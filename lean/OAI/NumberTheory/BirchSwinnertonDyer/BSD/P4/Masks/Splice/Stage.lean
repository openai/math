module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Splice.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Algebra of the box witnesses

Here we only use the slot-action picture (on a field grid, after
testing at a modulus), no geometry or entropy.

Use wider wires at fixed sector heights. A slot mask operator is
measured via witnesses in the wider wire, splitting its input under
a pair of conditions. These are imposed through a certain duration
via modified jets. The wider-wire witnesses can represent the operator
exactly. And the ambiguity (if using arbitrary splitting witnesses) has
small measure **after read to target**, without any restriction on
wire width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Masks.Splice
open P2 P3 Jets SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

section

variable {ι : Type} [Fintype ι] {X Y : C} {A : ι → C} {f : ∀ i, X ⟶ A i}

lemma part_ext (h : Partition f) {a b : Y ⟶ X} (e : ∀ i, a ≫ f i = b ≫ f i) :
    a = b := by
  rw [← sub_eq_zero, ← Subobject.image_eq_bot_iff, ← le_bot_iff]
  apply le_trans _ h.impose_bot.le
  rw [Jets.impose_bot]
  refine le_iInf fun i => Subobject.image_le_kernel_iff.mpr ?_
  rw [Preadditive.sub_comp, e, sub_self]

lemma part_solve (h : Partition f) (g : ∀ i, Y ⟶ A i) :
    ∃ a : Y ⟶ X, ∀ i, a ≫ f i = g i := by
  have : Mono (biproduct.lift f) :=
    ⟨fun _ _ e => part_ext h (fun i => by
      rw [← biproduct.lift_π f i, ← Category.assoc, e, Category.assoc])⟩
  have := isIso_of_mono_of_len_le (biproduct.lift f) (by rw [h.full, len_biproduct])
  refine ⟨biproduct.lift g ≫ inv (biproduct.lift f), fun i => ?_⟩
  rw [Category.assoc, ← biproduct.lift_π f i, IsIso.inv_hom_id_assoc, biproduct.lift_π]

end

/-! ## Width schedule -/

variable {v : Place ℚ}

/-- Witness wire, parameter L controls both duration and width. -/
def room (S U : Pane v) (B : ℝ) (p : Pole) (L : ℝ) : Pole :=
  (active U).widen (S.τ + (p ⊓ (B • Pole.atBase v))) (max (2 * B) L)

lemma width_room (S U : Pane v) (B p L) : (room S U B p L).width = max (2 * B) L :=
  Sector.widen_width ..

lemma room_mono (S U : Pane v) (B p) : Monotone (room S U B p) :=
  fun _ _ le => Sector.widen_mono _ _ (sup_le_sup_left le _)

variable {S U : Pane v} {p : Pole} {B : ℝ}

structure Budgeted (S U : Pane v) (p : Pole) (B : ℝ) : Prop where
  move : S.CanMove p U
  nonneg : 0 ≤ p
  paid : ∀ y ∈ U.region, S.depth y.lab + p y.lab ≤ B
  budget : 0 < B
  input : S.depth.width ≤ B
  output : U.depth.width ≤ B

lemma Budgeted.le_room (h : Budgeted S U p B) (L) : S.τ ≤ room S U B p L := by
  let b := B • Pole.atBase v
  have hw : (S.τ + (p ⊓ b)).width ≤ max (2 * B) L := by
    apply le_sup_of_le_left
    rw [Pole.width_add, Pane.width_τ, two_mul]
    exact add_le_add h.input ((Pole.width_le_width inf_le_right).trans (by simp [b]))
  refine le_trans ?_ ((active U).widen_mono _ hw)
  rw [Sector.widen_self]
  exact le_add_of_nonneg_right (le_inf h.nonneg (smul_nonneg h.budget.le (Pole.atBase_nonneg v)))

lemma Budgeted.room_eq (b : Budgeted S U p B) (L) :
    ∀ y ∈ U.region, room S U B p L y.lab = S.hi y.lab + p y.lab := by
  intro y hy
  have h : p y.lab ≤ B := by
    linarith [b.paid y hy, show 0 ≤ S.depth y.lab from S.depth_nonneg _]
  simp [room, Sector.widen, show (active U).v = v from rfl, y.atBase_lab_of_ne (Pane.ne_aux v), h]

lemma Budgeted.below (b : Budgeted S U p B) (L) : U.Below (room S U B p L) :=
  fun y hy => (b.room_eq L y hy).le.trans (b.move.hi y hy)

variable {F : Level}

abbrev endHi (S : Pane v) (p : Pole) (i : Cells U F) := hi S i + val p i

structure Festival (S U : Pane v) (p : Pole) (B : ℝ) (F : Level) : Prop
    extends Grid S U p F, Budgeted S U p B where
  fee : Res U F p

open Filter in
lemma Budgeted.eventually_festival (b : Budgeted S U p B) :
    ∀ᶠ F in atTop, Festival S U p B F := by
  filter_upwards [eventually_grid b.move, eventually_res U p] with F g f
  exact ⟨g,b.nonneg,b.paid,b.budget,b.input,b.output,f⟩

namespace Festival

variable (h : Festival S U p B F)
include h

lemma pole (i : Cells U F) (L) : (sector U i).At (room S U B p L) (endHi S p i) :=
  fun y hy => (h.room_eq L y (cell_region h.ddep i hy)).trans
    (congrArg₂ _ (h.src i y hy) (h.fee i y hy))

lemma duration (i : Cells U F) : dep S i + val p i ≤ B :=
  h.paid _ (region_pt U i)

lemma d_le (i : Cells U F) : dep S i ≤ B :=
  (le_add_of_nonneg_right (h.nonneg _)).trans (h.duration i)

variable {P : ProCompletion C} (T : Theatre P)

lemma solve {d L : ℝ} (hd : 0 ≤ d) (le : d ≤ L)
    {X : C} (g : ∀ i : Cells U F, X ⟶ (T.run (sector U i)).slot (endHi S p i) d) :
    ∃ a : X ⟶ T.W.obj (room S U B p L),
      ∀ i, a ≫ T.read (sector U i) (endHi S p i) d _ = g i := by
  let q := room S U B p L
  let w := ∑ i : Cells U F, d⁺ * (sector U i).width
  let z := (active U).widen q w
  have l : z ≤ q := by
    calc
      z ≤ (active U).widen q q.width := by
        apply (active U).widen_mono
        unfold w q
        rw [← Finset.mul_sum, posPart_eq_self.mpr hd, width_room]
        exact le_sup_of_le_right ((mul_le_of_le_one_right hd (sum_width_le_one U F)).trans le)
      _ = q := Sector.widen_self ..
  have part : Partition (fun i : Cells U F => T.read (sector U i) (endHi S p i) d z) :=
    T.partition_read ((active U).piece_apart F) (fun i => (h.pole i L).widen w)
      (Sector.widen_width ..).symm
  obtain ⟨a,ha⟩ := part_solve part g
  refine ⟨a ≫ T.W.incl l, fun i => ?_⟩
  rw [Category.assoc, T.incl_read _ (h.pole i L).below, ha]

end Festival

/-! ## Witness cut -/

variable {P : ProCompletion C} {T : Theatre P}
variable {I : Cells U F → Type} {χ : ∀ i : Cells U F, Chart (T.run (sector U i)) (I i)}

open Subobject

abbrev Mid (T : Theatre P) (S U : Pane v) (B : ℝ) (p : Pole) (L : ℝ) :=
  T.W.obj (room S U B p L)

/-- Modified vanishing condition through duration D. -/
def restraint (S : Pane v) (p : Pole) (χ : ∀ i : Cells U F, Chart (T.run (sector U i)) (I i))
    (A : ∀ i, Set (I i)) (D : ℝ) (q : Pole) : Subobject (T.W.obj q) :=
  impose (fun i => T.read (sector U i) (endHi S p i) D q)
    (fun i => (T.run (sector U i)).image D ((χ i).modif (endHi S p i) (A i) 1 D))

variable {L L' D D' : ℝ} {A : ∀ i, Set (I i)}

lemma restraint_pull (h : Festival S U p B F) (le : L ≤ L') :
    (restraint S p χ A D _).pull (T.W.incl (room_mono S U B p le)) =
      restraint S p χ A D _ := by
  simp only [restraint, impose, pull_iInf, ← pull_comp]
  exact iInf_congr fun i => by rw [T.incl_read _ (h.pole i L').below]

lemma restraint_anti (h : Festival S U p B F) (pos : ∀ i, (χ i).Pos)
    (hd : 0 ≤ D) (le : D ≤ D') :
    restraint S p χ A D' (room S U B p L) ≤ restraint S p χ A D _ := by
  refine iInf_mono fun i => ?_
  dsimp only
  rw [← T.read_move (h.pole i L).below le_rfl (sub_le_sub_left le _), pull_comp]
  apply pull_mono
  rw [← push_le_iff_le_pull, ← Run.short, Run.image_short]
  exact (T.run _).image_mono _ ((χ i).modif_anti (pos i) _ _ zero_le_one hd le_rfl le)
  exact le

lemma restraint_inf (pos : ∀ i, (χ i).Pos) (hd : 0 ≤ D) (q : Pole) :
    restraint S p χ A D q ⊓ restraint S p χ Aᶜ D q =
    restraint S p χ (fun _ => Set.univ) D q := by
  have e (i : Cells U F) (h) :
      (χ i).modif h (A i) 1 D ⊓ (χ i).modif h (Aᶜ i) 1 D =
        (χ i).modif h Set.univ 1 D := by
    apply le_antisymm
    · refine le_iInf₂ fun j _ => ?_
      by_cases hj : j ∈ A i
      · exact inf_le_of_left_le (iInf₂_le j hj)
      · exact inf_le_of_right_le (iInf₂_le j hj)
    · exact le_inf
        (le_iInf₂ fun j _ => iInf₂_le j (Set.mem_univ _))
        (le_iInf₂ fun j _ => iInf₂_le j (Set.mem_univ _))
  rw [restraint, restraint, ← impose_inf, restraint]
  congr 1
  funext i
  rw [← Run.image_inf_of_le _ _ ((χ i).tail_modif (pos i) _ _ zero_le_one hd), e]

/-! ## Playing the cue -/

abbrev out (T : Theatre P) (S U : Pane v) (B : ℝ) (p : Pole) (L : ℝ) :
    Mid T S U B p L ⟶ T.W.obj U.τ :=
  U.read T.W.toFunctor _

abbrev Budgeted.enter (b : Budgeted S U p B) (T : Theatre P) (L : ℝ) :
    T.W.obj S.τ ⟶ Mid T S U B p L :=
  T.W.incl (b.le_room L)

/-- Facts used at one cell:
* Actual chosen mask at fee c; its cue and its complement have expected range.
* Production at possibly higher fee (for ambiguity).
-/
structure Role {Z : Sector} {J : Type} [Fintype J]
    (L : Chart (T.run Z) J) (A : Set J) (a : Operator T) (c c₀ : ℝ) : Prop where
  costs : Costs T Z a c
  keep (h d) : imageSubobject (cue T Z a h (h+c) d) ≤
    (T.run Z).image d (L.K (h+c) Aᶜ)
  drop (h d) : imageSubobject (cue T Z (1-a) h (h+c) d) ≤
    (T.run Z).image d (L.K (h+c) A)
  full : ∃ q, Production L c₀ q

variable [∀ i, Fintype (I i)]

structure Show (S : Pane v) (p : Pole) (B : ℝ)
    (χ : ∀ i : Cells U F, Chart (T.run (sector U i)) (I i))
    (A : ∀ i, Set (I i)) (a : LocallyConstant (PlaceOver v) (Operator T)) : Prop
    extends Festival S U p B F where
  allowed : S.Allows U a
  resolved : Resolves U F a
  role (i : Cells U F) : Role (χ i) (A i) (a (pt U i)) (val p i) (B - dep S i)

namespace Show

variable {a : LocallyConstant (PlaceOver v) (Operator T)}
variable (h : Show S p B χ A a)
include h

def cuePart (_h : Show S p B χ A a) (i : Cells U F) (d : ℝ) :
    T.W.obj S.τ ⟶ (T.run (sector U i)).slot (endHi S p i) d :=
  T.read (sector U i) (hi S i) d S.τ ≫
    cue T (sector U i) (a (pt U i)) (hi S i) (endHi S p i) d

omit [Length.Complete C] in
lemma positive (i) : (χ i).Pos := by
  obtain ⟨_,H⟩ := (h.role i).full
  exact H.sound.pos

/-- Exact masked output admits splitting witnesses on every wider
wire: prescribe all sector slot reads simultaneously. -/
lemma exact_witness (hd : B ≤ L) :
    ∃ g : T.W.obj S.τ ⟶ Mid T S U B p L,
      g ≫ out T S U B p L = S.transport U a ∧
      imageSubobject g ≤ restraint S p χ Aᶜ L _ ∧
      imageSubobject (h.enter T L - g) ≤ restraint S p χ A L _ := by
  have hl := h.budget.le.trans hd
  obtain ⟨g,e⟩ := h.solve T hl le_rfl (fun i => h.cuePart i L)
  refine ⟨g,?_,?_,?_⟩
  · apply part_ext (h.partition T)
    intro i
    have le := sub_le_sub_left ((h.d_le i).trans hd)
    rw [Category.assoc, h.transport_proj h.allowed h.resolved i (h.role i).costs,
      out, h.read_proj i (h.below L) (h.pole i L).below,
      ← T.read_move (h.pole i L).below le_rfl (le _),
      ← Category.assoc, ← Category.assoc, e, cuePart]
    rw [Category.assoc (T.read ..), ← (h.role i).costs.natural le_rfl le_rfl le_rfl (le _)
      le_rfl (le _), T.read_move_assoc (h.τ i).below, Category.assoc]
  · refine le_impose.mpr fun i => ?_
    rw [← push_top, ← push_comp, e, cuePart, push_comp]
    exact (push_le_image ..).trans (((h.role i).keep ..).trans
      ((T.run _).image_mono L ((χ i).K_modif (h.positive i) _ _ hl)))
  · refine le_impose.mpr fun i => ?_
    have le : hi S i ≤ endHi S p i := le_add_of_nonneg_right (h.nonneg _)
    rw [← push_top, ← push_comp, Preadditive.sub_comp, e, Budgeted.enter,
      T.incl_read _ (h.pole i L).below, cuePart,
      ← T.read_move (h.τ i).below le (sub_le_sub_right le L),
      ← Preadditive.comp_sub,
      ← cue_one T _ le L, ← cue_sub (.one (h.nonneg _)) (h.role i).costs le_rfl, push_comp]
    exact (push_le_image ..).trans (((h.role i).drop ..).trans
      ((T.run _).image_mono L ((χ i).K_modif (h.positive i) _ _ hl)))

/-- Ambiguity read at one cell. -/
private lemma ambiguity_cell (hd : B ≤ D) (L) (i : Cells U F) :
    size (((restraint S p χ (fun _ => Set.univ) D (room S U B p L)).push
          (out T S U B p L)).push (proj T i)) ≤
      B / D * (B * T.factor) * (sector U i).width := by
  obtain ⟨q,H⟩ := (h.role i).full
  have hb := h.budget
  have hD : 0 < D := hb.trans_le hd
  have lt : 0 ≤ B / D := by positivity
  rw [← push_comp, out, h.read_proj i (h.below L) (h.pole i L).below, push_comp]
  refine (size_push_le ..).trans ?_
  rw [← T.read_move (h.pole i L).below le_rfl
    (sub_le_sub_left ((h.d_le i).trans hd) _), push_comp]
  refine (size_mono (push_mono _ (le_impose.mp le_rfl i))).trans ?_
  have le := (h.d_le i).trans hd
  rw [← Run.short, Run.image_short]
  · refine (H.action.ambiguity H.sound.pos H.sound.dep H.sound.total _ hD lt
      ((div_le_one hD).mpr hd) (by rw [add_sub_cancel])).trans ?_
    rw [Run.len_slot, add_sub_cancel, max_eq_left hb.le,
      mul_assoc, mul_right_comm B T.factor, mul_assoc, ← T.run_weight]
  · exact le

/-- Splitting ambiguity has small rank after reading out. -/
lemma ambiguity (hd : B ≤ D) (L) :
    size (((restraint S p χ Aᶜ D (room S U B p L)) ⊓
          (restraint S p χ A D _)).push (out T S U B p L)) ≤
      B / D * (B * T.factor) := by
  have hb := h.budget
  have hD := hb.trans_le hd
  rw [inf_comm, restraint_inf h.positive hD.le]
  refine (size_part_le (h.partition T) _).trans
    ((Finset.sum_le_sum fun i _ => h.ambiguity_cell hd L i).trans ?_)
  rw [← Finset.mul_sum]
  have := T.factor_nonneg
  exact mul_le_of_le_one_right (by positivity) (sum_width_le_one U F)

end Show
end BSD.P4.Masks.Splice

end OAI.NumberTheory.BirchSwinnertonDyer
