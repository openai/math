module

public import OAI.NumberTheory.BSD.C02.Landing.Flight
public import OAI.NumberTheory.BSD.C02.Landing.Manifest
import OAI.NumberTheory.BSD.C02.Assign.CoreSlotsVec
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.Landing.Arc
import OAI.NumberTheory.BSD.C02.Compare.Slim
import OAI.NumberTheory.BSD.C03.Lit.Rank
import OAI.NumberTheory.BSD.C04.Cells.Minor
import OAI.NumberTheory.BSD.C04.Cells.MinorNF
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Graph relations on the enlarged samples

First, complete the source-join rank estimate. Use `Dial` for growth
bounds; rank-map compatibility from `Lit`; `Cells` for minor existence,
archimedean determinant bound and application of product formula. Thus
`arc`, applying `wing_arc`.

Decode an arbitrary legless register on a comparison sample back to the
core on trial rows. Under these identifications we read all the relations
from `Swallow`. In particular the binary stack is exactly the binary sum
reshape and the rational bool shear is the lower shear on rows.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open HeckeWeil AR G Graphs Assign Palette
open scoped RankCircuits

variable {B : Bench} {ρ : Roster Time}

section Arc
open Real Filter
open scoped Topology

variable {I : Type 1} {C : Catalog Arena2}
variable {R : Run B} {v : B.V} {l : Gear} (T : Trial R v l I)
variable (d : Dial B) {j : ℕ} (m : Sq B.F j)

private theorem row_small :
    ∀ᶠ t in timeF, (Fintype.card (d.row j t) : ℝ) ≤ exp (B.rate t) := by
  apply eventually_timeUF.mpr
  filter_upwards [(d.slim j).subexp] with n hn
  filter_upwards [hn (B.fuel n) (B.fuel_pos n)] with t ht
  rw [Bench.rate, mul_comm]
  exact ht

private theorem rank_script (p : I) :
    (T.script d m p).rank = (m (d.D (T.time p))).rank :=
  Lit.matrix_rank_map (B.emb v) (m (d.D (T.time p)))

private theorem rank_limit :
    Tendsto (fun p => ((T.script d m p).rank : ℝ) / Fintype.card (d.row j (T.time p)))
      T.uf (𝓝 (d.frac m)) := by
  have ht : Tendsto d.D timeF d.U := tendsto_map
  apply ((d.tends_frac m).comp (ht.comp T.tendsto_time)).congr
  intro p
  rw [rank_script, d.card_row, Nat.cast_pow]
  rfl

private theorem fin_log_det {D : ℕ+} {u b : ℝ} (hk : ((m D).rank : ℝ) ≤ exp u)
    (ha : ∀ g : B.F →+* ℂ, ∀ i j, ‖g (m D i j)‖ ≤ exp b)
    {r c : Fin (m D).rank → Idx j D} (hne : ((m D).submatrix r c).det ≠ 0) :
    -(B.F.deg : ℝ) * ((m D).rank * (u + b)) ≤
      log ‖B.emb v (((m D).submatrix r c).det)‖ := by
  apply C04.Minor.fin_log_lower
  · intro w
    apply C04.Minor.fin_det
    exact fun i j => RankCircuits.finEmb_norm_le_one w.2 ⟨_, m.integral D (r i) (c j)⟩
  · intro g
    rw [log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero g).mpr hne)), g.map_det]
    exact C04.Minor.det_arch _ _ _ hk (fun i j => ha g (r i) (c j))

private theorem eventually_minor :
    ∀ᶠ p in T.uf,
      Minor (T.cv.tariff p) (T.script d m p) ((l : ℝ) * d.slack m) := by
  let b := m.growth.choose
  have hb : Growth m b := m.growth.choose_spec
  filter_upwards [T.tendsto_time.eventually (row_small (j := j) d),
    T.tendsto_time.eventually (d.arch hb zero_lt_one)] with p h ha
  let D := d.D (T.time p)
  let u := B.rate (T.time p)
  have hu : 0 < u := B.rate_pos _
  have hk : ((m D).rank : ℝ) ≤ Fintype.card (d.row j (T.time p)) :=
    Nat.cast_le.mpr (Matrix.rank_le_card_width _)
  obtain ⟨r,c,hne⟩ := C04.Minor.exists_minor (m D)
  have he : ((T.script d m p).submatrix r c).det =
      B.emb v (((m D).submatrix r c).det) :=
    ((B.emb v).map_det ((m D).submatrix r c)).symm
  refine ⟨_, (rank_script T d m p).symm, r, c, he.trans_ne ((map_ne_zero _).mpr hne), ?_⟩
  rw [he, Trial.abv_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fin_log_det m (v := v) (b := (d.σ * b + 1) * u) (hk.trans h) ha hne)
    (T.cv.tariff p).pos.le)
  have hs : 0 ≤ (l : ℝ) * d.slack m := by
    have := d.pos
    have := hb.1
    have := show 0 < (l : ℝ) from l.2
    change 0 ≤ (l : ℝ) * (B.F.deg * (d.σ * b + 2))
    positivity
  refine (neg_le_neg (mul_le_mul_of_nonneg_left hk hs)).trans_eq ?_
  change -((l : ℝ) * (B.F.deg * (d.σ * b + 2)) * (m D).rank) =
    ((l : ℝ) / u) * (- (B.F.deg : ℝ) * ((m D).rank * (u + (d.σ * b + 1) * u)))
  field_simp
  ring

/-- Source join tracks the dial rank, with error proportional to the trial
gear and independent of duration. -/
private theorem arc (c : Coda T.cv C) {s : ℝ} (hs : 0 ≤ s) :
    2 * len (c.W.swallow 1 (T.script d m) s ⊔ c.W.twin (shift 0 s) 0) - s ∈
      Set.Icc (s * d.frac m - (l : ℝ) * d.slack m) (s * d.frac m) := by
  rw [c.W.swallow_source]
  refine wing_arc _ _ _ ?_ (rank_limit T d m) (eventually_minor T d m) hs
  intro p x y
  rw [Trial.abv_eq]
  exact B.norm_intEmb_le_one v (d.literal m (T.time p) x y)

end Arc

namespace Dial

variable [Nonempty Time] {Site : Type} {C : Catalog Site}

@[expose] public section

def Fits (d : Dial B) (ρ : Roster Time) : Prop :=
  ∀ j, ρ.allows (d.row j)

/-- Dial rows as palette graph registers. -/
@[implicit_reducible] def regs (d : Dial B) (C : Catalog Site) (h : d.Fits ρ) : Regs (palette C ρ) where
  reg j := badge C ρ 1 _ (h j)
  merge e := regular _ _ (.rightUnit 1) (d.glue e)
  unit := regular _ _ (.refl 1) (fun _ => {
    toFun := fun _ => Fin.elim0
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun i => Fin.elim0 i
  })
  merge_assoc e f g k := gate_ext_empty ((Rack.Iso.rightUnit (1*1)).trans (.rightUnit 1))
    (funext fun _ => Equiv.ext fun _ => append_assoc e f g k _ _ _)
  merge_unit _ := gate_ext_empty (.rightUnit 1)
    (funext fun _ => Equiv.ext fun _ => append_unit_right _ _)

end
end Dial

private theorem mix_shear {I : Type 1} {K : Type} [Field K] [CharZero K]
    (a : Atmos I K) [a.Air] (A : Row I) :
    Change.mix a RowWeb.duo A Slots.boolShear = leanTwo A := by
  have hm (b c : Bool) : Win.mat .two Slots.boolShear b c =
      if b = false ∧ c = true then 0 else 1 := by
    rw [Win.mat_apply]
    cases b <;> cases c <;> simp [Slots.boolShear, Slots.only]
  ext i ⟨b,j⟩ ⟨c,k⟩
  rw [Change.mix, Change.prod_hom, Mat.kron_apply, Matrix.kroneckerMap_apply,
    Change.refl_hom, leanTwo, ← Change.perm_symm, Change.trans_hom, Change.trans_hom,
    Change.perm_hom, Change.perm_hom, Mat.mul_perm_apply, Mat.perm_mul_apply, Change.lower_hom]
  change Bool at b c
  change Rat.castHom K (Win.mat .two Slots.boolShear b c) * _ = _
  rw [hm]
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
      and_self, ite_false, ite_true, map_zero, map_one, one_mul, zero_mul] <;> rfl

variable [Nonempty Time] {I : Type 1}

private theorem two {Site} {C : Catalog Site} {A : palette C ρ} (h : Plain A) :
    Plain (pairReg A) := (Plain.copy .two).box h

section
variable {Site K : Type} [Field K] [CharZero K] {a : Atmos I K} [a.Air]
variable {C : Catalog Site}

variable {W : WOps a C} [WCore W] {f : I → Time} {U : Web (palette C ρ)} [Lat U] [Blocks U]
variable {L : C.kind → Slot}
variable {Y : ∀ k, W.toRowWeb.pull f (.single k) (L k).row}

variable (r : Reads (W.toRowWeb.pull f) U L Y) {A D : palette C ρ}

/-- Decode a legless point into the trial core. The relation packages
plainness along with the identification. -/
private def Read (x : U A) (x' : W 1 (A.row ∘ f)) : Prop :=
  ∃ h, r.plain h x = x'

private theorem zero (h : Plain A) : Read r (0 : U A) 0 :=
  ⟨h, r.plain_zero h⟩

private theorem base (h : Plain A) (s) : Read r (anchor s : U A) (shift 0 s) :=
  ⟨h, by rw [anchor, r.plain_shift, r.plain_zero]⟩

namespace Read
variable {r} {x y : U A} {x' y' : W 1 (A.row ∘ f)}

private theorem eq : Read r x x' → Read r y y' → x' = y' → x = y := by
  rintro ⟨h,rfl⟩ ⟨_,rfl⟩
  exact fun he => (r.plain h).injective he

private theorem length : Read r x x' → len x = len x' := by
  rintro ⟨h,rfl⟩
  exact (r.plain_len h x).symm

private theorem dist_eq : Read r x x' → Read r y y' → dist x y = dist x' y' := by
  rintro ⟨h,rfl⟩ ⟨_,rfl⟩
  exact ((r.plain h).dist_eq ..).symm

private theorem join :
    Read r x x' → Read r y y' → Read r (x ⊔ y) (x' ⊔ y') := by
  rintro ⟨h,rfl⟩ ⟨_,rfl⟩
  exact ⟨h, r.plain_sup h x y⟩

private theorem le (hx : Read r x x') (hy : Read r y y') (h : x' ≤ y') : x ≤ y :=
  sup_eq_right.mp ((hx.join hy).eq hy (sup_eq_right.mpr h))

private theorem act (d : Plain D) (g : A ⟶ᵍ D) :
    Read r x x' → Read r (g ▷ᵍ x) (W.perm (RowWeb.pullIso f g.perm) x') := by
  rintro ⟨a,rfl⟩
  exact ⟨d, (r.plain_act a d g x).trans (W.pull_reindex ..)⟩

private theorem ten {z : U D} {z'} :
    Read r x x' → Read r z z' →
    Read r (x ⊗ᵍ z) (W.via (.leftUnit 1) (W.ten x' z')) := by
  rintro ⟨a,rfl⟩ ⟨d,rfl⟩
  exact ⟨a.box d, (r.plain_tensor a d x z).trans (W.pull_ltensor ..)⟩

private theorem pair :
    Read r x x' → Read r y y' → Read r (x ⊕ᵍ y) (W.twin x' y') := by
  rintro ⟨a,rfl⟩ ⟨_,rfl⟩
  refine ⟨two a, (r.plain_stack .two a _).trans ?_⟩
  exact W.stack_duo (fun i => r.plain a ((fun | false => x | true => y) i))

private theorem tilt {z : U (pairReg A)} {z'} (h : Plain A) :
    Read r z z' → Read r (mix .two Slots.boolShear z) (W.act (leanTwo _) z') := by
  rintro ⟨a,rfl⟩
  refine ⟨a, (r.plain_mix .two h _ z).trans ?_⟩
  rw [← mix_shear]
  rfl

private theorem transpose {z : U (pairReg (pairReg A))} {z'} (hz : Read r z z') :
    Read r (transposeGate A ▷ᵍ z) (W.perm (twirl (A.row ∘ f)) z') :=
  hz.act hz.choose _

private theorem shape (hx : Read r x x') {s q : ℝ}
    (g : 0 ≤ x' ∧ x' ≤ shift 0 s ∧ len x' = q * s ∧ dist 0 x' ^ 2 = q * s^2) :
    Single.Shape s q x :=
  ⟨(zero r hx.choose).le hx g.1, hx.le (base r hx.choose _) g.2.1,
   hx.length.trans g.2.2.1, by rw [(zero r hx.choose).dist_eq hx]; exact g.2.2.2⟩

end Read

private theorem diag (h : Plain A) (s) :
    Read r (shear (anchor s : U A) 0) (W.swallow 1 1 s) := by
  rw [W.swallow_one]
  exact ((base r h s).pair (zero r h)).tilt h

end

variable {C : Catalog Arena2} {U : Web (palette C ρ)} [Lat U] [Blocks U]
variable {R : Run B} {v : B.V} {l : Gear} (T : Trial R v l I) (c : Coda T.cv C)
variable {d : Dial B} (h : d.Fits ρ)

variable (C)

private theorem bare (j) : Plain ((d.regs C h).reg j) := ⟨.refl 1⟩

public theorem Dial.plain_pair (j) : Plain (pairReg ((d.regs C h).reg j)) := two (bare C h j)

public theorem Dial.plain_four (j) : Plain (pairReg (pairReg ((d.regs C h).reg j))) :=
  two (Dial.plain_pair C h j)

variable {C}
variable (G : ∀ {j}, Sq B.F j → U (pairReg ((d.regs C h).reg j)))
variable (K : ∀ {j}, Sq B.F j → Sq B.F j → U (pairReg (pairReg ((d.regs C h).reg j))))
variable {s : ℝ}

open Dial

public theorem formation [ColumnAPI] {L : C.kind → Slot} {Y}
    (r : Reads (c.W.toRowWeb.pull T.time) U L Y)
    (hs : 0 ≤ s)
    (g : ∀ {j} (m : Sq B.F j), r.plain (plain_pair C h j) (G m) =
      T.path c (d.graph m) s)
    (k : ∀ {j} (m n : Sq B.F j), r.plain (plain_four C h j) (K m n) =
      T.path c (d.fork m n) s) :
    Single.Formation d v (d.regs C h) l s G K := by
  have g {j} (m : Sq B.F j) : Read r (G m) (c.W.swallow 1 (T.script d m) s) :=
    ⟨_, (g m).trans (T.path_swallow c d m hs)⟩
  have k {j} (m n : Sq B.F j) : Read r (K m n) (c.W.forked 1 (T.script d m) (T.script d n) s) :=
    ⟨_, (k m n).trans (T.path_forked c d m n hs)⟩
  have hz j := zero r (bare C h j)
  have hb j := base r (bare C h j) s
  have hb₂ j := base r (plain_pair C h j) s
  have hd j := diag r (bare C h j) s
  have ii {j} (m : Sq B.F j) := T.integral_script d m
  exact {
    graph m := (g m).shape (c.W.swallow_shape 1 (ii m) hs)
    target {j} m := ((g m).join ((hz j).pair (hb j))).eq (hb₂ j)
      (c.W.swallow_target 1 (ii m) hs)
    source {j} m := by
      rw [((g m).join ((hb j).pair (hz j))).length]
      exact arc T d m c hs
    cylinder {i j t e m n} he := (g n).eq (((g m).ten (hz j)).act (plain_pair C h t) _)
      (c.W.swallow_stretch (RowWeb.pullIso T.time (d.glue e)) (T.script_cyl d he) s).symm
    swap {i j t e e' m} he := (g m).eq ((hd t).act (plain_pair C h t) _) (by
      have hp : RowWeb.pullIso T.time (sndGate ((d.regs C h).swapGate e e')).perm =
          back (RowWeb.pullIso T.time (d.tumble e e')) := by
        funext a; exact Equiv.ext (by rintro ⟨_|_,_⟩ <;> rfl)
      rw [hp]
      exact (c.W.swallow_back _ (T.script_swap d he) s).symm)
    depth {m _} _ hu he := (g m).eq ((hb 0).pair (hz 0)) (by
      rw [he]
      exact c.W.swallow_flat 1 (T.script_depth d hu))
    fork m n := (k m n).shape (c.W.forked_shape 1 (ii m) (ii n) hs)
    thin m n := (k m n).le ((g m).pair (g n)) (c.W.forked_thin 1 (ii m) (ii n) hs)
    diag {j} m n := (k m n).transpose.le ((hd j).pair (hb₂ j))
      (c.W.forked_diag 1 (ii m) (ii n) hs)
    mul {j m n b} he := (k m n).transpose.le ((hb₂ j).pair (g b))
      (c.W.forked_mul 1 (ii m) (ii n) (ii b) (T.script_mul d he) hs)
    add {j m n b} he := ((k m n).tilt (plain_pair C h j)).le ((hb₂ j).pair (g b))
      (c.W.forked_add 1 (ii m) (ii n) (ii b) (T.script_add d he) hs)
  }

end OAI.NumberTheory.BSD.C02.Landing
