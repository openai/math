module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector.SectorPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Splicing local cues

Decompose at a finite level, over those cells where the output slot
has positive depth. Transport is then governed by a single cue per
cell. Here we give that formula and deduce a local-to-global rule for
rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Jets Filter

variable {v : Place ℚ}

namespace Splice

variable (U : Pane v)

/-- Active sector of a pane. -/
@[instance_reducible] def active : Sector where
  v := v
  U := ⟨{y | 0 < U.depth y.lab},
    ⟨⟨U.depth.locallyConstant_lab v (Set.Ioi 0)ᶜ⟩, U.depth.locallyConstant_lab v (Set.Ioi 0)⟩⟩

lemma region {y : PlaceOver v} (hy : y ∈ (active U).U) : y ∈ U.region :=
  U.mem_region y (sub_pos.mp hy)

abbrev Cells (F : Level) := (active U).places F

variable {F : Level}

abbrev sector (i : Cells U F) : Sector := (active U).piece F i

def pt (i : Cells U F) : PlaceOver v := i.property.choose

lemma mem (i : Cells U F) : pt U i ∈ (sector U i).U := i.property.choose_spec.2

lemma region_pt (i : Cells U F) : pt U i ∈ U.region :=
  region U i.property.choose_spec.1

/-- Data passing to the finite grid. -/
def Resolves {α : Type*} (F : Level) (f : PlaceOver v → α) : Prop :=
  ∀ (i : Cells U F), ∀ y ∈ (sector U i).U, f y = f (pt U i)

lemma eventually_resolves {α : Type*} {f : PlaceOver v → α} (lf : IsLocallyConstant f) :
    ∀ᶠ F in atTop, Resolves U F f := by
  obtain ⟨F,h⟩ := PlaceOver.exists_factors f lf
  filter_upwards [eventually_ge_atTop F] with G hG i y hy
  have e : y.val.res G = (pt U i).val.res G :=
    Eq.trans (show _ = i.val from hy) (Eq.symm (mem U i))
  exact h _ _ (by simpa using congrArg (Level.below hG) e)

/-- Pole data passing to the finite grid. -/
abbrev Res (F : Level) (p : Pole) : Prop :=
  ∀ i : Cells U F, (sector U i).At p (p (pt U i).lab)

lemma eventually_res (p : Pole) : ∀ᶠ F in atTop, Res U F p :=
  eventually_resolves U (p.locallyConstant_lab v)

/-- Weighted sum as a pole, computation on a cell. -/
lemma integrate_lab (f : Cells U F → ℝ) (i : Cells U F) (y) (hy : y ∈ (sector U i).U) :
    (∑ i, f i • (sector U i).pole) y.lab = f i := by
  rw [Pole.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pole.smul_apply, (sector U i).pole_one _ hy, mul_one]
  · intro j _ hj
    have := ((active U).piece_apart F hj y.lab).resolve_right
      (ne_zero_of_eq_one ((sector U i).pole_one _ hy))
    rw [Pole.smul_apply, this, mul_zero]

lemma integrate_or (f : Cells U F → ℝ) (x : Label) :
    (∑ i, f i • (sector U i).pole) x = 0 ∧ U.depth x = 0 ∨
      ∃ i : Cells U F, ∃ y ∈ (sector U i).U, x = y.lab := by
  classical
  induction x using PlaceOver.lab_cases v with
  | onLab y =>
    by_cases hy : ∃ i : Cells U F, y ∈ (sector U i).U
    · obtain ⟨i,hi⟩ := hy
      exact Or.inr ⟨i,y,hi,rfl⟩
    refine Or.inl ⟨?_, le_antisymm ?_ (U.depth_nonneg _)⟩
    · rw [Pole.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Pole.smul_apply, Sector.pole, Pole.sector_lab, _root_.ite_eq_right (not_exists.mp hy i), mul_zero]
    · by_contra! pos
      exact hy ⟨⟨_, (active U).res_mem_places F (x := y) pos⟩,rfl⟩
  | off x hx =>
    refine Or.inl ⟨?_, U.depth_off hx⟩
    rw [Pole.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pole.smul_apply, Sector.pole, Pole.sector_off (sector U i).v _ hx, mul_zero]

lemma sum_le {p : Pole} {f : Cells U F → ℝ}
    (hp : 0 ≤ p) (le : ∀ i, ∀ y ∈ (sector U i).U, f i ≤ p y.lab) :
    ∑ i, f i * (sector U i).width ≤ p.width := by
  suffices (∑ i, f i • (sector U i).pole) ≤ p by
    simpa using Pole.width_le_width this
  intro x
  rcases integrate_or U f x with h|⟨i,y,hy,rfl⟩
  · exact h.1.le.trans (hp x)
  rw [integrate_lab U f i y hy]
  exact le i y hy

lemma sum_width_le_one (F) : ∑ i : Cells U F, (sector U i).width ≤ 1 := by
  simpa using sum_le U (F := F) (f := fun _ => 1) (Pole.atBase_nonneg v)
    (by intro i y hy; change 1 ≤ Pole.atBase (sector U i).v y.lab; simp)

lemma sum_depth (hd : Res U F U.depth) :
    ∑ i : Cells U F, U.depth (pt U i).lab * (sector U i).width = U.depth.width := by
  let f (i : Cells U F) := U.depth (pt U i).lab
  suffices ∑ i, f i • (sector U i).pole = U.depth by
    simpa using congrArg Pole.width this
  ext x
  rcases integrate_or U f x with h|⟨i,y,hy,rfl⟩
  · exact h.1.trans h.2.symm
  exact (integrate_lab U f i y hy).trans (hd i y hy).symm

variable {U}

lemma cell_region (hd : Res U F U.depth) (i : Cells U F) :
    ((sector U i).U : Set _) ⊆ U.region := by
  intro y hy
  apply region
  change 0 < U.depth y.lab
  erw [hd i y hy]
  exact i.property.choose_spec.1

variable {S : Pane v}

/-- At a cell. -/
abbrev val (p : Pole) (i : Cells U F) : ℝ := p (pt U i).lab

abbrev hi (S : Pane v) (i : Cells U F) := val S.hi i

abbrev dep (S : Pane v) (i : Cells U F) := val S.depth i

lemma dep_nonneg (S : Pane v) (i : Cells U F) : 0 ≤ dep S i := S.depth_nonneg _

lemma hi_dep (S : Pane v) (i : Cells U F) : hi S i - dep S i = val S.lo i :=
  sub_sub_cancel ..

section Focus

open Topology

variable (U) (y : PlaceOver v)

/-- Cells focusing in on y. -/
def focus : Filter (Σ F, Cells U F) :=
  comap Sigma.fst atTop ⊓ comap (fun i => pt U i.2) (𝓝 y)

lemma focus_level : Tendsto Sigma.fst (focus U y) atTop :=
  tendsto_iff_comap.mpr inf_le_left

lemma focus_pt : Tendsto (fun i => pt U i.2) (focus U y) (𝓝 y) :=
  tendsto_iff_comap.mpr inf_le_right

lemma focus_val (p : Pole) : ∀ᶠ i in focus U y, val p i.2 = p y.lab :=
  (focus_pt U y).eventually ((p.locallyConstant_lab v).eventually_eq y)

lemma focus_lc {α : Type*} (a : LocallyConstant (PlaceOver v) α) :
    ∀ᶠ i in focus U y, a (pt U i.2) = a y :=
  (focus_pt U y).eventually (a.isLocallyConstant.eventually_eq y)

lemma of_focus {P : ∀ F, Cells U F → Prop}
    (h : ∀ y ∈ U.region, ∀ᶠ i in focus U y, P i.1 i.2) :
    ∀ᶠ F in atTop, ∀ i, P F i := by
  let s (V : Set (PlaceOver v)) := ∀ᶠ F in atTop, ∀ i, pt U i ∈ V → P F i
  suffices s U.region from this.mono fun _ g i => g i (region_pt U i)
  refine U.closed.isCompact.induction_on (p := s)
    (Eventually.of_forall fun _ _ h => h.elim) (fun _ _ sub h => ?_)
    (fun _ _ h k => ?_) (fun y hy => ?_)
  · exact h.mono fun _ g i hi => g i (sub hi)
  · exact (h.and k).mono fun _ g i hi => hi.elim (g.1 i) (g.2 i)
  · obtain ⟨_,⟨a,ha,le⟩,_,⟨b,hb,le'⟩,k⟩ := mem_inf_iff_superset.mp (h y hy)
    refine ⟨b,nhdsWithin_le_nhds hb, ?_⟩
    filter_upwards [ha] with F hF i hi
    exact @k ⟨F,i⟩ ⟨le hF,le' hi⟩

end Focus

structure Grid (S U : Pane v) (p : Pole) (F : Level) : Prop where
  move : S.CanMove p U
  src : Res U F S.hi
  sdep : Res U F S.depth
  dst : Res U F U.hi
  ddep : Res U F U.depth

lemma eventually_grid {p} (h : S.CanMove p U) : ∀ᶠ F in atTop, Grid S U p F := by
  filter_upwards [eventually_res U S.hi, eventually_res U S.depth,
    eventually_res U U.hi, eventually_res U U.depth] with _ a b c d
  exact ⟨h,a,b,c,d⟩

private lemma project (i : Cells U F)
    (h : ((sector U i).U : Set _) ⊆ S.region)
    (hs : Res U F S.hi) (hd : Res U F S.depth) :
    S.CanMove 0 ((sector U i).pane (hi S i) (dep S i)) where
  sub := by erw [Sector.pane_region]; exact h
  hi y hy := by
    erw [Sector.pane_region] at hy
    erw [hs i y hy, Sector.pane_hi, Pole.zero_apply, add_zero]
  lo y hy := by
    erw [Sector.pane_region] at hy
    erw [Pole.zero_apply, add_zero, (sector U i).pane_lo _ _ y hy,
      posPart_eq_self.mpr (dep_nonneg S i)]
    unfold hi dep val
    erw [← hs i y hy, ← hd i y hy, Pane.depth, Pole.sub_apply, sub_sub_cancel]

variable {C : Type*} [Category* C] [Abelian C] [Length C] {P : ProCompletion C}
variable {T : Theatre P} {a : LocallyConstant (PlaceOver v) (Operator T)} {p : Pole}

/-- Projection to the output cell. -/
abbrev proj (T : Theatre P) (i : Cells U F) :=
  T.read (sector U i) (hi U i) (dep U i) U.τ

namespace Grid

variable (g : Grid S U p F)
include g

lemma up (i : Cells U F) : hi S i + val p i ≤ hi U i :=
  g.move.hi _ (region_pt U i)

lemma low (i : Cells U F) : hi S i + val p i - dep S i ≤ hi U i - dep U i := by
  rw [add_sub_right_comm, hi_dep, hi_dep]
  exact g.move.lo _ (region_pt U i)

lemma src_project (i : Cells U F) :
    S.CanMove 0 ((sector U i).pane (hi S i) (dep S i)) :=
  project i ((cell_region g.ddep i).trans g.move.sub) g.src g.sdep

lemma dst_project (i : Cells U F) :
    U.CanMove 0 ((sector U i).pane (hi U i) (dep U i)) :=
  project i (cell_region g.ddep i) g.dst g.ddep

lemma τ (i : Cells U F) : (sector U i).At S.τ (hi S i) :=
  fun y hy => (S.τ_lab y).trans (g.src i y hy)

lemma partition [Length.Complete C] (T : Theatre P) :
    Partition (proj (U := U) (F := F) T) := by
  apply T.partition_read ((active U).piece_apart F)
  · exact fun i y hy => (U.τ_lab y).trans (g.dst i y hy)
  · rw [Pane.width_τ]
    simp only [posPart_eq_self.mpr (dep_nonneg _ _)]
    exact sum_depth U g.ddep

lemma transport_proj (ha : S.Allows U a) (ra : Resolves U F a)
    (i : Cells U F) (f : Costs T (sector U i) (a (pt U i)) (val p i)) :
    S.transport U a ≫ proj T i =
    T.read (sector U i) (hi S i) (dep S i) S.τ ≫
    cue T (sector U i) (a (pt U i)) (hi S i) (hi S i + val p i) (dep S i) ≫
    (T.run (sector U i)).move (g.up i) (g.low i) := by
  change _ ≫ U.move _ T.W.toFunctor =
    S.move _ T.W.toFunctor ≫ Pane.transport _ _ _ ≫ Pane.move _ _ _
  erw [Pane.transport_move T.binary ha (g.dst_project i),
    Pane.transport_move T.binary (f.allows le_rfl _)
      ((sector U i).canMove_zero (g.up i) (g.low i)),
    Pane.move_transport T.binary (g.src_project i) ((f.allows le_rfl _).post
      ((sector U i).canMove_zero (g.up i) (g.low i)))]
  apply Pane.transport_congr T.binary (ha.post (g.dst_project i))
  intro y hy
  erw [Sector.pane_region] at hy
  exact ra i y hy

lemma read_proj (i : Cells U F) {q} (hq : U.Below q)
    (hq' : (sector U i).Below q (hi S i + val p i)) :
    U.read T.W.toFunctor q ≫ proj T i =
      T.read (sector U i) (hi S i + val p i) (dep S i) q ≫
      (T.run (sector U i)).move (g.up i) (g.low i) := by
  rw [T.read_move hq']
  exact Pane.read_move T.binary (g.dst_project i) hq

end Grid

variable [Length.Complete C]

lemma size_part_le {ι : Type*} [Fintype ι] {Y : ι → C}
    {X : C} {f : ∀ i, X ⟶ Y i} (h : Partition f) (S : Subobject X) :
    size S ≤ ∑ i, size (S.push (f i)) := by
  rw [← h.impose_size]
  exact size_mono (le_impose.mpr fun _ => le_rfl)

/-- Integrated local rank estimate. -/
lemma rk_transport (ha : S.Allows U a) (move : S.CanMove p U)
    {E : Pole} (hE : 0 ≤ E)
    (thin : ∀ᶠ F in atTop, ∀ i : Cells U F,
      Thin T (sector U i) (a (pt U i)) (val p i) (dep S i) (val E i)) :
    rk (S.transport U a) ≤ E.width * T.factor := by
  obtain ⟨F,g,ra,rE,h⟩ := ((eventually_grid move).and
    ((eventually_resolves U a.isLocallyConstant).and ((eventually_res U E).and thin))).exists
  have hl := mul_le_mul_of_nonneg_right
    (sum_le U (F := F) (f := val E) hE (fun i y hy => (rE i y hy).ge)) T.factor_nonneg
  rw [Finset.sum_mul] at hl
  refine (size_part_le (g.partition T) _).trans (le_trans ?_ hl)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Subobject.push_top, ← Subobject.push_comp, Subobject.push_top,
    g.transport_proj ha ra i (h i).costs,
    mul_assoc, ← Theatre.run_weight T]
  exact (rk_comp_le_right ..).trans ((rk_comp_le_left ..).trans ((h i).thin _))

end Splice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
