module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart

/-!
# Volumes and exchanges of frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary
open MeasureTheory Chart

/-! ## Age tiles and box volume -/

/-- Age cell, ignoring band coordinate. -/
def tile (l u : WithBot ι → ℝ) : Set (Ω ι) :=
  {p | (∀ i, l i < p.2 i) ∧ p.2 ≤ u}

lemma tile_eq (l u : WithBot ι → ℝ) :
    tile l u = Set.univ ×ˢ (Set.univ.pi fun i ↦ Set.Ioc (l i) (u i)) := by
  ext p
  simp only [tile,_root_.Set.mem_ofPred,Set.mem_prod,Set.mem_univ,true_and,Set.mem_pi,
    Set.mem_Ioc,forall_const,forall_and]
  rfl

variable [Fintype ι]

lemma measurableSet_tile (l u : WithBot ι → ℝ) : MeasurableSet (tile l u) := by
  rw [tile_eq]
  exact MeasurableSet.univ.prod (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))

lemma tile_volume {l u : WithBot ι → ℝ} (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    μ.real (tile l u) = ∏ i, (u i - l i) := by
  have sub : (Set.univ.pi fun i ↦ Set.Ioc (l i) (u i)) ⊆ Set.Icc 0 1 :=
    fun _ hp ↦ ⟨fun i ↦ (hl i).trans (hp i trivial).1.le,
      fun i ↦ (hp i trivial).2.trans (hu i)⟩
  rw [tile_eq,Measure.real,μ, Measure.prod_prod,Measure.restrict_apply_univ,
    Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_self_of_subset_left sub,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one,one_mul,volume_pi_pi, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))]

variable [LinearOrder ι] {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X]
  [LengthLattice X] {V : Venue r I X}

namespace Frame
variable {F : Frame I} (hF : F.Good V)
variable (C : Chart V.g r.W V.tint F.B)

def inside (F : Frame I) : Set (Ω ι) := {p | p.2 ≤ F.hi}

def wall (F : Frame I) : Set (Ω ι) := ⋃ i, {p | p.2 ≤ F.edge i}

lemma measurableSet_wall (F : Frame I) : MeasurableSet F.wall :=
  .iUnion fun _ ↦ measurableSet_Iic.preimage measurable_snd

include hF

lemma Good.wall : F.wall ⊆ F.inside :=
  Set.iUnion_subset (fun i _ h ↦ le_trans h (hF.edge_le i))

omit hF [Fintype ι] in
lemma diff (F : Frame I) : F.inside \ F.wall = tile F.lo F.hi := by
  ext p
  simp only [inside,wall,tile,Set.mem_sdiff,Set.mem_iUnion,_root_.Set.mem_ofPred]
  constructor
  · rintro ⟨hi,hw⟩
    refine ⟨fun i ↦ lt_of_not_ge (fun he ↦ hw ⟨i, fun j ↦ ?_⟩),hi⟩
    rw [edge]
    obtain rfl|ne := eq_or_ne j i
    · rw [Function.update_self]; exact he
    · rw [Function.update_of_ne ne]; exact hi _
  · rintro ⟨hl,hi⟩
    refine ⟨hi, ?_⟩
    rintro ⟨i,h⟩
    have := h i
    rw [edge,Function.update_self] at this
    exact (hl i).not_ge this

lemma Good.R_inside (h : F.P = C.P) :
    C.R (F.roof V) F.inside := by
  rw [roof,h]
  exact C.R_here hF.high

lemma Good.R_wall (h : F.P = C.P) :
    C.R (F.rim V) F.wall :=
  Chart.R.iSup fun i ↦ by
    rw [lower,h]
    exact C.R_here (hF.edge i)

variable [CompleteSpace X]

lemma Good.volume :
    size (F.roof V) - size (F.rim V) = F.vol V := by
  let c := Chart.plain V.good hF.usable V.tint F.P
  rw [(hF.R_inside c rfl).size_eq,(hF.R_wall c rfl).size_eq, ← mul_sub,
    ← measureReal_sdiff hF.wall F.measurableSet_wall, diff,
    tile_volume hF.nonneg hF.le hF.one]
  rfl

/-- Read the frame cell with another choice of orientations.
At changed paint labels, the depth is reversed. This will let us
use bypasses without knowing the target labels at later axes. -/
lemma Good.exchange (P : I.Pattern) {y : WithBot ι → ℝ} (hy : Cube y) (hb : F.hi ⊥ ≤ y ⊥)
    (he : ∀ i : ι,
      (F.P i = P i ∧ F.hi i ≤ y i) ∨
      ((∀ c ∈ V.tint, F.P i c ≠ P i c) ∧ 1-F.lo i ≤ y i)) :
    F.roof V ≤ F.rim V ⊔ V.g.jacket V.tint F.B P y := by
  have make (i : ι) :
      ∃ d : Bool, ∃ q : I.Paint i,
        (∀ c ∈ V.tint, F.P i c ≠ q c) ∧
        P i = (bif d then q else F.P i) ∧
        (bif d then 1-F.lo i else F.hi i) ≤ y i := by
    rcases he i with ⟨e,h⟩ | ⟨e,h⟩
    · exact ⟨false,fun c ↦ (exists_ne (F.P i c)).choose,
        fun c _ ↦ (exists_ne (F.P i c)).choose_spec.symm,e.symm,h⟩
    · exact ⟨true,P i,e,rfl,h⟩
  choose d q sep eq bound using make
  let c : Chart V.g r.W V.tint F.B :=
    ⟨V.good,hF.usable,F.P,q, fun k hk i ↦ sep i k hk⟩
  rw [show P = c.paint d from funext eq]
  apply (hF.R_inside c rfl).le ((hF.R_wall c rfl).sup (c.R_jacket le_rfl d hy))
  filter_upwards [ae_band F.B] with p band hp
  by_cases hw : p ∈ F.wall
  · exact Or.inl hw
  have ht : p ∈ tile F.lo F.hi := F.diff ▸ (show p ∈ F.inside \ F.wall from ⟨hp,hw⟩)
  refine Or.inr ⟨band, fun i ↦ ?_⟩
  induction i using WithBot.recBotCoe with
  | bot =>
    rw [ages_bot,mul_div_cancel_left₀ _ F.B.pos.ne']
    exact (ht.2 ⊥).trans hb
  | coe i =>
    rw [ages_coe]
    apply le_trans _ (bound i)
    cases d i
    · exact ht.2 _
    · exact sub_le_sub_left (ht.1 _).le _

end Frame
end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
