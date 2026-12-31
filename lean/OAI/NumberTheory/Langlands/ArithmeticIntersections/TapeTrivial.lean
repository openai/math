module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.PNT.Primes

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonPNT
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! The trivial label gives a phase on every tape. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open Set Profile

variable {L : ℝ} (B : Box L)
variable {G : Type*} [TopologicalSpace G]

def insideSet : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ B.band.interior}

lemma isOpen_insideSet : IsOpen (B.insideSet (G := G)) :=
  isOpen_Ioo.preimage (by fun_prop)

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def inside : Profile G :=
  B.profile.restrict B.isOpen_insideSet.measurableSet

lemma inside_mem {z : TimeGroup G} (m : z ∈ B.insideSet) : B.inside z = B.age :=
  (indicator_of_mem m B.profile.toFun).trans
    (Box.bar_mem _ _ ⟨⟨m.1,m.2.le⟩,mem_univ _⟩)

lemma inside_notMem {z : TimeGroup G} (m : z ∉ B.insideSet) : B.inside z = 0 :=
  indicator_of_notMem m _

lemma inside_eq : (B.inside (G := G)).toFun = B.interiorBar univ := by
  funext z
  rw [interiorBar]
  by_cases m : z ∈ B.insideSet
  · rw [B.inside_mem m,indicator_of_mem]; exact ⟨m,mem_univ _⟩
  · exact (B.inside_notMem m).trans (indicator_of_notMem (fun h => m h.1) _).symm

lemma inside_lsc : LowerSemicontinuous (B.inside (G := G)).toFun := by
  intro z b hb
  by_cases m : z ∈ B.insideSet
  · filter_upwards [B.isOpen_insideSet.mem_nhds m] with y my
    rwa [B.inside_mem my, ← B.inside_mem m]
  · rw [B.inside_notMem m] at hb
    exact Filter.Eventually.of_forall (fun _ => hb.trans_le (Profile.nonneg_apply ..))

variable [Group G] [IsTopologicalGroup G]

open _root_.MeasureTheory TimeGroup

lemma ae_time_ne (x : ℝ) : ∀ᵐ z : TimeGroup G ∂kappa G, z.1.toAdd ≠ x := by
  rw [ae_iff]
  simp only [not_not,Ne]
  have e : {z : TimeGroup G | z.1.toAdd = x} =
      (Multiplicative.toAdd ⁻¹' {x}) ×ˢ univ := by ext; simp
  rw [e,kappa,Measure.prod_prod,preserving_toAdd.measure_preimage
    (measurableSet_singleton _).nullMeasurableSet]
  simp

lemma ae_inside : B.inside.toFun =ᵐ[kappa G] B.profile.toFun := by
  filter_upwards [ae_time_ne (G := G) B.band.hi] with z nz
  by_cases m : z ∈ B.insideSet
  · exact indicator_of_mem m _
  · rw [B.inside_notMem m]
    exact (Box.bar_notMem _ _ (fun h => m ⟨h.1.1,h.1.2.lt_of_ne nz⟩)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open Set

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

open Classical in
def trivialLabel (t : Tape P L) (G : Type) [One G] : t.Label G where
  cell _ _ s := if 1 ∈ s then ⊤ else ⊥

namespace Valid

open MeasureTheory.Langlands

variable (G : Type) [Group G] [Subsingleton G]

private lemma eq_univ {s : Set G} (h : 1 ∈ s) : s = univ :=
  eq_univ_of_forall fun g => Subsingleton.elim (1:G) g ▸ h

private lemma eq_empty {s : Set G} (h : 1 ∉ s) : s = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun g => Subsingleton.elim (1:G) g ▸ h

variable [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

lemma trivial_label (t : Tape P L) : (t.trivialLabel G).Valid where
  inter _ _ := by
    intro s t _ _
    by_cases h : 1 ∈ s <;> by_cases h' : 1 ∈ t <;> simp [trivialLabel,h,h']
  rank B w := by
    intro s _
    change rk ((t.trivialLabel G).cell B w s) = _
    by_cases h : 1 ∈ s
    · rw [eq_univ G h]
      simp [trivialLabel,Sb.rk_top]
      rfl
    · rw [eq_empty G h]
      simp [trivialLabel,Sb.rk_bot]
  res _ := by
    intro s _ _
    by_cases h : 1 ∈ s <;> simp [trivialLabel,h]
  rad _ := by
    intro _ _ s _ _ _
    by_cases h : 1 ∈ s <;> simp [trivialLabel,h]

lemma trivial_at (ht : t.Valid) {p} (hp : p ∈ t.uses) (h : P.Eval p → G) :
    (t.trivialLabel G).ValidAt p h := by
  refine ⟨ht,trivial_label G _,hp,⟨?_,?_⟩⟩
  · intro B w a b s _ _
    by_cases m : 1 ∈ s <;>
      simp [Label.spCell,trivialLabel,m,ht.places.sp_bot hp]
  · intro j B C w a b s e _ _
    by_cases m : 1 ∈ s
    · rw [eq_univ G m]
      simp [Label.spCell,trivialLabel,ht.places.sp_top hp]
    · rw [eq_empty G m]
      simp [Label.spCell,trivialLabel,ht.places.sp_bot hp]

open Filter _root_.MeasureTheory
open scoped Topology

variable [LengthComplete R.G]
variable {G} {l : t.Label G}

lemma trivial_separation (ht : t.Valid) (hl : l.Valid) : l.Separation := by
  intro K U _ _ sub
  refine ⟨L,ht.pos,fun x _ _ => ?_⟩
  by_cases m : 1 ∈ U
  swap
  · have eu := eq_empty G m
    have ek : K = ∅ := eq_empty G (fun h => m (sub h))
    rw [eu,ek]
    refine ⟨_,tendsto_const_nhds,fun B _ => ⟨0,hl.regular_zero ht,?_,?_,?_,?_⟩⟩
    · exact lowerSemicontinuous_const
    · simp [Box.interiorBar]
      exact le_rfl
    · simp [Box.interiorBar]
      exact le_rfl
    · rw [hl.qdeg_zero ht,mul_zero]
  rw [eq_univ G m]
  obtain ⟨c,hc⟩ := ht.price
  let loss (b : ℝ) := (Real.exp x - 1) * (c * b * Real.log (2 / x))
  have lim : Tendsto loss (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous loss := by unfold loss; fun_prop
    simpa [loss] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨loss,lim,fun B e => ⟨B.inside,
    (hl.regular_profile ht B).congr hl ht B.ae_inside.symm,
    B.inside_lsc, ?_, B.inside_eq.le, ?_⟩⟩
  · intro z
    rw [Box.interiorBar]
    by_cases hz : z.1.toAdd ∈ B.band.interior ∧ z.2 ∈ K
    · rw [indicator_of_mem (by exact hz), B.inside_mem hz.1]
    rw [indicator_of_notMem (by exact hz)]
    exact Profile.nonneg_apply ..
  · have shape : B.band.upper = Real.exp x * B.band.lower := by
      rw [← e,FBand.len,FBand.lower, ← Real.exp_add,sub_add_cancel]
      rfl
    have h := hl.slot_laws ht B 0
    rw [Label.qdeg,h.of_ae_eq B.ae_inside,h.profile,Arith.Bundle.d_bot,
      EReal.toReal_zero,sub_zero]
    refine (div_le_iff₀ ht.mult_pos).mpr ((hc B 0).trans ?_)
    rw [e,Box.moment,FBand.moment,shape]
    unfold loss
    exact le_of_eq (by ring)

variable (G)

/-- Trivial phases exist on every valid tape. -/
lemma trivial_phase [PNT.PrimeTheorem] (ht : t.Valid) :
    (t.trivialLabel G).Phase (PrimeMotion.trivial P G t.uses) := by
  let m := PrimeMotion.trivial P G t.uses
  have v : m.Valid := ⟨ht.places,ht.sparse,fun _ => continuous_const,fun _ => measurable_const⟩
  have hl := trivial_label G t
  refine ⟨⟨ht,v,hl,ht.trivial_separation hl,Subset.rfl,
    fun hp => (ht.trivial_at G hp _).localAt⟩,?_⟩
  have eq (p) (hp : p ∈ m.retained) : haarProb G = m.measure p := by
    rw [m.measure_of_mem hp]
    have prob : IsProbabilityMeasure (m.law p) := by
      rw [m.law_eq_map p (v.measurable p).aemeasurable]
      exact (Measure.isProbabilityMeasure_map_iff (v.measurable p).aemeasurable).mpr inferInstance
    ext s
    by_cases h : 1 ∈ s
    · rw [eq_univ G h,measure_univ,measure_univ]
    · rw [eq_empty G h,measure_empty,measure_empty]
  refine (horizonLaw_haarProb G).congr_sparse (B := 1) (B' := 1) (by simp)
    ?_ v.sparse (fun p hp => eq p (not_not.mp hp))
  intro p
  change (m.measure p).real _ ≤ 1
  by_cases hp : p ∈ m.retained
  · rw [← eq p hp]
    simp
  · rw [m.measure_of_notMem hp]
    simp

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
