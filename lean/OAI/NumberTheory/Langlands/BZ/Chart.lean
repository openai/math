module

public import OAI.Topology.Langlands.CompactOpen
public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
public import OAI.NumberTheory.Langlands.SmRep.AvgDefs
public import OAI.NumberTheory.Langlands.SmRep.MackeyBasic
public import Mathlib.MeasureTheory.Group.Integral
import OAI.NumberTheory.Langlands.SmRep.Mackey
import OAI.NumberTheory.Langlands.SmRep.AvgBasic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integration on an affine chart as coinvariant projection

A small general lemma used in computing both Jacquet and Whittaker modules of induced
representations. On a cell that is an affine space, integration realizes translation
coinvariants on smooth compactly supported sections, valued in an arbitrary complex
vector space (no topology, needn't be finite-dimensional).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Topology.Langlands

open Set MeasureTheory SmRep

variable {G X : Type} [Group G] [TopologicalSpace G] [Group X] [TopologicalSpace X]
variable {σ : SmRep G} {a : X →ₜ* G}
variable {T Z : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup Z] [Module ℂ Z]

variable (X) in
def Exhausts : Prop :=
  ∀ C : Set X, IsCompact C → ∃ K : Subgroup X, IsCO K ∧ C ⊆ K

lemma eq_dual {y z : T} (h : ∀ ℓ : T →ₗ[ℂ] ℂ, ℓ y = ℓ z) : y = z := by
  apply Module.eval_apply_injective ℂ
  exact LinearMap.ext h

lemma isCoinv_of_avg [IsTopologicalGroup X] {p : σ →ₗ[ℂ] T}
    (hs : Function.Surjective p)
    (hp : ∀ x v, p (σ.ρ (a x) v) = p v)
    (hk : ∀ v, p v = 0 → ∃ K : Subgroup X, IsCompact (K : Set X) ∧
      (σ.pull a).avg K v = 0) :
    σ.IsCoinv a 1 p := by
  refine ⟨hs, fun x v ↦ by simpa using hp x v, ?_⟩
  intro W _ _ q hq
  obtain ⟨s, e⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨q.comp s, fun v ↦ ?_⟩
  apply sub_eq_zero.mp
  rw [LinearMap.comp_apply, ← q.map_sub]
  obtain ⟨K, hc, ha⟩ := hk (s (p v) - v)
    (by rw [p.map_sub, ← LinearMap.comp_apply, e]; simp)
  simp at hq
  rw [← (σ.pull a).test_avg hc q _ (fun x _ ↦ hq x _), ha, q.map_zero]

structure Chart (a : X →ₜ* G) (F : σ →ₗ[ℂ] T) : Prop where
  bounded (v : σ) : ∃ C, IsCompact C ∧ ∀ x ∉ C, F (σ.ρ (a x) v) = 0
  detect (v : σ) : (∀ x, F (σ.ρ (a x) v) = 0) → v = 0
  tests : ∃ K : Subgroup X, IsCO K ∧ ∀ t : T, ∃ v : σ,
    ∀ x : X, F (σ.ρ (a x) v) = (K : Set X).indicator (fun _ ↦ t) x

namespace Chart

variable {F : σ →ₗ[ℂ] T}

section
variable [MeasurableSpace X] (μ : Measure X)

def Integrates (a : X →ₜ* G) (F I : σ →ₗ[ℂ] T) : Prop :=
  ∀ (v : σ) (ℓ : T →ₗ[ℂ] ℂ), ℓ (I v) = ∫ x, ℓ (F (σ.ρ (a x) v)) ∂μ

variable [IsTopologicalGroup X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ]

omit [IsTopologicalGroup X] [IsFiniteMeasureOnCompacts μ] in
private lemma integral_step {v : σ} {K : Subgroup X} (hk : IsCO K) {t : T}
    (he : ∀ x : X, F (σ.ρ (a x) v) = (K : Set X).indicator (fun _ ↦ t) x)
    (ℓ : T →ₗ[ℂ] ℂ) :
    ∫ x, ℓ (F (σ.ρ (a x) v)) ∂μ = ℓ ((μ.real (K : Set X) : ℂ) • t) := by
  have e x : ℓ (F (σ.ρ (a x) v)) = (K : Set X).indicator (fun _ ↦ ℓ t) x := by
    rw [he]
    by_cases hx : x ∈ (K : Set X)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  simp_rw [e]
  rw [integral_indicator hk.isOpen.measurableSet, setIntegral_const, map_smul]
  simp

variable [Measure.IsMulRightInvariant μ] [Measure.IsOpenPosMeasure μ]

lemma exists_integral (h : Chart a F) (hx : Exhausts X) :
    ∃ I : σ →ₗ[ℂ] T, σ.IsCoinv a 1 I ∧ Integrates μ a F I := by
  have hint (v : σ) (ℓ : T →ₗ[ℂ] ℂ) : Integrable (fun x ↦ ℓ (F (σ.ρ (a x) v))) μ := by
    have hlc : IsLocallyConstant (fun x ↦ ℓ (F (σ.ρ (a x) v))) :=
      ((σ.pull a).locallyConstant_ρ v).comp (fun y ↦ ℓ (F y))
    obtain ⟨C, hc, he⟩ := h.bounded v
    exact hlc.continuous.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact hc (fun x hne ↦ by
        by_contra hx'
        exact hne (by simp only [he x hx', map_zero])))
  let i (ℓ : T →ₗ[ℂ] ℂ) : σ →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∫ x, ℓ (F (σ.ρ (a x) v)) ∂μ
      map_add' := fun v w ↦ by simp [integral_add (hint v ℓ) (hint w ℓ)]
      map_smul' := fun c v ↦ by
        simp only [map_smul, integral_smul, RingHom.id_apply] }
  have hi ℓ x v : i ℓ (σ.ρ (a x) v) = i ℓ v := by
    simp only [i, LinearMap.coe_mk, AddHom.coe_mk, ← σ.ρ_mul, ← map_mul]
    exact integral_mul_right_eq_self (fun y ↦ ℓ (F (σ.ρ (a y) v))) x
  let vol (K : Subgroup X) : ℂ := μ.real (K : Set X)
  have hvol K (hk : IsCO K) : vol K ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos (hk.isOpen.measure_pos μ ⟨1, K.one_mem⟩).ne'
        hk.isCompact.measure_ne_top).ne'
  have aux (v : σ) : ∃ t, (∀ ℓ : T →ₗ[ℂ] ℂ, ℓ t = i ℓ v) ∧
      (t = 0 → ∃ K : Subgroup X, IsCompact (K : Set X) ∧ (σ.pull a).avg K v = 0) := by
    obtain ⟨C, hc, he⟩ := h.bounded v
    obtain ⟨K, hk, hs⟩ := hx C hc
    let w := (σ.pull a).avg K v
    have he' x : F (σ.ρ (a x) w) = (K : Set X).indicator (fun _ ↦ F w) x := by
      by_cases hm : x ∈ (K : Set X)
      · rw [indicator_of_mem hm]
        exact congrArg F ((σ.pull a).ρ_avg hk.isCompact hm v)
      rw [indicator_of_notMem hm]
      have hz := he x (fun hxc ↦ hm (hs hxc))
      refine ((σ.pull a).test_avg hk.isCompact (F.comp (σ.ρ (a x))) v ?_).trans hz
      intro k hkm
      change F (σ.ρ (a x) (σ.ρ (a k) v)) = F (σ.ρ (a x) v)
      rw [hz, ← σ.ρ_mul, ← map_mul, he]
      exact fun hxk ↦ hm ((K.mul_mem_cancel_right hkm).mp (hs hxk))
    refine ⟨vol K • F w, fun ℓ ↦ ?_, fun heq ↦ ⟨K, hk.isCompact, h.detect w ?_⟩⟩
    · rw [← (σ.pull a).test_avg hk.isCompact (i ℓ) v (fun x _ ↦ hi ℓ x v)]
      exact (integral_step μ hk he' ℓ).symm
    · have hz := (smul_eq_zero.mp heq).resolve_left (hvol K hk)
      intro x
      rw [he', hz]
      simp
  choose I hI hk using aux
  let I' : σ →ₗ[ℂ] T :=
    { toFun := I
      map_add' := fun v w ↦ eq_dual (fun ℓ ↦ by rw [map_add, hI, hI, hI, map_add])
      map_smul' := fun c v ↦ eq_dual (fun ℓ ↦ by rw [map_smul, hI, hI, map_smul, RingHom.id_apply]) }
  refine ⟨I', isCoinv_of_avg ?_ ?_ hk, hI⟩
  · intro t
    obtain ⟨K, hk', ht⟩ := h.tests
    obtain ⟨v, he⟩ := ht ((vol K)⁻¹ • t)
    refine ⟨v, ?_⟩
    suffices I v = vol K • (vol K)⁻¹ • t from this.trans (smul_inv_smul₀ (hvol K hk') t)
    exact eq_dual (fun ℓ ↦ (hI v ℓ).trans (integral_step μ hk' he ℓ))
  · intro x v
    change I _ = I _
    exact eq_dual (fun ℓ ↦ by rw [hI, hI, hi])

end
end Chart

/-! ### Charts on cells of induced representations -/

variable {H : Type} [Group H] [TopologicalSpace H] {f : H →ₜ* G} {π : SmRep H}

structure Cell (f : H →ₜ* G) (a : X →ₜ* G) : Prop where
  isOpen : IsOpen (doubleCoset f 1 a)
  disj (h : H) (x : X) : f h = a x → h = 1 ∧ x = 1

namespace Cell

variable (s : Cell f a)
include s

private lemma square : MackeySquare f a 1 (1 : X →ₜ* H) 1 where
  comm _ := by simp
  onto h x e := by
    obtain ⟨rfl,rfl⟩ := s.disj h x (by simpa using e)
    exact ⟨1, map_one _, map_one _⟩

private lemma patch : MackeyPatch f a (doubleCoset f 1 a) :=
  ⟨s.isOpen, fun h _ ↦ doubleCoset_left h, fun x _ hg ↦ doubleCoset_right hg x⟩

variable [IsTopologicalGroup G]

omit s in
lemma detect (v : π.cind f) (hv : ∀ g ∉ doubleCoset f 1 a, π.evalCind f g v = 0)
    (he : ∀ x, π.evalCind f (a x) v = 0) : v = 0 := by
  apply π.ext_cind
  intro g
  rw [map_zero]
  by_cases hg : g ∈ doubleCoset f 1 a
  · obtain ⟨h, x, rfl⟩ := hg
    rw [mul_one, evalCind_mul, he, map_zero]
  exact hv g hg

variable [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup H] [SigmaCompactSpace H]
  [IsTopologicalGroup X] [SigmaCompactSpace X]

lemma test [TotallyDisconnectedSpace G] {K : Subgroup X} (hk : IsCO K) (t : π) :
    ∃ v : π.cind f, (∀ g ∉ doubleCoset f 1 a, π.evalCind f g v = 0) ∧
      ∀ x, π.evalCind f (a x) v = (K : Set X).indicator (fun _ ↦ t) x := by
  let τ := π.pull (1 : X →ₜ* H)
  let F : X → τ := (K : Set X).indicator (fun _ ↦ t)
  let w := τ.mkCind (1 : X →ₜ* X) F
    (by
      intro h g
      change F (1 * g) = π.ρ 1 (F g)
      rw [one_mul, ρ_one])
    (by
      filter_upwards [hk.isOpen.mem_nhds K.one_mem] with k hk' g
      have e : g * k ∈ (K : Set X) ↔ g ∈ (K : Set X) := K.mul_mem_cancel_right hk'
      unfold F
      by_cases h : g ∈ (K : Set X)
      · rw [indicator_of_mem (e.mpr h), indicator_of_mem h]
      · rw [indicator_of_notMem (e.not.mpr h), indicator_of_notMem h])
    ⟨K, hk.isCompact, fun g h ↦ ⟨1, g, by_contradiction (fun h' ↦ h
      (indicator_of_notMem h' _)), by simp⟩⟩
  obtain ⟨v, he⟩ := s.patch.exists_restrict s.square (mem_doubleCoset_self ..)
    s.isOpen.isLocallyClosed w
  exact ⟨v.val, v.property, fun x ↦ by rw [← one_mul (a x)]; exact he x⟩

variable [LocallyCompactSpace H] [LocallyCompactSpace X]

lemma bounded (v : π.cind f) (hv : ∀ g ∉ doubleCoset f 1 a, π.evalCind f g v = 0) :
    ∃ C, IsCompact C ∧ ∀ x ∉ C, π.evalCind f (a x) v = 0 := by
  obtain ⟨C, hc, h⟩ := s.patch.restrict_compact s.square (mem_doubleCoset_self ..)
    (by simp) (π := π) ⟨v, hv⟩
  refine ⟨C, hc, fun x hx ↦ by_contradiction fun hne ↦ ?_⟩
  obtain ⟨_,y,hy,rfl⟩ := h x (show π.evalCind f (1 * a x) v ≠ 0 by rwa [one_mul])
  exact hx (by simpa using hy)

omit s in
lemma chart [TotallyDisconnectedSpace G] (hall : doubleCoset f 1 a = univ)
    (hd : ∀ h x, f h = a x → h = 1 ∧ x = 1)
    (hx : Exhausts X) (π : SmRep H) : Chart a (π.evalCind f 1) := by
  have s : Cell f a := ⟨by rw [hall]; exact isOpen_univ, hd⟩
  constructor
  · intro v
    simp_rw [evalCind_ρ, one_mul]
    exact s.bounded v (by simp [hall])
  · intro v
    simp_rw [evalCind_ρ, one_mul]
    exact detect v (by simp [hall])
  · obtain ⟨K,hk,-⟩ := hx ∅ isCompact_empty
    refine ⟨K,hk, fun t ↦ ?_⟩
    obtain ⟨v,-,he⟩ := s.test hk t
    exact ⟨v, fun x ↦ by rw [evalCind_ρ, one_mul, he]⟩

end Cell

end OAI.NumberTheory.Langlands.BZ
