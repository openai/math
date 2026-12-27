module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TransferAPI

/-!
# Sampling a Frobenius class
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open BSD Sums Recognition Filter
open scoped BigOperators Topology

variable {K : Type} [Field K] [NumberField K] [Places K] {s : Set (FPlace K)} {Z : ℝ}
variable {D : Type} [Group D]

def label (x : D) : D → ℂ := {y | IsConj y x}.indicator 1

lemma label_central (x : D) : Moment.Central (label x) := by
  intro a g
  have h : IsConj g (a * g * a⁻¹) := isConj_iff.mpr ⟨a,rfl⟩
  have e : IsConj (a * g * a⁻¹) x ↔ IsConj g x := ⟨h.trans, h.symm.trans⟩
  classical
  simp [label, Set.indicator, -isConj_iff, e]

variable [Fintype D]

lemma label_mass (x : D) : ∃ r > (0 : ℝ), (𝔼 y, label x y) = (r : ℂ) := by
  classical
  let f (y : D) := if IsConj y x then (1 : ℝ) else 0
  refine ⟨𝔼 y, f y, ?_, ?_⟩
  · exact Finset.expect_pos' (fun y _ => by unfold f; split <;> norm_num)
      ⟨x,Finset.mem_univ _, by simp [f, -isConj_iff, IsConj.refl]⟩
  · rw [Complex.ofReal_expect]
    exact Finset.expect_congr rfl (fun y _ => by
      by_cases h : IsConj y x <;> simp [label,f,Set.indicator,-isConj_iff,h])

omit [Fintype D] in
lemma label_eval (hs : s ∈ cofinite)
    (π : GalAbs K →* D) (x : D) (c : FPlace K → ℂ) :
    ∀ᶠ v in cofinite,
      (inClass (standard K) s π x).indicator c v = label x (π v.arithFrob) * c v := by
  filter_upwards [hs] with v hv
  have mem : v ∈ inClass (standard K) s π x ↔ IsConj (π v.arithFrob) x :=
    and_iff_right hv
  classical
  by_cases h : IsConj (π v.arithFrob) x <;> simp [label, Set.indicator, -isConj_iff, mem, h]

lemma class_rate (hs : s ∈ cofinite) (hz : 0 ≤ Z)
    (π : GalAbs K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (GalAbs K))) (x : D) :
    Rate (aggregate FPlace.q ((inClass (standard K) s π x).indicator 1)) 0 0
      (𝔼 y, label x y) Z := by
  refine (Transfer.cheb π hπ ho (b := label x) (label_central x) ?_).mono le_rfl hz
  simpa using label_eval hs π x 1

lemma terminal {G : Type} [Group G] [TopologicalSpace G] :
    ∃ π : G →* Unit, Function.Surjective π ∧ IsOpen (π.ker : Set G) := by
  refine ⟨1, fun _ => ⟨1,rfl⟩, ?_⟩
  rw [Set.eq_univ_of_forall (fun g => MonoidHom.mem_ker.mpr rfl)]
  exact isOpen_univ

lemma whole_rate (hs : s ∈ cofinite) (hz : 0 ≤ Z) :
    Rate (aggregate FPlace.q (s.indicator 1)) 0 0 1 Z := by
  obtain ⟨π,hπ,ho⟩ := terminal (G := GalAbs K)
  rw [show (1:ℂ) = 𝔼 _ : Unit, (1:ℂ) by simp]
  refine (Transfer.cheb π hπ ho (b := fun _ => 1) (fun _ _ => rfl) ?_).mono le_rfl hz
  filter_upwards [hs] with v hv
  rw [Set.indicator_of_mem hv, Pi.one_apply]

lemma whole_wide (hs : s ∈ cofinite) :
    Wide FPlace.q s (saving 0) :=
  wide (standard_goodQ K) zero_lt_one (by rw [Complex.ofReal_one]; exact whole_rate hs le_rfl)

lemma whole_target {c : FPlace K → ℂ} {z : ℂ}
    (hs : s ∈ cofinite) (r : Rate (aggregate FPlace.q c) 0 0 z Z) :
    OnTarget FPlace.q s (saving Z) c z := by
  refine OnTarget.of_rate (standard_goodQ K) zero_lt_one ?_ ?_
  · rw [Complex.ofReal_one]
    exact whole_rate hs r.Z_nonneg
  · rw [Complex.ofReal_one, mul_one]
    apply r.congr_aggregate
    filter_upwards [hs] with v hv
    exact Set.indicator_of_mem hv _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
