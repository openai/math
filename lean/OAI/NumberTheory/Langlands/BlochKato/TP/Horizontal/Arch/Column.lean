module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.ArchAPI.Arch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch.Draught

/-!
# A column of marker needles in the volume
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch

open Studio Aura Scale CX ED REC MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {R : Rates K} {A : Aura K} {χ : Chime K d}
variable {I : Batch} {s : A.Shines R} {a : A.Alloy} {q : QBatch I} {S : Finset (Place ℚ)}
variable {r : A.Rink R χ} (g : r.Goalie s a q S)
variable {l : LieQuotient K} {f : Fleet (A.dust I).X}
variable {J : Type}
variable (active : Set ℕ) (pm : J → d → GaussRat)

open scoped Classical

def lay : r.lamp.Slides I →ₗ[A.Z.R] pages S (A.dust I).X J 0 :=
  LinearMap.pi fun x => if x ∈ active then
    LinearMap.pi fun n => LinearMap.pi fun j => g.fund x (pm j) (step I n)
    else 0

variable {active}

lemma lay_active {x} (hx : x ∈ active) (u n) :
    lay g active pm u x n = fun j => g.fund x (pm j) (step I n) u := by
  simp only [lay, LinearMap.pi_apply, ite_eq_left hx]
  rfl

lemma lay_off {x} (hx : x ∉ active) (u) :
    lay g active pm u x = 0 := by
  simp only [lay, LinearMap.pi_apply, ite_eq_right hx, LinearMap.zero_apply]

-- Align depth indices to reduce defeq cost.
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma zone (x k) : (nest S 0 x k : HD I K) = -badge S x (step I k) := rfl

lemma lay_keeps (wide : ∀ x ∈ active, r.active x) (pitch : ∀ j, OnPitch χ (pm j))
    (u x) : Keeps (lay g active pm u x) := by
  by_cases hx : x ∈ active
  · have eq : lay g active pm u x = fun n j => g.fund x (pm j) (step I n) u :=
      funext fun _ => lay_active g pm hx u _
    have k : Keeps (d := fun n => -badge S x (step I n))
        (fun n j => g.fund x (pm j) (step I n) u) := by
      refine Keeps.of_anti (fun _ _ h => neg_le_neg (badge_mono (step_mono h))) ?_
      exact fun n m h j => g.up_fund (wide x hx) (pitch j) (tall_one m) (step_mono h) u
    rw [eq]
    exact k
  · rw [lay_off g pm hx]
    exact fun _ _ _ _ => map_zero _

variable {pm}

lemma lay_tail {x} (hx : x ∈ active) (u n) :
    lay g active pm u x n = fun j => (g.pin x (pm j) u).tail (step I n) := by
  rw [lay_active g pm hx]
  exact funext fun _ => g.fund_tail ..

variable [Fintype J] {p : ℕ} [Fact p.Prime] [DecidableEq J] {M : Rotor K p J}

variable (D : DocketAPI R) (wide : ∀ x ∈ active, r.active x)
    (arch : Arc.archPin ∈ S) (tax : Pixel.Taxed l S) (lease : YLease s.toStageLights q l S f)
    (works : f.Works S l (a.coef I) (a.sky I).spin)
    (sound : M.Sound) (lesser : M.Lesser l) (pass : MarkerPass χ M.X pm)

include D wide arch tax lease works sound lesser pass

lemma lay_ride (u) {x y e} (hx : x ∈ active) (hy : y ∈ active)
    (xy : x ≠ y) (he : Postcard e) :
    Ride S (f.roll M) 0 x y e (lay g active pm u x) (lay g active pm u y) := by
  intro n m _ op rel _
  rw [lay_tail g hx, lay_tail g hy]
  exact D.leg s q ⟨_, arch⟩ tax lease works.one r g.pin g.fits g.critical
    sound lesser pass u (wide x hx) (wide y hy) xy he
    (tall_one n) (tall_one n) (tall_pico m) rel le_rfl

lemma lay_mem (η : ℝ) (u) :
    lay g active pm (r.lamp.insert I u) ∈ volume S η active (f.roll M) (a.sky I).spin 0 := by
  refine ⟨fun _ hx => lay_off g pm hx _, lay_keeps g pm wide pass.wt _, ?_, ?_⟩
  · intro x n j
    by_cases hx : x ∈ active
    · rw [lay_active g pm hx]
      dsimp +instances only [zone]
      exact g.dot (wide x hx) (pass.wt j) (tall_one n) u
    · rw [lay_off g pm hx]
      exact Submodule.zero_mem _
  · exact fun _ _ _ hx hy xy he =>
      lay_ride g D wide arch tax lease works sound lesser pass _ hx hy xy he.1

lemma column (η : ℝ) :
    ∃ col : r.lamp.X →ₗ[A.Z.R] Volume S η active (f.roll M) (a.sky I).spin 0,
      ∀ u, ∀ x ∈ active, ∀ δ, view x δ (col u) = fun j =>
        ((A.dust I).X.up ∅ (seen S 0 x δ)).H 1
          (g.fund x (pm j) (step I 6) (r.lamp.insert I u)) := by
  refine ⟨(lay g active pm ∘ₗ r.lamp.insert I).codRestrict _
    (lay_mem g D wide arch tax lease works sound lesser pass _),
    fun u x hx δ => ?_⟩
  funext j
  change ((A.dust I).X.up ∅ (seen S 0 x δ)).H 1 (lay g active pm (r.lamp.insert I u) x 6 j) = _
  rw [lay_active g pm hx]

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch
