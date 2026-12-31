module

public import OAI.ArithmeticGeometry.Langlands.Adic.Nearest
public import OAI.ArithmeticGeometry.Langlands.Adic.Motion
public import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.NumberTheory.Langlands.Xi

/-!
# Riding a tilt motion on a deep quotient of Cp

If a generator of the Fontaine kernel still has deep θ-image after a
tilt motion, we get a map on a deep quotient and hence can apply the
nearest Galois lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
local notation "O" => unitBall (Cp p)
local notation "Z" => unitBall ℚ_[p]
local notation "C♭" => Tilt p (Cp p)
local notation "O♭" => unitBall C♭

variable (y : Tilt p (Cp p) →+* Tilt p (Cp p)) (hy : ∀ x, ‖y x‖ = ‖x‖) {D : ℝ}

/-- Induced sharp motion on the deep quotient. -/
def Rides (r : O →+* Cut p D) : Prop :=
  ∀ x : O♭, cut p D (Tilt.sharpInt (unitBall.map y (fun z => (hy z).le) x)) =
    r (Tilt.sharpInt x)

def riding : AinfC p →+* O :=
  (Ainf.theta p _).comp (WittVector.map (unitBall.map y (fun z => (hy z).le)))

lemma riding_teich (x : O♭) :
    riding y hy (WittVector.teichmuller p x) =
      Tilt.sharpInt (unitBall.map y (fun z => (hy z).le) x) := by
  rw [riding, RingHom.comp_apply, WittVector.map_teichmuller, Ainf.theta_teichmuller]

lemma rides_of_generator {ξ : AinfC p} (hξ : Ainf.Generator ξ) (h : Deep p (riding y hy ξ) D) :
    ∃ r : O →+* Cut p D, Rides y hy r := by
  let t := (cut p D).comp (riding y hy)
  have k : RingHom.ker (Ainf.theta p (Cp p)) ≤ RingHom.ker t := by
    rw [hξ.ker, Ideal.span_singleton_le_iff_mem]
    exact cut_eq_zero.mpr h
  let r := RingHom.liftOfSurjective _ (Ainf.theta_surjective p (Cp p)) ⟨t, k⟩
  have c : r.comp (Ainf.theta p (Cp p)) = t := RingHom.liftOfSurjective_comp _ _ ⟨t, k⟩
  refine ⟨r, fun x => ?_⟩
  rw [← riding_teich y hy, ← Ainf.theta_teichmuller]
  exact (DFunLike.congr_fun c _).symm

lemma riding_xi : (riding y hy (Ainf.xi p)).val = xiAt y := by
  simp [Ainf.xi, xiAt, riding_teich]

variable {y hy}

lemma Rides.nearest [Monogenic] {r : O →+* Cut p D} (hr : Rides y hy r) :
    ∃ g, SharpClose y g D := by
  obtain ⟨g, hg⟩ := Adic.nearest r
  refine ⟨g, ?_, ?_⟩
  · intro x hx n hi hn
    exact hg.small (b := Tilt.sharpInt ⟨x, hx⟩) hi hn (hr ⟨x, hx⟩)
  · intro x n hn hi
    have hx : ‖x‖ ≤ 1 := by
      rw [← Tilt.norm_sharp]
      by_contra! h
      have h1 := pow_right_strictMono₀ h
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne')
      dsimp only at h1
      rw [pow_one, ← norm_pow, hi] at h1
      exact lt_irrefl _ h1
    exact hg.residue hn (hy := hr ⟨x, hx⟩) (Subtype.ext hi)

theorem motion [Monogenic] : Motion where
  nearest y hy _ h := by
    obtain ⟨r, hr⟩ := rides_of_generator y hy (Ainf.generator_xi _) (h.of_norm_le (by
      rw [← riding_xi y hy]; exact le_rfl))
    exact hr.nearest

end OAI.ArithmeticGeometry.Langlands.Adic
