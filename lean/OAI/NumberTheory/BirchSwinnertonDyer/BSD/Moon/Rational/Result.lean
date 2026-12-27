module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.EchoPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractRoots

import Mathlib.FieldTheory.Finite.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.WeightsAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExtractProduct
import OAI.NumberTheory.BirchSwinnertonDyer.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ColourCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoAPI
import OAI.NumberTheory.BirchSwinnertonDyer.ScreenAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invert
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho

/-!
# Smooth-proper rationality

Integral moments together with weights rigidify the spectra.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational

open CategoryTheory AlgebraicGeometry
open BSDSpec.Moon BSDSpec.Trace

open Box Land

variable {k : Type} [Field k] [Finite k] {X : Land} {f : X ⟶ spec k}
  {p : Nat.Primes}

def Count (f : X ⟶ spec k) (n : ℕ) (b : ℤ) : Prop :=
  0 < n → ∃ (L : Type) (_ : Field L) (_ : Finite L) (g : spec L ⟶ spec k),
    Nat.card L = Nat.card k ^ n ∧ b = Nat.card (Samples f g)

/-- Point counts in positive extension degree; may use any one extension in
each degree. -/
def Counts (f : X ⟶ spec k) (c : ℕ → ℤ) : Prop :=
  ∀ n, Count f n (c n)

theorem exists_counts (f : X ⟶ spec k) : ∃ c, Counts f c := by
  unfold Counts
  apply Classical.skolem.mp
  intro n
  by_cases hn : 0 < n
  · have : NeZero n := ⟨hn.ne'⟩
    let l := ringChar k
    have : Fact l.Prime := ⟨CharP.char_is_prime k l⟩
    let L := FiniteField.Extension k l n
    let g : spec L ⟶ spec k := specMap (algebraMap _ _)
    exact ⟨Nat.card (Samples f g), fun _ =>
      ⟨L, inferInstance, inferInstance, g, FiniteField.natCard_extension k l n, rfl⟩⟩
  · exact ⟨0, fun h => (hn h).elim⟩

private lemma adic (hp : Proper f) (v : (spec k).Inv p) :
    Adic p (K! f (U p X)) :=
  (adic_U p X).K v hp.compact

private lemma fiber_trace (hp : Proper f) (v : (spec k).Inv p) {L : Type}
    [Field L] [Finite L] (g : spec L ⟶ spec k) :
    chi p (𝟙 (pull g (K! f (U p X)))) = Nat.card (Samples f g) := by
  have eq : chi p (pb g (km f (𝟙 (U p X)))) =
      ∑ᶠ s : Samples f g, chi p (pb s.1 (𝟙 (U p X))) := by
    exact trace_fiber v hp.compact (adic_U p X) (deg_id _) g
  simp only [km_id, pb_id] at eq
  rw [eq]
  have : Finite (Samples f g) := hp.ft.finite_samples g
  let := Fintype.ofFinite (Samples f g)
  change ∑ᶠ _ : Samples f g, chi p (𝟙 (U p (spec L))) = _
  simp [finsum_eq_sum_of_fintype, chi_unit_id, Nat.card_eq_fintype_card]

private lemma inv (h : ringChar k ≠ p.val) : (spec k).Inv p :=
  fun x => (mem_invert_pt p x).mp ((mem_invert_spec p (𝟙 (Spec (.of k))) x.top).mpr h)

private lemma geo {σ : BSDSpec.Abelian.Galois k} (h : GeometricFrob σ) : σ = fr k := by
  apply inv_injective
  exact DFunLike.ext _ _ fun x => (h x).trans (fr_inv k x).symm

/-- Base-changing through a field embedding carries along eigenvalues. -/
private lemma map_evals {K A : Type} [Field K] [Algebra K ℂ] [AddCommGroup A]
    [Module K A] [Module.Finite K A] (σ : ℂ →+* ℂ) (f : Module.End K A) :
    (evals f).map σ = letI := (σ.comp (algebraMap K ℂ)).toAlgebra; evals f := by
  apply Common.eq_of_power_sums
  intro n
  calc
    _ = σ (algebraMap K ℂ (LinearMap.trace K A (f ^ n))) := by
      rw [evals.trace, map_multiset_sum]
      simp
    _ = _ := by
      let := (σ.comp (algebraMap K ℂ)).toAlgebra
      exact evals.trace f n

section

variable [Algebra ℚ_[p] ℂ]

theorem healthy (hs : SM f) (hp : Proper f) (v : (spec k).Inv p) (x : (spec k).Pt)
    {c : ℕ → ℤ} (hc : Counts f c) :
    Healthy (Nat.card k) c (roots p x (K! f (U p X))) where
  many := Finite.one_lt_card
  fin := roots_support _ _ _ ((adic hp v).cofin x)
  trace n hn := by
    obtain ⟨L,_,_,g,hn,eq⟩ := hc n hn
    rw [← chi_pull_pow _ x ((adic hp v).cofin x) g n hn, fiber_trace hp v, eq]
    simp
  norm i z hz σ := by
    have := ((adic hp v).cofin x).v_slice_finite i
    have hm := map_evals σ (phiN p x (K! f (U p X)) i)
    have hh : σ z ∈ (roots p x (K! f (U p X)) i).map σ :=
      Multiset.mem_map.mpr ⟨_, hz, rfl⟩
    rw [roots, hm] at hh
    let := (σ.comp (algebraMap ℚ_[p] ℂ)).toAlgebra
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [roots_norm_smooth v hs hp x i (σ z) hh, ← Real.rpow_mul_natCast (by positivity)]
    simp

private lemma via_computes (hp : Proper f) (v : (spec k).Inv p) {w : ℕ}
    {Z : Rho (BSDSpec.Abelian.Galois k)} (h : Computes f.scm w p Z) :
    Z.roots (fr k) = roots p (pt k) (K! f (U p X)) w := by
  let s := Pin.std k
  have : Computes f.scm w p (rho s (adic hp v) w) := by
    exact K_computes v hp s (adic hp v) w
  rw [(h.unique this).roots_eq]
  exact rho_roots_fr s (adic hp v) _

theorem spectrum_roots (hs : SM f) (hp : Proper f) (v : (spec k).Inv p) (x : (spec k).Pt)
    (w : ℕ) : Spectrum f.scm w (roots p x (K! f (U p X)) w) := by
  intro ℓ _ ne Z h σ hσ
  have v' := inv ne
  rw [geo hσ, via_computes hp v' h]
  obtain ⟨c,hc⟩ := exists_counts f
  exact congrFun ((healthy hs hp v' _ hc).unique (healthy hs hp v x hc)) w

end

private lemma spectra (hs : SM f) (hp : Proper f) (w : ℕ) :
    ∃ Λ, Spectrum f.scm w Λ ∧ PureAt ⊥ (Nat.card k) w Λ := by
  obtain ⟨l,hl,pr⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let p : Nat.Primes := ⟨l,pr⟩
  let := Common.padicComplex p
  have v : (spec k).Inv p := inv (Nat.ne_of_lt hl)
  obtain ⟨_,hc⟩ := exists_counts f
  exact ⟨_, spectrum_roots hs hp v (pt k) w, (healthy hs hp v (pt k) hc).pureAt w⟩

theorem spectrum_aux {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [IsProper f] [Smooth f]
    (w : ℕ) : ∃ Λ, Spectrum f w Λ ∧ PureAt ⊥ (Nat.card k) w Λ := by
  let g : (spec k).over f ⟶ spec k := arrow f
  have eq : g.scm = f := arrow_scm _
  rw [← eq]
  apply spectra
  · unfold SM; rw [eq]; infer_instance
  · unfold Proper; rw [eq]; infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational
