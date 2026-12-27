module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler

/-!
Families of cyclotomic Euler systems parametrized by a formal variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function Filter
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {τ : Branch p}
    {σ : RepMat Γ ι (PowerSeries (Λ p))} {v : ι → ℤ_[p]} {z : Γ → ι → PowerSeries (Λ p)}

scoped instance tight_A (p : Primes) (m : Finset Primes) : Tight (A p m) :=
  Tight.of_finite (Λ p) _

/-- Patching input varying in the extra variable; hypotheses on slices. -/
structure Drift (S : Finset Primes) (τ : Branch p)
    (σ : RepMat Γ ι (PowerSeries (Λ p))) (v : ι → ℤ_[p]) (z : Γ → ι → PowerSeries (Λ p)) where
  dim : Fintype.card ι = 2
  entry (m : Finset Primes) : Γ → ι → PowerSeries (A p m)
  slice : RepMat Γ ι ℤ_[p]
  eval_rep : pushM PowerSeries.constantCoeff σ = lead slice τ
  frame : Frame S slice (fun _ => 1) (sign τ)
  latch : Latch slice
  tail : ∀ᶠ n : ℕ in atTop, ∃ ρ : RepMat Γ ι ℤ_[p],
    ∃ e : Euler S ρ τ (fun g i => evalY p (some n) _ (z g i)),
    pushM (evalY p (some n) _) σ = lead ρ τ ∧
    (∀ m g i, evalY p (some n) _ (entry m g i) = e.entry m g i) ∧
    Frame S ρ (fun _ => 1) (sign τ) ∧
    (sign τ : ℤ_[p]) • act (ρ qbarConj) v = v

namespace Drift

section
variable {R A H : Type} [Group H] [CommRing R] [CommRing A]
    (φ : R →+* A) (ρ : RepMat H ι R)

theorem map_act (g : H) (x : ι → R) (i : ι) :
    φ (act (ρ g) x i) = act (pushM φ ρ g) (φ ∘ x) i :=
  let f : R →ₛₗ[φ] A := { φ.toAddMonoidHom with map_smul' := map_mul φ }
  congrFun (map_actₛₗ f _ _) i

theorem map_post (g : H) (x : ι → R) (i : ι) :
    φ (post ρ x g i) = post (pushM φ ρ) (φ ∘ x) g i := by
  simp [post, map_act]

end

theorem lambda_ne (p : Primes) : (p.val : Λ p) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.prop.ne_zero

variable (d : Drift S τ σ v z)

abbrev Vertical := Patch.Vertical d.slice (sign τ)

/-- Data on a single slice as in the tail condition. -/
structure View (n : ℕ) where
  rep : RepMat Γ ι ℤ_[p]
  euler : Euler S rep τ (fun g i => evalY p (some n) _ (z g i))
  eval_rep : pushM (evalY p (some n) _) σ = lead rep τ
  eval_entry (m g i) : evalY p (some n) _ (d.entry m g i) = euler.entry m g i
  frame : Frame S rep (fun _ => 1) (sign τ)
  betti : (sign τ : ℤ_[p]) • act (rep qbarConj) v = v

theorem view {P : ℕ → Prop} (h : ∀ n, d.View n → P n) :
    ∀ᶠ n : ℕ in atTop, P n :=
  d.tail.mono fun _ ⟨_, _, e, m, f, b⟩ => h _ ⟨_, _, e, m, f, b⟩

include d

theorem mem : p ∈ S := d.frame.mem

theorem ready : Ready S σ := by
  have h : ∀ᶠ n : ℕ in atTop, Ready S (pushM (evalY p (some n) _) σ) :=
    d.view fun _ w => w.eval_rep ▸ w.frame.ready.lead τ d.mem
  constructor
  · exact continuous_matrix (fun i j => continuous_of_evalY p (lambda_ne p) _
      (h.mono fun _ hn => hn.continuous.matrix_elem i j))
  · intro q hq g hg
    ext i j : 1
    refine evalY_ext p (lambda_ne p) (h.mono fun n hn => ?_)
    change pushM (evalY p (some n) _) σ g i j = ((1 : Matrix ι ι _).map (evalY p (some n) (Λ p))) i j
    rw [hn.quiet q hq _ hg, Matrix.map_one _ (map_zero _) (map_one _)]

theorem relative : Relative S σ z := by
  have h : ∀ᶠ n : ℕ in atTop, Relative S (pushM (evalY p (some n) _) σ)
      (fun g => evalY p (some n) _ ∘ z g) := by
    refine d.view fun n w => ?_
    rw [w.eval_rep]
    exact w.euler.relative
  constructor
  · intro g₁ g₂
    funext i
    refine evalY_ext p (lambda_ne p) (h.mono fun n hn => ?_)
    rw [Pi.add_apply, map_add, map_act]
    exact congrFun (hn.law g₁ g₂) i
  · exact continuous_pi (fun i => continuous_of_evalY p (lambda_ne p) _
      (h.mono fun _ hn => (continuous_apply i).comp hn.continuous))
  · intro q hq g hg
    funext i
    refine evalY_ext p (lambda_ne p) (h.mono fun n hn => ?_)
    rw [Pi.zero_apply, map_zero]
    exact congrFun (hn.quiet q hq _ hg) i
  · funext i
    refine evalY_ext p (lambda_ne p) (h.mono fun n hn => ?_)
    rw [Pi.zero_apply, map_zero]
    exact congrFun hn.arch i

theorem relative_post :
    Relative S σ (post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ v)) := by
  apply d.ready.relative_post
  funext i
  refine evalY_ext p (lambda_ne p) (d.view fun n w => ?_)
  simp only [map_act, w.eval_rep, lead_apply, wind_conj, comp_def, evalY_algebraMap]
  exact congrFun (fixed_twist τ _ v w.betti) i

/-- Scale in two variables (preserves Vertical by definition). -/
def mul (a : PowerSeries (Λ p)) : Drift S τ σ v (a • z) :=
  { d with
    entry := fun m => PowerSeries.map (scalar p m) a • d.entry m
    tail := by
      refine d.view fun n w => ?_
      let e : Euler S w.rep τ (fun g i => evalY p (some n) _ ((a • z) g i)) := {
        avoid := w.euler.avoid
        entry := fun m => scalar p m (evalY p (some n) _ a) • w.euler.entry m
        init := by simp [trim_scalar, w.euler.init]
        rel := fun h => (w.euler.rel h).smul _
        norm := by
          intro m n k h g i
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, aug_scalar, w.euler.norm k h]
          rw [mul_left_comm]
      }
      refine ⟨_, e, w.eval_rep, ?_, w.frame, w.betti⟩
      simp [← map_evalY, w.eval_entry, e] }

end Drift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
