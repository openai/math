module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API

/-!
# Individual character side of orbit formula

We use P1's continuation and boundary nonvanishing for finite-order characters.
Tokens are real positive, and depend only on base and absolute Galois character,
not on a finite extension realizing the character.

Euler calculations below use the same line/invariant and reverse-polynomial
observations as `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Hecke.HeckeImpl` and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit

open Common ArtinRep P1
open scoped Classical

variable {K : Type} [Field K]

/-- Condition for a finite-order character (over a number field). -/
@[expose] def Lisse (ψ : GalAbs K →* ℂˣ) : Prop := IsOpen (ψ.ker : Set (GalAbs K))

private def line (ψ : GalAbs K →* ℂˣ) (h : Lisse ψ) : ArtinRep K where
  carrier := ℂ
  ρ := Representation.line ((Units.coeHom _).comp ψ)
  openKer := by
    apply Subgroup.isOpen_mono _ h
    intro g hg
    change ψ g = 1 at hg
    apply LinearMap.ext
    intro x
    change (ψ g : ℂ) * x = x
    rw [hg, Units.val_one, one_mul]

/-- Line realization (defaults to trivial outside `Lisse`). -/
def rep (ψ : GalAbs K →* ℂˣ) : ArtinRep K :=
  if h : Lisse ψ then line ψ h else triv K

variable {ψ : GalAbs K →* ℂˣ}

theorem rep_dim (ψ : GalAbs K →* ℂˣ) : (rep ψ).dim = 1 := by
  rw [rep]
  split
  · exact Module.finrank_self _
  · exact dim_triv

theorem rep_character (h : Lisse ψ) (g : GalAbs K) :
    (rep ψ).character g = ψ g := by
  rw [rep, _root_.dite_eq_left h]
  exact Representation.character_line ((Units.coeHom _).comp ψ) _

theorem lisse_one : Lisse (1 : GalAbs K →* ℂˣ) := by
  unfold Lisse
  simp

theorem lisse_comp {G : Type} [Group G] {τ : GalAbs K →* G}
    (h : IsOpen (τ.ker : Set (GalAbs K))) (ξ : G →* ℂˣ) : Lisse (ξ.comp τ) := by
  apply Subgroup.isOpen_mono _ h
  intro g hg
  change τ g = 1 at hg
  change ξ (τ g) = 1
  rw [hg, map_one]

private theorem fix_zero (h : Lisse ψ) {g : GalAbs K} (hne : ψ g ≠ 1) :
    ∀ x : rep ψ, (rep ψ).ρ g x = x → x = 0 := by
  rw [rep, _root_.dite_eq_left h]
  change ∀ x : ℂ, (ψ g : ℂ) * x = x → x = 0
  intro x hx
  by_contra hx'
  exact hne (Units.ext (mul_right_cancel₀ hx' (hx.trans (one_mul x).symm)))

private theorem ker (h : Lisse ψ) : ψ.ker ≤ (rep ψ).ρ.ker := by
  rw [rep, _root_.dite_eq_left h]
  intro g hg
  apply LinearMap.ext
  change ∀ x : ℂ, (ψ g : ℂ) * x = x
  intro x
  rw [show ψ g = 1 from hg, Units.val_one, one_mul]

theorem rep_invDim (h : Lisse ψ) (hne : ψ ≠ 1) : (rep ψ).invDim = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, ψ g ≠ 1 := by
    by_contra! he
    exact hne (MonoidHom.ext he)
  have hi : (rep ψ).ρ.invariants = ⊥ :=
    le_bot_iff.mp fun x hx => fix_zero h hg x (hx g)
  rw [FiniteRep.invDim, hi, finrank_bot]

open Polynomial

private theorem charpoly (h : Lisse ψ) (g : GalAbs K) :
    ((rep ψ).ρ g).charpoly = X - C (ψ g : ℂ) := by
  rw [rep, _root_.dite_eq_left h]
  change ((ψ g : ℂ) • (1 : Module.End ℂ ℂ)).charpoly = _
  have e := LinearMap.charpoly_sub_smul (0 : Module.End ℂ ℂ) (-(ψ g : ℂ))
  simpa [LinearMap.charpoly_zero, sub_eq_add_neg] using e

variable [NumberField K]

section Euler
variable [Places K]

theorem rep_D_unr (h : Lisse ψ) (v : FPlace K) (hu : v.inertia ≤ ψ.ker) (s : ℂ) :
    (rep ψ).euler.D v s = 1 - (ψ v.arithFrob : ℂ) * (v.q : ℂ) ^ (-s) := by
  rw [Euler.D, ArtinRep.euler, frobPoly_unramified _ _ _ (hu.trans (ker h)),
    charpoly h, Euler.reverse_X_sub_C, FPlace.frob_false, Euler.q_fPlace]
  simp

theorem rep_D_ram (h : Lisse ψ) (v : FPlace K) (hr : ¬ v.inertia ≤ ψ.ker) (s : ℂ) :
    (rep ψ).euler.D v s = 1 := by
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ v.inertia, ψ g ≠ 1 := by
    by_contra! h'
    exact hr (fun g hg => h' g hg)
  have hi : inertiaSpace (rep ψ).ρ v.inertia = ⊥ :=
    le_bot_iff.mp fun x hx => fix_zero h hne x (hx ⟨g, hg⟩)
  have he : (rep ψ).euler v = 1 := by
    apply (frobPoly_monic ..).natDegree_eq_zero.mp
    rw [frobPoly_eq, LinearMap.charpoly_natDegree, hi, finrank_bot]
  rw [Euler.D, he, ← C_1, reverse_C, eval_C]

end Euler

variable (K)

/-- Positive contribution of one character to analytic class number formula. -/
@[expose] def token (ψ : GalAbs K →* ℂˣ) : ℝ :=
  ‖xi ((rep ψ).coind ℚ) 0‖

theorem token_pos (ψ : GalAbs K →* ℂˣ) : 0 < token K ψ :=
  norm_pos_iff.mpr (MFunc.ord_zero.mp (xi_outside _ (by simp [InStrip])))

/-- Entire stripped completion, including pole-clearing if trivial. -/
def packet (ψ : GalAbs K →* ℂˣ) (s : ℂ) : ℂ :=
  Complex.exp (-(s * ((rep ψ).coind ℚ).logConductor / 2)) *
    xi ((rep ψ).coind ℚ) s

theorem packet_zero (ψ : GalAbs K →* ℂˣ) : ‖packet K ψ 0‖ = token K ψ := by
  simp [packet, token]

theorem packet_differentiable (ψ : GalAbs K →* ℂˣ) :
    Differentiable ℂ (packet K ψ) := by
  refine Differentiable.mul ?_ ?_
  · fun_prop
  intro s
  exact (MFunc.ord_nonneg.mp (xi_line_nonneg _ (rep_dim ψ) s)).differentiableAt

variable {K}

theorem packet_right [Places K] (h : Lisse ψ) (hne : ψ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    packet K ψ s = Complex.Gammaℝ s ^ ((rep ψ).coind ℚ).dPlus *
      Complex.Gammaℝ (s + 1) ^ ((rep ψ).coind ℚ).dMinus * (rep ψ).euler.L s := by
  rw [packet, xi_coind_right _ _ hs, Y, arch, rep_invDim h hne,
    pow_zero, one_mul, Complex.exp_neg]
  simp only [mul_assoc]
  rw [inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

theorem packet_rat_even {ψ : GalAbs ℚ →* ℂˣ} (h : Lisse ψ) (hne : ψ ≠ 1)
    (he : ψ qbarConj = 1) {s : ℂ} (hs : 1 < s.re) :
    packet ℚ ψ s = Complex.Gammaℝ s * (rep ψ).euler.L s := by
  have hd : ((rep ψ).coind ℚ).dim = 1 := by rw [dim_coind, Module.finrank_self, rep_dim, one_mul]
  have hp : ((rep ψ).coind ℚ).dPlus = 1 := by
    apply Nat.cast_injective (R := ℂ)
    rw [dPlus_eq, hd, character_coind_self, rep_character h, he]
    norm_num
  have hm := dPlus_add_dMinus ((rep ψ).coind ℚ)
  rw [hp, hd, add_eq_left] at hm
  erw [packet_right h hne hs, hp, hm, pow_one, pow_zero, mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit
