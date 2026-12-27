module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Recovering Frobenius multipliers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

variable [Palette]

variable {p q : Primes}

open _root_.Matrix Matrix

structure IsInert (q : Primes) : Prop where
  sound : Sound q
  frob : (ratPlace q).arithFrob ∉ gSub

theorem coeff (hq : Sound q) (hp : p ≠ q) :
    (refE.ap q : ℤ_[p]) =
      (refE.cof.act p (ratPlace q).arithFrob⁻¹).trace * q.val := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  obtain ⟨b, hb⟩ := refE.exists_basis_cof p
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  rw [map_intCast, map_mul, map_natCast, ← hb, ← LinearMap.trace_eq_matrix_trace,
    ← LinearMap.trace_baseChange]
  let V := inertiaSpace (refE.ρV p) (ratPlace q).inertia
  let e : V ≃ₗ[ℚ_[p]] refE.Vp p := LinearEquiv.ofBijective V.subtype ⟨Subtype.val_injective,
    fun x => ⟨⟨x, by unfold V; rw [inertia_full hq hp]; trivial⟩, rfl⟩⟩
  have h : refE.ρV p (ratPlace q).arithFrob⁻¹ =
      e.conj (frobOp true (refE.ρV p) (ratPlace q)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (frobOp_apply true (refE.ρV p) (ratPlace q) x).symm
  change _ = LinearMap.trace _ _ (refE.ρV p _) * _
  rw [h, LinearMap.trace_conj', refE.trace_frob hp, div_mul_cancel₀]
  exact_mod_cast q.prop.ne_zero

omit [Palette] in
theorem cyc_frob (hp : p ≠ q) : (cyc ℚ p (ratPlace q).arithFrob).val = q.val :=
  cyc_arithFrob _ hp.symm

theorem IsInert.beta (h : IsInert q) (hp : p ≠ q) :
    (Prim.beta p ((ratPlace q).arithFrob^2)).val = -q.val := by
  rw [beta_sq p h.frob, cyc_frob hp, map_natCast]

theorem IsInert.ap (h : IsInert q) : refE.ap q = 0 := by
  obtain ⟨p, hp⟩ := exists_ne q
  classical
  have t := coeff h.sound hp
  rw [trace_act, _root_.ite_eq_right (fun hi => h.frob (by simpa using gSub.inv_mem hi)), zero_mul] at t
  exact_mod_cast t

theorem coeff_split (hq : Sound q)
    (hf : (ratPlace q).arithFrob ∈ gSub) (hp : p ≠ q) :
    gTrace (beta p (ratPlace q).arithFrob).val = refE.ap q ∧
    (beta p (ratPlace q).arithFrob).val.norm = q.val := by
  let F := (ratPlace q).arithFrob
  have n : (beta p F).val.norm = q.val := by rw [← val_gN, gN_beta _ hf, cyc_frob hp]
  refine ⟨?_, n⟩
  have u : beta p F * beta p F⁻¹ = 1 := by
    simpa [F, skewU_pos hf] using (beta_mul p F F⁻¹).symm

  have eq : (q.val : ℤ_[p]) • (beta p F⁻¹).val = star (beta p F).val := by
    rw [← n, Algebra.smul_def, gN_in, mul_comm _ (star _), mul_assoc, ← Units.val_mul,
      u, Units.val_one, mul_one]
  have e := congrArg gTrace eq
  rw [map_smul, gTrace_star, smul_eq_mul] at e
  rw [coeff hq hp, trace_act, _root_.ite_eq_left (by exact gSub.inv_mem hf), mul_comm]
  exact e.symm

/-- Realization at all levels away from q, given all coefficient primes. -/
theorem betaMod_of_all {a : Gauss ℤ} {g : GalAbs ℚ}
    (h : ∀ p : Primes, p ≠ q → (beta p g).val = gCast _ a)
    {d : ℕ} (hd : ¬ q.val ∣ d) : (betaMod d g).val = gCast _ a := by
  have ne : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  have he (p : Primes) (n : ℕ) (hn : p.val ^ n ∣ d) (h0 : n ≠ 0) :
      gMod hn (betaMod d g).val = gMod hn (gCast _ a) := by
    have hp : p ≠ q := by rintro rfl; exact hd ((dvd_pow_self _ h0).trans hn)
    rw [← val_dropLabel, dropLabel_betaMod _ ne, ← gRed_beta, h p hp, gRed_cast, gMod_cast]
  exact QuadraticAlgebra.ext
    (zmod_pow_ext ne fun p n hn h0 => congrArg QuadraticAlgebra.re (he p n hn h0))
    (zmod_pow_ext ne fun p n hn h0 => congrArg QuadraticAlgebra.im (he p n hn h0))

structure SplitFrob (q : Primes) (π : Gauss ℤ) : Prop where
  sound : Sound q
  frob : (ratPlace q).arithFrob ∈ gSub
  beta {p : Primes} : p ≠ q → (Prim.beta p (ratPlace q).arithFrob).val = gCast _ π

namespace SplitFrob

variable {π : Gauss ℤ}

theorem norm (h : SplitFrob q π) : gNorm π = q.val := by
  obtain ⟨p,hp⟩ := exists_ne q
  have h' := (coeff_split h.sound h.frob hp).2
  rw [h.beta hp, norm_gCast_eq, Nat.cast_inj] at h'
  exact h'

theorem ap (h : SplitFrob q π) : refE.ap q = gTrace π := by
  obtain ⟨p,hp⟩ := exists_ne q
  have h' := (coeff_split h.sound h.frob hp).1
  rw [h.beta hp, gCast, gTrace_gMap, Int.coe_castRingHom, Int.cast_inj] at h'
  exact h'.symm

theorem betaMod (h : SplitFrob q π) {d : ℕ} (hd : ¬ q.val ∣ d) :
    (Prim.betaMod d (ratPlace q).arithFrob).val = gCast _ π :=
  betaMod_of_all (fun _ hp => h.beta hp) hd

theorem chip (h : SplitFrob q π) {d : ℕ} (hd : ¬ q.val ∣ d) :
    (Prim.chip d (ratPlace q).arithFrob).val.val = gCast _ π := h.betaMod hd
end SplitFrob

theorem IsInert.chip (h : IsInert q) {d : ℕ} (hd : ¬ q.val ∣ d) :
    (Prim.chip d ((ratPlace q).arithFrob ^ 2)).val.val = gCast _ (-q.val) :=
  betaMod_of_all (fun _ hp => by simpa using h.beta hp) hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
