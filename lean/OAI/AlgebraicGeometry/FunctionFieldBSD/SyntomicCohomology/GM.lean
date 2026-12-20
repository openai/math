module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.GMTan
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Restricted
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Integrator

/-! # Logarithmic derivative and restricted power for Gm -/

public section
noncomputable section

open _root_.AlgebraicGeometry DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {k R : Type} [CommRing k] [CommRing R]
  {s : (Sp k).pt R} {D : Derivation ℤ R R}
  {p : ℕ} [Fact p.Prime]

lemma mul_gmTan_dlogD (h : D.Fixed s) (x : (GmGroup k).pt s) :
    ((gmPt s x).toMul : R) * gmTan s ((GmGroup k).dlogD s D h x) =
      D (gmPt s x).toMul := by
  have eq := pt_dlogD h x
  rw [eq_sub_iff_add_eq, add_comm] at eq
  apply_fun gmPt _ at eq
  rw [map_add, gmPt_map, liftDual, gmPt_map] at eq
  apply_fun (fun a => (a.toMul : R[ε]).snd) at eq
  have snd_mul_left (r : R) (z : R[ε]) :
      ((algebraMap R R[ε] r) * z).snd = r * z.snd := by
    change r * z.snd + 0 * z.fst = r * z.snd
    simp
  let z : R[ε] := ⟨1, gmTan s ((GmGroup k).dlogD s D h x)⟩
  have heq : ((algebraMap R R[ε] (gmPt s x).toMul) * z).snd = D (gmPt s x).toMul := by
    simp at eq
    exact eq
  exact (snd_mul_left _ z).symm.trans heq

lemma gmTan_dlogD (h : D.Fixed s) (x : (GmGroup k).pt s) :
    gmTan s ((GmGroup k).dlogD s D h x) =
      (((gmPt s x).toMul)⁻¹ : Rˣ) * D (gmPt s x).toMul := by
  rw [← mul_gmTan_dlogD h x, Units.inv_mul_cancel_left]

@[simp] lemma gmTan_rpower (hp : (p : R) = 0) (v : (GmGroup k).Tan s) :
    gmTan s ((GmGroup k).rpower p hp s v) = gmTan s v ^ p := by
  have h := Derivation.fixed_zero s
  obtain ⟨A, _, i, r, E, c, x, ri, hx⟩ := OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.integrate p hp h v
  have inj : Function.Injective i :=
    Function.LeftInverse.injective (g := r) (DFunLike.congr_fun ri)
  have ha : (p : A) = 0 := by rw [← map_natCast i, hp, map_zero]
  have hv := (mul_gmTan_dlogD (h.map i c) x).symm
  rw [hx, gmTan_tanMap] at hv
  have pow (n : ℕ) :
      E^[n] (gmPt _ x).toMul = (gmPt _ x).toMul * i (gmTan s v ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, E.leibniz, c, hv]
      simp [pow_succ, mul_left_comm]
  apply inj
  rw [← gmTan_tanMap i rfl, rpower, ← pAction_map hp h ha (h.map i c) i rfl c,
      ← hx, pAction_dlogD, gmTan_dlogD, E.frobIter_apply, pow, Units.inv_mul_cancel_left]

end OAI.NumberTheory.Transcendence.AGp
