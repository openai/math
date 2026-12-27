module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Torsion on an elliptic curve with CM

On a Tate module, an action anticommuting with a (nonzero) square-root
endomorphism is traceless. Thus the square of its action is scalar,
explicitly given by the determinant if this is Galois action. We also
use an eigenspace consequence of anticommutation on mod-`p` torsion:
at most one eigenline for each sign if `p` is odd and the square root
stays invertible modulo `p`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common
variable {E : EC ℚ} {p : Nat.Primes}

abbrev Ω := AlgebraicClosure ℚ
abbrev Γ := GalAbs ℚ

/-- Mod-`p` torsion as a continuous representation. -/
def V (E : EC ℚ) (p : Nat.Primes) : CRep ℤ Γ := E.torsGal p

def valV : V E p →+ E.pts Ω :=
  E.galPtsEquiv.toAddMonoidHom.comp (ntors _ _).subtype

lemma valV_injective : Function.Injective (valV (E := E) (p := p)) := Subtype.val_injective

lemma valV_ρ (g : Γ) (v : V E p) :
    valV ((V E p).ρ g v) = g • valV v := rfl

lemma valV_tors (v : V E p) : p.val • valV v = 0 := v.property

lemma valV_range {x : E.pts Ω} (h : p.val • x = 0) : ∃ v : V E p, valV v = x :=
  ⟨⟨_, h⟩, rfl⟩

lemma card_V (E : EC ℚ) (p : Nat.Primes) : Nat.card (V E p) = p.val ^ 2 :=
  (E.card_ntors (algebraMap ℚ Ω) p.val).trans (by rw [E.dim_eq_one, mul_one])

instance : Finite (V E p) :=
  Nat.finite_of_card_ne_zero (by rw [card_V]; exact pow_ne_zero _ p.prop.ne_zero)

instance : DiscreteTopology (V E p) := inferInstanceAs (DiscreteTopology (E.torsGal p))

lemma tors_V (v : V E p) : p.val • v = 0 := Subtype.ext (valV_tors v)

instance : Module (ZMod p) (V E p) := AddCommGroup.zmodModule tors_V

lemma valV_smul (a : ZMod p) (v : V E p) :
    valV (a • v) = a.val • valV v := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- An additive endomorphism squaring to the nonzero integer `d` and anticommuting
with Galois elements of negative sign. -/
structure CM (E : EC ℚ) (η : Γ →* ℤˣ) (d : ℤ) where
  ne_zero : d ≠ 0
  B : E.pts Ω →+ E.pts Ω
  sq (x : E.pts Ω) : B (B x) = d • x
  anti (g : Γ) (hg : η g = -1) (x : E.pts Ω) : g • B x = -B (g • x)

namespace CM
variable {η : Γ →* ℤˣ} {d : ℤ}

open Polynomial in
private lemma square_of_anti {R M : Type} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hr : Module.finrank R M = 2)
    (T J : Module.End R M) {a : R} (ha : a ≠ 0)
    (sq : J * J = a • 1) (anti : T * J = -(J * T)) :
    T ^ 2 = -(T.det • 1) := by
  have ht : LinearMap.trace R M T = 0 := by
    have h := LinearMap.trace_mul_comm R (T * J) J
    rw [mul_assoc, sq, mul_smul_comm, mul_one] at h
    rw [anti, mul_neg, ← mul_assoc, sq, smul_mul_assoc, one_mul, map_neg,
      map_smul, smul_eq_mul] at h
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (two_ne_zero' R) ha)
    rw [mul_assoc, two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  have h := T.aeval_self_charpoly
  let b := Module.finBasisOfFinrankEq R M hr
  rw [← T.charpoly_toMatrix b, Matrix.charpoly_fin_two, ← LinearMap.trace_eq_matrix_trace,
    LinearMap.det_toMatrix, ht, map_zero, zero_mul, sub_zero, map_add, map_pow, aeval_X,
    aeval_C, Algebra.algebraMap_eq_smul_one] at h
  exact eq_neg_iff_add_eq_zero.mpr h

lemma tate_square (D : CM E η d) (p : Nat.Primes) (g : Γ) (hg : η g = -1) :
    E.ρT p (g ^ 2) = -((cyc ℚ p g).val • (1 : Module.End ℤ_[p] (E.Tp p))) := by
  rw [map_pow, ← E.det_ρT]
  refine square_of_anti (E.finrank_Tp_eq_two p) _ (Tate.map D.B)
    (a := d) (Int.cast_ne_zero.mpr D.ne_zero) ?_ ?_
  · apply LinearMap.ext
    intro t
    rw [LinearMap.smul_apply, Module.End.one_apply, Int.cast_smul_eq_zsmul]
    exact Tate.ext fun n ↦ D.sq (t n)
  · exact LinearMap.ext fun t ↦ Tate.ext fun n ↦ D.anti g hg (t n)

/-- On prime power torsion, negative-sign elements square to scalar. -/
lemma square (D : CM E η d) (g : Γ) (hg : η g = -1) {n : ℕ}
    (x : E.pts Ω) (hx : (p.val ^ n) • x = 0) :
    (g ^ 2) • x = -((cycMod ℚ (p.val ^ n) g).val.val • x) := by
  obtain ⟨t, ht⟩ := E.surjective_proj p n ⟨x, hx⟩
  have h : t n = x := congrArg Subtype.val ht
  rw [← h]
  change (E.ρT p (g ^ 2) t) n = _
  rw [D.tate_square p g hg, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply,
    Tate.neg_apply, Tate.smul_apply, cyc_toZModPow]

lemma square_V (D : CM E η d) (g : Γ) (hg : η g = -1) (v : V E p) :
    (V E p).ρ (g ^ 2) v = -((cycMod ℚ p g).val • v) := by
  apply valV_injective
  rw [map_neg, valV_smul, valV_ρ]
  have aux (m n : ℕ) [NeZero m] [NeZero n] (h : m = n) :
      (cycMod ℚ m g).val.val = (cycMod ℚ n g).val.val := by
    subst n
    rfl
  rw [← aux _ _ (pow_one p.val)]
  apply D.square g hg
  rw [pow_one]
  exact valV_tors _

end CM

lemma odd_two (hp : 2 < p.val) : (2 : ZMod p) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using
    ((ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp))

lemma onto_of_card {X Y : Type} [Finite X] [Finite Y] (h : Nat.card X = Nat.card Y)
    {f : X → Y} (hf : Function.Injective f) : Function.Surjective f := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, h⟩).surjective

private lemma eigen_line {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    (hp : 2 < p.val) (hc : Nat.card U = p.val ^ 2)
    (T : U →+ U) (a : ZMod p) (ha : a ≠ 0)
    (v w : U) (hv : v ≠ 0) (hw : w ≠ 0) (tv : T v = a • v) (tw : T w = (-a) • w)
    (u : U) (tu : T u = a • u) : ∃ b : ZMod p, b • v = u := by
  let f : ZMod p × ZMod p →+ U :=
    { toFun := fun x ↦ x.1 • v + x.2 • w
      map_zero' := by simp
      map_add' := by intros; simp [add_smul]; abel }
  have sec (x y : ZMod p) (h : T (f (x,y)) = a • f (x,y)) : y = 0 := by
    change T (x • v + y • w) = a • (x • v + y • w) at h
    rw [map_add, ZMod.map_smul, ZMod.map_smul, tv, tw, smul_comm x, smul_comm y,
      smul_add, add_right_inj] at h
    have hy : (2 * a) • (y • w) = 0 := by
      rw [two_mul, add_smul]
      exact eq_neg_iff_add_eq_zero.mp ((neg_smul a (y • w)).symm.trans h).symm
    exact (smul_eq_zero.mp
      ((smul_eq_zero.mp hy).resolve_left (mul_ne_zero (odd_two hp) ha))).resolve_right hw
  have sur : Function.Surjective f := by
    apply onto_of_card (by rw [Nat.card_prod, Nat.card_zmod, hc, sq])
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ h
    obtain rfl := sec x y (by rw [h, map_zero, smul_zero])
    change x • v + (0 : ZMod p) • w = 0 at h
    rw [zero_smul, add_zero] at h
    exact Prod.ext ((smul_eq_zero.mp h).resolve_right hv) rfl
  obtain ⟨⟨x,y⟩, rfl⟩ := sur u
  obtain rfl := sec x y tu
  exact ⟨x, by change x • v = x • v + (0 : ZMod p) • w; simp⟩

/-- Mod-`p` eigenline rigidity for a negative-sign element. -/
lemma CM.line {η : Γ →* ℤˣ} {d : ℤ} (D : CM E η d)
    (hp : 2 < p.val) (hd : (d : ZMod p) ≠ 0) {g : Γ} (hg : η g = -1)
    {a : ZMod p} (ha : a ≠ 0) {v u : V E p} (hv : v ≠ 0)
    (tv : (V E p).ρ g v = a • v) (tu : (V E p).ρ g u = a • u) :
    ∃ b : ZMod p, b • v = u := by
  obtain ⟨w, hw⟩ := valV_range (x := D.B (valV v)) (p := p)
    (by rw [← map_nsmul, valV_tors, map_zero])
  refine eigen_line hp (card_V E p) ((V E p).ρ g).toAddMonoidHom a ha v w hv ?_ tv ?_ u tu
  · rintro hw0
    have h : (d : ZMod p) • v = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      apply valV_injective
      rw [map_zero, map_zsmul, ← D.sq, ← hw, hw0, map_zero, map_zero]
    exact smul_ne_zero hd hv h
  · change (V E p).ρ g w = _
    apply valV_injective
    rw [valV_ρ, hw, D.anti _ hg, ← valV_ρ, tv, valV_smul, map_nsmul, neg_smul, map_neg,
      valV_smul, hw]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
