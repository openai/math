module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.SmoothPairs
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Coordinate

/-!
Lifting sweeps through the root. See Sweep, TaylorField and Coordinate
for source credits.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open RingHom Root PowerSeries
open scoped DualNumber

variable {A L : Type} [CommRing A] [CommRing L] [Algebra A L]

public lemma Sweep.exists_finite [Algebra ℚ A] {t : A} (h : Clear t)
    (hl : IsLocalization.Away t L) :
    ∃ D : Sweep A L, D.w = t ∧ Finite D.Idx := by
  obtain ⟨d,hd⟩ := TaylorField.poly.extend h.formallySmooth
  have deriv : d t = 1 := by
    have := hd Polynomial.X
    rwa [axis_X,TaylorField.poly_X,map_one] at this
  obtain ⟨ι,hι,x,hx,dense⟩ := h.dense
  choose J cj dj using fun i => d.trajectory (x i)
  exact ⟨⟨t,hl,d,deriv,ι,J,fun i => derivative.ext (by rw [dj,deriv,map_one,derivative_X])
    (by rw [cj,hx,constantCoeff_X]),dj,fun a ha => dense a (fun i => by rw [← cj,ha])⟩,
    rfl, hι⟩

namespace Sweep

variable (D : Sweep A L) (e : ℕ+)

local notation "Rₑ" => Root D.w e
local notation "t" => u D.w e
local notation "i" => base D.w e
local notation "n" => (e:ℕ)
local notation "q" => ((n:Rₑ) * t ^ (n-1))

open TrivSqZeroExt in
lemma rootField :
    ∃ d : TaylorField Rₑ, d t = 1 ∧ ∀ a, d (i a) = q * i (D.d a) := by
  let v := q • D.d.along i
  let z : Rₑ[ε] := ⟨t,1⟩
  have eq : z ^ n = v.dualHom D.w := by
    ext
    · rw [fst_pow]; exact Root.pow ..
    · rw [snd_pow,v.snd_dualHom]
      change n • (t ^ Nat.pred n * 1) = q * i (D.d _)
      rw [D.deriv,map_one,mul_one,mul_one,nsmul_eq_mul]; rfl
  let f := Root.lift D.w e v.dualHom z eq
  have red : (DualNumber.red Rₑ).comp f = .id _ := Root.ext
    (fun a => by rw [comp_apply,lift_base]; rfl) (by rw [comp_apply,lift_u]; rfl)
  obtain ⟨d,hd⟩ := Tangent.exists_dualHom (f := algebraMap ℤ Rₑ) f red (Subsingleton.elim ..)
  exact ⟨d,
    congrArg snd ((RingHom.congr_fun hd t).trans (lift_u ..)),
    fun a => congrArg snd ((RingHom.congr_fun hd (i a)).trans (lift_base ..))⟩

local notation "xp" => PowerSeries.expand (R := ℂ) n e.pos.ne'

def jet' (x : D.Idx) : Rₑ →+* ℂ⟦X⟧ :=
  Root.lift _ _ ((xp).toRingHom.comp (D.jet x)) X (by simp [D.jet_w])

lemma jet'_t (x : D.Idx) : D.jet' e x t = X := lift_u ..

lemma jet'_i (x : D.Idx) (a) : D.jet' e x (i a) = xp (D.jet x a) :=
  by rw [jet',lift_base]; rfl

lemma jet'_comm (d : TaylorField Rₑ) (dt : d t = 1) (di : ∀ a, d (i a) = q * i (D.d a))
    (x : D.Idx) (b : Rₑ) :
    derivative (R := ℂ) (D.jet' e x b) = D.jet' e x (d b) := by
  have hb : b ∈ Algebra.adjoin A ({t} : Set Rₑ) := by
    unfold Root.u; rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    rw [show b = t from hb, dt, map_one, jet'_t, derivative_X]
  | algebraMap a =>
    change derivative (R := ℂ) (D.jet' e x (i a)) = D.jet' e x (d (i a))
    have hs : HasSubst (X ^ n : ℂ⟦X⟧) := by simp [HasSubst,e.pos.ne']; exact constantCoeff_X
    rw [di, map_mul, jet'_i, jet'_i, expand_apply, derivative_subst hs, D.comm,
      expand_apply, Derivation.leibniz_pow, derivative_X, map_mul, map_pow, jet'_t, map_natCast,
      smul_eq_mul, mul_one, nsmul_eq_mul, mul_comm]
  | add _ _ _ _ ih jh =>
    simp only [map_add,ih,jh]
  | mul _ _ _ _ ih jh =>
    rw [map_mul,Derivation.leibniz,ih,jh,d.leibniz,map_add,map_mul,map_mul]
    rfl

variable (B : Type) [CommRing B] [Algebra (Root D.w e) B] [IsLocalization.Away (Root.u D.w e) B]

def round : Sweep Rₑ B where
  w := t
  away := inferInstance
  d := (D.rootField e).choose
  deriv := (D.rootField e).choose_spec.1
  Idx := D.Idx
  jet := D.jet' e
  jet_w := D.jet'_t e
  comm := D.jet'_comm e _ (D.rootField e).choose_spec.1 (D.rootField e).choose_spec.2
  dense := by
    apply Root.dense _ _ (fun x => constantCoeff.comp (D.jet' e x))
    · intro x; rw [comp_apply,jet'_t,constantCoeff_X]
    · intro a ha
      refine D.dense a (fun x => ?_)
      have := ha x
      rwa [comp_apply,jet'_i,constantCoeff_expand] at this

-- Same coefficient algebra as expand (not via PowerSeries), cf. MildAll.
public local instance : Algebra ℂ (LaurentSeries ℂ) := HahnSeries.instAlgebra

public lemma round_exists (f : L →+* B)
    (hf : ∀ a, f (algebraMap A L a) = algebraMap Rₑ B (i a)) :
    ∃ P : Sweep Rₑ B, ∀ x : P.Idx, ∃ y : D.Idx,
      (P.mer x).comp f = (LaurentSeries.expand e).toRingHom.comp (D.mer y) := by
  have := D.away
  refine ⟨D.round e B, fun (x : D.Idx) => ⟨x, IsLocalization.ringHom_ext (.powers D.w)
    (RingHom.ext fun a => ?_)⟩⟩
  rw [comp_apply,comp_apply,comp_apply,comp_apply,hf,(round D e B).mer_R x,D.mer_R x]
  change algebraMap _ _ (D.jet' e x (i a)) = _
  rw [jet'_i]
  exact (LaurentSeries.expand_coe ..).symm

end Sweep
end OAI.AlgebraicGeometry.ZilberPink.Tangent
