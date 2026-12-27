module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic.Gas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorRoots

/-!
# The Kummer sequence on a variety over an algebraically closed field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic
open CategoryTheory Limits AlgebraicGeometry
open Comparator.Abelian.Etale (res res_comp)
open Moon Screen
open BSDSpec.Tariff Match

open Land

variable {K : Type} [Field K] [Countable K] {X Y : Land}
variable (f : X ⟶ spec K)

abbrev constUnit : Kˣ →* X.Secˣ := Units.map f.resSpec.toMonoidHom

lemma res_const (g : Y ⟶ X) (a : Kˣ) :
    res g.scm (gas (constUnit f a)) = gas (constUnit (g ≫ f) a) := by
  rw [gas_res]
  exact congrArg gas (Units.ext (comp_resSpec g f a).symm)

lemma twist_const (g : K →+* K) (a : Kˣ) :
    constUnit (f ≫ specMap g) a = constUnit f (Units.map g.toMonoidHom a) :=
  Units.ext (resSpec_comp_specMap f g a)

lemma bij_const [IsAlgClosed K] [IsIntegral X.scm] [IsProper f.scm] :
    Function.Bijective (constUnit f) := by
  refine Units.map_bijective (IsAlgClosed.ringHom_bijective_of_isIntegral f.resSpec ?_)
  have : IsAffine (spec K).scm := inferInstanceAs (IsAffine (Spec _))
  exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
    (specEquiv K).symm.surjective) (isIntegral_appTop_of_universallyClosed f.scm)

variable {m : ℕ} [NeZero m]

lemma div_global [IsAlgClosed K] [IsIntegral X.scm] [IsProper f.scm]
    (s : Comparator.Abelian.Etale.Sec gm X.scm) :
    ∃ t, m • t = s := by
  obtain ⟨u,rfl⟩ := gas.surjective s
  obtain ⟨a,rfl⟩ := (bij_const f).2 u
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (NeZero.pos m)
  have h : b ≠ 0 := fun e => a.ne_zero (by rw [← hb, e, zero_pow (NeZero.ne _)])
  have : (Units.mk0 _ h)^m = a := Units.ext hb
  exact ⟨gas (constUnit f (Units.mk0 _ h)), by rw [← gas_pow, ← map_pow, this]⟩

variable {ζ : Kˣ}

omit [NeZero m] in
lemma eval_prim (x : X.Pt) (hζ : IsPrimitiveRoot (ζ : K) m) :
    IsPrimitiveRoot (x.eval (constUnit f ζ)) m :=
  hζ.map_of_injective (x.eval.comp f.resSpec).injective

lemma eval_ne (x : X.Pt) (u : X.Secˣ) : x.eval u ≠ 0 :=
  (u.isUnit.map _).ne_zero

include f in
lemma char_ne [CharZero K] (x : X.Pt) :
    (m : Ω x.color) ≠ 0 := by
  rw [← map_natCast (x.eval.comp f.resSpec)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))

lemma eq_gas_pow (u : X.Secˣ) (k : ℕ) :
    k • gas u = 0 ↔ (u : X.Sec)^k = 1 := by
  rw [← gas_pow, ← gas_one (X := X.scm), gas.injective.eq_iff]
  exact Units.ext_iff

omit [NeZero m] in
lemma kill_const (hζ : IsPrimitiveRoot (ζ : K) m) :
    m • gas (constUnit f ζ) = 0 := by
  rw [eq_gas_pow]
  change (f.resSpec ζ)^m = 1
  rw [← map_pow, hζ.pow_eq_one, map_one]

variable [CharZero K] [IsAlgClosed K]

/-- Kummer sequence data from a primitive root of unity. -/
def wick [IsIntegral X.scm] [IsProper f.scm] (hζ : IsPrimitiveRoot (ζ : K) m) :
    Lamp X gm m where
  seed := gas (constUnit f ζ)
  kill := kill_const f hζ
  inj T y k h := by
    rw [res_const, eq_gas_pow] at h
    exact (eval_prim (T.f ≫ f) y hζ).dvd_of_pow_eq_one k (by rw [← map_pow, h, map_one])
  div := div_global f
  divLocal T s y := by
    obtain ⟨u,rfl⟩ := gas.surjective s
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y.eval u) (NeZero.pos m)
    have han : a ≠ 0 := fun e => eval_ne y u (by rw [← ha, e, zero_pow (NeZero.ne _)])
    obtain ⟨Z,g,z,b,hg,hz,hb,hp,_⟩ := lift_root han (char_ne (T.f ≫ f) y) ha
    refine ⟨Z,g,hg,⟨⟨_,z⟩,congrArg (Pt.mk _) hz⟩,gas hb.unit,?_⟩
    rw [gas_res, ← gas_pow]
    exact congrArg gas (Units.ext hp)
  cyclic T s hs y := by
    obtain ⟨u,rfl⟩ := gas.surjective s
    rw [eq_gas_pow] at hs
    let v := constUnit (T.f ≫ f) ζ
    have hu : (y.eval u)^m = 1 := by rw [← map_pow, hs, map_one]
    obtain ⟨k,_,hk⟩ := (eval_prim (T.f ≫ f) y hζ).eq_pow_of_pow_eq_one hu
    have hv : (v : T.Y.Sec)^m = 1 := (eq_gas_pow ..).mp (kill_const _ hζ)
    have h : (u : T.Y.Sec)^m = ((v : T.Y.Sec)^k)^m := by
      rw [hs, pow_right_comm, hv, one_pow]
    obtain ⟨Z,g,z,hg,hz,he⟩ := eq_root (char_ne (T.f ≫ f) y) h (eval_ne y u)
      (by rw [map_pow]; exact hk.symm)
    refine ⟨Z,g,hg,⟨z,hz⟩,k,?_⟩
    rw [comp_scm, res_comp, res_const, ← map_nsmul, ← gas_pow, gas_res, gas_res]
    exact congrArg gas (Units.ext he)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic
