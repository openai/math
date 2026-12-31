module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Coefficient

/-! The SES of units for a diagram of square-zero thickenings. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open Inf

namespace Wick

abbrev un (A : Type) [CommRing A] := Additive Aˣ

variable {A B : Type} [CommRing A] [CommRing B]

abbrev val (x : un A) := x.toMul.val

lemma ext {x y : un A} (h : val x = val y) : x = y :=
  Additive.toMul.injective (Units.ext h)

abbrev map (f : A →+* B) : un A →+ un B :=
  MonoidHom.toAdditive (Units.map f.toMonoidHom)

variable (X : Tube 1 A)

lemma van (x : X.Layer) : X.p (X.inc x) = 0 := by
  have h := X.mem x
  rw [pow_one] at h
  exact h

def glow : X.Layer →+ un X.T := by
  have h x : (1 + X.inc x) * (1 - X.inc x) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, X.annul _ (van X x), sub_zero, sub_add_cancel]
  refine .mk' (fun x => .ofMul ⟨_, _, h x, (mul_comm ..).trans (h x)⟩)
    (fun x y => ext ?_)
  change 1 + X.inc (x+y) = (1 + X.inc x) * (1 + X.inc y)
  rw [mul_add, mul_one, add_mul, one_mul, X.annul _ (van X x), add_zero, map_add, add_assoc]

lemma is {t : X.T} (h : IsUnit (X.p t)) : IsUnit t := by
  obtain ⟨s,e⟩ := X.surj h.unit.inv
  have d : X.p (t*s-1) = 0 := by
    rw [map_sub,map_mul,map_one,e,sub_eq_zero]
    exact h.unit.val_inv
  let x : X.Layer := ⟨_, by rw [pow_one]; exact d⟩
  have u : IsUnit (1+(t*s-1)) := (glow X x).toMul.isUnit
  rw [add_sub_cancel] at u
  exact isUnit_of_mul_isUnit_left u

lemma surj : Function.Surjective (map X.p) := by
  intro x
  obtain ⟨t,h⟩ := X.surj (val x)
  exact ⟨Additive.ofMul (is X (by rw [h]; exact x.toMul.isUnit)).unit, ext h⟩

lemma exact : Function.Exact (glow X) (map X.p) := by
  intro x
  constructor
  · intro h
    refine ⟨⟨val x-1, ?_⟩, ext ?_⟩
    · rw [pow_one, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
      exact congrArg val h
    · exact add_sub_cancel ..
  · rintro ⟨t,rfl⟩
    apply ext
    change X.p (1+X.inc t) = 1
    rw [map_add, map_one, van, add_zero]

lemma inj : Function.Injective (glow X) :=
  fun _ _ h => X.inj (add_left_cancel (show 1+_ = 1+_ from congrArg val h))

variable (n : ℕ) (k : (n : X.T) = 0)

include k in
lemma power (a b : un X.T) (h : map X.p a = map X.p b) : n • a = n • b := by
  obtain ⟨x,hx⟩ := (exact X (a-b)).mp (by rw [map_sub, h, sub_self])
  have hx0 : n • x = 0 := X.inj (by rw [map_nsmul, map_zero, nsmul_eq_mul,k, zero_mul])
  rw [← sub_eq_zero, ← nsmul_sub, ← hx, ← map_nsmul, hx0, map_zero]

variable (D : Diagram 1 A) (E : Diagram 1 B)

def lamp : Ladder where
  X i := un (D.X i).T
  map g := map (D.face g)
  map_id i x := ext (DFunLike.congr_fun (D.identity i) (val x))
  map_comp g f x := ext (DFunLike.congr_fun (D.comp g f) (val x))

def pool (A : Type) [CommRing A] : Ladder where
  X _ := un A
  map _ := .id _
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def incl : D.cx.Hom (lamp D).cx :=
  D.ladder.arrow _ (fun _ => glow _) (fun g z => ext (by
    change D.face g (1 + _) = 1 + _
    rw [map_add, map_one]
    rfl))

def proj : (lamp D).cx.Hom (pool A).cx :=
  (lamp D).arrow _ (fun i => map (D.X i).p) (fun g z =>
    ext (DFunLike.congr_fun (D.over g).symm (val z)))

def lam {f : A →+* B} (h : D.Hom E f) : (lamp D).cx.Hom (lamp E).cx :=
  (lamp D).arrow _ (fun i => map (h.g i)) (fun g z =>
    ext (DFunLike.congr_fun (h.natural g) (val z)))

def pond (f : A →+* B) : (pool A).cx.Hom (pool B).cx :=
  (pool A).arrow _ (fun _ => map f) (fun _ _ => rfl)

lemma ses : Cx.SES (incl D) (proj D) := by
  intro i
  constructor
  · exact fun _ _ h => ULift.ext _ _ (inj (D.X i) (congrArg ULift.down h))
  · intro x
    constructor
    · intro h
      obtain ⟨t,ht⟩ := (exact (D.X i) x.down).mp (congrArg ULift.down h)
      exact ⟨⟨t⟩, ULift.ext _ _ ht⟩
    · rintro ⟨t,rfl⟩
      exact ULift.ext _ _ ((exact (D.X i)).apply_apply_eq_zero t.down)
  · intro x
    obtain ⟨t,h⟩ := surj (D.X i) x.down
    exact ⟨⟨t⟩, ULift.ext _ _ h⟩

lemma lam_incl {f} (h : D.Hom E f) (i x) :
    (lam D E h).f i ((incl D).f i x) = (incl E).f i (h.chain.f i x) :=
  ULift.ext _ _ (ext (by
    change h.g i (1 + _) = 1 + _
    rw [map_add, map_one]
    rfl))

lemma proj_lam {f} (h : D.Hom E f) (i x) :
    (proj E).f i ((lam D E h).f i x) = (pond f).f i ((proj D).f i x) :=
  ULift.ext _ _ (ext (DFunLike.congr_fun (h.over i) (val x.down)))

end Wick
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
