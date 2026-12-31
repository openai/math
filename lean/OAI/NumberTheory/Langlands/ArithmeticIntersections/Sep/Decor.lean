module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rat
public import OAI.NumberTheory.Langlands.LMS.Defs
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Decoration on local systems

State of each row = arbitrary point of `S` on that row. Arrow permission
 = stability by shear. `DecorKit` is an API assumption to be supplied from
LMS theory.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open CategoryTheory.Langlands

open scoped Ac
set_option autoImplicit false
variable {R : Ac.{0}} [Tensor R] [Rows R] (S : LMS R)

namespace Decor

def Stable {A B} (h : Row.Same A B) (x : S A) (f : Mor A.obj B.obj) (y : S B) : Prop :=
  S.act (.shear h f) (S.sum h x y) = S.sum h x y

/-- Grade-aware extension. -/
def allow {A B} (x : S A) (f : Mor A.obj B.obj) (y : S B) : Prop :=
  f = 0 ∨ ∃ h, Stable S h x f y

structure Law : Prop where
  zero {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    Stable S h x 0 y
  add {A B} {h : Row.Same A B} {x : S A} {y : S B} {f g} :
    Stable S h x f y → Stable S h x g y → Stable S h x (f + g) y
  neg {A B} {h : Row.Same A B} {x : S A} {y : S B} {f} :
    Stable S h x f y → Stable S h x (-f) y
  seq {A B D} {h : Row.Same A B} {k : Row.Same B D} {x : S A} {y : S B} {z : S D} {f g} :
    Stable S h x f y → Stable S k y g z → Stable S (h.trans k) x (f ≫ₐ g) z
  tensor {A B D E} {h : Row.Same A B} {k : Row.Same D E}
      {x : S A} {y : S B} {z : S D} {w : S E} {f g} :
    Stable S h x f y → Stable S k z g w →
      Stable S (h.mul k) (S.mul x z) (f ⊗ₐ g) (S.mul y w)
  inl {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    Stable S h.left x bip.inl (S.sum h x y)
  inr {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    Stable S h.right y bip.inr (S.sum h x y)
  fst {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    Stable S h.left.symm (S.sum h x y) bip.fst x
  snd {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    Stable S h.right.symm (S.sum h x y) bip.snd y
  iso {A B} (e : Row.Iso A B) (x : S A) (y : S B) :
    Stable S e.same x e.hom y ↔ S.act e x ≤ y

end Decor

/-- Stable calculus API assumption. -/
class DecorKit : Prop where
  law : ∀ {R : Ac.{0}} [Tensor R] [Rows R] (S : LMS R), Decor.Law S

variable [DecorKit]

open Decor

namespace Decor

variable {A B : Row R}

theorem allow_iff (h : A.Same B) (x : S A) (f) (y : S B) :
    allow S x f y ↔ Stable S h x f y := by
  refine ⟨?_, fun a => .inr ⟨h,a⟩⟩
  rintro (rfl|⟨_,a⟩)
  · exact (DecorKit.law S).zero ..
  · exact a

theorem allow_iso (e : A.Iso B) (x : S A) (y : S B) :
    allow S x e.hom y ↔ S.act e x ≤ y :=
  (allow_iff S e.same ..).trans ((DecorKit.law S).iso e ..)

theorem allow_match (e : A.Iso B) {x : S A} {y : S B} :
    allow S x e.hom y ∧ allow S y e.inv x ↔ S.act e x = y := by
  change _ ∧ allow S y e.symm.hom x ↔ _
  rw [allow_iso S e, allow_iso S e.symm]
  constructor
  · rintro ⟨h,k⟩
    exact le_antisymm h (by simpa [← S.act_trans] using S.act_mono e k)
  · rintro rfl
    exact ⟨le_rfl, by simp [← S.act_trans]⟩

theorem stable_id (x : S A) : Stable S .rfl x (aid _) x :=
  ((DecorKit.law S).iso (.refl A) x x).mpr (S.act_refl x).le

end Decor

/-- Fabric of decorated rows. -/
@[instance_reducible] def decor : Fabric R where
  State A := S A
  unit := 0
  mul := S.mul
  sum := S.sum
  permit := allow S
  orthog a k := a.resolve_right (fun h => k h.choose)
  id x := .inr ⟨_, stable_id S x⟩
  negId x := .inr ⟨_, (DecorKit.law S).neg (stable_id S x)⟩
  zero _ _ := .inl rfl
  add a b := by
    rcases a with rfl | ⟨h,a⟩
    · rwa [zero_add]
    rw [allow_iff S h] at b ⊢
    exact (DecorKit.law S).add a b
  seq a b := by
    rcases a with rfl | ⟨_,a⟩
    · exact .inl (Mor.zero_seq ..)
    rcases b with rfl | ⟨_,b⟩
    · exact .inl (Mor.seq_zero ..)
    exact .inr ⟨_,(DecorKit.law S).seq a b⟩
  tensor a b := by
    rcases a with rfl | ⟨_,a⟩
    · exact .inl (zero_tMap ..)
    rcases b with rfl | ⟨_,b⟩
    · exact .inl (tMap_zero ..)
    exact .inr ⟨_,(DecorKit.law S).tensor a b⟩
  inl h x y := .inr ⟨_,(DecorKit.law S).inl h x y⟩
  inr h x y := .inr ⟨_,(DecorKit.law S).inr h x y⟩
  fst h x y := .inr ⟨_,(DecorKit.law S).fst h x y⟩
  snd h x y := .inr ⟨_,(DecorKit.law S).snd h x y⟩
  assoc {A B D} x y z := (allow_match S (.mulAssoc A B D)).mpr (S.act_mulAssoc x y z)
  braid {A B} x y := ((allow_match S (.mulComm A B)).mpr (S.act_mulComm x y)).1
  lUnit {A} x := (allow_match S (.oneMul A)).mpr (S.act_oneMul x)
  rUnit {A} x := (allow_match S (.mulOne A)).mpr (S.act_mulOne x)

namespace Decor
variable {S}

/-- Reference of a decorated row. -/
@[instance_reducible] def mark (A : Row (decor S).C) : S ((decor S).drop A) :=
  (decor S).state A

theorem mark_iso {A B : Row (decor S).C} (e : A.Iso B) :
    S.act ((decor S).dropIso e) (mark A) = mark B :=
  (allow_match S ((decor S).dropIso e)).mp
    ⟨(decor S).permit_arrow e.hom, (decor S).permit_arrow e.inv⟩

def mkIso {A B : Row (decor S).C} (e : Row.Iso ((decor S).drop A) ((decor S).drop B))
    (h : S.act e (mark A) = mark B) : A.Iso B :=
  (decor S).mkIso e ((allow_match S e).mpr h).1 ((allow_match S e).mpr h).2

theorem permit_zero {A B : Row R} (h : A.Same B) (f : Mor A.obj B.obj) :
    (decor S).permit (A := A) (B := B) (0 : S A) f (0 : S B) := by
  refine .inr ⟨h,?_⟩
  unfold Stable
  rw [S.sum_zero_zero, S.act_zero]

variable (S)

instance [QLinear R] : (decor S).Rational where
  exists_div n hn := by
    let A : Row R := 1
    obtain ⟨f,p,_⟩ := QLinear.isIso_nsmul_aid A.obj n hn
    refine ⟨f, permit_zero (.refl A) f, ?_⟩
    calc
      _ = n • (aid A.obj ≫ₐ f) := by rw [Mor.aid_seq]
      _ = (n • aid A.obj) ≫ₐ f := (map_nsmul (Mor.postHom f) n (aid A.obj)).symm
      _ = _ := p

end Decor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
