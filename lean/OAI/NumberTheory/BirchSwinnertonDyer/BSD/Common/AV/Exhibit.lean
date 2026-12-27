module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

open Function

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {n : ℕ} [NeZero n]
    {W H : Type} [AddCommGroup W] [AddCommGroup H]

/-- Division-module interface.

W has three layers; projection onto MW/n has kernel H, projecting
in turn onto V=A[n]. The kernel in H is called the tail. We ask for
a pairing which on H induces the perfect Weil pairing on V, and
detects the tail. Also a Galois action with cyclotomic multiplier;
displacements d landing in H should project to Kummer displacement
on V. -/
structure Exhibit (A : AV ℚ) (P : Biext A.toGS A.toGS) (n : ℕ) [NeZero n]
    (W H : Type) [AddCommGroup W] [AddCommGroup H] where
  i : H →+ W
  leaf : W →+ A.ShortMW n
  proj : H →+ A.Short n
  i_inj : Injective i
  leaf_surj : Surjective leaf
  exact_leaf : Exact i leaf
  proj_surj : Surjective proj
  tail_size : Nat.card proj.ker = Nat.card (A.ShortMW n)
  pair : W →+ W →+ ZMod n
  skew (w z) : pair w z = -pair z w
  middle (x y) : pair (i x) (i y) = P.eP n (proj x) (proj y)
  middle_good : LinearMap.Nondegenerate (P.eP n)
  detect {t} : proj t = 0 → (∀ w, pair (i t) w = 0) → t = 0

  act : GalAbs ℚ → W →+ W
  act_one (w) : act 1 w = w
  act_mul (a b w) : act (a*b) w = act a (act b w)
  multiplier (a w z) : pair (act a w) (act a z) = (cycMod ℚ n a : ZMod n) * pair w z
  continuous_act : IsLocallyConstant act
  d : GalAbs ℚ → W →+ H
  i_d (a w) : i (d a w) = act a w - w
  projects (a x v) :
    A.locMap n _ a rfl x = A.coinMk n _ v ↔ ∃ w, leaf w = x ∧ proj (d a w) = v
  translates (a : (A.ρₙ n).ker) (w) : proj (d a w) = A.translation n a (leaf w)

namespace Exhibit

variable (X : A.Exhibit P n W H)

lemma cyclic : CyclicOf n (ZMod n) :=
  ⟨NeZero.ne n, inferInstance, Nat.card_zmod n⟩

@[simp] lemma leaf_i (h) : X.leaf (X.i h) = 0 := (X.exact_leaf _).mpr ⟨_,rfl⟩

@[simp] lemma leaf_act (a w) : X.leaf (X.act a w) = X.leaf w := by
  rw [← sub_eq_zero,← map_sub,← X.i_d,X.leaf_i]

lemma act_surj (a) : Surjective (X.act a) :=
  fun w => ⟨X.act a⁻¹ w,by rw [← X.act_mul,mul_inv_cancel,X.act_one]⟩

omit [NeZero n] in
lemma killed (G : Type) [AddCommGroup G] [Module (ZMod n) G] : KilledBy n G := fun x => by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n),ZMod.natCast_self,zero_smul]

lemma char_exists (t : X.proj.ker) :
    ∃ l : A.ShortMW n →+ ZMod n, l.comp X.leaf = X.pair (X.i t) := by
  apply cyclic.factor (killed _)
  intro w hw
  obtain ⟨h,rfl⟩ := (X.exact_leaf _).mp hw
  rw [AddMonoidHom.mem_ker,X.middle,(show X.proj t = 0 from t.property),map_zero]
  rfl

def char : X.proj.ker →+ A.ShortMW n →+ ZMod n :=
  AddMonoidHom.mk' (fun t => (X.char_exists t).choose) (by
    intro t u
    ext x
    obtain ⟨w,rfl⟩ := X.leaf_surj x
    simp only [AddMonoidHom.add_apply]
    simp only [← AddMonoidHom.comp_apply, (X.char_exists _).choose_spec]
    simp only [AddMonoidHom.comp_apply,AddSubgroup.coe_add,map_add,AddMonoidHom.add_apply])

lemma char_leaf (t w) : X.char t (X.leaf w) = X.pair (X.i t) w :=
  DFunLike.congr_fun (X.char_exists t).choose_spec w

lemma finite_hom (G : Type) [AddCommGroup G] [Finite G] : Finite (G →+ ZMod n) :=
  Finite.of_injective _ DFunLike.coe_injective

lemma char_bijective : Bijective X.char := by
  have : Finite X.proj.ker := Nat.finite_of_card_ne_zero (by rw [X.tail_size]; exact Nat.card_pos.ne')
  have := finite_hom (n := n) (A.ShortMW n)
  rw [Nat.bijective_iff_injective_and_card,cyclic.card_hom (killed _),injective_iff_map_eq_zero]
  exact ⟨fun t h => Subtype.ext (X.detect t.property (fun w => by rw [← X.char_leaf,h]; rfl)),X.tail_size⟩

lemma perfect : Injective X.pair := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have le : X.leaf w = 0 := by
    apply (cyclic (n := n)).eq_zero (killed _)
    intro l
    obtain ⟨t,rfl⟩ := X.char_bijective.surjective l
    rw [X.char_leaf,X.skew,hw,AddMonoidHom.zero_apply,neg_zero]
  obtain ⟨h,rfl⟩ := (X.exact_leaf w).mp le
  have t : X.proj h = 0 := by
    apply X.middle_good.1
    intro v
    obtain ⟨y,rfl⟩ := X.proj_surj v
    rw [← X.middle,hw]
    rfl
  rw [X.detect t (DFunLike.congr_fun hw),map_zero]

lemma act_tail_pair (a) {t} (ht : X.proj t = 0) (w) :
    X.pair (X.act a (X.i t)) w = (cycMod ℚ n a : ZMod n) * X.pair (X.i t) w := by
  obtain ⟨w,rfl⟩ := X.act_surj a w
  rw [X.multiplier, ← X.char_leaf ⟨t,ht⟩, ← X.char_leaf ⟨t,ht⟩, X.leaf_act]

lemma act_tail {a} (ha : cycMod ℚ n a = 1) {t} (ht : X.proj t = 0) :
    X.act a (X.i t) = X.i t :=
  X.perfect (AddMonoidHom.ext fun _ => by rw [X.act_tail_pair a ht,ha,Units.val_one,one_mul])

lemma proj_zero (t) : X.proj t = 0 ↔ ∀ y, X.pair (X.i t) (X.i y) = 0 := by
  simp only [X.middle]
  rw [← X.proj_surj.forall (p := fun v => P.eP n (X.proj t) v = 0)]
  exact ⟨fun h _ => by simp [h], X.middle_good.1 _⟩

def Flat (f : GalAbs ℚ) (w : W) : Prop := X.proj (X.d f w) = 0

lemma lift (f x) :
    x ∈ A.relators n f ↔ ∃ w, X.leaf w = x ∧ X.Flat f w := by
  rw [AV.relators,LinearMap.mem_ker]
  simpa [Flat] using X.projects f x 0

lemma conj_d (a f w) :
    X.i (X.d (a*f*a⁻¹) (X.act a w)) = X.act a (X.i (X.d f w)) := by
  rw [X.i_d,X.i_d,← X.act_mul,inv_mul_cancel_right,X.act_mul,map_sub]

lemma flat_conj (a) {f w} (h : X.Flat f w) :
    X.Flat (a*f*a⁻¹) (X.act a w) := by
  rw [Flat,X.proj_zero]
  intro y
  rw [X.conj_d,X.act_tail_pair _ h,(X.proj_zero _).mp h,mul_zero]

lemma sym (f) (hf : cycMod ℚ n f = 1) {w z} (hw : X.Flat f w) :
    X.pair (X.i (X.d f w)) z = X.pair (X.i (X.d f z)) w := by
  calc
    _ = X.pair (X.i (X.d f w)) (X.act f z) := by
      rw [← X.char_leaf ⟨_,hw⟩, ← X.char_leaf ⟨_,hw⟩, X.leaf_act]
    _ = _ := by
      rw [X.i_d,X.i_d,X.skew (_ - _) w]
      simp [X.multiplier,hf]

variable (a b : (A.ρₙ n).ker)

lemma twice (ha : cycMod ℚ n a.val = 1) (w z) :
    X.pair (X.i (X.d a (X.i (X.d b w)))) z =
      P.eP n (A.translation n a (X.leaf z)) (A.translation n b (X.leaf w)) := by
  rw [X.sym _ ha (by rw [Flat,X.translates,X.leaf_i,map_zero]),
      X.middle,X.translates,X.translates]

open scoped commutatorElement

lemma comm (ha : cycMod ℚ n a.val = 1) (hb : cycMod ℚ n b.val = 1) (w z) :
    X.pair (X.i (X.d ⁅a.val,b.val⁆ w)) z =
      P.eP n (A.translation n a (X.leaf w)) (A.translation n b (X.leaf z)) +
      P.eP n (A.translation n a (X.leaf z)) (A.translation n b (X.leaf w)) := by
  obtain ⟨v,rfl⟩ := X.act_surj (b.val*a.val) w
  have eq : X.i (X.d ⁅a.val,b.val⁆ (X.act (b.val*a.val) v)) =
      X.i (X.d a (X.i (X.d b v))) - X.i (X.d b (X.i (X.d a v))) := by
    simp only [X.i_d,map_sub]
    rw [← X.act_mul, show ⁅a.val,b.val⁆ * (b.val*a.val) = a.val*b.val by group,
      X.act_mul,X.act_mul]
    abel
  have skew (x y) : P.eP n x y = - P.eP n y x := by
    obtain ⟨x,rfl⟩ := X.proj_surj x
    obtain ⟨y,rfl⟩ := X.proj_surj y
    rw [← X.middle, ← X.middle,X.skew]

  rw [eq,map_sub,AddMonoidHom.sub_apply,X.twice a b ha,X.twice b a hb,
    skew (A.translation n b _),X.leaf_act,sub_neg_eq_add,add_comm]

lemma flat_comm (ha : cycMod ℚ n a.val = 1) (hb : cycMod ℚ n b.val = 1) (w) :
    X.Flat ⁅a.val,b.val⁆ w := by
  rw [Flat,X.proj_zero]
  intro y
  simp [X.comm a b ha hb]

lemma flat_mul_d {f} (hf : cycMod ℚ n f = 1) {g w} (h : X.Flat g w) :
    X.d (f*g) w = X.d f w + X.d g w := by
  apply X.i_inj
  rw [map_add, ← X.act_tail hf h]
  simp only [X.i_d,X.act_mul,map_sub]
  abel

end Exhibit
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
