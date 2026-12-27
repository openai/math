module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.ZMod

/-!
Additive invariants in modular representation theory; behavior
on reductions of integral representations.

Convenience type `GAb` for the auxiliary G-modules, which may be infinite
(such as multiplicative groups). We don't ask for topology or any module
structure (thus there are no diamonds over ℤ internally), and do not use
the abelian category structure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
open Function

structure GAb (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  act : G → V →+ V
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)

namespace GAb

variable {G : Type} [Group G]

instance : CoeSort (GAb G) Type := ⟨V⟩
attribute [instance] add

structure Map (X Y : GAb G) where
  hom : X →+ Y
  comm' : ∀ g x, hom (X.act g x) = Y.act g (hom x)

scoped infixr:25 " →ₐ₊ " => Map

variable {X Y Z : GAb G}

instance : FunLike (X →ₐ₊ Y) X Y where
  coe f := f.hom
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr; exact DFunLike.coe_injective h

instance : AddMonoidHomClass (X →ₐ₊ Y) X Y where
  map_zero f := map_zero f.hom
  map_add f := map_add f.hom

lemma Map.comm (f : X →ₐ₊ Y) (g : G) (x : X) : f (X.act g x) = Y.act g (f x) := f.comm' g x

lemma Map.hom_apply (f : X →ₐ₊ Y) (x : X) : f.hom x = f x := rfl

def idMap (X : GAb G) : X →ₐ₊ X := ⟨AddMonoidHom.id _,fun _ _ ↦ rfl⟩

instance : Zero (X →ₐ₊ Y) := ⟨⟨0,fun g _ ↦ (map_zero (Y.act g)).symm⟩⟩

def Map.comp (g : Y →ₐ₊ Z) (f : X →ₐ₊ Y) : X →ₐ₊ Z :=
  ⟨g.hom.comp f.hom, by simp [Map.comm']⟩

abbrev trivial (G : Type) [Group G] (A : Type) [AddCommGroup A] : GAb G :=
  ⟨A, fun _ ↦ .id _, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

abbrev prod (X Y : GAb G) : GAb G :=
  ⟨X × Y, fun g ↦ (X.act g).prodMap (Y.act g),
    fun _ ↦ Prod.ext (one_act ..) (one_act ..),
    fun _ _ _ ↦ Prod.ext (mul_act ..) (mul_act ..)⟩

def mulMap (X : GAb G) (n : ℕ) : X →ₐ₊ X :=
  ⟨n • AddMonoidHom.id _, fun g x ↦ (map_nsmul (X.act g) n x).symm⟩

variable (f : X →ₐ₊ Y)

abbrev Map.ker : GAb G where
  V := f.hom.ker
  act g := ((X.act g).comp f.hom.ker.subtype).codRestrict _ (fun x ↦
    show f.hom (X.act g x) = 0 by rw [comm',show f.hom x = 0 from x.prop,map_zero])
  one_act _ := Subtype.ext (GAb.one_act ..)
  mul_act _ _ _ := Subtype.ext (GAb.mul_act ..)

abbrev Map.image : GAb G where
  V := f.hom.range
  act g := ((Y.act g).comp f.hom.range.subtype).codRestrict _ (by
    rintro ⟨_,x,rfl⟩; exact ⟨X.act g x,f.comm g x⟩)
  one_act _ := Subtype.ext (GAb.one_act ..)
  mul_act _ _ _ := Subtype.ext (GAb.mul_act ..)

abbrev Map.coker : GAb G where
  V := Y ⧸ f.hom.range
  act g := QuotientAddGroup.map _ _ (Y.act g) (by
    rintro _ ⟨x,rfl⟩; exact ⟨_,f.comm g x⟩)
  one_act x := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg QuotientAddGroup.mk (Y.one_act y)
  mul_act g h x := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg QuotientAddGroup.mk (Y.mul_act g h y)

def Map.inKer : f.ker →ₐ₊ X := ⟨f.hom.ker.subtype,fun _ _ ↦ rfl⟩

def Map.inImage : f.image →ₐ₊ Y := ⟨f.hom.range.subtype,fun _ _ ↦ rfl⟩

def Map.toImage : X →ₐ₊ f.image :=
  ⟨f.hom.rangeRestrict,fun g x ↦ Subtype.ext (f.comm g x)⟩

lemma Map.toImage_surjective : Surjective f.toImage := f.hom.rangeRestrict_surjective

def Map.proj : Y →ₐ₊ f.coker := ⟨QuotientAddGroup.mk' _,fun _ _ ↦ rfl⟩

lemma Map.proj_surjective : Surjective f.proj := QuotientAddGroup.mk_surjective

lemma Map.exact_proj : Exact f f.proj := fun y ↦ QuotientAddGroup.eq_zero_iff y

variable {f} {p : ℕ}

structure Good (p : ℕ) (X : GAb G) : Prop where
  finite : Finite X
  killed : KilledBy p X

lemma Good.of_inj (h : Good p Y) (f : X →ₐ₊ Y) (hf : Injective f) : Good p X :=
  have := h.finite
  ⟨Finite.of_injective _ hf,fun x ↦ hf (by rw [map_nsmul,h.killed,map_zero])⟩

lemma Good.of_surj (h : Good p X) (f : X →ₐ₊ Y) (hf : Surjective f) : Good p Y := by
  have := h.finite
  refine ⟨Finite.of_surjective _ hf,fun y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := hf y
  rw [← map_nsmul,h.killed,map_zero]

lemma Good.of_subsingleton [Subsingleton X] : Good p X :=
  ⟨inferInstance,fun _ ↦ Subsingleton.elim ..⟩

lemma Good.prod (hx : Good p X) (hy : Good p Y) : Good p (X.prod Y) :=
  have := hx.finite
  have := hy.finite
  ⟨inferInstance, fun x ↦ Prod.ext (hx.killed x.1) (hy.killed x.2)⟩

variable {A : Type} [AddCommGroup A]

/-- Additive invariant on finite modules annihilated by p (values elsewhere immaterial). -/
structure IsAdditive (p : ℕ) (D : GAb G → A) : Prop where
  ses : ∀ {X Y Z : GAb G} (f : X →ₐ₊ Y) (g : Y →ₐ₊ Z),
    Injective f → Exact f g → Surjective g →
    Good p X → Good p Y → Good p Z → D Y = D X + D Z

namespace IsAdditive

variable {D : GAb G → A} (h : IsAdditive p D)
include h

lemma zero (X : GAb G) [Subsingleton X] : D X = 0 := by
  have hx : Good p X := .of_subsingleton
  have e : D X = D X + D X :=
    h.ses (idMap _) (idMap _) injective_id
      (fun x ↦ iff_of_true (Subsingleton.elim ..) ⟨x,rfl⟩)
      surjective_id hx hx hx
  simpa using e.symm

lemma congr (f : X →ₐ₊ Y) (hf : Bijective f) (hx : Good p X) : D X = D Y := by
  rw [h.ses f (0 : Y →ₐ₊ trivial G Unit) hf.injective
    (fun y ↦ iff_of_true rfl (hf.surjective y)) (fun _ ↦ ⟨0,rfl⟩)
    hx (hx.of_surj f hf.surjective) .of_subsingleton,h.zero (trivial G Unit),add_zero]

lemma congr' (f : X →ₐ₊ Y) (hf : Bijective f) (hy : Good p Y) : D X = D Y :=
  h.congr f hf (hy.of_inj f hf.injective)

lemma prod (hx : Good p X) (hy : Good p Y) : D (X.prod Y) = D X + D Y := by
  let i : X →ₐ₊ X.prod Y := ⟨AddMonoidHom.inl _ _, fun g _ ↦ Prod.ext rfl (map_zero (Y.act g)).symm⟩
  let j : X.prod Y →ₐ₊ Y := ⟨AddMonoidHom.snd _ _,fun _ _ ↦ rfl⟩
  exact h.ses i j (fun _ _ ↦ congrArg Prod.fst)
    (fun x ↦ ⟨fun h ↦ ⟨x.1,Prod.ext rfl h.symm⟩,by rintro ⟨_,rfl⟩; rfl⟩)
    Prod.snd_surjective hx (hx.prod hy) hy

lemma of_exact (f : X →ₐ₊ Y) (g : Y →ₐ₊ Z) (he : Exact f g) (hy : Good p Y) :
    D Y = D f.image + D g.image := by
  refine h.ses f.inImage g.toImage Subtype.val_injective ?_ g.toImage_surjective
    (hy.of_inj f.inImage Subtype.val_injective) hy (hy.of_surj _ g.toImage_surjective)
  intro y
  rw [← (show Injective g.inImage from Subtype.val_injective).eq_iff,map_zero]
  change g y = 0 ↔ _
  rw [he]
  exact ⟨fun h ↦ ⟨⟨y,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.prop⟩

lemma of_inj (f : X →ₐ₊ Y) (hf : Injective f) (hx : Good p X) : D X = D f.image :=
  h.congr f.toImage ⟨fun _ _ he ↦ hf (congrArg Subtype.val he),f.toImage_surjective⟩ hx

lemma of_surj (f : X →ₐ₊ Y) (hf : Surjective f) (hy : Good p Y) : D f.image = D Y :=
  h.congr' f.inImage ⟨Subtype.val_injective,fun y ↦ ⟨⟨y,hf y⟩,rfl⟩⟩ hy

end IsAdditive

abbrev tors (X : GAb G) (p : ℕ) := (X.mulMap p).ker
abbrev red (X : GAb G) (p : ℕ) := (X.mulMap p).coker
abbrev torsSub (X : GAb G) (p : ℕ) : X.tors p →ₐ₊ X := (X.mulMap p).inKer
abbrev π (X : GAb G) (p : ℕ) : X →ₐ₊ X.red p := (X.mulMap p).proj

lemma tors_killed (X : GAb G) (p) : KilledBy p (X.tors p) := fun x ↦ Subtype.ext x.prop

lemma π_surj (X : GAb G) (p) : Surjective (X.π p) := Map.proj_surjective _

lemma π_eq_zero (p) (x : X) : X.π p x = 0 ↔ ∃ y : X, p • y = x :=
  (X.mulMap p).exact_proj x

lemma red_killed (X : GAb G) (p) : KilledBy p (X.red p) := by
  intro x
  obtain ⟨x,rfl⟩ := X.π_surj _ x
  rw [← map_nsmul, π_eq_zero]
  exact ⟨_,rfl⟩

def Map.tors (f : X →ₐ₊ Y) (p : ℕ) : X.tors p →ₐ₊ Y.tors p where
  hom := (f.hom.comp (X.torsSub p).hom).codRestrict _ (fun x ↦
    show p • f x = 0 by rw [← map_nsmul, show p • (x:X) = 0 from x.prop, map_zero])
  comm' _ _ := Subtype.ext (f.comm ..)

def Map.liftRed (f : X →ₐ₊ Y) (h : KilledBy p Y) : X.red p →ₐ₊ Y where
  hom := QuotientAddGroup.lift _ f.hom (by
    rintro _ ⟨x,rfl⟩
    show f (p • x) = 0
    rw [map_nsmul,h])
  comm' g x := by
    obtain ⟨x,rfl⟩ := X.π_surj _ x
    exact f.comm g x

lemma Map.liftRed_π (f : X →ₐ₊ Y) (h : KilledBy p Y) (x : X) :
    f.liftRed h (X.π p x) = f x := rfl

def Map.red (f : X →ₐ₊ Y) (p : ℕ) : X.red p →ₐ₊ Y.red p :=
  ((Y.π p).comp f).liftRed (red_killed Y p)

lemma Map.red_π (f : X →ₐ₊ Y) (p) (x : X) :
    f.red p (X.π p x) = Y.π p (f x) := rfl

section Snake

variable (f : X →ₐ₊ Y) (g : Y →ₐ₊ Z)

private lemma exists_delta (hf : Injective f) (he : Exact f g) (hg : Surjective g) (p : ℕ) :
    ∃ δ : Z.tors p →ₐ₊ X.red p,
      ∀ z y x, g y = z.val → f x = p • y → δ z = X.π p x := by
  have aux (z : Z.tors p) : ∃ y x, g y = z.val ∧ f x = p • y := by
    obtain ⟨y,hy⟩ := hg z
    obtain ⟨x,hx⟩ := (he (p • y)).mp (by rw [map_nsmul,hy]; exact z.prop)
    exact ⟨_,_,hy,hx⟩
  choose y x hy hx using aux
  let d (z : Z.tors p) := X.π p (x z)
  have hd (z : Z.tors p) (b a) (hb : g b = z.val) (ha : f a = p • b) : d z = X.π p a := by
    obtain ⟨c,hc⟩ := (he (y z - b)).mp (by rw [map_sub, hy,hb,sub_self])
    unfold d
    rw [← sub_eq_zero, ← map_sub,π_eq_zero]
    exact ⟨c,hf (by rw [map_nsmul,hc,map_sub,hx,ha,smul_sub])⟩
  let D : Z.tors p →ₐ₊ X.red p := {
    hom := {
      toFun := d
      map_zero' := (hd 0 0 0 (map_zero g) (by simp)).trans (map_zero _)
      map_add' z z' := (hd _ (y z + y z') (x z + x z') (by rw [map_add,hy,hy]; rfl)
        (by rw [map_add,hx,hx,smul_add])).trans (map_add _ _ _)
    }
    comm' σ z := (hd _ (Y.act σ (y z)) (X.act σ (x z)) (by rw [g.comm,hy]; rfl)
      (by rw [f.comm,hx,map_nsmul])).trans ((X.π p).comm _ _)
  }
  exact ⟨D,hd⟩

lemma reduction_snake (hf : Injective f) (he : Exact f g) (hg : Surjective g) (p : ℕ) :
    ∃ δ : Z.tors p →ₐ₊ X.red p,
      Injective (f.tors p) ∧ Exact (f.tors p) (g.tors p) ∧ Exact (g.tors p) δ ∧
      Exact δ (f.red p) ∧ Exact (f.red p) (g.red p) ∧ Surjective (g.red p) := by
  obtain ⟨δ,hd⟩ := exists_delta f g hf he hg p
  have rep (z : Z.tors p) : ∃ y x, g y = z.val ∧ f x = p • y := by
    obtain ⟨y,hy⟩ := hg z
    obtain ⟨x,hx⟩ := (he (p • y)).mp (by rw [map_nsmul,hy]; exact z.prop)
    exact ⟨_,_,hy,hx⟩
  have gf (x) : g (f x) = 0 := (he _).mpr ⟨x,rfl⟩
  refine ⟨δ, fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
    fun y ↦ ⟨?_,?_⟩, fun z ↦ ⟨?_,?_⟩, fun x ↦ ⟨?_,?_⟩, fun y ↦ ⟨?_,?_⟩, ?_⟩
  · intro hy
    obtain ⟨x,hx⟩ := (he y).mp (congrArg Subtype.val hy)
    have ht : p • x = 0 := hf (by rw [map_nsmul,hx,map_zero]; exact y.prop)
    exact ⟨⟨x,ht⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩; exact Subtype.ext (gf x)
  · obtain ⟨y,x,hy,hx⟩ := rep z
    rw [hd z y x hy hx,π_eq_zero]
    rintro ⟨a,rfl⟩
    have ht : p • (y - f a) = 0 := by rw [smul_sub,← map_nsmul,hx,sub_self]
    exact ⟨⟨_,ht⟩,Subtype.ext (show g (y - f a) = _ by rw [map_sub,hy,gf,sub_zero])⟩
  · rintro ⟨y,rfl⟩; exact (hd _ y 0 rfl ((map_zero f).trans y.prop.symm)).trans (map_zero _)
  · obtain ⟨x,rfl⟩ := X.π_surj _ x
    rw [Map.red_π,π_eq_zero]
    rintro ⟨y,hy⟩
    have ht : p • g y = 0 := by rw [← map_nsmul,hy,gf]
    exact ⟨⟨_,ht⟩,hd _ y x rfl hy.symm⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,x,hy,hx⟩ := rep z
    rw [hd z y x hy hx, Map.red_π,π_eq_zero]
    exact ⟨_,hx.symm⟩
  · obtain ⟨y,rfl⟩ := Y.π_surj _ y
    rw [Map.red_π,π_eq_zero]
    rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := hg z
    obtain ⟨a,ha⟩ := (he (y - p • b)).mp (by rw [map_sub,map_nsmul,hz,sub_self])
    exact ⟨X.π p a, by rw [Map.red_π,ha,map_sub,map_nsmul,Y.red_killed,sub_zero]⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := X.π_surj _ x
    rw [Map.red_π,Map.red_π,gf,map_zero]
  · intro z
    obtain ⟨z,rfl⟩ := Z.π_surj _ z
    obtain ⟨y,rfl⟩ := hg z
    exact ⟨Y.π p y,g.red_π p y⟩

end Snake

structure RedFinite (p : ℕ) (X : GAb G) : Prop where
  torsFinite : Finite (X.tors p)
  redFinite : Finite (X.red p)

lemma RedFinite.goodTors (h : RedFinite p X) : Good p (X.tors p) := ⟨h.torsFinite,X.tors_killed p⟩
lemma RedFinite.goodRed (h : RedFinite p X) : Good p (X.red p) := ⟨h.redFinite,X.red_killed p⟩

lemma RedFinite.of_finite [Finite X] : RedFinite p X := ⟨inferInstance,inferInstance⟩

def reduced (p : ℕ) (D : GAb G → A) (X : GAb G) := D (X.red p) - D (X.tors p)

namespace IsAdditive

variable {D : GAb G → A} (h : IsAdditive p D)
include h

lemma reduced_ses (f : X →ₐ₊ Y) (g : Y →ₐ₊ Z)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g)
    (hx : RedFinite p X) (hy : RedFinite p Y) (hz : RedFinite p Z) :
    reduced p D Y = reduced p D X + reduced p D Z := by
  obtain ⟨d,i,a,b,c,e,s⟩ := reduction_snake f g hf he hg p
  unfold reduced
  rw [h.of_exact _ _ a hy.goodTors, h.of_exact _ _ b hz.goodTors,
    h.of_exact _ _ c hx.goodRed,h.of_exact _ _ e hy.goodRed,
    h.of_inj _ i hx.goodTors,h.of_surj _ s hz.goodRed]
  abel

lemma reduced_good (hx : Good p X) : reduced p D X = 0 := by
  have ht : Bijective (X.torsSub p) := ⟨Subtype.val_injective,fun x ↦ ⟨⟨x,hx.killed x⟩,rfl⟩⟩
  have hr : Bijective (X.π p) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,X.π_surj p⟩
    intro x e
    obtain ⟨y,rfl⟩ := (π_eq_zero p x).mp e
    exact hx.killed y
  rw [reduced,h.congr' _ ht hx, ← h.congr _ hr hx,sub_self]

lemma reduced_finite (X : GAb G) [Finite X] : reduced p D X = 0 := by
  induction n : Nat.card X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    subst n
    let f := X.mulMap p
    rcases (Nat.card_le_card_of_surjective f.toImage f.toImage_surjective).lt_or_eq with lt|eq
    · have ht : RedFinite p X := .of_finite
      have he : Exact (X.torsSub p) f.toImage := fun x ↦
        ⟨fun hx ↦ ⟨⟨x,congrArg Subtype.val hx⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact Subtype.ext x.prop⟩
      rw [h.reduced_ses _ _ Subtype.val_injective he f.toImage_surjective .of_finite ht .of_finite,
        h.reduced_good ht.goodTors,ih _ lt _ rfl,zero_add]
    · have hs : Surjective f := AddMonoidHom.range_eq_top.mp (AddSubgroup.eq_top_of_card_eq _ eq)
      have hi := Finite.injective_iff_surjective.mpr hs
      have : Subsingleton (X.tors p) := ⟨fun x y ↦ Subtype.ext (hi (x.prop.trans y.prop.symm))⟩
      have hr (x : X.red p) : x = 0 := by
        obtain ⟨x,rfl⟩ := X.π_surj _ x
        exact (π_eq_zero p x).mpr (hs x)
      have : Subsingleton (X.red p) := ⟨fun x y ↦ (hr x).trans (hr y).symm⟩
      rw [reduced,h.zero,h.zero,sub_self]

lemma reduced_commensurable (f : X →ₐ₊ Y) (hf : Injective f)
    (hfin : Finite f.coker)
    (hx : RedFinite p X) (hy : RedFinite p Y) :
    reduced p D X = reduced p D Y := by
  rw [h.reduced_ses _ _ hf f.exact_proj f.proj_surjective hx hy .of_finite,
    h.reduced_finite f.coker,add_zero]

end IsAdditive

/-- A concrete model of reduction and torsion. -/
structure RedModel (p : ℕ) (X T R : GAb G) : Prop where
  tors : ∃ i : T →ₐ₊ X, Injective i ∧ Exact i (X.mulMap p)
  red : ∃ q : X →ₐ₊ R, Surjective q ∧ Exact (X.mulMap p) q
  torsFinite : Finite T
  redFinite : Finite R

namespace RedModel

variable {T R : GAb G}

lemma tors_iso (m : RedModel p X T R) : ∃ i : T →ₐ₊ X.tors p, Bijective i := by
  obtain ⟨i,hi,he⟩ := m.tors
  let j : T →ₐ₊ X.tors p :=
    ⟨i.hom.codRestrict _ (fun x ↦ (he _).mpr ⟨x,rfl⟩),fun _ _ ↦ Subtype.ext (i.comm ..)⟩
  refine ⟨j,fun _ _ h ↦ hi (congrArg Subtype.val h),fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := (he x).mp x.prop
  exact ⟨y,Subtype.ext hy⟩

lemma red_iso (m : RedModel p X T R) : ∃ q : X.red p →ₐ₊ R, Bijective q := by
  obtain ⟨q,hq,he⟩ := m.red
  have hr : KilledBy p R := by
    intro x
    obtain ⟨x,rfl⟩ := hq x
    rw [← map_nsmul]
    exact (he _).mpr ⟨x,rfl⟩
  refine ⟨q.liftRed hr,(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := X.π_surj _ x
    rw [Map.liftRed_π,he x]
    exact (π_eq_zero p x).mpr
  · intro x
    obtain ⟨x,rfl⟩ := hq x
    exact ⟨X.π p x,rfl⟩

lemma finite (m : RedModel p X T R) : RedFinite p X := by
  obtain ⟨i,hi⟩ := m.tors_iso
  obtain ⟨q,hq⟩ := m.red_iso
  have := m.torsFinite
  have := m.redFinite
  exact ⟨Finite.of_surjective _ hi.surjective,Finite.of_injective _ hq.injective⟩

lemma goodTors (m : RedModel p X T R) : Good p T := by
  obtain ⟨i,hi⟩ := m.tors_iso
  exact m.finite.goodTors.of_inj i hi.injective

lemma goodRed (m : RedModel p X T R) : Good p R := by
  obtain ⟨q,hq⟩ := m.red_iso
  exact m.finite.goodRed.of_surj q hq.surjective

lemma reduced_eq (m : RedModel p X T R) {D : GAb G → A} (h : IsAdditive p D) :
    reduced p D X = D R - D T := by
  obtain ⟨i,hi⟩ := m.tors_iso
  obtain ⟨q,hq⟩ := m.red_iso
  rw [reduced, h.congr i hi m.goodTors, h.congr' q hq m.goodRed]

end RedModel

def Map.prod {W : GAb G} (f : X →ₐ₊ Z) (g : Y →ₐ₊ W) : X.prod Y →ₐ₊ Z.prod W :=
  ⟨f.hom.prodMap g.hom,fun _ _ ↦ Prod.ext (f.comm ..) (g.comm ..)⟩

private lemma prod_exact {X' Y' Z' : GAb G}
    {f : X →ₐ₊ Y} {g : Y →ₐ₊ Z} {f' : X' →ₐ₊ Y'} {g' : Y' →ₐ₊ Z'}
    (h : Exact f g) (h' : Exact f' g') :
    Exact (f.prod f') (g.prod g') := by
  intro y
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (h y.1).mp (congrArg Prod.fst e)
    obtain ⟨x',hx'⟩ := (h' y.2).mp (congrArg Prod.snd e)
    exact ⟨(x,x'),Prod.ext hx hx'⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext ((h _).mpr ⟨x.1,rfl⟩) ((h' _).mpr ⟨x.2,rfl⟩)

lemma RedModel.prod {T R T' R' : GAb G} (m : RedModel p X T R) (m' : RedModel p Y T' R') :
    RedModel p (X.prod Y) (T.prod T') (R.prod R') := by
  obtain ⟨⟨i,hi,he⟩,⟨q,hq,hf⟩,_,_⟩ := m
  obtain ⟨⟨i',hi',he'⟩,⟨q',hq',hf'⟩,_,_⟩ := m'
  exact ⟨⟨i.prod i',hi.prodMap hi', prod_exact he he'⟩,
    ⟨q.prod q',hq.prodMap hq',prod_exact hf hf'⟩,inferInstance,inferInstance⟩

lemma redModel_torsFree {R : GAb G} (ht : ∀ x : X, p • x = 0 → x = 0)
    [Finite R] (q : X →ₐ₊ R) (hq : Surjective q)
    (he : ∀ x, q x = 0 ↔ ∃ y : X, p • y = x) :
    RedModel p X (trivial G Unit) R := by
  refine ⟨⟨0,injective_of_subsingleton _, fun x ↦ ⟨fun h ↦ ⟨(),(ht x h).symm⟩,?_⟩⟩,
    ⟨q,hq,he⟩,inferInstance,inferInstance⟩
  rintro ⟨_,rfl⟩; exact map_zero _

end GAb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
