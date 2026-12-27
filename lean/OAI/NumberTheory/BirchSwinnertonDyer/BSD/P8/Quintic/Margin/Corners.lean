module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Fibers in the tenfold and in the arms
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open BSDSpec.Abelian

variable {H : IntermediateField ℚ ℂ} [NumberField H]
  {κ : Gal(H/ℚ) ≃* Multiplicative Five} {F F' : Points ℚ}
  {b : Hub F κ} {b' : Hub F' κ}
  (D : Diagram b b')

local notation "o" => algebraMap ℚ Ω
local notation "A" => b.A
local notation "B" => b'.A
local notation "X" => F.resB H
local notation "X'" => F'.resB H
local notation "V" => r X'

section Arms

variable {R : Type} [CommRing R] (s : ℚ →+* R)

lemma through_X (p : F.rational) (x) :
    Fiber D p 0 s x ↔ ∃ y, b.tr.app s y = embed F s p ∧ D.center.k.app s y = x := by
  simp only [Fiber, map_zero]
  have top y : D.t.app s (D.center.k.app s y) = D.right.k.app s (b.tr.app s y) :=
    congr($(D.across_t.top.symm).app s y)
  have e := (D.center.kernel _ s).2
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨y,rfl⟩ := (e _).mp h
    exact ⟨y, (D.right.kernel _ s).1 ((top y).symm.trans a), rfl⟩
  · rintro ⟨y,a,rfl⟩
    exact ⟨by rw [top,a], (e _).mpr ⟨_,rfl⟩⟩

lemma through_B (z : (B).rational) (x) :
    Fiber D 0 z s x ↔ ∃ y, D.left.t.app s y = embed B s z ∧ D.i.app s y = x := by
  simp only [Fiber, map_zero]
  have bt y : D.center.t.app s (D.i.app s y) = b'.i.app s (D.left.t.app s y) :=
    congr($(D.across_i.bottom).app s y)
  have e := (D.kernel _ s).2
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨y,rfl⟩ := (e _).mp h
    exact ⟨y, Subtype.ext ((bt y).symm.trans a), rfl⟩
  · rintro ⟨y,a,rfl⟩
    exact ⟨(e _).mpr ⟨_,rfl⟩, by rw [bt,a]⟩

lemma corner_inj : Function.Injective (D.corner.app s) :=
  (D.center.kernel _ s).1.comp Subtype.val_injective

lemma corner (x) : Fiber D 0 0 s x ↔ ∃ a, D.corner.app s a = x := by
  rw [through_X,map_zero]
  exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨⟨y,h⟩,rfl⟩,
    by rintro ⟨a,rfl⟩; exact ⟨_,a.property,rfl⟩⟩

lemma plus {s : ℚ →+* R} {p p' z z' x x'}
    (h : Fiber D p z s x) (h' : Fiber D p' z' s x') :
    Fiber D (p+p') (z+z') s (x+x') := by simp [Fiber,h.1,h.2,h'.1,h'.2]

end Arms

variable {K J : Type} [Field K] [Field J] {p : F.rational} {pay : b'.A.rational}

lemma label {Y Z : Points ℚ} (f : Y ⟶ Z) (s : ℚ →+* K) (x) :
    f.app s (embed Y s x) = embed Z s (f.app _ x) := f.naturality s rfl x

lemma transport {Y : Points ℚ} (h : Y.IsAV)
    {s : ℚ →+* K} {t : ℚ →+* J} (i : K →+* J) (a : i.comp s = t) (x u) :
    Y.map i a x = embed Y t u ↔ x = embed Y s u := by
  subst t
  have : Y.map i rfl (embed Y s u) = embed Y (i.comp s) u := h.av.map_map s rfl i rfl u
  rw [← this]
  exact (h.av.map_injective _ _).eq_iff

structure Proper : Prop where
  rows : (r F').IsAV
  cols : (X').IsAV
  center : (V).IsAV

lemma proper (P : F'.IsAV) : Proper (H := H) (F' := F') :=
  let x := (weilRestriction ℚ H).res _ ((weilRestriction ℚ H).bc _ P)
  ⟨(weilRestriction ℚ L).res _ ((weilRestriction ℚ L).bc _ P),
   x, (weilRestriction ℚ L).res _ ((weilRestriction ℚ L).bc _ x)⟩

variable (P : F'.IsAV)

include P in
lemma reflect {s : ℚ →+* K} {t : ℚ →+* J} (i : K →+* J) (a : i.comp s = t) (x) :
    Fiber D p pay t ((V).map i a x) ↔ Fiber D p pay s x := by
  simp_rw [Fiber,label,Points.Hom.naturality]
  let pr := proper (H := H) P
  rw [transport pr.rows,transport pr.cols]

section Field
variable [CharZero K]
local notation "k" => algebraMap ℚ K
local notation "up" => algebraMap K (AlgebraicClosure K)
local notation "top" => RingHom.comp up k

include P in
lemma descent :
    (∃ x, Fiber D p pay k x) ↔ ∃ x, Fiber D p pay top x ∧
      ∀ σ, ((V).over K).act σ x = x := by
  let G := (proper (H := H) P).center.av.bc k
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(reflect D P up rfl x).mpr h,fun σ => G.smul_extend σ x⟩
  · rintro ⟨x,h,hx⟩
    obtain ⟨y,rfl⟩ := G.gal_descend x hx
    exact ⟨y,(reflect D P up rfl y).mp h⟩

include P in
lemma test {g : Galois K → (A).pt top} {x}
    (hx : Fiber D p pay top x)
    (act : ∀ σ, D.corner.app top (g σ) = ((V).over K).act σ x - x) :
    (∃ y, ∀ σ, g σ = ((A).over K).act σ y - y) ↔ ∃ v, Fiber D p pay k v := by
  have natural σ y :
      D.corner.app top (((A).over K).act σ y) = ((V).over K).act σ (D.corner.app top y) :=
    D.corner.naturality _ _ y
  rw [descent D P]
  constructor
  · rintro ⟨y,hy⟩
    have c := (corner D top _).mpr ⟨y,rfl⟩
    refine ⟨x - D.corner.app top y, by simp [Fiber,hx.1,hx.2,c.1,c.2], fun σ => ?_⟩
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← act, hy, map_sub, natural]
  · rintro ⟨v,hv,h⟩
    obtain ⟨y,hy⟩ := (corner D top (x-v)).mp (by simp [Fiber,hx.1,hx.2,hv.1,hv.2])
    refine ⟨y, fun σ => corner_inj D top ?_⟩
    rw [act,map_sub,natural,hy,map_sub,h,sub_sub_sub_cancel_right]

def Origin (p : F.rational) (pay : (B).rational) (c : Galois ℚ → (A).geom) : Prop :=
  ∃ x, Fiber D p pay o x ∧ ∀ g, D.corner.app o (c g) = (V).act g x - x

include P

lemma solve {c} (O : Origin D p pay c) :
    Split A c K ↔ ∃ x, Fiber D p pay k x := by
  obtain ⟨x,hx,act⟩ := O
  have iff (i : Ω →+* AlgebraicClosure K) (e : i.comp o = top) :
      (∃ y, ∀ (σ : Galois ℚ) (τ : Galois K), (∀ a, i (σ a) = τ (i a)) →
        (A).map i e (c σ) = ((A).over K).act τ y - y) ↔ ∃ v, Fiber D p pay k v := by
    let j : Ω →ₐ[ℚ] AlgebraicClosure K := i.toRatAlgHom
    let r := GalAbs.restrict j
    have hr τ a : i (r τ a) = τ (i a) := GalAbs.restrict_apply j τ a
    rw [← test D P (g := fun τ => (A).map i e (c (r τ))) ((reflect D P i e _).mpr hx)]
    · refine exists_congr fun y => ⟨fun h τ => h _ τ (hr τ), fun h σ τ g => ?_⟩
      have : σ = r τ := AlgEquiv.ext fun a => i.injective ((g a).trans (hr τ a).symm)
      rw [this]; exact h τ
    · intro τ
      rw [D.corner.naturality,act,map_sub]
      congr 1
      let G := (proper (H := H) P).center.av.toGS
      change G.map i e (G.map (r τ).toAlgHom.toRingHom (Subsingleton.elim ..) x) =
        G.map τ.toAlgHom.toRingHom (Subsingleton.elim ..) (G.map i e x)
      rw [G.map_map,G.map_map]
      exact G.map_congr (RingHom.ext (hr τ)) _
  let i : Ω →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  exact ⟨fun h => (iff i.toRingHom (Subsingleton.elim ..)).mp (h _ _),
    fun h j e => (iff j e).mpr h⟩

end Field

lemma via_X {c x} (h : b.tr.app o x = embed F o p)
    (a : ∀ g, b.i.app o (c g) = (X).act g x - x) : Origin D p 0 c := by
  let v := D.center.k
  refine ⟨_,(through_X D o p _).mpr ⟨x,h,rfl⟩, fun g => ?_⟩
  have : v.app o ((X).act g x) = (V).act g (v.app o x) := v.naturality _ _ x
  change v.app o (b.i.app o (c g)) = _
  rw [a,map_sub,this]

lemma via_B {c x} (h : D.left.t.app o x = embed B o pay)
    (a : ∀ g, D.left.k.app o (c g) = (r B).act g x - x) : Origin D 0 pay c := by
  refine ⟨_,(through_B D o pay _).mpr ⟨x,h,rfl⟩, fun g => ?_⟩
  have : D.i.app o ((r B).act g x) = (V).act g (D.i.app o x) := D.i.naturality _ _ x
  have he : D.corner.app o (c g) = D.i.app o (D.left.k.app o (c g)) :=
    congr($(D.across_i.top).app o (c g))
  rw [he,a,map_sub,this]

lemma both {c d} (a : Origin D p 0 c) (b : Origin D 0 pay d) : Origin D p pay (c+d) := by
  obtain ⟨x,hx,t⟩ := a
  obtain ⟨y,hy,u⟩ := b
  refine ⟨x+y,by simpa using plus D hx hy,fun g => ?_⟩
  rw [Pi.add_apply,map_add,t,u,map_add]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
