module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Table

/-!
# Bicharacters

Pairings of commutative group schemes into the multiplicative group.

Study a perfectness condition in terms of bases for global functions; in
particular a pairing from G and a group H representing characters of G can be
constructed to satisfy this condition, for G finite free.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module CategoryTheory

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

structure Bichar (G H : GS R) where
  app : ∀ {S} [CommRing S] (a : R →+* S), G.pt a →+ H.pt a →+ (Gm R).pt a
  naturality : ∀ {S T} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    (i : S →+* T) (w : i.comp a = b) (x y),
    app b (G.map i w x) (H.map i w y) = (Gm R).map i w (app a x y)

namespace Bichar

variable {G H : GS R}

def flip (P : Bichar G H) : Bichar H G where
  app a := (P.app a).flip
  naturality i w x y := P.naturality i w y x

def bc (P : Bichar G H) (a : R →+* S) : Bichar (G.bc a) (H.bc a) where
  app b := P.app (b.comp a)
  naturality i w x y := P.naturality i (right_whisker a w) x y

def char (P : Bichar G H) (a : R →+* S) :
    G.pt a →+ (H.bc a ⟶ (Gm R).bc a) where
  toFun x :=
    { app := fun b => P.app _ (G.map b rfl x)
      naturality := by
        intro T U _ _ b c i w y
        subst c
        have h : G.map (i.comp b) (g := (i.comp b).comp a) rfl x =
            G.map i rfl (G.map b (g := b.comp a) rfl x) := (G.map_map ..).symm
        rw [h]
        exact P.naturality i rfl _ y }
  map_zero' := by
    ext T _ b y
    change P.app _ (G.map b rfl 0) y = 0
    simp
  map_add' x y := by
    ext T _ b z
    change P.app _ (G.map b rfl (x + y)) z = P.app _ _ z + P.app _ _ z
    rw [map_add, map_add]
    rfl

lemma char_onBase (P : Bichar G H) (a : R →+* S) (x y) :
    (P.char a x).onBase y = P.app a x y :=
  congrArg (fun z => P.app a z y) (G.map_id x)

lemma char_map (P : Bichar G H) {a : R →+* S} {b : R →+* T}
    (i : S →+* T) (w : i.comp a = b) (x) :
    P.char b (G.map i w x) = (P.char a x).bcMap i w := by
  subst b
  ext U _ j y
  change P.app _ (G.map j rfl (G.map i (g := i.comp a) rfl x)) y = _
  rw [G.map_map]
  rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The value of a pairing represents the tensor of matched bases. -/
def Match (P : Bichar G H) (b : Basis ι R G.Func) (c : Basis ι R H.Func) : Prop :=
  ∀ {S} [CommRing S] (a : R →+* S) (x y),
    (P.app a x y).toMul.val = ∑ i, G.eval x (b i) * H.eval y (c i)

/-- Perfectness on functions. -/
def Perfect (P : Bichar G H) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι R G.Func) (c : Basis ι R H.Func),
    P.Match b c

lemma Match.flip {P : Bichar G H} {b : Basis ι R G.Func} {c : Basis ι R H.Func}
    (h : P.Match b c) : P.flip.Match c b := by
  intro S _ a y x
  change (P.app a x y).toMul.val = _
  rw [h]
  simp only [mul_comm]

lemma Perfect.flip {P : Bichar G H} (h : P.Perfect) : P.flip.Perfect := by
  obtain ⟨ι,_,_,_,h⟩ := h
  exact ⟨ι, inferInstance, _, _, h.flip⟩

-- Adjointness of pullbacks in matched bases.
variable {G' H' : GS R}

def Related (P : Bichar G H) (Q : Bichar G' H') (f : G ⟶ G') (g : H' ⟶ H) : Prop :=
  ∀ ⦃S⦄ [CommRing S] (a : R →+* S) (x y),
    P.app a x (g.app a y) = Q.app a (f.app a x) y

section

variable [G.Aff] [H'.Aff]
variable {P : Bichar G H} {Q : Bichar G' H'} {f : G ⟶ G'} {g : H' ⟶ H}

open scoped TensorProduct

private lemma tensor_rel
    {b : Basis ι R G.Func} {c : Basis ι R H.Func}
    {b' : Basis κ R G'.Func} {c' : Basis κ R H'.Func}
    (hp : P.Match b c) (hq : Q.Match b' c') (hr : P.Related Q f g) :
    ∑ i, b i ⊗ₜ[R] g.pullFun (c i) =
    ∑ j, f.pullFun (b' j) ⊗ₜ[R] c' j := by
  let i : G.Func →ₐ[R] (G.Func ⊗[R] H'.Func) := Algebra.TensorProduct.includeLeft
  let j : H'.Func →ₐ[R] (G.Func ⊗[R] H'.Func) := Algebra.TensorProduct.includeRight
  have h := congrArg (fun z => z.toMul.val) (hr (algebraMap R _)
    (G.map _ i.comp_algebraMap G.gpt) (H'.map _ j.comp_algebraMap H'.gpt))
  unfold Match at hp hq
  simp only [hp, hq, ← eval_pullFun, eval_map_apply, eval_gpt, RingHom.id_apply] at h
  simpa [i,j] using h

lemma Related.transpose (hr : P.Related Q f g) (hp : P.Perfect) (hq : Q.Perfect) :
    ∃ (e : Dual R G.Func ≃ₗ[R] H.Func) (e' : Dual R G'.Func ≃ₗ[R] H'.Func),
      ∀ u, g.pullFun (e u) = e' (f.pullFun.toLinearMap.dualMap u) := by
  classical
  obtain ⟨ι,_,b,c,hp⟩ := hp
  obtain ⟨κ,_,b',c',hq⟩ := hq
  refine ⟨b.dualBasis.equivFun.trans c.equivFun.symm,
    b'.dualBasis.equivFun.trans c'.equivFun.symm, fun u => ?_⟩
  let t := (TensorProduct.lid R H'.Func).toLinearMap ∘ₗ u.rTensor H'.Func
  have h := congrArg t (tensor_rel hp hq hr)
  simpa [t, Basis.equivFun_symm_apply, Basis.dualBasis_repr] using h

end

def Represents (P : Bichar G H) : Prop :=
  ∀ ⦃S⦄ [CommRing S] (a : R →+* S), Function.Bijective (P.char a)

-- Abstraction for constructing representing pairing.
section

variable (e : ∀ {S} [CommRing S] (a : R →+* S),
    G.pt a ≃+ (H.bc a ⟶ (Gm R).bc a))
variable (he : ∀ {S T} [CommRing S] [CommRing T] (a : R →+* S) (i : S →+* T) (x),
    e (i.comp a) (G.map i rfl x) = (e a x).bc i)
include he

private lemma exists_ofRep :
    ∃ P : Bichar G H, P.Represents ∧
      ∀ {S} [CommRing S] (a : R →+* S) (x y),
        P.app a x y = (e a x).onBase y := by
  let p : Bichar G H := {
    app := fun a => (onBaseAddHom H (Gm R) a).comp (e a).toAddMonoidHom
    naturality := by
      intro S T _ _ a b i w x y
      subst b
      change (e (i.comp a) (G.map i rfl x)).onBase _ = _
      rw [he]
      exact (e a x).bcMap_naturality i rfl y }
  refine ⟨p, ?_, fun _ _ _ => rfl⟩
  intro S _ a
  have h : ⇑(p.char a) = ⇑(e a) := by
    funext x
    ext T _ i y
    change (e (i.comp a) (G.map i rfl x)).onBase y = _
    rw [he]
    rfl
  rw [h]
  exact (e a).bijective

end

lemma exists_perfect (G : GS R) [G.Aff] (b : Basis ι R G.Func) :
    ∃ (H : GS R) (P : Bichar H G), H.Aff ∧ P.Represents ∧ P.Perfect := by
  obtain ⟨A,_,_,d,tb⟩ := exists_dualTable G b
  let X := Sch.spec (algebraMap R A)
  let e {S} [CommRing S] (a : R →+* S) :
      X.pt a ≃ (G.bc a ⟶ (Gm R).bc a) := (tb.equiv a).symm
  let {S} [CommRing S] (a : R →+* S) : AddCommGroup (X.pt a) :=
    (e a).addCommGroup
  let e' {S} [CommRing S] (a : R →+* S) :
      X.pt a ≃+ (G.bc a ⟶ (Gm R).bc a) := (e a).addEquiv
  have he {S T} [CommRing S] [CommRing T] (a : R →+* S) (i : S →+* T) (x) :
      e' (i.comp a) (X.map i rfl x) = (e' a x).bc i := by
    apply (tb.equiv (i.comp a)).injective
    change tb.equiv _ ((tb.equiv _).symm _) =
      tb.equiv (i.comp a) (((tb.equiv a).symm x).bc i)
    rw [tb.naturality]
    simp [X]
  let H : GS R := {
    pt := @X.pt
    group := fun _ => inferInstance
    map := fun {S T} _ _ {a z} i w => {
      toFun := X.map i w
      map_zero' := by
        subst z
        apply (e' _).injective
        rw [he, map_zero, map_zero]
        rfl
      map_add' := by
        subst z
        intro x y
        apply (e' _).injective
        rw [map_add, he, he, he, map_add]
        rfl }
    representable := X.representable }
  obtain ⟨P,hr,hP⟩ := exists_ofRep (G := H) e' he
  let y : H.pts A := Sch.specId _
  have hy : H.space.Univ y := Sch.univ_specId _
  let E : H.Func ≃ₐ[R] A := hy.algEquiv
  refine ⟨H,P,hy.aff,hr,ι,inferInstance,d.map E.symm.toLinearEquiv,b,?_⟩
  intro S _ a x z
  let x' : X.pt a := x
  have hev (u : H.Func) : H.eval x u = x'.val (E u) := by
    have hx : H.map x'.val x'.property y = x := by rfl
    exact hx ▸ eval_map_apply _ x'.property y u
  rw [hP]
  change ((((tb.equiv a).symm x).app (.id S)) z).toMul.val = _
  rw [tb.char_val, Equiv.apply_symm_apply]
  simp only [hev, Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

section
variable {P : Bichar G H} {Q : Bichar G' H'}
variable {f : G ⟶ G'} {g : H' ⟶ H}

lemma Related.flip (hr : P.Related Q f g) : Q.flip.Related P.flip g f :=
  fun {_} _ _ _ _ => (hr _ _ _).symm

lemma related_iff_char :
    P.Related Q f g ↔ ∀ {S} [CommRing S] (a : R →+* S) (x),
      g.bc a ≫ P.char a x = Q.char a (f.app a x) := by
  constructor
  · intro h S _ a x
    ext T _ i y
    change P.app (i.comp a) _ (g.app _ y) = Q.app _ _ _
    rw [h, f.naturality]
  · intro h S _ a x y
    rw [← char_onBase, ← char_onBase, ← h]
    rfl

def Represents.equiv (hq : Q.Represents) (a : R →+* S) :
    G'.pt a ≃+ (H'.bc a ⟶ (Gm R).bc a) :=
  AddEquiv.ofBijective _ (hq a)

-- Commuting square with a prescribed map on second argument.
lemma Represents.existsUnique_related (hq : Q.Represents) (P : Bichar G H)
    (g : H' ⟶ H) : ∃! f : G ⟶ G', P.Related Q f g := by
  let t {S} [CommRing S] (a : R →+* S) (x) :=
    (hq.equiv a).symm (g.bc a ≫ P.char a x)
  have ht {S} [CommRing S] (a : R →+* S) (x) :
      Q.char a (t a x) = g.bc a ≫ P.char a x :=
    (hq.equiv a).apply_symm_apply _
  let f : G ⟶ G' := {
    app := fun a => {
      toFun := t a
      map_zero' := by apply (hq a).injective; simp [ht]
      map_add' := by intro _ _; apply (hq a).injective; simp [ht, Preadditive.comp_add] }
    naturality := by
      intro S T _ _ a b i w x
      apply (hq b).injective
      change Q.char b (t b _) = Q.char b (G'.map _ _ (t a _))
      rw [ht, char_map, char_map, ht, NatHom.comp_bcMap, NatHom.bc_bcMap] }
  refine ⟨f, related_iff_char.mpr (fun _ _ => (ht _ _).symm), ?_⟩
  intro f' h'
  ext S _ a x
  exact (hq a).injective (((related_iff_char.mp h') a x).symm.trans (ht _ _).symm)

lemma Related.id_char {Q : Bichar G' H} (h : P.Related Q f (𝟙 H))
    (a : R →+* S) :
    ⇑(P.char a) = Q.char a ∘ f.app a :=
  funext fun x => related_iff_char.mp h a x

lemma Perfect.represents [G.Aff] [H.Aff] (hp : P.Perfect) : P.Represents := by
  obtain ⟨ι,_,_,c,_⟩ := id hp
  obtain ⟨G', Q, _, hq, hqp⟩ := exists_perfect H c
  obtain ⟨f,hr,_⟩ := hq.existsUnique_related P (𝟙 H)
  change P.Related Q f (𝟙 H) at hr
  obtain ⟨e,e',he⟩ := Related.transpose (P := Q.flip) (Q := P.flip) hr.flip hqp.flip hp.flip
  have hf : Function.Bijective f.pullFun := by
    have h (u : Dual R H.Func) :
        (𝟙 H : H ⟶ H).pullFun.toLinearMap.dualMap u = u :=
      LinearMap.ext fun x => congrArg u (Sch.pullFun_id H.space x)
    have h' : f.pullFun ∘ e = (e' : _ → _) :=
      funext fun x => (he x).trans (congrArg e' (h x))
    rw [← e.bijective.of_comp_iff, h']
    exact e'.bijective
  intro S _ a
  rw [hr.id_char]
  apply (hq a).comp
  let := a.toAlgebra
  let E := (AlgEquiv.ofBijective _ hf).symm.arrowCongr (.refl (R := R) (A₁ := S))
  have h : G'.ptsEquiv S ∘ f.app a = E ∘ G.ptsEquiv S :=
    funext fun x => AlgHom.ext fun z => (eval_pullFun f x z).symm
  rw [← (G'.ptsEquiv S).bijective.of_comp_iff', h]
  exact E.bijective.comp (G.ptsEquiv S).bijective

lemma Related.id_iso_iff {Q : Bichar G' H} (h : P.Related Q f (𝟙 H))
    (hq : Q.Represents) :
    IsIso f ↔ P.Represents := by
  rw [isIso_iff_app]
  have key {S} [CommRing S] (a : R →+* S) :
      Function.Bijective (P.char a) ↔ Function.Bijective (f.app a) := by
    rw [h.id_char, (hq a).of_comp_iff']
  exact ⟨fun h {_} _ a => (key a).mpr (h a), fun h {_} _ a => (key a).mp (h a)⟩

lemma Represents.perfect_of_basis [H.Aff] (hp : P.Represents)
    (b : Basis ι R H.Func) : P.Perfect := by
  obtain ⟨G', Q, _, hq, hqp⟩ := exists_perfect H b
  obtain ⟨f,hr,_⟩ := hq.existsUnique_related P (𝟙 H)
  change P.Related Q f (𝟙 H) at hr
  have := (hr.id_iso_iff hq).mpr hp
  obtain ⟨κ,_,c,d,h⟩ := hqp
  have : IsIso f.space := (Sch.isIso_iff_app _).mpr ((isIso_iff_app _).mp this)
  let e := Sch.funcEquiv (asIso f.space)
  refine ⟨κ, inferInstance, c.map e.toLinearEquiv, d, ?_⟩
  intro S _ a x y
  change (P.app a x ((𝟙 H : H ⟶ H).app a y)).toMul.val = _
  rw [hr, h]
  simp only [Basis.map_apply, AlgEquiv.toLinearEquiv_apply, ← eval_pullFun]
  simp [e]

lemma Perfect.bc [G.Aff] [H.Aff] (hp : P.Perfect) (a : R →+* S) :
    (P.bc a).Perfect := by
  obtain ⟨ι,_,c,d,h⟩ := hp
  obtain ⟨c',hc⟩ := exists_bcBasis G c a
  obtain ⟨d',hd⟩ := exists_bcBasis H d a
  refine ⟨ι, inferInstance, c', d', ?_⟩
  intro T _ t x y
  simp only [hc, hd, eval_funcBc]
  exact h (t.comp a) x y

end

end Bichar

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
