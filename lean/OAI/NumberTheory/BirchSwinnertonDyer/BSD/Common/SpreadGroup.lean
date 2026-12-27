module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadObj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc

/-!
# Spreading out group schemes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

/-- Data of a commutative group law (before the axioms). -/
structure GroupLaw (X : Sch R) where
  zero : trivial R ⟶ X
  add : X.prod X ⟶ X
  neg : X ⟶ X

namespace GroupLaw

variable {X Y : Sch R} (L : GroupLaw X) {a : R →+* S}

abbrev plus (x y : X.pt a) := L.add.app a (x,y)

abbrev origin (a : R →+* S) := L.zero.app a ()

structure Valid : Prop where
  unit {S : Type} [CommRing S] {a : R →+* S} (x : X.pt a) : L.plus (L.origin a) x = x
  inverse {S : Type} [CommRing S] {a : R →+* S} (x : X.pt a) :
    L.plus (L.neg.app a x) x = L.origin a
  comm {S : Type} [CommRing S] {a : R →+* S} (x y : X.pt a) : L.plus x y = L.plus y x
  assoc {S : Type} [CommRing S] {a : R →+* S} (x y z : X.pt a) :
    L.plus (L.plus x y) z = L.plus x (L.plus y z)

variable {L}

@[instance_reducible]
def Valid.group (h : L.Valid) (a : R →+* S) : AddCommGroup (X.pt a) :=
  letI : Zero (X.pt a) := ⟨L.origin a⟩
  letI : Add (X.pt a) := ⟨L.plus⟩
  letI : Neg (X.pt a) := ⟨L.neg.app a⟩
  {
    add := L.plus
    zero := L.origin a
    neg := L.neg.app a
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := h.assoc
    add_comm := h.comm
    zero_add := h.unit
    add_zero x := (h.comm ..).trans (h.unit x)
    neg_add_cancel := h.inverse }

@[instance_reducible]
def Valid.toGS (h : L.Valid) : GS R where
  pt := X.pt
  group := h.group
  map {_ _} _ _ {a b} i k :=
    letI := h.group a
    letI := h.group b
    { toFun := X.map i k
      map_zero' := (L.zero.naturality i k ()).symm
      map_add' x y := (L.add.naturality i k (x,y)).symm }
  representable := X.representable

variable (L)

@[instance_reducible]
def bc (a : R →+* S) : GroupLaw (X.bc a) :=
  ⟨L.zero.bc a,L.add.bc a,L.neg.bc a⟩

lemma Valid.bc {L : GroupLaw X} (h : L.Valid) (a : R →+* S) :
    (L.bc a).Valid where
  unit := h.unit
  inverse := h.inverse
  assoc := h.assoc
  comm := h.comm

local instance canonicalGroup (G : GS R) (a : R →+* S) : AddCommGroup (G.space.pt a) := G.group a

@[instance_reducible]
def canonical (G : GS R) : GroupLaw G.space where
  zero := ⟨fun a _ => (0 : G.pt a), fun i h _ => (map_zero (G.map i h)).symm⟩
  add := ⟨fun a (x,y) => (x : G.pt a) + y, fun i h (x,y) => (map_add (G.map i h) x y).symm⟩
  neg := ⟨fun a x => -(x : G.pt a), fun i h x => (map_neg (G.map i h) x).symm⟩

lemma valid_canonical (G : GS R) : (canonical G).Valid where
  unit x := zero_add x
  inverse x := neg_add_cancel x
  assoc x y z := add_assoc x y z
  comm x y := add_comm x y

@[instance_reducible]
def transport (e : Y ≅ X) : GroupLaw Y where
  zero := L.zero ≫ e.inv
  add := prodLift (prodFst _ _ ≫ e.hom) (prodSnd _ _ ≫ e.hom) ≫ L.add ≫ e.inv
  neg := e.hom ≫ L.neg ≫ e.inv

lemma transport_plus (e : Y ≅ X) (x y : Y.pt a) :
    isoPt e a ((L.transport e).plus x y) = L.plus (isoPt e a x) (isoPt e a y) :=
  (isoPt e a).apply_symm_apply _

lemma transport_origin (e : Y ≅ X) (a : R →+* S) :
    isoPt e a ((L.transport e).origin a) = L.origin a :=
  (isoPt e a).apply_symm_apply _

lemma transport_neg (e : Y ≅ X) (x : Y.pt a) :
    isoPt e a ((L.transport e).neg.app a x) = L.neg.app a (isoPt e a x) :=
  (isoPt e a).apply_symm_apply _

lemma Valid.transport {L : GroupLaw X} (h : L.Valid) (e : Y ≅ X) :
    (L.transport e).Valid := by
  constructor
  · intro _ _ a _
    apply (isoPt e a).injective
    rw [transport_plus, transport_origin, h.unit]
  · intro _ _ a _
    apply (isoPt e a).injective
    rw [transport_plus, transport_neg, transport_origin, h.inverse]
  · intro _ _ a _ _
    apply (isoPt e a).injective
    rw [transport_plus, transport_plus, h.comm]
  · intro _ _ a _ _ _
    apply (isoPt e a).injective
    rw [transport_plus, transport_plus, transport_plus, transport_plus, h.assoc]

lemma compatible (G : GS R) (e : X ≅ G.space)
    (he : L = (canonical G).transport e) (h : L.Valid) :
    Nonempty (h.toGS ≅ G) := by
  subst L
  let u : h.toGS ⟶ G :=
    GS.homOfAdd e.hom (fun a x y => (canonical G).transport_plus e x y)
  exact ⟨GS.isoOfBijective u (fun a => (isoPt e a).bijective)⟩

-- Encode the axioms in one equality.
private abbrev Cube (X : Sch R) := (X.prod X).prod X
private abbrev Quad (X : Sch R) := (X.prod X).prod (X.prod X)

section

private def plusHom (x y : Y ⟶ X) : Y ⟶ X := prodLift x y ≫ L.add
private def originHom : Y ⟶ X := (⟨fun _ _ => (), fun _ _ _ => rfl⟩ : Y ⟶ trivial R) ≫ L.zero

private abbrev x : Cube X ⟶ X := prodFst _ _ ≫ prodFst _ _
private abbrev y : Cube X ⟶ X := prodFst _ _ ≫ prodSnd _ _
private abbrev z : Cube X ⟶ X := prodSnd _ _

private def left : Cube X ⟶ Quad X :=
  prodLift (prodLift (L.plusHom L.originHom x) (L.plusHom (x ≫ L.neg) x))
    (prodLift (L.plusHom x y) (L.plusHom (L.plusHom x y) z))

private def right : Cube X ⟶ Quad X :=
  prodLift (prodLift x L.originHom)
    (prodLift (L.plusHom y x) (L.plusHom x (L.plusHom y z)))

private lemma valid_iff : L.Valid ↔ L.left = L.right := by
  constructor
  · intro h
    apply hom_ext
    rintro _ _ a ⟨⟨x,y⟩,z⟩
    exact Prod.ext (Prod.ext (h.unit x) (h.inverse x))
      (Prod.ext (h.comm x y) (h.assoc x y z))
  intro h
  constructor
  · intro _ _ a x
    exact congr(($(h).app a ((x,x),x)).1.1)
  · intro _ _ a x
    exact congr(($(h).app a ((x,x),x)).1.2)
  · intro _ _ a x y
    exact congr(($(h).app a ((x,y),x)).2.1)
  · intro _ _ a x y z
    exact congr(($(h).app a ((x,y),z)).2.2)

lemma spread_valid {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {D : RingNet I S} (b : D.Base a) (hx : X.FP) (h : (L.bc a).Valid) :
    ∃ i, (L.bc (b.of i)).Valid := by
  have hc : (Cube X).FP := (hx.prod hx).prod hx
  have hq : (Quad X).FP := (hx.prod hx).prod (hx.prod hx)
  have := hc.qc
  have := hq.lfp
  obtain ⟨i,e⟩ := b.exists_bc_eq (u := L.left) (v := L.right) ((valid_iff _).mp h)
  exact ⟨i,(valid_iff _).mpr e⟩

end

end GroupLaw
end Sch

namespace RingNet

open Sch Sch.GroupLaw

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

private def Carries (G : GS S) {X : Sch S} (L : GroupLaw X) : Prop :=
  ∃ e : X ≅ G.space, L = (canonical G).transport e

private lemma descend_fixed_law {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    {X : Sch R} (hx : X.FP) (G : GS S) (L : GroupLaw X) (h : Carries G (L.bc a)) :
    ∃ i, ∃ Y : GS (D.obj i), Y.space.FP ∧ Nonempty (Y.bc (D.ι i) ≅ G) := by
  have hV : (L.bc a).Valid := by
    obtain ⟨e,he⟩ := h
    rw [he]
    exact (valid_canonical G).transport e
  obtain ⟨i,hi⟩ := L.spread_valid b hx hV
  refine ⟨i,hi.toGS,hx.bc _,?_⟩
  have h' : Carries G ((L.bc (b.of i)).bc (D.ι i)) := by
    change Carries G (L.bc ((D.ι i).comp (b.of i)))
    rwa [b.ι_of]
  obtain ⟨e,he⟩ := h'
  exact compatible _ G e he (hi.bc _)

private lemma carries_transport (G : GS S) {X : Sch R} {a : R →+* S} {b : R →+* T}
    (i : T →+* S) (h : i.comp b = a)
    (z : (trivial R).bc b ⟶ X.bc b) (p : (X.prod X).bc b ⟶ X.bc b) (n : X.bc b ⟶ X.bc b)
    (hc : Carries G (X := X.bc a) ⟨z.bcMap i h,p.bcMap i h,n.bcMap i h⟩) :
    Carries G ((⟨z,p,n⟩ : GroupLaw (X.bc b)).bc i) := by
  subst a; exact hc

private lemma descend_fixed_space {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    {X : Sch R} (hx : X.FP) (G : GS S) (e : X.bc a ≅ G.space) :
    ∃ i, ∃ Y : GS (D.obj i), Y.space.FP ∧ Nonempty (Y.bc (D.ι i) ≅ G) := by
  let L := (canonical G).transport e
  rcases hx.prod hx with ⟨⟩
  rcases fp_trivial R with ⟨⟩
  have := hx.qc
  have := hx.qs
  have := hx.lfp
  have hz := b.eventually_hom (X := trivial R) (Y := X) L.zero
  have hp := b.eventually_hom (X := X.prod X) (Y := X) L.add
  have hn := b.eventually_hom (X := X) (Y := X) L.neg
  obtain ⟨i,⟨z,hz⟩,⟨p,hp⟩,n,hn⟩ := (hz.and (hp.and hn)).exists
  have hc := carries_transport G (X := X) _ (b.ι_of i) z p n (by
    rw [hz,hp,hn]
    exact ⟨e,rfl⟩)
  obtain ⟨j,hj⟩ := descend_fixed_law (D.tailBase i) (hx.bc (b.of i)) G _ hc
  exact ⟨j.val,hj⟩

/-- Descend any group scheme of finite presentation. -/
lemma descend_group (D : RingNet I S) (G : GS S) (h : G.space.FP) :
    ∃ i, ∃ Y : GS (D.obj i), Y.space.FP ∧ Nonempty (Y.bc (D.ι i) ≅ G) := by
  obtain ⟨i,X,hx,⟨e⟩⟩ := D.descend_obj G.space h
  obtain ⟨j,hj⟩ := descend_fixed_space (D.tailBase i) hx G e
  exact ⟨j.val,hj⟩

namespace Base

variable {G H : GS R} {a : R →+* S} {d : R →+* T}

private lemma qc_self_prod (X : Sch R) [QuasiCompact X.scheme.hom] :
    QuasiCompact (X.prod X).scheme.hom := by
  apply (prop_model_iff (@QuasiCompact) (X := X.prod X)
    (prodModel X.model X.model) _).mp
  change QuasiCompact (pullback.fst X.scheme.hom X.scheme.hom ≫ X.scheme.hom)
  infer_instance

private def lhs (v : G.space.bc a ⟶ H.space.bc a) :
    (G.space.prod G.space).bc a ⟶ H.space.bc a :=
  (canonical G).add.bc a ≫ v

private def rhs (v : G.space.bc a ⟶ H.space.bc a) :
    (G.space.prod G.space).bc a ⟶ H.space.bc a :=
  prodLift ((prodFst G.space G.space).bc a ≫ v) ((prodSnd G.space G.space).bc a ≫ v) ≫
    (canonical H).add.bc a

private lemma eq_bcMap (v : G.space.bc a ⟶ H.space.bc a) (i : S →+* T) (h : i.comp a = d) :
    (lhs v).bcMap i h = (rhs v).bcMap i h ↔ lhs (v.bcMap i h) = rhs (v.bcMap i h) := by
  subst d; rfl

private lemma eq_iff (v : G.space.bc a ⟶ H.space.bc a) :
    lhs v = rhs v ↔ ∃ w : G.bc a ⟶ H.bc a, w.space = v := by
  constructor
  · intro h
    exact ⟨GS.homOfAdd v (fun f x y => congr($(h).app f (x,y))),rfl⟩
  · rintro ⟨w,rfl⟩
    exact hom_ext (fun f (x,y) => map_add (w.app f) (show (G.bc a).pt f from x)
      (show (G.bc a).pt f from y))

variable {D : RingNet I S} (b : D.Base a)

lemma exists_group_hom [QuasiCompact G.space.scheme.hom] [QuasiSeparated G.space.scheme.hom]
    [LocallyOfFinitePresentation H.space.scheme.hom] (u : G.bc a ⟶ H.bc a) :
    ∃ i, ∃ w : G.bc (b.of i) ⟶ H.bc (b.of i), w.bcMap _ (b.ι_of i) = u := by
  obtain ⟨i,v,hv⟩ := b.exists_hom (X := G.space) (Y := H.space) u.space
  have := qc_self_prod G.space
  obtain ⟨j,hij,e⟩ := b.exists_eq (u := lhs v) (v := rhs v)
    ((eq_bcMap ..).mpr ((eq_iff _).mpr ⟨u,hv.symm⟩))
  obtain ⟨w,hw⟩ := (eq_iff _).mp ((eq_bcMap ..).mp e)
  refine ⟨j,w,(GS.forgetSpace _).map_injective ?_⟩
  change (w.bcMap _ _).space = u.space
  rw [GS.NatHom.bcMap_space, hw, b.bcMap_toLimit, hv]

lemma exists_group_eq [QuasiCompact G.space.scheme.hom]
    [LocallyOfFiniteType H.space.scheme.hom] {i}
    {u v : G.bc (b.of i) ⟶ H.bc (b.of i)}
    (h : u.bcMap _ (b.ι_of i) = v.bcMap _ (b.ι_of i)) :
    ∃ j, ∃ hij : i ≤ j, u.bcMap _ (b.map_of hij) = v.bcMap _ (b.map_of hij) := by
  have e := congrArg GS.NatHom.space h
  rw [GS.NatHom.bcMap_space, GS.NatHom.bcMap_space] at e
  obtain ⟨j,hij,h⟩ := b.exists_eq e
  refine ⟨j,hij,(GS.forgetSpace _).map_injective ?_⟩
  change (u.bcMap _ _).space = (v.bcMap _ _).space
  rw [GS.NatHom.bcMap_space, GS.NatHom.bcMap_space]
  exact h

end Base
end RingNet
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
