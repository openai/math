module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.BaseChange

/-! Projection homomorphism of a restriction of scalars. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

section

variable {T : Scheme.{0}} {F G : AGp T}
  (op : ∀ {U : Scheme.{0}} (s : U ⟶ T), Sec F s →+ Sec G s)
  (nat : ∀ {U U' : Scheme.{0}} {s : U ⟶ T} {s' : U' ⟶ T}
    (j : U' ⟶ U) (e : j ≫ s = s') (x : Sec F s),
    op s' (Sec.pull j e x) = Sec.pull j e (op s x))

def homOfSec : F ⟶ G where
  pt x := Sec.toPt.toAddMonoidHom.comp ((op x.hom).comp Sec.ofPt.toAddMonoidHom)
  naturality φ h x :=
    congrArg Sec.toPt (nat (Sp.map φ) (congrArg Scheme.pt.hom h) (Sec.ofPt x))

lemma map_homOfSec {U : Scheme.{0}} {s : U ⟶ T} (x : Sec F s) :
    Sec.map (homOfSec op nat) x = op s x := by
  apply Sec.ext_pt
  intro A _ z
  rw [Sec.atPt_map]
  exact congrArg Sec.toPt (nat z.hom rfl x)

end

namespace WeilRes

variable {X Y T U V : Scheme.{0}} {f : Y ⟶ X} {t : T ⟶ X} {u : T ⟶ Y}
  {R : AGp X} {G : AGp Y} {R' G' : AGp T}

variable (r : WeilRes f R G) (c : AGp.Cart t R' R) (d : AGp.Cart u G' G) (e : u ≫ f = t)

def projectionOp (e : u ≫ f = t) (s : U ⟶ T) : Sec R' s →+ Sec G' s :=
  (Sec.cart d rfl).symm.toAddMonoidHom.comp
    ((r.proj (𝟙 _) (by rw [Category.id_comp, Category.assoc, e])).comp
      (Sec.cart c rfl).toAddMonoidHom)

lemma projectionOp_cart {s : U ⟶ T} (x : Sec R' s) :
    Sec.cart d rfl (r.projectionOp c d e s x) =
      r.proj (𝟙 _) (by rw [Category.id_comp, Category.assoc, e]) (Sec.cart c rfl x) :=
  (Sec.cart d rfl).apply_symm_apply _

def projection (e : u ≫ f = t) : R' ⟶ G' :=
  homOfSec (r.projectionOp c d e) fun j h x => by
    apply (Sec.cart d rfl).injective
    rw [projectionOp_cart, cart_pull, cart_pull, projectionOp_cart]
    exact r.natural _ _ _ _ (by simp) _

lemma projection_map {s : U ⟶ T} (x : Sec R' s) :
    Sec.cart d rfl (Sec.map (r.projection c d e) x) =
      r.proj (𝟙 _) (by rw [Category.id_comp, Category.assoc, e]) (Sec.cart c rfl x) := by
  rw [projection, map_homOfSec, projectionOp_cart]

lemma projection_map' {s : U ⟶ T} (x : Sec R' s)
    {b : U ⟶ X} {a : U ⟶ Y} (ht : s ≫ t = b) (hu : s ≫ u = a) :
    Sec.cart d hu (Sec.map (r.projection c d e) x) =
      r.proj (𝟙 _) (by rw [Category.id_comp, ← hu, Category.assoc, e, ht]) (Sec.cart c ht x) := by
  subst a b; exact r.projection_map ..

lemma ofPt_map {A : Type} [CommRing A] {z : T.pt A} (q : R' ⟶ G') (x : R'.pt z) :
    Sec.ofPt (q.pt z x) = Sec.map q (Sec.ofPt x) := by
  apply Sec.ext
  rw [Sec.ofPt_hom, Sec.map_hom, Sec.ofPt_hom, ← AGp.alg_val]
  rfl

lemma proj_congr {s : U ⟶ X} {a : V ⟶ Y} {j j' : V ⟶ U} {h : j ≫ s = a ≫ f} (w : j = j') :
    r.proj j h = r.proj j' ((congrArg (· ≫ s) w.symm).trans h) := by subst j'; rfl

lemma ofPt_cart {A : Type} [CommRing A] {z : T.pt A} {b : X.pt A}
    (ht : t.pt z = b) (x : R'.pt z) :
    Sec.ofPt (c.pt ht x) = Sec.cart c (congrArg Scheme.pt.hom ht) (Sec.ofPt x) := by
  apply Sec.ext
  rw [Sec.ofPt_hom, Sec.cart_hom, Sec.ofPt_hom]
  rfl

private lemma via {s : U ⟶ X} {a : V ⟶ Y} {j j' : V ⟶ U} (w : j = j')
    {x : Sec R s} {y : Sec G a} {h : j ≫ s = a ≫ f} {h' : j' ≫ s = a ≫ f}
    (e : y = r.proj j h x) : y = r.proj j' h' x := by subst j'; exact e

lemma ofPt_pt_id {A : Type} [CommRing A] {b : X.pt A} {a : Y.pt A}
    (h : b.map (.id A) = f.pt a) (x : R.pt b) :
    Sec.ofPt (r.pt (.id A) h x) =
      r.proj (𝟙 _) (by rw [← Sp.map_id]; exact congrArg Scheme.pt.hom h) (Sec.ofPt x) := by
  exact r.via Sp.map_id (r.ofPt_pt _ h x)

lemma projection_pt {A : Type} [CommRing A] {z : T.pt A} (x : R'.pt z)
    {b : X.pt A} {a : Y.pt A} (ht : t.pt z = b) (hu : u.pt z = a) :
    d.pt hu ((r.projection c d e).pt z x) =
      r.pt (.id A) (by rw [Scheme.pt.map_id, ← hu, ← Scheme.pt.pt_comp, e, ht]) (c.pt ht x) := by
  apply Sec.ofPt.injective
  simp only [ofPt_pt_id, ofPt_cart, ofPt_map, projection_map' r c d e _ (congrArg Scheme.pt.hom ht)]

end WeilRes
end OAI.AlgebraicGeometry.FunctionFieldBSD
