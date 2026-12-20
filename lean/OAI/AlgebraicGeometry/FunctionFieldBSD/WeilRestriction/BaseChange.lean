module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Point

/-! Base change stability of restriction of scalars. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {a : X' ⟶ X} {b : Y' ⟶ Y} {R : AGp X} {R' : AGp X'} {G : AGp Y} {G' : AGp Y'}

variable (r : WeilRes f R G) (sq : IsPullback f' b a f)
  (c : AGp.Cart a R' R) (d : AGp.Cart b G' G)

variable {T U : Scheme.{0}} {t' : T ⟶ X'} {u' : U ⟶ Y'} {t : T ⟶ X} {u : U ⟶ Y}

def baseChangeProj
    (g : U ⟶ T) (h : g ≫ t' = u' ≫ f') : Sec R' t' →+ Sec G' u' :=
  (Sec.cart d rfl).symm.toAddMonoidHom.comp
    ((r.proj g (by rw [← Category.assoc, h, Category.assoc, sq.w, Category.assoc])).comp
      (Sec.cart c rfl).toAddMonoidHom)

lemma cart_baseChangeProj (g : U ⟶ T) (h : g ≫ t' = u' ≫ f') (s : Sec R' t') :
    Sec.cart d rfl (r.baseChangeProj sq c d g h s) =
      r.proj g (by rw [← Category.assoc, h, Category.assoc, sq.w, Category.assoc]) (Sec.cart c rfl s) :=
  (Sec.cart d rfl).apply_symm_apply _

lemma cart_pull {V : Scheme.{0}} (k : V ⟶ T) {v : V ⟶ X'} (h : k ≫ t' = v) (s : Sec R' t') :
    Sec.cart c rfl (Sec.pull k h s) =
      Sec.pull k (by rw [← Category.assoc, h]) (Sec.cart c rfl s) :=
  Sec.ext (Category.assoc ..)

def baseChange : WeilRes f' R' G' where
  proj := r.baseChangeProj sq c d
  natural h h' _ _ hk hl w s := by
    apply (Sec.cart d rfl).injective
    rw [cart_baseChangeProj, cart_pull, cart_pull, cart_baseChangeProj]
    exact r.natural _ _ _ _ w _
  bijective pb :=
    (Sec.cart d rfl).symm.bijective.comp ((r.bijective (pb.paste_vert sq)).comp (Sec.cart c rfl).bijective)

/-- Compatibility of Weil restrictions under base change. -/
structure Compatible (r' : WeilRes f' R' G') (r : WeilRes f R G)
    (c : AGp.Cart a R' R) (d : AGp.Cart b G' G) : Prop where
  pb : IsPullback f' b a f
  proj {T U : Scheme.{0}} {t' : T ⟶ X'} {u' : U ⟶ Y'} {t : T ⟶ X} {u : U ⟶ Y}
    (ht : t' ≫ a = t) (hu : u' ≫ b = u) (g : U ⟶ T) (h : g ≫ t' = u' ≫ f') (s : Sec R' t') :
    Sec.cart d hu (r'.proj g h s) =
      r.proj g (by rw [← ht, ← hu, ← Category.assoc, h, Category.assoc, pb.w, Category.assoc])
        (Sec.cart c ht s)

lemma compatible_baseChange : Compatible (r.baseChange sq c d) r c d where
  pb := sq
  proj ht hu g h s := by
    subst_vars
    exact r.cart_baseChangeProj sq c d g h s

variable {r c d}
variable {r' : WeilRes f' R' G'}

lemma Compatible.pt (e : Compatible r' r c d)
    {A B : Type} [CommRing A] [CommRing B] {x : X.pt A} {y : Y.pt B} {x' : X'.pt A} {y' : Y'.pt B}
    (hx : a.pt x' = x) (hy : b.pt y' = y)
    (g : A →+* B) (h : x'.map g = f'.pt y') (s : R'.pt x') :
    d.pt hy (r'.pt g h s) =
      r.pt g (by rw [← hx, ← hy, ← Scheme.pt.pt_map, h, ← Scheme.pt.pt_comp, e.pb.w,
        Scheme.pt.pt_comp]) (c.pt hx s) :=
  congrArg Sec.toPt (e.proj (congrArg Scheme.pt.hom hx) (congrArg Scheme.pt.hom hy)
    (Sp.map g) (congrArg Scheme.pt.hom h) (Sec.ofPt s))

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
