module

public import OAI.NumberTheory.BSD.C03.Strong.Sat
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C03.Zero

/-!
# Bundle link operations
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} (F : Map A A')

@[acproj] theorem bundle_obj (X) : (F.bundle X).obj = F.C.obj X.obj := rfl
@[acproj] theorem bundle_fiber (X) : (F.bundle X).fiber = F.G.obj X.fiber := rfl
@[acproj] theorem bundle_link (X) : (F.bundle X).link =
    ⟨(F.sq.app _).trans (F.G.mapIso X.link.iso)⟩ := rfl

@[acproj] theorem root_obj (X) : (F.root X).obj = F.C.root X.obj := rfl
@[acproj] theorem root_fiber (X) : (F.root X).fiber = F.G.root X.fiber := rfl

namespace Link

@[xfer, implicit_reducible] def zero : F.Link 0 0 where
  obj := F.C.zeroLink
  fiber := F.G.zeroLink
  comm := Subsingleton.elim _ _

@[acproj] theorem zero_obj : (zero F).obj = F.C.zeroLink := rfl
@[acproj] theorem zero_fiber : (zero F).fiber = F.G.zeroLink := rfl

@[acproj] theorem id_obj (X : A.Bundle) : (id X).obj = .id _ := rfl
@[acproj] theorem id_fiber (X : A.Bundle) : (id X).fiber = .id _ := rfl

variable {F} {H : Map A' A''}
variable {W X Y Z : A.Bundle} {w x y z : A'.Bundle} {a b : A''.Bundle}
variable (l : F.Link X x) (m : F.Link Y y)

instance (priority := low) [Subsingleton (F.C.Link X.obj x.obj)] : Subsingleton (F.Link X x) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _)⟩

@[acproj] theorem comp_obj (k : H.Link x a) :
    (k.comp l).obj = k.obj.comp l.obj := rfl

@[acproj] theorem relink_obj (e : x ≅ᵦ y) :
    (l.relink e).obj = l.obj.relink e.obj := rfl

@[acproj] theorem comp_fiber (k : H.Link x a) :
    (k.comp l).fiber = k.fiber.comp l.fiber := rfl

@[acproj] theorem relink_fiber (e : x ≅ᵦ y) :
    (l.relink e).fiber = l.fiber.relink e.fiber := rfl

@[xfer, implicit_reducible] def prod : F.Link (X ×ᵦ Y) (x ×ᵦ y) where
  obj := l.obj.prod m.obj
  fiber := l.fiber.prod m.fiber
  comm := l.comm.prod m.comm

@[acproj] theorem prod_obj : (l.prod m).obj = l.obj.prod m.obj := rfl
@[acproj] theorem prod_fiber : (l.prod m).fiber = l.fiber.prod m.fiber := rfl

@[xfer] theorem rel_fst : (l.prod m).relHom l (X.fst Y) (x.fst y) :=
  l.obj.rel_fst m.obj

@[xfer] theorem rel_snd : (l.prod m).relHom m (X.snd Y) (x.snd y) :=
  l.obj.rel_snd m.obj

@[xfer] theorem rel_inl : l.relHom (l.prod m) (X.inl Y) (x.inl y) :=
  l.obj.rel_inl m.obj

@[xfer] theorem rel_inr : m.relHom (l.prod m) (X.inr Y) (x.inr y) :=
  l.obj.rel_inr m.obj

theorem prod_id (X Y : A.Bundle) : (id X).prod (id Y) = id _ :=
  ext (AddFun.Link.prod_id _ _)

theorem prod_comp (k : H.Link x a) (k' : H.Link y b) (l : F.Link X x) (m : F.Link Y y) :
    (k.prod k').comp (l.prod m) = (k.comp l).prod (k'.comp m) :=
  ext (AddFun.Link.prod_comp _ _ _ _)

section

variable {l m} {o : F.Link W w} {n : F.Link Z z}

@[xfer] theorem relHom.prod {f f' g g'} (h : o.relHom l f f') (k : o.relHom m g g') :
    o.relHom (l.prod m) (f.prod g) (f'.prod g') :=
  h.obj.prod k.obj

@[xfer] theorem relHom.prodMap {f f' g g'} (h : o.relHom l f f') (k : n.relHom m g g') :
    (o.prod n).relHom (l.prod m) (f.prodMap g) (f'.prodMap g') :=
  h.obj.prodMap k.obj

@[xfer] theorem relIso.prod {f f' g g'} (h : o.relIso l f f') (k : n.relIso m g g') :
    (o.prod n).relIso (l.prod m) (f.prod g) (f'.prod g') :=
  h.hom.prodMap k.hom

end

section Pi

variable {ι : Type} [Finite ι]
variable {S T : ι → A.Bundle} {s t : ι → A'.Bundle} (k : ∀ i, F.Link (S i) (s i))

@[xfer, implicit_reducible] def pi : F.Link (.pi S) (.pi s) where
  obj := .pi fun i => (k i).obj
  fiber := .pi fun i => (k i).fiber
  comm := .pi fun i => (k i).comm

@[acproj] theorem pi_obj : (pi k).obj = .pi fun i => (k i).obj := rfl
@[acproj] theorem pi_fiber : (pi k).fiber = .pi fun i => (k i).fiber := rfl

@[xfer] theorem rel_eval (i : ι) :
    (pi k).relHom (k i) (Bundle.eval S i) (Bundle.eval s i) :=
  AddFun.Link.rel_eval (fun j => (k j).obj) i

@[xfer] theorem rel_single [DecidableEq ι] (i : ι) :
    (k i).relHom (pi k) (Bundle.single S i) (Bundle.single s i) :=
  AddFun.Link.rel_single (fun j => (k j).obj) i

theorem pi_id (S : ι → A.Bundle) : pi (fun i => id (S i)) = id _ :=
  ext (AddFun.Link.pi_id _)

theorem pi_comp {v : ι → A''.Bundle} (j : ∀ i, H.Link (s i) (v i))
    (k : ∀ i, F.Link (S i) (s i)) :
    (pi j).comp (pi k) = pi (fun i => (j i).comp (k i)) :=
  ext (AddFun.Link.pi_comp _ _)

variable {l k} {k' : ∀ i, F.Link (T i) (t i)}

@[xfer] theorem rel_pi {f : ∀ i, X ⟶ᵦ S i} {f' : ∀ i, x ⟶ᵦ s i}
    (h : ∀ i, l.relHom (k i) (f i) (f' i)) :
    l.relHom (pi k) (.pi f) (.pi f') :=
  AddFun.Link.rel_pi fun i => (h i).obj

@[xfer] theorem rel_piMap {f : ∀ i, S i ⟶ᵦ T i} {f' : ∀ i, s i ⟶ᵦ t i}
    (h : ∀ i, (k i).relHom (k' i) (f i) (f' i)) :
    (pi k).relHom (pi k') (.piMap f) (.piMap f') :=
  AddFun.Link.rel_piMap fun i => (h i).obj

@[xfer] theorem rel_piIso {f : ∀ i, S i ≅ᵦ T i} {f' : ∀ i, s i ≅ᵦ t i}
    (h : ∀ i, (k i).relIso (k' i) (f i) (f' i)) :
    (pi k).relIso (pi k') (.pi f) (.pi f') :=
  rel_piMap fun i => (h i).hom

end Pi

section Raw

variable {U : X.obj.Cut} {u : x.obj.Cut} {S : X.Cut} {s : x.Cut}
variable (h : l.obj.relCut U u) (g : X.generic U = S) (g' : x.generic u = s)

include h g g' in
theorem rel_generic_of_eq : l.fiber.relCut S s :=
  g ▸ g' ▸ l.rel_generic h

@[xfer, implicit_reducible] def rawSub (h : l.obj.relCut U u)
    (g : X.generic U = S) (g' : x.generic u = s) :
    F.Link (X.rawSub U S g) (x.rawSub u s g') where
  obj := l.obj.sub h
  fiber := l.fiber.sub (l.rel_generic_of_eq h g g')
  comm := l.comm.sub g g' h _

@[acproj] theorem rawSub_obj : (l.rawSub h g g').obj = l.obj.sub h := rfl

@[acproj] theorem rawSub_fiber :
    (l.rawSub h g g').fiber = l.fiber.sub (l.rel_generic_of_eq h g g') := rfl

@[xfer] theorem rel_rawIncl :
    (l.rawSub h g g').relHom l (X.rawIncl U S g) (x.rawIncl u s g') :=
  l.obj.rel_incl h

end Raw

variable {S : X.Cut} {s : x.Cut} (h : l.fiber.relCut S s) (g : X.Good S)

include h g in
theorem good_of_rel : x.Good s :=
  h.eq ▸ l.good g

@[xfer, implicit_reducible] def sub (h : l.fiber.relCut S s) (g : X.Good S) :
    F.Link (X.sub S g) (x.sub s (l.good_of_rel h g)) where
  obj := l.obj.sub (l.rel_sat h g)
  fiber := l.fiber.sub h
  comm := l.comm.sub g.generic_sat (l.good_of_rel h g).generic_sat (l.rel_sat h g) h

@[acproj] theorem sub_obj : (l.sub h g).obj = l.obj.sub (l.rel_sat h g) := rfl
@[acproj] theorem sub_fiber : (l.sub h g).fiber = l.fiber.sub h := rfl

@[xfer] theorem rel_incl :
    (l.sub h g).relHom l (X.incl S g) (x.incl s (l.good_of_rel h g)) :=
  l.obj.rel_incl (l.rel_sat h g)

theorem sub_id :
    (id X).sub (s := S) (id_cut S) g = id _ :=
  ext (AddFun.Link.sub_id _)

theorem sub_comp (k : H.Link x a) (l : F.Link X x) {t}
    (hk : k.fiber.relCut s t) (h : l.fiber.relCut S s) (g : X.Good S) :
    (k.sub hk (l.good_of_rel h g)).comp (l.sub h g) =
      (k.comp l).sub (h.trans hk) g :=
  ext_fiber (AddFun.Link.sub_comp _ _ hk h)

@[xfer, implicit_reducible] def quot (h : l.fiber.relCut S s) (g : X.Good S) :
    F.Link (X.quot S g) (x.quot s (l.good_of_rel h g)) where
  obj := l.obj.quot (l.rel_sat h g)
  fiber := l.fiber.quot h
  comm := l.comm.quot g.generic_sat (l.good_of_rel h g).generic_sat (l.rel_sat h g) h

@[acproj] theorem quot_obj : (l.quot h g).obj = l.obj.quot (l.rel_sat h g) := rfl
@[acproj] theorem quot_fiber : (l.quot h g).fiber = l.fiber.quot h := rfl

@[xfer] theorem rel_proj :
    l.relHom (l.quot h g) (X.proj S g) (x.proj s (l.good_of_rel h g)) :=
  l.obj.rel_proj (l.rel_sat h g)

theorem quot_id :
    (id X).quot (s := S) (id_cut S) g = id _ :=
  ext (AddFun.Link.quot_id _)

theorem quot_comp (k : H.Link x a) (l : F.Link X x) {t}
    (hk : k.fiber.relCut s t) (h : l.fiber.relCut S s) (g : X.Good S) :
    (k.quot hk (l.good_of_rel h g)).comp (l.quot h g) =
      (k.comp l).quot (h.trans hk) g :=
  ext_fiber (AddFun.Link.quot_comp _ _ hk h)

end Link

end OAI.NumberTheory.BSD.AC.Map
