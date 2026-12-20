module

public import OAI.NumberTheory.BSD.C03.Form.Maps
public import OAI.NumberTheory.BSD.C03.Form.Prod
public import OAI.NumberTheory.BSD.C03.Form.Sub
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Twist
public import OAI.NumberTheory.BSD.C03.Strong.BundleOps
public import OAI.NumberTheory.BSD.C03.Strong.Tens

/-!
# Mapping forms

Use `F.relForm` with stage links on the generic side. When the forms come
from bundles this is equivalent to there being a bundle link with this
generic link; `F.ofForm` constructs one with *definitionally* given
generic link. For canonical bundles just use `h.link`.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} (F : Map A A')
variable {X Y : A.G.Obj} {x y : A'.G.Obj}
variable {B D : A.Bundle} {b d : A'.Bundle}
variable (g : F.G.Link X x) (L : A.Form X)

def mapForm : A'.Form x :=
  (F.bundle L.bundle).form.transport g.iso

def relForm (l : A'.Form x) : Prop :=
  F.mapForm g L = l

theorem rel_mapForm : F.relForm g L (F.mapForm g L) := rfl

theorem mapForm_form (B : A.Bundle) (g : F.G.Link B.fiber x) :
    F.mapForm g B.form = (F.bundle B).form.transport g.iso := by
  let e := (F.root B).mapIso (F.root B.form.bundle) B.bundleIso
  have he : e.fiber = .refl _ :=
    ((F.root B).rel_mapIso _ B.bundleIso).fiber.unique
      (by rw [B.bundleIso_fiber]; exact (F.root B).fiber.rel_refl)
  have t := e.form_transport
  rw [he, Form.transport_refl] at t
  exact congrArg (fun M => M.transport g.iso) t.symm

theorem Link.form {F} (l : Link (F : Map A A') B b) :
    F.relForm l.fiber B.form b.form :=
  (F.mapForm_form _ _).trans l.iso.form_transport

@[implicit_reducible] def ofForm (B : A.Bundle) (b : A'.Bundle)
    (g : F.G.Link B.fiber b.fiber) (h : F.relForm g B.form b.form) :
    F.Link B b :=
  let e := (F.bundle B).transportFormIso b g.iso ((F.mapForm_form B g).symm.trans h)
  { (F.root B).relink e with fiber := g }

@[simp] theorem ofForm_fiber (B : A.Bundle) (b : A'.Bundle)
    (g : F.G.Link B.fiber b.fiber) (h : F.relForm g B.form b.form) :
    (F.ofForm B b g h).fiber = g := rfl

theorem relForm_iff_link (B : A.Bundle) (b : A'.Bundle)
    (g : F.G.Link B.fiber b.fiber) :
    F.relForm g B.form b.form ↔ ∃ l : F.Link B b, l.fiber = g :=
  ⟨fun h => ⟨F.ofForm B b g h, rfl⟩, by rintro ⟨l, rfl⟩; exact l.form⟩

namespace relForm

variable {F g L} {l : A'.Form x}

theorem eq (h : F.relForm g L l) : F.mapForm g L = l := h

@[implicit_reducible] def link (h : F.relForm g L l) : F.Link L.bundle l.bundle :=
  F.ofForm _ _ g (by simpa only [Form.bundle_form] using h)

@[simp] theorem link_fiber (h : F.relForm g L l) : h.link.fiber = g := rfl

variable {k : F.G.Link Y y} {M : A.Form Y} {m : A'.Form y}

theorem integral (hl : F.relForm g L l) (hm : F.relForm k M m)
    {f f'} (h : g.relHom k f f') (hf : L.Integral M f) :
    l.Integral m f' :=
  hl.link.integral hm.link h hf

theorem le (hl : F.relForm g L l)
    {N n} (hn : F.relForm g N n) (h : L ≤ N) : l ≤ n :=
  hl.integral hn g.rel_id h

@[xfer] theorem transport (hl : F.relForm g L l) {e e'} (h : g.relIso k e e') :
    F.relForm k (L.transport e) (l.transport e') := by
  apply Eq.symm
  apply Form.transport_eq_iff.mpr
  exact ⟨hl.integral (F.rel_mapForm _ _) h.hom (L.integral_transport _),
    (F.rel_mapForm _ _).integral hl h.symm.hom (L.integral_transport_symm _)⟩

theorem mass_eq [F.PresDegree] (h : F.relForm g L l) : l.mass = L.mass :=
  h.link.mass_eq

theorem trans {H : Map A' A''} {z} {k : H.G.Link x z} {n}
    (hl : F.relForm g L l) (hn : H.relForm k l n) :
    (H.comp F).relForm (k.comp g) L n := by
  have h : (H.comp F).relForm (k.comp g) L.bundle.form n.bundle.form :=
    (hn.link.comp hl.link).form
  simpa only [Form.bundle_form] using h

end relForm

@[gcongr] theorem mapForm_mono {M : A.Form X} (h : L ≤ M) :
    F.mapForm g L ≤ F.mapForm g M :=
  (F.rel_mapForm g L).le (F.rel_mapForm g M) h

theorem mapForm_transport (k : F.G.Link Y y) (e : X ≅ₒ Y) :
    F.mapForm k (L.transport e) =
      (F.mapForm g L).transport (g.mapIso k e) :=
  (F.rel_mapForm g L).transport (g.rel_mapIso k e)

@[simp] theorem change_mapForm (k : F.G.Link X y) :
    (F.mapForm g L).transport (g.change k) = F.mapForm k L := by
  rw [mapForm, ← Form.transport_trans, g.change_iso]
  rfl

theorem comp_mapForm (H : Map A' A'') {z} (k : H.G.Link x z) :
    (H.comp F).mapForm (k.comp g) L = H.mapForm k (F.mapForm g L) :=
  (F.rel_mapForm g L).trans (H.rel_mapForm _ _)

theorem id_mapForm (L : A.Form X) : (id A).mapForm (.id X) L = L := by
  have h : (id A).mapForm (.id X) L.bundle.form = L.bundle.form :=
    (Link.id L.bundle).form
  simpa only [Form.bundle_form] using h

namespace Link

variable {F g} (l : F.Link B b) {e : B.fiber ≅ₒ X} {e' : b.fiber ≅ₒ x}
variable (h : l.fiber.relIso g e e')

@[xfer, implicit_reducible] def transport (h : l.fiber.relIso g e e') :
    F.Link (B.transport e) (b.transport e') where
  obj := l.obj
  fiber := g
  comm := l.comm.of_epi (B.transportIso e).comm.hom (b.transportIso e').comm.hom
    l.obj.rel_id h.hom e'.surjective

@[acproj] theorem transport_obj : (l.transport h).obj = l.obj := rfl
@[acproj] theorem transport_fiber : (l.transport h).fiber = g := rfl

@[xfer] theorem rel_transportIso :
    l.relIso (l.transport h) (B.transportIso e) (b.transportIso e') :=
  l.obj.rel_id

end Link

namespace relForm

variable {F g L} {l : A'.Form x} {k : F.G.Link Y y} {M : A.Form Y} {m : A'.Form y}

@[xfer] theorem prod (h : F.relForm g L l) (h' : F.relForm k M m) :
    F.relForm (g.prod k) (L.prod M) (l.prod m) :=
  (h.link.prod h'.link).form

variable {U : X.Cut} {u : x.Cut}

theorem good (h : F.relForm g L l) (w : g.relCut U u) (hu : L.Good U) :
    l.Good u :=
  h.link.good_of_rel w hu

@[xfer] theorem sub (h : F.relForm g L l) (w : g.relCut U u) (hu : L.Good U) :
    F.relForm (g.sub w) (L.sub U hu) (l.sub u (h.good w hu)) :=
  (h.link.sub w hu).form

@[xfer] theorem quot (h : F.relForm g L l) (w : g.relCut U u) (hu : L.Good U) :
    F.relForm (g.quot w) (L.quot U hu) (l.quot u (h.good w hu)) :=
  (h.link.quot w hu).form

@[xfer] theorem pi {ι : Type} [Finite ι] {X : ι → A.G.Obj} {x : ι → A'.G.Obj}
    {k : ∀ i, F.G.Link (X i) (x i)} {L : ∀ i, A.Form (X i)} {l : ∀ i, A'.Form (x i)}
    (h : ∀ i, F.relForm (k i) (L i) (l i)) :
    F.relForm (.pi k) (.pi L) (.pi l) :=
  (Link.pi fun i => (h i).link).form

variable [A.Tensor] [A'.Tensor] [F.Monoidal]

@[xfer] theorem unit : F.relForm F.G.unitLink A.unit.form A'.unit.form :=
  F.unitLink.form

@[xfer] theorem tens (h : F.relForm g L l) (h' : F.relForm k M m) :
    F.relForm (g.tens k) (L.tens M) (l.tens m) :=
  (h.link.tens h'.link).form

@[xfer] theorem pack {n : ℕ} {X : Fin n → A.G.Obj} {x : Fin n → A'.G.Obj}
    {k : ∀ i, F.G.Link (X i) (x i)} {L : ∀ i, A.Form (X i)} {l : ∀ i, A'.Form (x i)}
    (h : ∀ i, F.relForm (k i) (L i) (l i)) :
    F.relForm (.pack k) (.pack L) (.pack l) :=
  (Link.pack fun i => (h i).link).form

@[xfer] theorem tensor {ι : Type*} [Finite ι] {X : ι → A.G.Obj} {x : ι → A'.G.Obj}
    {k : ∀ i, F.G.Link (X i) (x i)} {L : ∀ i, A.Form (X i)} {l : ∀ i, A'.Form (x i)}
    (h : ∀ i, F.relForm (k i) (L i) (l i)) :
    F.relForm (.tensor k) (.tensor L) (.tensor l) :=
  (Link.tensor fun i => (h i).link).form

variable {V : A.Form A.G.unit} {v : A'.Form A'.G.unit}

@[implicit_reducible, xfer] def tw (h : F.relForm F.G.unitLink V v) (k : F.Link B b) :
    F.Link (V.tw B) (v.tw b) :=
  (h.link.tens k).transport k.fiber.rel_unitLeft

@[xfer] theorem twist (h : F.relForm F.G.unitLink V v) (w : F.relForm g L l) :
    F.relForm g (V.twist L) (v.twist l) :=
  (h.tw w.link).form

end relForm

end OAI.NumberTheory.BSD.AC.Map
