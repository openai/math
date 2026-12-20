module
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Twist
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.Form.Maps

/-!
# Transport on forms

Correspondence predicate `P.relForm g` on forms (family, target) for
a given generic link g. This is just an unbundled version of Links.

* `l.form`: correspondence for a Link.
* `h.link`: Link on representing bundles from corresponding forms.
* `P.ofForm`: Link on arbitrary bundles from correspondence of their forms.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

variable {V W : ∀ i, (A i).G.Obj} {v w : B.G.Obj}

/-- Correspondence of forms along a generic link. -/
def relForm (g : P.G.Link V v) (F : ∀ i, (A i).Form (V i)) (f : B.Form v) : Prop :=
  ∃ l : P.Link (fun i => (F i).bundle) f.bundle, l.fiber = g

variable {g : P.G.Link V v} {g' : P.G.Link W w}
variable {F : ∀ i, (A i).Form (V i)} {f : B.Form v}
variable {F' : ∀ i, (A i).Form (W i)} {f' : B.Form w}

namespace relForm
variable {P}

@[implicit_reducible] def link (h : P.relForm g F f) : P.Link (fun i => (F i).bundle) f.bundle :=
  h.choose.copy g h.choose_spec

@[acproj] theorem link_fiber (h : P.relForm g F f) : h.link.fiber = g := rfl

theorem tendsto_mass (h : P.relForm g F f) :
    Tendsto (fun i => (F i).mass) u (𝓝 f.mass) :=
  h.link.tendsto_mass

theorem integral_eventually (h : P.relForm g F f) (k : P.relForm g' F' f')
    {a : ∀ i, V i ⟶ₒ W i} {b : v ⟶ₒ w} (ha : g.relHom g' a b)
    (hi : ∀ᶠ i in (u : Filter ι), (F i).Integral (F' i) (a i)) :
    f.Integral f' b := by
  rw [← ha.eq]
  exact h.link.map_integral_eventually k.link a hi

theorem le_eventually {G : ∀ i, (A i).Form (V i)} {f' : B.Form v}
    (h : P.relForm g F f) (k : P.relForm g G f')
    (hle : ∀ᶠ i in (u : Filter ι), F i ≤ G i) : f ≤ f' :=
  h.integral_eventually k g.rel_id hle

theorem integral (h : P.relForm g F f) (k : P.relForm g' F' f')
    {a : ∀ i, V i ⟶ₒ W i} {b : v ⟶ₒ w} (ha : g.relHom g' a b)
    (hi : ∀ i, (F i).Integral (F' i) (a i)) :
    f.Integral f' b := by
  rw [← ha.eq]
  exact h.link.map_integral k.link a hi

theorem le {G : ∀ i, (A i).Form (V i)} {f' : B.Form v}
    (h : P.relForm g F f) (k : P.relForm g G f') (hle : ∀ i, F i ≤ G i) : f ≤ f' :=
  h.integral k g.rel_id hle

theorem unique {f' : B.Form v} (h : P.relForm g F f) (k : P.relForm g F f') : f = f' :=
  (h.le k (fun _ => le_rfl)).antisymm (k.le h (fun _ => le_rfl))

end relForm

variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}

@[xfer]
theorem Link.form {P : Transport u A B} (l : P.Link X x) :
    P.relForm l.fiber (fun i => (X i).form) x.form :=
  ⟨l.moveTo (fun i => (X i).bundleIso) x.bundleIso l.fiber l.fiber.rel_refl, rfl⟩

variable (X x) (k : P.G.Link (fun i => (X i).fiber) x.fiber)

@[implicit_reducible]
def ofForm (h : P.relForm k (fun i => (X i).form) x.form) : P.Link X x :=
  h.link.moveTo (fun i => (X i).bundleIso.symm) x.bundleIso.symm k k.rel_refl.symm

@[acproj] theorem ofForm_fiber (h : P.relForm k (fun i => (X i).form) x.form) :
    (P.ofForm X x k h).fiber = k := rfl

theorem has_form (g : P.G.Link V v) (h : UI u (fun i => (F i).bundle)) :
    ∃ f, P.relForm g F f := by
  let l := P.imageLink h (P.C.root (P.adm_ui h)) g
  have H := l.form
  rw [funext fun i => (F i).bundle_form] at H
  exact ⟨_, H⟩

variable {P}

@[xfer]
theorem relForm.transport (h : P.relForm g F f)
    {e : ∀ i, V i ≅ₒ W i} {e' : v ≅ₒ w} (he : g.relIso g' e e') :
    P.relForm g' (fun i => (F i).transport (e i)) (f.transport e') :=
  (h.link.moveTo (fun i => (F i).bundle.transportIso (e i))
    (f.bundle.transportIso e') g' he).form

@[xfer]
theorem relForm.tens (h : P.relForm g F f) (k : P.relForm g' F' f') :
    P.relForm (g.tens g') (fun i => (F i).tens (F' i)) (f.tens f') :=
  (h.link.tens k.link).form

variable {L : ∀ i, (A i).Form (A i).G.unit} {M : B.Form B.G.unit}
variable (h : P.relForm P.G.unitLink L M)

namespace Link
variable {X x} (l : P.Link X x)

@[implicit_reducible, xfer]
def twForm (h : P.relForm P.G.unitLink L M) :
    P.Link (fun i => (L i).tw (X i)) (M.tw x) where
  ui := P.stable.iso (h.link.tens l).ui (fun i => (L i).twIso (X i))
  obj := h.link.obj.tens l.obj
  fiber := l.fiber
  comm := (h.link.tens l).comm.of_surjective (h.link.tens l).obj.rel_id
    l.fiber.rel_unitLeft.hom (fun i => ((L i).twIso (X i)).comm.hom)
    (M.twIso x).comm.hom x.fiber.unitLeft.surjective

@[acproj] theorem twForm_obj : (l.twForm h).obj = h.link.obj.tens l.obj := rfl
@[acproj] theorem twForm_fiber : (l.twForm h).fiber = l.fiber := rfl

@[xfer]
theorem rel_twIso :
    (h.link.tens l).relIso (l.twForm h) (fun i => (L i).twIso (X i)) (M.twIso x) :=
  (h.link.tens l).obj.rel_id

end Link

include h in
@[xfer]
theorem relForm.twist (k : P.relForm g F f) :
    P.relForm g (fun i => (L i).twist (F i)) (M.twist f) :=
  (k.link.twForm h).form

end Transport
end OAI.NumberTheory.BSD.AC
