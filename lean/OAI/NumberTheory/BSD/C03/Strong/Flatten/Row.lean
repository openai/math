module

public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Ops
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Inverts
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.AC.Transport.Flatten

variable {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
variable {A : Sigma κ → AC} {B : ι → AC} {C : AC}
variable [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
variable {P : Transport u B C}
variable {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}
variable {R : Transport (uSum u v) A C}
variable {X X' : ∀ k, (A k).Bundle} {Y Y' : ∀ i, (B i).Bundle} {x x' : C.Bundle}
variable (f : P.Flatten Q R)

variable (g : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (Y i).fiber)

structure Witness (_f : P.Flatten Q R) (X : ∀ k, (A k).Bundle) (Y : ∀ i, (B i).Bundle)
    (g : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (Y i).fiber) where
  M : ∀ k, (A k).Bundle
  T : ∀ k, (A k).Bundle
  p : ∀ k, M k ⟶ᵦ X k
  q : ∀ k, M k ⟶ᵦ T k
  invP : R.Inverts p
  invQ : R.Inverts q
  m : ∀ i, (Q i).G.Link (fun j => (M ⟨i,j⟩).fiber) (Y i).fiber
  t : ∀ i, (Q i).Link (fun j => T ⟨i,j⟩) (Y i)
  pRows : ∀ᶠ i in (u : Filter ι),
    (m i).relHom (g i) (fun j => (p ⟨i,j⟩).fiber) (Y i).fiber.id
  qRows : ∀ᶠ i in (u : Filter ι),
    (m i).relHom (t i).fiber (fun j => (q ⟨i,j⟩).fiber) (Y i).fiber.id

/-- A row presentation via a span as above. -/
def Row (X : ∀ k, (A k).Bundle) (Y : ∀ i, (B i).Bundle)
    (g : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (Y i).fiber) : Prop :=
  Nonempty (f.Witness X Y g)

theorem row_of_genuine (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) (hx : UI (uSum u v) X) :
    f.Row X Y (fun i => (l i).fiber) :=
  ⟨⟨X, X, _, _, R.inverts_id hx, R.inverts_id hx, fun i => (l i).fiber, l,
    .of_forall fun i => (l i).fiber.rel_id, .of_forall fun i => (l i).fiber.rel_id⟩⟩

theorem row_of_outer (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) (hy : UI u Y) :
    f.Row X Y (fun i => (l i).fiber) :=
  f.row_of_genuine l (ui_flat l (P.root hy))

theorem row_unit :
    f.Row (fun k => (A k).unit) (fun i => (B i).unit) (fun i => (Q i).G.unitLink) :=
  f.row_of_outer (X := fun k => (A k).unit) (fun i => (Q i).unit) P.unit.ui

variable {g}

private theorem rel_id_of_rows
    {M : ∀ k, (A k).Bundle} (p : ∀ k, M k ⟶ᵦ X k)
    {m : ∀ i, (Q i).G.Link (fun j => (M ⟨i,j⟩).fiber) (Y i).fiber}
    (h : ∀ᶠ i in (u : Filter ι),
      (m i).relHom (g i) (fun j => (p ⟨i,j⟩).fiber) (Y i).fiber.id)
    {z} (b : P.G.Link (fun i => (Y i).fiber) z) :
    (f.G.link m b).relHom (f.G.link g b) (fun k => (p k).fiber) z.id :=
  f.G.relHom (fun i => (m i).rel_map (g i) _)
    (P.limit.hom_congr b.rel_id (h.mono fun _ hi => hi.eq.symm))

namespace Witness
variable {f} (w : f.Witness X Y g) {z} (b : P.G.Link (fun i => (Y i).fiber) z)

theorem rel_p :
    (f.G.link w.m b).relHom (f.G.link g b) (fun k => (w.p k).fiber) z.id :=
  f.rel_id_of_rows w.p w.pRows b

theorem rel_q :
    (f.G.link w.m b).relHom (f.G.link (fun i => (w.t i).fiber) b)
      (fun k => (w.q k).fiber) z.id :=
  f.rel_id_of_rows w.q w.qRows b

end Witness

namespace Row
variable {f} (h : f.Row X Y g)
include h

theorem ui : UI (uSum u v) X := by
  obtain ⟨w⟩ := h
  exact w.invP.ui_right

theorem ui_outer : UI u Y := by
  obtain ⟨w⟩ := h
  obtain ⟨_, ⟨r⟩⟩ := R.has w.invQ.ui_right
  exact Flatten.ui_outer w.t r

theorem has_link (b : P.G.Link (fun i => (Y i).fiber) x.fiber) :
    (∃ r : R.Link X x, r.fiber = f.G.link g b) ↔
    ∃ l : P.Link Y x, l.fiber = b := by
  obtain ⟨w⟩ := h
  exact (w.invP.has_iff (w.rel_p b)).symm.trans <|
    (w.invQ.has_iff (w.rel_q b)).trans <| f.has_link w.t b

def link (h : f.Row X Y g) (b : P.Link Y x) : R.Link X x :=
  let k := (h.has_link b.fiber).mpr ⟨b, rfl⟩
  k.choose.copy _ k.choose_spec

theorem link_fiber (b : P.Link Y x) : (h.link b).fiber = f.G.link g b.fiber := rfl

variable {g' : ∀ i, (Q i).G.Link (fun j => (X' ⟨i,j⟩).fiber) (Y' i).fiber}

theorem of_inverts {g' : ∀ i, (Q i).G.Link (fun j => (X' ⟨i,j⟩).fiber) (Y i).fiber}
    (p : ∀ k, X k ⟶ᵦ X' k) (hp : R.Inverts p)
    (e : ∀ᶠ i in (u : Filter ι),
      (g i).relHom (g' i) (fun j => (p ⟨i,j⟩).fiber) (Y i).fiber.id) :
    f.Row X' Y g' := by
  obtain ⟨w⟩ := h
  exact ⟨{
    w with
    p k := p k ∘ᵦ w.p k
    invP := w.invP.trans hp
    pRows := by
      filter_upwards [e, w.pRows] with i hi hw
      exact hi.comp hw
  }⟩

theorem relink (e : ∀ i, Y i ≅ᵦ Y' i) :
    f.Row X Y' (fun i => (g i).relink (e i).fiber) := by
  obtain ⟨w⟩ := h
  exact ⟨{
    w with
    m i := (w.m i).relink (e i).fiber
    t i := (w.t i).relink (e i)
    pRows := by
      filter_upwards [w.pRows] with i hi
      simpa using! (((g i).rel_relink (e i).fiber).hom.comp
        (hi.comp ((w.m i).rel_relink (e i).fiber).symm.hom))
    qRows := by
      filter_upwards [w.qRows] with i hi
      simpa using! (((w.t i).rel_relink (e i)).hom.fiber.comp
        (hi.comp ((w.m i).rel_relink (e i).fiber).symm.hom))
  }⟩

theorem of_iso (e : ∀ k, X k ≅ᵦ X' k) (d : ∀ i, Y i ≅ᵦ Y' i)
    (he : ∀ᶠ i in (u : Filter ι),
      (g i).relIso (g' i) (fun j => (e ⟨i,j⟩).fiber) (d i).fiber) :
    f.Row X' Y' g' := by
  refine (h.relink d).of_inverts _ (R.inverts_of_iso h.ui e) ?_
  filter_upwards [he] with i hi
  simpa using! hi.hom.comp ((g i).rel_relink (d i).fiber).symm.hom

theorem link_inj {b c : P.Link Y x} : h.link b = h.link c ↔ b = c :=
  ⟨fun e => Link.ext_fiber (f.G.link_inj.mp <| congrArg Link.fiber e), by rintro rfl; rfl⟩

theorem link_relink (b : P.Link Y x) (e : x ≅ᵦ x') :
    h.link (b.relink e) = (h.link b).relink e :=
  Link.ext_fiber (f.G.link_relink ..)

/-- Given inner generic links (with Row) and flat bundle link, factor to a unique
compatible outer bundle link. -/
theorem exists_factor (r : R.Link X x) :
    ∃ b : P.Link Y x, h.link b = r := by
  obtain ⟨z, ⟨b⟩⟩ := P.has h.ui_outer
  let c := h.link b
  let e := c.change r
  refine ⟨b.relink e, ?_⟩
  rw [h.link_relink]
  exact Link.ext (Stage.Transport.Link.eq_of_epi
    (c.rel_relink e).hom.obj (c.rel_change r).hom.obj e.obj.surjective)

def factor (h : f.Row X Y g) (r : R.Link X x) : P.Link Y x :=
  (h.exists_factor r).choose

@[simp] theorem link_factor (r : R.Link X x) : h.link (h.factor r) = r :=
  (h.exists_factor r).choose_spec

@[simp] theorem factor_link (b : P.Link Y x) : h.factor (h.link b) = b :=
  h.link_inj.mp (h.link_factor _)

theorem relHom_iff (h' : f.Row X' Y' g')
    {b : P.Link Y x} {c : P.Link Y' x'}
    {p : ∀ k, X k ⟶ᵦ X' k} {q : ∀ i, Y i ⟶ᵦ Y' i} {r : x ⟶ᵦ x'}
    (hp : ∀ᶠ i in (u : Filter ι),
      (g i).relHom (g' i) (fun j => (p ⟨i,j⟩).fiber) (q i).fiber) :
    (h.link b).relHom (h'.link c) p r ↔ b.relHom c q r := by
  rw [Link.relHom_iff_fiber, Link.relHom_iff_fiber, link_fiber, link_fiber,
    f.G.relHom_iff (fun i => (g i).rel_map (g' i) _)]
  exact ⟨fun hm => P.limit.hom_congr hm (hp.mono fun _ hi => hi.eq),
    fun hm => P.limit.hom_congr hm (hp.mono fun _ hi => hi.eq.symm)⟩

theorem prod (h' : f.Row X' Y' g') :
    f.Row (fun k => X k ×ᵦ X' k) (fun i => Y i ×ᵦ Y' i)
      (fun i => (g i).prod (g' i)) := by
  obtain ⟨w⟩ := h
  obtain ⟨w'⟩ := h'
  exact ⟨{
    M k := w.M k ×ᵦ w'.M k
    T k := w.T k ×ᵦ w'.T k
    p k := (w.p k).prodMap (w'.p k)
    q k := (w.q k).prodMap (w'.q k)
    invP := w.invP.prodMap w'.invP
    invQ := w.invQ.prodMap w'.invQ
    m i := (w.m i).prod (w'.m i)
    t i := (w.t i).prod (w'.t i)
    pRows := by
      filter_upwards [w.pRows, w'.pRows] with i hi hi'
      exact hi.prodMap hi'
    qRows := by
      filter_upwards [w.qRows, w'.qRows] with i hi hi'
      exact hi.prodMap hi'
  }⟩

theorem tens (h' : f.Row X' Y' g') :
    f.Row (fun k => X k ⊗ᵦ X' k) (fun i => Y i ⊗ᵦ Y' i)
      (fun i => (g i).tens (g' i)) := by
  obtain ⟨w⟩ := h
  obtain ⟨w'⟩ := h'
  exact ⟨{
    M k := w.M k ⊗ᵦ w'.M k
    T k := w.T k ⊗ᵦ w'.T k
    p k := (w.p k).tens (w'.p k)
    q k := (w.q k).tens (w'.q k)
    invP := w.invP.tens w'.invP
    invQ := w.invQ.tens w'.invQ
    m i := (w.m i).tens (w'.m i)
    t i := (w.t i).tens (w'.t i)
    pRows := by
      filter_upwards [w.pRows, w'.pRows] with i hi hi'
      simpa only [id_tens_id] using! hi.tens hi'
    qRows := by
      filter_upwards [w.qRows, w'.qRows] with i hi hi'
      simpa only [id_tens_id] using! hi.tens hi'
  }⟩

omit h

theorem pi {α : Type} [Finite α]
    {X : α → ∀ k, (A k).Bundle} {Y : α → ∀ i, (B i).Bundle}
    {g : ∀ a i, (Q i).G.Link (fun j => (X a ⟨i,j⟩).fiber) (Y a i).fiber}
    (h : ∀ a, f.Row (X a) (Y a) (g a)) :
    f.Row (fun k => .pi fun a => X a k) (fun i => .pi fun a => Y a i)
      (fun i => .pi fun a => g a i) := by
  let w a := Classical.choice (h a)
  exact ⟨{
    M k := .pi fun a => (w a).M k
    T k := .pi fun a => (w a).T k
    p k := .piMap fun a => (w a).p k
    q k := .piMap fun a => (w a).q k
    invP := .piMap fun a => (w a).invP
    invQ := .piMap fun a => (w a).invQ
    m i := .pi fun a => (w a).m i
    t i := .pi fun a => (w a).t i
    pRows := by
      filter_upwards [eventually_all.mpr fun a => (w a).pRows] with i hi
      exact Stage.Transport.Link.rel_piMap hi
    qRows := by
      filter_upwards [eventually_all.mpr fun a => (w a).qRows] with i hi
      exact Stage.Transport.Link.rel_piMap hi
  }⟩

theorem tensor {α : Type*} [Finite α]
    {X : α → ∀ k, (A k).Bundle} {Y : α → ∀ i, (B i).Bundle}
    {g : ∀ a i, (Q i).G.Link (fun j => (X a ⟨i,j⟩).fiber) (Y a i).fiber}
    (h : ∀ a, f.Row (X a) (Y a) (g a)) :
    f.Row (fun k => .tensor fun a => X a k) (fun i => .tensor fun a => Y a i)
      (fun i => .tensor fun a => g a i) := by
  let w a := Classical.choice (h a)
  exact ⟨{
    M k := .tensor fun a => (w a).M k
    T k := .tensor fun a => (w a).T k
    p k := .tensor fun a => (w a).p k
    q k := .tensor fun a => (w a).q k
    invP := .tensor fun a => (w a).invP
    invQ := .tensor fun a => (w a).invQ
    m i := .tensor fun a => (w a).m i
    t i := .tensor fun a => (w a).t i
    pRows := by
      filter_upwards [eventually_all.mpr fun a => (w a).pRows] with i hi
      simpa only [tensor_id] using! Stage.Transport.Link.rel_tensor hi
    qRows := by
      filter_upwards [eventually_all.mpr fun a => (w a).qRows] with i hi
      simpa only [tensor_id] using! Stage.Transport.Link.rel_tensor hi
  }⟩

end Row
end OAI.NumberTheory.BSD.AC.Transport.Flatten

/-!
# Existence of row presentations

Given inner generic links with some form available on each target,
we can choose forms exhibiting a row presentation (via taming).
-/

namespace OAI.NumberTheory.BSD.AC.Transport.Flatten

class RowAPI : Prop where
  exists_row
    {ι : Type} {κ : ι → Type} {u : Ultrafilter ι} {v : ∀ i, Ultrafilter (κ i)}
    {A : Sigma κ → AC} {B : ι → AC} {C : AC}
    [∀ k, (A k).Tensor] [∀ i, (B i).Tensor] [C.Tensor]
    {P : Transport u B C}
    {Q : ∀ i, Transport (v i) (fun j => A ⟨i, j⟩) (B i)}
    [∀ i, (Q i).IsLimit]
    {R : Transport (uSum u v) A C}
    (f : P.Flatten Q R)
    {X : ∀ k, (A k).Bundle} {y : ∀ i, (B i).G.Obj}
    (hx : UI (uSum u v) X)
    (g : ∀ i, (Q i).G.Link (fun j => (X ⟨i,j⟩).fiber) (y i))
    (hy : ∀ i, Nonempty ((B i).Form (y i))) :
    ∃ M : ∀ i, (B i).Form (y i), f.Row X (fun i => (M i).bundle) g

export RowAPI (exists_row)

end OAI.NumberTheory.BSD.AC.Transport.Flatten
