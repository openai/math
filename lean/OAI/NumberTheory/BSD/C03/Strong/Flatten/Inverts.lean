module
public import OAI.NumberTheory.BSD.C03.Transport.Nary

/-!
# Arrays of bundle arrows that go to isomorphisms

For use in genuine presentations of iterated limits.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology Function

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ i, (A i).Tensor] [B.Tensor]
variable {X Y Z W : ∀ i, (A i).Bundle} {x y : B.Bundle}
variable (P : Transport u A B)

def Inverts (f : ∀ i, X i ⟶ᵦ Y i) : Prop :=
  ∃ (x : B.Bundle) (l : P.Link X x) (m : P.Link Y x), l.relHom m f x.id

theorem inverts_id (hx : UI u X) : P.Inverts (fun i => (X i).id) :=
  ⟨_, _, _, (P.root hx).rel_id⟩

namespace Inverts
variable {P} {f : ∀ i, X i ⟶ᵦ Y i}

theorem of_rel {l : P.Link X x} {m : P.Link Y y} {e : x ≅ᵦ y}
    (h : l.relHom m f e.hom) : P.Inverts f := by
  refine ⟨_, l, m.relink e.symm, ?_⟩
  simpa using ((m.rel_relink e.symm).hom.comp h)

theorem of_map (l : P.Link X x) (m : P.Link Y y) (h : Bijective (l.map m f).obj) :
    P.Inverts f :=
  of_rel (e := (l.map m f).toIso h) (l.rel_map m f)

variable (h : P.Inverts f)
include h

theorem ui_left : UI u X := by
  obtain ⟨_, l, _, _⟩ := h
  exact l.ui

theorem ui_right : UI u Y := by
  obtain ⟨_, _, m, _⟩ := h
  exact m.ui

theorem left (m : P.Link Y x) :
    ∃ l : P.Link X x, l.relHom m f x.id := by
  obtain ⟨z, l, n, k⟩ := h
  refine ⟨l.relink (n.change m), ?_⟩
  simpa using (n.rel_change m).hom.comp (k.comp (l.rel_relink (n.change m)).symm.hom)

theorem right (l : P.Link X x) :
    ∃ m : P.Link Y x, l.relHom m f x.id := by
  obtain ⟨z, n, m, k⟩ := h
  refine ⟨m.relink (n.change l), ?_⟩
  simpa using (m.rel_relink (n.change l)).hom.comp (k.comp (n.rel_change l).symm.hom)

theorem bijective (l : P.Link X x) (m : P.Link Y y) :
    Bijective (l.map m f).obj := by
  obtain ⟨n, hn⟩ := h.right l
  have e : l.relHom m f (n.change m).hom := by
    simpa using (n.rel_change m).hom.comp hn
  rw [e.eq]
  exact (n.change m).obj.bijective

theorem trans {g : ∀ i, Y i ⟶ᵦ Z i} (k : P.Inverts g) :
    P.Inverts (fun i => g i ∘ᵦ f i) := by
  obtain ⟨_, l, m, hm⟩ := h
  obtain ⟨n, hn⟩ := k.right m
  exact ⟨_, l, n, hn.comp hm⟩

/-- Extension criterion when the generic links are chosen to identify
the given arrow with identity. -/
theorem has_iff
    {a : P.G.Link (fun i => (X i).fiber) x.fiber}
    {b : P.G.Link (fun i => (Y i).fiber) x.fiber}
    (hf : a.relHom b (fun i => (f i).fiber) x.fiber.id) :
    (∃ l : P.Link X x, l.fiber = a) ↔ (∃ m : P.Link Y x, m.fiber = b) := by
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨m, hm⟩ := h.right l
    exact ⟨m, Stage.Transport.Link.eq_of_epi hm.fiber hf surjective_id⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨l, hl⟩ := h.left m
    exact ⟨l, Stage.Transport.Link.eq_of_mono hl.fiber hf injective_id⟩

theorem prodMap {g : ∀ i, Z i ⟶ᵦ W i} (k : P.Inverts g) :
    P.Inverts (fun i => (f i).prodMap (g i)) := by
  obtain ⟨_, l, m, hl⟩ := h
  obtain ⟨_, n, p, hn⟩ := k
  exact ⟨_, l.prod n, m.prod p, hl.prodMap hn⟩

theorem tens {g : ∀ i, Z i ⟶ᵦ W i} (k : P.Inverts g) :
    P.Inverts (fun i => (f i).tens (g i)) := by
  obtain ⟨_, l, m, hl⟩ := h
  obtain ⟨_, n, p, hn⟩ := k
  refine ⟨_, l.tens n, m.tens p, ?_⟩
  simpa using hl.tens hn

omit h

theorem piMap {α : Type} [Finite α]
    {X Y : α → ∀ i, (A i).Bundle} {f : ∀ a i, X a i ⟶ᵦ Y a i}
    (h : ∀ a, P.Inverts (f a)) :
    P.Inverts (fun i => .piMap (fun a => f a i)) := by
  unfold Inverts at h
  choose x l m r using h
  refine ⟨_, .pi l, .pi m, ?_⟩
  exact Link.rel_piMap r

theorem tensor {α : Type*} [Finite α]
    {X Y : α → ∀ i, (A i).Bundle} {f : ∀ a i, X a i ⟶ᵦ Y a i}
    (h : ∀ a, P.Inverts (f a)) :
    P.Inverts (fun i => .tensor (fun a => f a i)) := by
  unfold Inverts at h
  choose x l m r using h
  refine ⟨_, .tensor l, .tensor m, ?_⟩
  simpa only [Bundle.tensor_id] using Link.relHom.tensor r

end Inverts

theorem inverts_of_iso (hx : UI u X) (e : ∀ i, X i ≅ᵦ Y i) :
    P.Inverts (fun i => (e i).hom) :=
  .of_rel ((P.root hx).rel_move e (.refl _)).hom

end OAI.NumberTheory.BSD.AC.Transport
