module

public import OAI.NumberTheory.Langlands.Fock.Mirror
public import OAI.NumberTheory.Langlands.Fock.Through

/-! Lifting families of arrows through a presentation of a functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Palette

open DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {V : Type} {wire : V → V → Type} {B D : DGCat.{0}} {b : Palette wire B}
    {t : b.Steps} {good : Enh B D → Prop}

/-- A presentation by enhancement. -/
structure View (good : Enh B D → Prop) (L : B.Obj ⥤ D.Obj) where
  repr : Enh B D
  valid : good repr
  iso : repr.h ≅ L

variable {L M N : B.Obj ⥤ D.Obj}

def Raises (p : View good L) (q : View good M) (u : ∀ X, L.obj X ⟶ M.obj X) : Prop :=
  ∃ α : p.repr ⟶ q.repr,
    ∀ X, Through (p.iso.app X) (q.iso.app X) (atV α X) (u X)

variable {p : View good L} {q : View good M} {r : View good N}
    {u v : ∀ X, L.obj X ⟶ M.obj X}

theorem Raises.comp {w : ∀ X, M.obj X ⟶ N.obj X}
    (h : Raises p q u) (k : Raises q r w) : Raises p r (fun X => u X ≫ w X) := by
  obtain ⟨α,a⟩ := h
  obtain ⟨β,b⟩ := k
  refine ⟨α ≫ β, fun X => ?_⟩
  rw [atV_comp]
  exact (a X).comp (b X)

theorem Raises.ext (d : Tested t good) (h : Raises p q u) (k : Raises p q v)
    (e : ∀ i, u (b.obj i) = v (b.obj i)) (X) : u X = v X := by
  obtain ⟨α,a⟩ := h
  obtain ⟨β,z⟩ := k
  have eq : α = β :=
    d.inj p.valid q.valid α β fun i =>
      (a _).unique (by rw [e i]; exact z _)
  subst β
  exact (a X).symm.unique (z X).symm

theorem View.map (p : View good L) {X Y} (f : X ⟶ Y) :
    Through (p.iso.app X) (p.iso.app Y) (p.repr.h.map f) (L.map f) :=
  p.iso.hom.naturality _

variable (p q)

/-- Lift a vertex comparison. -/
theorem Tested.raise_iso (d : Tested t good)
    (w : ∀ i, L.obj (b.obj i) ≅ M.obj (b.obj i))
    (nat : ∀ {i j} (a : t.edge i j),
      Through (w i) (w j) (L.map (t.arr a)) (M.map (t.arr a))) :
    ∃ e : L ≅ M, Raises p q e.hom.app ∧ ∀ i, e.hom.app (b.obj i) = (w i).hom := by
  obtain ⟨e,h⟩ := d.lift_iso p.valid q.valid
    (fun i => p.iso.app (b.obj i) ≪≫ w i ≪≫ (q.iso.app (b.obj i)).symm)
    (fun a => ((p.map _).trans ((nat a).trans (q.map _).symm)).eq)
  refine ⟨p.iso.symm ≪≫ underlyingIso e ≪≫ q.iso, ⟨e.hom,
    fun X => (Through.via (p.iso.app X).symm (q.iso.app X).symm (atV e.hom X)).symm⟩, ?_⟩
  intro i
  change (p.iso.app (b.obj i)).inv ≫ atV e.hom (b.obj i) ≫ (q.iso.app (b.obj i)).hom = _
  rw [h]
  simp

end OAI.NumberTheory.Langlands.Fock.Palette
