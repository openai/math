module

public import OAI.NumberTheory.BSD.C06.Split.MulRel
public import OAI.NumberTheory.BSD.C06.Split.Edges
public import OAI.NumberTheory.BSD.C06.Split.Wire
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Triangle relations and exact cocycles

On a triangle of objects X,Y,Z (that is, on `(X⊗Y)⊗Z`), a triangle
of edge labels u,v,w is said to obey the triangle relation
if u·v=w as compatible measurements. A cocycle is an edge label
which obeys the triangle relation with itself.

## Main results

* Invariants, subquotients: e.g. `Triangle.preserves`, `Triangle.of_injective`.
* AddFun actions on triangles, cocycles, and splittings.
* `coboundary_eq_iff` (characterization by multiplication relation).
* `SplitsLabel` and `MapsSplit` functoriality.

This file: all statements exact, not asymptotic.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD

variable {K : Type*} [MeasurableSpace K] [Group K]
variable {C D E : Stage}
variable [C.Full] [C.Tensor] [C.TensorVol] [D.Full] [D.Tensor] [D.TensorVol]
variable [E.Full] [E.Tensor] [E.TensorVol]
variable {X Y Z : C.Obj}
variable {u : Label (X ⊗ₒ Y).Cut K} {v : Label (Y ⊗ₒ Z).Cut K} {w : Label (X ⊗ₒ Z).Cut K}
variable {a : Label (X ⊗ₒ X).Cut K}

omit [C.TensorVol] [D.TensorVol] in
/-- An edge label splits after F. -/
def OAI.NumberTheory.ShaFiniteness.Stage.AddFun.SplitsLabel (F : AddFun C D) [F.Monoidal]
    (a : Label (X ⊗ₒ X).Cut K) : Prop :=
  (((F.root X).tens (F.root X)).label a).IsSplit

namespace OAI.NumberTheory.BSD.Label

omit [C.TensorVol] in
theorem Triangle.mulRel (h : Triangle u v w) :
    MulRel (u.edge12 Z) (v.edge23 X) (w.edge13 Y) := h

omit [C.TensorVol] in
theorem IsCocycle.triangle (h : a.IsCocycle) : Triangle a a a := h

end OAI.NumberTheory.BSD.Label

variable [StandardBorelSpace K] [MeasurableMul₂ K]

namespace OAI.NumberTheory.BSD.Label
namespace Triangle

variable {R : X.Cut} {S : Y.Cut} {T : Z.Cut}

theorem preserves (h : Triangle u v w) (hY : 0 < Y.vol)
    (hu : u.Preserves (R ⊗ₛ ⊤)) (hv : v.Preserves (⊤ ⊗ₛ T)) :
    w.Preserves (R ⊗ₛ T) :=
  (edge13_preserves_tens_iff hY).mp
    (h.mulRel.preserves (hu.left T) (hv.edge23_tens R))

theorem preserves_left [MeasurableInv K] (h : Triangle u v w) (hZ : 0 < Z.vol)
    (hv : v.Preserves (S ⊗ₛ ⊤)) (hw : w.Preserves (R ⊗ₛ ⊤)) :
    u.Preserves (R ⊗ₛ S) :=
  (left_preserves_iff hZ).mp
    (h.mulRel.preserves_left (hv.edge23_tens R) (hw.edge13_tens S))

theorem preserves_right [MeasurableInv K] (h : Triangle u v w) (hX : 0 < X.vol)
    (hu : u.Preserves (⊤ ⊗ₛ S)) (hw : w.Preserves (⊤ ⊗ₛ T)) :
    v.Preserves (S ⊗ₛ T) :=
  (edge23_preserves_tens_iff hX).mp
    (h.mulRel.preserves_right (hu.left T) (hw.edge13_tens S))

variable {X' Y' Z' : C.Obj}
variable {u' : Label (X' ⊗ₒ Y').Cut K} {v' : Label (Y' ⊗ₒ Z').Cut K} {w' : Label (X' ⊗ₒ Z').Cut K}
variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {k : Z ⟶ₒ Z'}

theorem of_injective (h : Triangle u' v' w')
    (hf : Function.Injective f) (hg : Function.Injective g) (hk : Function.Injective k)
    (hu : u.Intertwines (f ⊗ₕ g) u') (hv : v.Intertwines (g ⊗ₕ k) v')
    (hw : w.Intertwines (f ⊗ₕ k) w') :
    Triangle u v w := by
  have := C.tensorFlat_of_vol
  exact h.mulRel.of_injective
    (Obj.Hom.tens_injective (Obj.Hom.tens_injective hf hg) hk)
    (hu.edge12 k) (hv.edge23 f) (hw.edge13 g)

theorem of_surjective (h : Triangle u v w)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hk : Function.Surjective k)
    (hu : u.Intertwines (f ⊗ₕ g) u') (hv : v.Intertwines (g ⊗ₕ k) v')
    (hw : w.Intertwines (f ⊗ₕ k) w') :
    Triangle u' v' w' := by
  exact h.mulRel.of_surjective
    (Obj.Hom.tens_surjective (Obj.Hom.tens_surjective hf hg) hk)
    (hu.edge12 k) (hv.edge23 f) (hw.edge13 g)

end Triangle
end OAI.NumberTheory.BSD.Label

theorem OAI.NumberTheory.BSD.Label.coboundary_eq_iff [MeasurableInv K] (r : Label X.Cut K) :
    r.coboundary = a ↔ Label.MulRel (r.left X) a (r.right X) :=
  (r.comm_left_right r).solveRight_iff

variable {F : AddFun C D} [F.RExact] [F.Scaling] [F.Monoidal]
variable {x y z : D.Obj} {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {b : Label (x ⊗ₒ x).Cut K}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relLabel

variable {u' : Label (x ⊗ₒ y).Cut K} {v' : Label (y ⊗ₒ z).Cut K} {w' : Label (x ⊗ₒ z).Cut K}

theorem triangle (hu : (l.tens m).relLabel u u')
    (hv : (m.tens n).relLabel v v') (hw : (l.tens n).relLabel w w')
    (h : Label.Triangle u v w) : Label.Triangle u' v' w' :=
  (hu.edge12 n).mulRel (hv.edge23 l) (hw.edge13 m) h

theorem triangle_iff [F.Faithful] (hu : (l.tens m).relLabel u u')
    (hv : (m.tens n).relLabel v v') (hw : (l.tens n).relLabel w w') :
    Label.Triangle u' v' w' ↔ Label.Triangle u v w :=
  (hu.edge12 n).mulRel_iff (hv.edge23 l) (hw.edge13 m)

theorem isCocycle (h : (l.tens l).relLabel a b) (ha : a.IsCocycle) : b.IsCocycle :=
  h.triangle h h ha

theorem isCocycle_iff [F.Faithful] (h : (l.tens l).relLabel a b) :
    b.IsCocycle ↔ a.IsCocycle :=
  h.triangle_iff h h

variable [MeasurableInv K]

@[xfer] theorem coboundary {r : Label X.Cut K} {r' : Label x.Cut K}
    (h : l.relLabel r r') :
    (l.tens l).relLabel r.coboundary r'.coboundary :=
  ((h.left l).pair (h.right l) (r.comm_left_right r)).map
    (measurable_fst.inv.mul measurable_snd)

theorem isSplit (h : (l.tens l).relLabel a b) (ha : a.IsSplit) : b.IsSplit := by
  obtain ⟨r, rfl⟩ := ha
  exact ⟨_, (l.rel_label r).coboundary.unique h⟩

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relLabel

namespace OAI.NumberTheory.BSD.Label

variable {X' Y' Z' : C.Obj}

omit [C.TensorVol] in
theorem rel_iso_tens {α : Type*} [MeasurableSpace α] (r : Label (X ⊗ₒ Y).Cut α)
    (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (e.toLink.tens d.toLink).relLabel r (r.iso (e.tens d)) := by
  rw [← Obj.Iso.toLink_tens]
  exact r.rel_iso _

theorem Triangle.iso (h : Triangle u v w) (e : X ≅ₒ X') (d : Y ≅ₒ Y') (g : Z ≅ₒ Z') :
    Triangle (u.iso (e.tens d)) (v.iso (d.tens g)) (w.iso (e.tens g)) :=
  (u.rel_iso_tens e d).triangle (v.rel_iso_tens d g) (w.rel_iso_tens e g) h

theorem IsCocycle.iso (h : a.IsCocycle) (e : X ≅ₒ X') :
    (a.iso (e.tens e)).IsCocycle :=
  h.triangle.iso e e e

variable [MeasurableInv K]

theorem coboundary_iso (r : Label X.Cut K) (e : X ≅ₒ X') :
    (r.iso e).coboundary = r.coboundary.iso (e.tens e) :=
  (r.rel_iso e).coboundary.unique (r.coboundary.rel_iso_tens e e)

theorem IsSplit.iso (h : a.IsSplit) (e : X ≅ₒ X') :
    (a.iso (e.tens e)).IsSplit :=
  (a.rel_iso_tens e e).isSplit h

end OAI.NumberTheory.BSD.Label

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

/-! ## Splitting after a functor -/

variable [MeasurableInv K]

section
omit [C.TensorVol]

namespace Link

variable {x' : D.Obj} {l' : F.Link X x'} {b' : Label (x' ⊗ₒ x').Cut K}

private theorem relLabel.isSplit_of (h : (l.tens l).relLabel a b)
    (h' : (l'.tens l').relLabel a b') (hs : b.IsSplit) : b'.IsSplit := by
  have hic := h.iso ((l.rel_change l').tens (l.rel_change l'))
  rw [Obj.Iso.refl_tens_refl, Label.iso_refl] at hic
  rw [← hic.unique h']
  exact hs.iso _

theorem relLabel.isSplit_iff_splitsLabel (h : (l.tens l).relLabel a b) :
    b.IsSplit ↔ F.SplitsLabel a :=
  ⟨h.isSplit_of (rel_label ..), (rel_label ..).isSplit_of h⟩

end Link

theorem SplitsLabel.link (h : F.SplitsLabel a) (l : F.Link X x) :
    ((l.tens l).label a).IsSplit :=
  ((l.tens l).rel_label a).isSplit_iff_splitsLabel.mpr h

theorem SplitsLabel.congr (h : F.SplitsLabel a) {G : AddFun C D} [G.Monoidal]
    {e : F.NatIso G} (he : e.IsMonoidal) : G.SplitsLabel a := by
  have hl := h.link ((G.root X).pull e)
  rw [← Link.tens_pull _ _ he, Link.pull_label] at hl
  exact hl

theorem SplitsLabel.iso (h : F.SplitsLabel a) (e : X ≅ₒ Y) :
    F.SplitsLabel (a.iso (e.tens e)) :=
  (((F.root X).tens (F.root X)).rel_label a |>.iso
    ((F.root_rel_mapIso e).tens (F.root_rel_mapIso e))).isSplit_iff_splitsLabel.mp
    (Label.IsSplit.iso h _)

omit [D.TensorVol] in
theorem splitsLabel_comp_iff (h : (l.tens l).relLabel a b)
    (G : AddFun D E) [G.RExact] [G.Scaling] [G.Monoidal] :
    (G.comp F).SplitsLabel a ↔ G.SplitsLabel b := by
  have r := h.trans (((G.root x).tens (G.root x)).rel_label b)
  rw [Link.tens_comp] at r
  exact r.isSplit_iff_splitsLabel.symm

theorem SplitsLabel.post (h : F.SplitsLabel a)
    (G : AddFun D E) [G.RExact] [G.Scaling] [G.Monoidal] :
    (G.comp F).SplitsLabel a :=
  (splitsLabel_comp_iff (((F.root X).tens (F.root X)).rel_label a) G).mpr
    (Link.rel_label .. |>.isSplit h)

omit [D.TensorVol] [F.RExact] [F.Scaling]
    [StandardBorelSpace K] [MeasurableMul₂ K] [MeasurableInv K] in
theorem MapsSplit.splitsLabel (h : F.MapsSplit K) (ha : a.IsCocycle) :
    F.SplitsLabel a :=
  h X a ha

theorem MapsSplit.link (h : F.MapsSplit K) (l : F.Link X x) (ha : a.IsCocycle) :
    ((l.tens l).label a).IsSplit :=
  (h.splitsLabel ha).link l

theorem MapsSplit.congr (h : F.MapsSplit K) {G : AddFun C D} [G.Monoidal]
    {e : F.NatIso G} (he : e.IsMonoidal) : G.MapsSplit K :=
  fun _ _ ha => (h.splitsLabel ha).congr he

theorem MapsSplit.post (h : F.MapsSplit K)
    (G : AddFun D E) [G.RExact] [G.Scaling] [G.Monoidal] :
    (G.comp F).MapsSplit K :=
  fun _ _ ha => (h.splitsLabel ha).post G

end

theorem MapsSplit.pre (h : F.MapsSplit K)
    (G : AddFun E C) [G.RExact] [G.Scaling] [G.Monoidal] :
    (F.comp G).MapsSplit K := by
  intro X a ha
  have r := ((G.root X).tens (G.root X)).rel_label a
  exact (splitsLabel_comp_iff r F).mpr (h.splitsLabel (r.isCocycle ha))

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
