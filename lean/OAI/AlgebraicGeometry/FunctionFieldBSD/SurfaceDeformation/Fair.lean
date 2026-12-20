module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dock
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.SmoothFiber
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Panel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.BC

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {d : ℕ} {B : Base k}

/-- Everywhere on V. -/
def Fine {X S : Scheme} (s : X ⟶ S) (V : S.Opens) (n : ℕ) : Prop :=
  ∀ x, s x ∈ V → s.SmoothAt x ∧ s.rdim x = n

namespace Family

variable {S : Scheme.{0}}

/-- Good reduction on V. -/
structure Fair (M : Family S d) (V : S.Opens) : Prop where
  surface : Fine M.s V 2
  curve : Fine M.sD V 1

end Family

open Scheme.Hom

variable {X Y S T : Scheme.{0}} {s : X ⟶ S} {U V : S.Opens} {n : ℕ}

namespace Fine

lemma mono (h : Fine s U n) (le : V ≤ U) : Fine s V n := fun _ hx => h _ (le hx)

lemma bc (h : Fine s U n) {t : Y ⟶ T} {j : Y ⟶ X} {i : T ⟶ S}
    (pb : IsPullback j t s i) (hi : ∀ z, i z ∈ U) :
    SmoothOfRelativeDimension n t := by
  rw [smoothOfRelativeDimension_iff_rdim,smooth_iff_forall_smoothAt]
  have hj (y : Y) := h (j y) (by rw [← comp_apply,pb.w]; exact hi _)
  exact ⟨fun y => (hj y).1.baseChange pb,
    fun y => ((hj y).1.rdim_baseChange pb).trans (hj y).2⟩

lemma restrict (h : Fine s U n) : Smooth (s ∣_ U) :=
  (smoothOfRelativeDimension_iff_rdim.mp
    (h.bc (isPullback_morphismRestrict s U).flip fun y => y.prop)).1

lemma of_fiber [IsIntegral Y] {s : X ⟶ B.S} [IsProper s] [Flat s]
    (o : B.Place) {t : Y ⟶ Sp k} [Smooth t] {i : Y ⟶ X}
    (pb : IsPullback i t s o.o) (dim : Order.krullDim Y = (n : WithBot ℕ∞)) :
    ∃ V : B.S.Opens, o.point ∈ V ∧ Fine s V n := by
  let W : Set X := {x | s.SmoothAt x ∧ s.rdim x = n}

  have hW : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
    filter_upwards [hx.1.eventually,hx.1.eventually_rdim]
      with y hy e using ⟨hy,e.trans hx.2⟩
  refine ⟨⟨_, (s.isClosedMap _ hW.isClosed_compl).isOpen_compl⟩, ?_,
    fun x hx => by_contra fun h => hx ⟨x,h,rfl⟩⟩
  rintro ⟨x,h,e⟩
  have sm := smoothAt_of_closed pb x ⟨_,e.symm⟩
  obtain ⟨y,rfl,_⟩ := Scheme.exists_preimage_of_isPullback pb _ _ e
  refine h ⟨sm, (sm.rdim_baseChange pb).symm.trans ?_⟩
  have := t.rdim_eq_dim y
  rw [Scheme.topologicalKrullDim_eq, dim] at this
  exact_mod_cast this

end Fine

lemma pullD {G : BFlag X} {F : BFlag Y} {f : Y ⟶ X} (e : F.x = f.rawMap G.x) (m) :
    ∃ a, IsPullback a (F.ι m) (G.ι m) f := by
  change ∃ a, IsPullback a (Y.thickι F.x m) _ _
  rw [e]
  exact ⟨_, BFlag.isPullback_mapD (show G.pull f = _ from rfl) m⟩

lemma Family.Fair.mono {M : Family S d} (h : M.Fair U) (le : V ≤ U) : M.Fair V :=
  ⟨h.surface.mono le,h.curve.mono le⟩

lemma Family.Dock.fair {M : Family B.S d} {P : Panel k d} (dock : Dock B M P)
    [Smooth P.π] [Smooth (P.ι 1 ≫ P.π)] :
    ∃ V : B.S.Opens, dock.o.point ∈ V ∧ M.Fair V := by
  obtain ⟨V,hV,h⟩ := Fine.of_fiber dock.o dock.pb (n := 2) (by simpa using P.surface.dim)
  obtain ⟨a,pb⟩ := pullD dock.painted.x 1
  have := P.integral_D
  obtain ⟨W,hW,g⟩ := Fine.of_fiber (s := M.sD) dock.o (pb.paste_vert dock.pb)
    (n := 1) (by simpa using P.surface.dim_D)
  exact ⟨V ⊓ W, ⟨hV,hW⟩, h.mono inf_le_left,g.mono inf_le_right⟩

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
