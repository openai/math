module

public import OAI.NumberTheory.BSD.C06.Decor.Fixed
public import OAI.NumberTheory.BSD.C06.LexCut.Short
public import OAI.NumberTheory.BSD.C06.LexCut.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Idempotents on cuts of left exact functors

Acyclicity and short exact sequences for slicing by an idempotent.
Used for masks (phase calibration) and later length calculations.

With `e` idempotent endomorphism of `F`, `X` a cut, we get
pointwise short exact sequences
* `ker e → F → fixed e`
* `ker e → e.comap X → X ⊓ fixed e`

When `e` preserves `X`, acyclicity of `F` and `X` implies that of
all terms here (similarly goodness).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage
open AG

variable {C : Stage}

section

variable {S : LexChart} {F G H : LexMod S C}

variable {V : VB S.X}

theorem acyclic_of_pointwise_short (p : F.Hom G) (q : G.Hom H)
    (h : ∀ U, (p.app U).Short (q.app U))
    (a : F.Acyclic V) (b : H.Acyclic V) : G.Acyclic V := by
  have hp (B : VB S.X) : (p.on B).Short (q.on B) := h _
  refine acyclic_of_surj ?_
  intro B D f g s x
  obtain ⟨y, hy⟩ := (b.short s).surjective (q.on D x)
  obtain ⟨y, rfl⟩ := (hp B).surjective y
  have hz : q.on D (x - G.hom g y) = 0 := by
    rw [_root_.map_sub, q.naturality_hom_apply, hy, sub_self]
  obtain ⟨z, hz'⟩ := (hp D).exact.exists_eq hz
  obtain ⟨z, rfl⟩ := (a.short s).surjective z
  exact ⟨p.on B z + y, by rw [_root_.map_add, ← p.naturality_hom_apply, hz', sub_add_cancel]⟩

namespace Hom

theorem ker_le_comap (p : F.Hom G) (X : G.Cut) :
    p.ker ≤ p.comap X :=
  p.comap_mono bot_le

theorem fixed_id_sub (e : F.Hom F) :
    (F.id - e).fixed = e.ker := by
  unfold fixed
  rw [sub_sub_cancel]

namespace Idem

variable {e : F.Hom F} (h : e.Idem)
include h

theorem id_sub : (F.id - e).Idem := by
  unfold Idem
  rw [sub_comp, id_comp, comp_sub, comp_id, h, sub_self, sub_zero]

theorem app_isProj (U : S.Obj) : (e.app U).IsProj (e.fixed.obj U) :=
  ⟨h.app U, (h.fixed_obj U).symm⟩

theorem comap_obj_eq_sup {X : F.Cut} (hx : X ≤ e.comap X) (U : S.Obj) :
    (e.comap X).obj U = X.obj U ⊔ e.ker.obj U :=
  le_antisymm
    (((h.app_isProj U).comap_eq _).trans_le (sup_le_sup_right inf_le_right _))
    (sup_le (hx U) (e.ker_le_comap X U))

theorem inf_fixed_obj {X : F.Cut} (hx : X ≤ e.comap X) (U : S.Obj) :
    (X ⊓ e.fixed).obj U = (e.app U).map (X.obj U) :=
  ((h.app_isProj U).map_eq_inf (((e.app U).gc _ _).mpr (hx U))).symm

theorem short_slice_app (U : S.Obj) :
    (e.ker.incl.app U).Short (h.sliceProj.app U) := by
  refine ⟨e.ker.incl_injective U, Obj.Hom.exact_iff.mpr (fun x => ?_), h.sliceProj_surjective U⟩
  constructor
  · rintro ⟨y, rfl⟩
    exact Subtype.ext y.2
  · intro hx
    exact ⟨⟨x, congrArg (e.sliceIncl.app U) hx⟩, rfl⟩

theorem short_slice : Short e.ker.incl h.sliceProj :=
  .of_pointwise h.short_slice_app

/-- On the preimage of `X`, the idempotent projects onto the intersection of
`X` with the fixed cut. -/
def comapProj (h : e.Idem) (X : F.Cut) :
    (e.comap X).sub.Hom (X ⊓ e.fixed).sub :=
  e.subMap _ _ (fun _ x hx => ⟨hx, h.app_mem_fixed_obj x⟩)

theorem short_comap_app (X : F.Cut) (U : S.Obj) :
    ((e.ker.inclusion _ (e.ker_le_comap X)).app U).Short ((h.comapProj X).app U) := by
  refine ⟨e.ker.inclusion_injective _ _ U, Obj.Hom.exact_iff.mpr (fun x => ?_), fun y => ?_⟩
  · constructor
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
    · intro hx
      exact ⟨⟨x.1, congrArg ((X ⊓ e.fixed).incl.app U) hx⟩, rfl⟩
  · have hy := e.mem_fixed_obj.mp y.2.2
    have : e.app U y.1 ∈ X.obj U := by rw [hy]; exact y.2.1
    exact ⟨⟨_, this⟩, Subtype.ext hy⟩

theorem short_comap (X : F.Cut) :
    Short (e.ker.inclusion _ (e.ker_le_comap X)) (h.comapProj X) :=
  .of_pointwise (h.short_comap_app X)

theorem acyclic_fixed (a : F.Acyclic V) : e.fixed.Acyclic V :=
  h.slice_acyclic a

theorem acyclic_ker (a : F.Acyclic V) : e.ker.Acyclic V :=
  fixed_id_sub e ▸ h.id_sub.acyclic_fixed a

end Idem
end Hom

theorem Cut.acyclic_inf_fixed {e : F.Hom F} {X : F.Cut} (a : X.Acyclic V)
    (h : e.Idem) (hx : X ≤ e.comap X) :
    (X ⊓ e.fixed).Acyclic V := by
  refine a.retract_functor ((X ⊓ e.fixed).inclusion X inf_le_left)
    ((h.comapProj X).comp (X.inclusion _ hx)) ?_
  exact Hom.ext fun _ => Obj.Hom.ext fun x => Subtype.ext (e.mem_fixed_obj.mp x.2.2)

theorem Hom.Idem.acyclic_comap {e : F.Hom F} (h : e.Idem)
    {X : F.Cut} (a : F.Acyclic V) (b : X.Acyclic V) (hx : X ≤ e.comap X) :
    (e.comap X).Acyclic V :=
  acyclic_of_pointwise_short _ _ (h.short_comap_app X)
    (h.acyclic_ker a) (Cut.acyclic_inf_fixed b h hx)

end

variable {E : RankCircuits.EC.Geo} {J : Scope} {F : LexMod (widthChart E J) C}
  {e : F.Hom F} {X : F.Cut} {W : Width}

theorem Hom.Idem.good_fixed (h : e.Idem) (a : F.Good W) :
    e.fixed.sub.Good W :=
  ⟨a.valid, fun d => h.acyclic_fixed (a.acyclic_add d)⟩

theorem Hom.Idem.good_ker (h : e.Idem) (a : F.Good W) :
    e.ker.sub.Good W :=
  ⟨a.valid, fun d => h.acyclic_ker (a.acyclic_add d)⟩

theorem Cut.good_inf_fixed (a : X.sub.Good W)
    (h : e.Idem) (hx : X ≤ e.comap X) :
    (X ⊓ e.fixed).sub.Good W :=
  ⟨a.valid, fun d => Cut.acyclic_inf_fixed (a.acyclic_add d) h hx⟩

theorem Hom.Idem.good_comap (h : e.Idem) (a : F.Good W) (b : X.sub.Good W)
    (hx : X ≤ e.comap X) :
    (e.comap X).sub.Good W :=
  ⟨a.valid, fun d => h.acyclic_comap (a.acyclic_add d) (b.acyclic_add d) hx⟩

end OAI.NumberTheory.BSD.LexMod
