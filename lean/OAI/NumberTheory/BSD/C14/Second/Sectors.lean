module

public import OAI.NumberTheory.BSD.Central.Arith.Selector
public import OAI.NumberTheory.BSD.Central.Point.Tensor
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Sector selectors on tensor products

On v-local objects the sector selector for x is a central idempotent;
if v,x are monoidal it is compatible with either tensor factor.
Transport this selector also to the point of v at any positive duration.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace BarePlace

variable {v x : A.BarePlace} {X Y : A.C.Obj}

/-- Sum the projections on any v-local X. -/
public theorem Splits.sum_sel {ι : Type} [Fintype ι] {w : ι → A.BarePlace}
    (h : v.Splits w) (hx : v.IsLocal X) :
    ∑ i, (w i).sel X = X.id := by
  classical
  obtain ⟨t, hx⟩ := hx
  let Z i := ((w i).red t).obj X
  let e : X ≅ₒ A.C.pi Z := hx.projIso.trans (h.iso t X)
  have sel (i) := (selector_iso_pi w h.pairwise (fun i => (w i).isLocal_red t X) e i).eq_sel
  simp_rw [← sel]
  ext a
  rw [Hom.sum_apply]
  change ∑ i, e.symm.hom (single Z i (e a i)) = a
  rw [← map_sum, sum_single]
  exact e.symm_apply_apply a

namespace Selector

/-- A projector factoring through an x-local object and acting as
identity modulo all x-projections, is the sector projector when that exists. -/
lemma eq_of_proj {e : X ⟶ₒ X} (h : x.Selector e)
    (d : X ⟶ₒ X) (hy : x.IsLocal Y)
    (f : X ⟶ₒ Y) (g : Y ⟶ₒ X) (hd : g ∘ₒ f = d)
    (proj : ∀ t, x.proj t X ∘ₒ d = x.proj t X) :
    e = d := by
  obtain ⟨t, ht⟩ := h.isLocal
  calc
    e = e.range.incl ∘ₒ e.toRange := rfl
    _ = e.range.incl ∘ₒ (e.toRange ∘ₒ d) := by
      have inj : Function.Injective (x.proj t e.range.sub) := ht.projIso.injective
      congr 1
      rw [← Hom.cancel_left inj, ← Hom.assoc, ← x.red_map_comp_proj,
        Hom.assoc, proj]
    _ = e ∘ₒ d := rfl
    _ = d := by rw [← hd, ← Hom.assoc, h.left hy g]

end Selector

namespace Branch

variable [A.Tensor] [v.IsMonoidal] [x.IsMonoidal]

public theorem sel_tens (h : v.Branch x) (hx : v.IsLocal X) (Y : A.C.Obj) :
    x.sel (X ⊗ₒ Y) = x.sel X ⊗ₕ Y.id := by
  have a := h.selector hx
  apply (h.selector (hx.tens Y)).eq_of_proj _ (a.isLocal.tens Y)
    ((x.sel X).toRange ⊗ₕ Y.id) ((x.sel X).range.incl ⊗ₕ Y.id)
  · rw [Hom.tens_comp_tens]
    rfl
  intro t
  rw [← Hom.cancel_left (x.redLeft t X Y).injective, ← Hom.assoc, x.redLeft_comp_proj,
    Hom.tens_comp_tens, a.right (x.isLocal_red t X) (x.proj t X), Hom.id_comp]

public theorem sel_tens' (h : v.Branch x) (hy : v.IsLocal Y) (X : A.C.Obj) :
    x.sel (X ⊗ₒ Y) = X.id ⊗ₕ x.sel Y := by
  rw [← Hom.cancel_left (X.braid Y).injective,
    h.sel_natural (hy.tens' X) (hy.tens X), h.sel_tens hy X, braid_nat]

end Branch
end BarePlace

variable [A.Tensor]

namespace Point
variable (P : A.Point)

@[expose] public section

abbrev Beam := ∀ B : A.Bundle, P.obj B ⟶ₒ P.obj B

/-- Properties of a sector projector. -/
structure Shutter (a : P.Beam) : Prop where
  idem (B) : (a B).comp (a B) = a B
  natural {B C} (f : P.obj B ⟶ₒ P.obj C) : f.comp (a B) = (a C).comp f
  stays (B) (U) : (a B).dmap U ≤ U
  left (B C) : a (B ⊗ᵦ C) = P.tensHom (a B) (P.obj C).id
  right (B C) : a (B ⊗ᵦ C) = P.tensHom (P.obj B).id (a C)

end

variable {P}

public theorem Shutter.both {a : P.Beam} (h : P.Shutter a) (B C) :
    a (B ⊗ᵦ C) = P.tensHom (a B) (a C) :=
  calc
    _ = _ := (h.idem _).symm
    _ = _ := by
      nth_rw 1 [h.left]
      rw [h.right, P.tensHom_comp_tensHom, Hom.comp_id, Hom.id_comp]

variable {a : P.Beam} (h : P.Shutter a)
include h

/-- Carrying support along any point map. -/
public theorem Shutter.carry {B C} {U} (f : P.obj B ⟶ₒ P.obj C)
    (hu : U ≤ (a C).drange) :
    f.dmap U ≤ (a B).drange := by
  apply (f.dmap_mono hu).trans
  rw [← Hom.dmap_top, ← Hom.comp_dmap, ← h.natural, Hom.comp_dmap]
  exact Hom.dmap_le_drange ..

end Point

namespace Point
variable {P : A.Point}

public theorem parts_le {ι : Type*} [Fintype ι] {a : ι → P.Beam} {B}
    (hs : ∑ i, a i B = (P.obj B).id)
    {U V : (P.obj B).DCut} (h : ∀ i, (a i B).dmap U ≤ V) :
    U ≤ V := by
  intro x hx
  have hi (i) : a i B x ∈ OrderDual.ofDual U := h i hx
  change (P.obj B).id x ∈ OrderDual.ofDual U
  rw [← hs, Hom.sum_apply]
  exact sum_mem fun i _ => hi i

end Point

namespace Place

variable (v : A.Place) [A.TorsionComplete] [BarePlace.EvalGap] {t : ℝ} (ht : 0 < t)
  {x : A.BarePlace}

local notation "P" => v.point _ ht

@[expose] public section

@[implicit_reducible]
def ptWrapHom (B C : A.Bundle) :
    (v.R t B ⟶ₒ v.R t C) ≃+ ((P).obj B ⟶ₒ (P).obj C) :=
  v.wrapRKHom t B C

def beam (x : A.BarePlace) : (P).Beam :=
  fun B => v.ptWrapHom ht B B (x.sel _)

end

variable {B C D : A.Bundle}

public theorem ptWrapHom_comp (g : v.R t C ⟶ₒ v.R t D) (f : v.R t B ⟶ₒ v.R t C) :
    v.ptWrapHom ht B D (g ∘ₒ f) = v.ptWrapHom ht C D g ∘ₒ v.ptWrapHom ht B C f := rfl

public theorem ptWrapHom_id (B : A.Bundle) :
    v.ptWrapHom ht B B (v.R t B).id = ((P).obj B).id := rfl

public theorem ptWrapHom_map (f : B ⟶ᵦ C) :
    v.ptWrapHom ht B C ((v.red t).map f.obj) = (P).map f := rfl

public theorem ptWrapHom_surjective {f : v.R t B ⟶ₒ v.R t C} (h : Function.Surjective f) :
    Function.Surjective (v.ptWrapHom ht B C f) := h

public theorem ptWrapHom_drespect (f : v.R t B ⟶ₒ v.R t C)
    {X : B.DCut} {Y : C.DCut}
    (h : f.map (v.spec t B (OrderDual.ofDual X)) ≤ v.spec t C (OrderDual.ofDual Y)) :
    (v.ptWrapHom ht B C f).dmap ((P).dspec C Y) ≤ (P).dspec B X :=
  Hom.dmap_le_iff_le_dcomap.mpr h

lemma ptWrapHom_tens
    (f : v.R t B ⟶ₒ v.R t B) (g : v.R t C ⟶ₒ v.R t C)
    (k : v.R t (B ⊗ᵦ C) ⟶ₒ v.R t (B ⊗ᵦ C))
    (h : (v.redTens t B.obj C.obj).hom ∘ₒ k =
      f ⊗ₕ g ∘ₒ (v.redTens t B.obj C.obj).hom) :
    v.ptWrapHom ht _ _ k = (P).tensHom (v.ptWrapHom ht B B f) (v.ptWrapHom ht C C g) := by
  rw [← Hom.cancel_left ((P).tensIso B C).injective, Point.tensIso_tensHom]
  ext y
  exact DFunLike.congr_fun h y

public theorem shutter (h : v.Branch x) [x.IsMonoidal] :
    (P).Shutter (v.beam ht x) where
  idem B := by
    unfold beam
    rw [← ptWrapHom_comp]
    apply congrArg
    ext y
    exact (h.selector (v.isLocal_red t B.obj)).apply_of_mem (Hom.range_mem _ y)
  natural {B C} f := by
    obtain ⟨f, rfl⟩ := (v.ptWrapHom ht _ _).surjective f
    unfold beam
    rw [← ptWrapHom_comp, ← ptWrapHom_comp,
      h.sel_natural (v.isLocal_red t B.obj) (v.isLocal_red t C.obj)]
  stays B U := by
    let Y := (v.wrapRK t B).symm (OrderDual.ofDual U)
    intro y hy
    exact h.sel_mem (v.isLocal_red t B.obj) (U := Y) hy
  left B C := by
    rw [← ptWrapHom_id]
    apply ptWrapHom_tens
    rw [← h.sel_tens (v.isLocal_red t B.obj)]
    exact h.sel_natural (v.isLocal_red ..) ((v.isLocal_red ..).tens _) _
  right B C := by
    rw [← ptWrapHom_id]
    apply ptWrapHom_tens
    rw [← h.sel_tens' (v.isLocal_red t C.obj)]
    exact h.sel_natural (v.isLocal_red ..) ((v.isLocal_red ..).tens _) _

public theorem sum_beam {ι : Type} [Fintype ι] {w : ι → A.BarePlace}
    (h : v.Splits w) (B) :
    ∑ i, v.beam ht (w i) B = ((P).obj B).id := by
  unfold beam
  rw [← map_sum, h.sum_sel (v.isLocal_red t B.obj), ptWrapHom_id]

end Place
end OAI.NumberTheory.BSD.AC
