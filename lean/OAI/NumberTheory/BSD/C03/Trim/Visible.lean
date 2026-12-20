module

public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.ShaFiniteness.Flags.Push

public import OAI.NumberTheory.BSD.C03.Strong.Visible
public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Visibility, also on fibers of coherent objects

Visible cuts are those approximable by rational ones in generic rank
distance. Here we set up this notion on fibers of all coherent objects, for
use in trimming. Visibility respects lattice operations, (co)images under
coherent arrows and tensor boxes; it is functorial under rank-scaling maps
of arithmetic categories.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A A' : AC} {X Y : A.C.Obj} {x y : A.G.Obj} {l : A.η.Link X x} {m : A.η.Link Y y}

variable (A) in
structure FiberVisible {X : A.C.Obj} {x : A.G.Obj} (l : A.η.Link X x) (u : x.Cut) : Prop where
  mem : u ∈ closure (Set.range l.cut)

theorem Bundle.visible_iff (B : A.Bundle) (u : B.Cut) :
    B.Visible u ↔ A.FiberVisible B.link u := by
  have e : {u | B.Good u} = Set.range B.link.cut :=
    Set.ext fun _ => B.good_iff
  rw [Visible, e]
  exact ⟨fun h => ⟨h⟩, fun h => h.mem⟩

namespace FiberVisible

theorem closed (l : A.η.Link X x) :
    IsClosed {u | A.FiberVisible l u} := by
  have e : {u | A.FiberVisible l u} = closure (Set.range l.cut) :=
    Set.ext fun u => ⟨fun h => FiberVisible.mem h, fun h => ⟨h⟩⟩
  rw [e]
  exact isClosed_closure

theorem cut (l : A.η.Link X x) (U) :
    A.FiberVisible l (l.cut U) := ⟨subset_closure ⟨U,rfl⟩⟩

theorem transfer {Z : A'.C.Obj} {z : A'.G.Obj} (n : A'.η.Link Z z)
    (f : x.Cut → z.Cut) (hc : Continuous f)
    (hr : ∀ U, A'.FiberVisible n (f (l.cut U)))
    {u : x.Cut} (hu : A.FiberVisible l u) : A'.FiberVisible n (f u) := by
  refine closure_minimal ?_ ((closed n).preimage hc) hu.mem
  rintro _ ⟨U,rfl⟩
  exact hr U

theorem binary {Z : A.C.Obj} {z : A.G.Obj} (n : A.η.Link Z z)
    (f : x.Cut → y.Cut → z.Cut)
    (cl : ∀ v, Continuous (fun u => f u v)) (cr : ∀ u, Continuous (f u))
    (hr : ∀ U V, A.FiberVisible n (f (l.cut U) (m.cut V)))
    {u : x.Cut} {v : y.Cut} (hu : A.FiberVisible l u) (hv : A.FiberVisible m v) :
    A.FiberVisible n (f u v) :=
  transfer n _ (cl v) (fun U => transfer n _ (cr _) (hr U) hv) hu

theorem top (l : A.η.Link X x) : A.FiberVisible l ⊤ := by
  rw [← l.cut_top]
  exact cut ..

theorem bot (l : A.η.Link X x) : A.FiberVisible l ⊥ := by
  rw [← l.cut_bot]
  exact cut ..

theorem inf {u v} (hu : A.FiberVisible l u) (hv : A.FiberVisible l v) :
    A.FiberVisible l (u ⊓ v) :=
  binary l (· ⊓ ·) (fun _ => continuous_id.inf continuous_const)
    (fun _ => continuous_const.inf continuous_id)
    (fun U V => by rw [← l.cut_inf]; exact cut ..) hu hv

theorem sup {u v} (hu : A.FiberVisible l u) (hv : A.FiberVisible l v) :
    A.FiberVisible l (u ⊔ v) :=
  binary l (· ⊔ ·) (fun _ => continuous_id.sup continuous_const)
    (fun _ => continuous_const.sup continuous_id)
    (fun U V => by rw [← l.cut_sup]; exact cut ..) hu hv

theorem map {f : X ⟶ₒ Y} {g : x ⟶ₒ y} (h : l.relHom m f g)
    {u} (hu : A.FiberVisible l u) : A.FiberVisible m (g.map u) :=
  transfer m _ g.continuous_map
    (fun U => by rw [← (h.map (l.rel_cut U)).eq]; exact cut ..) hu

theorem comap {f : X ⟶ₒ Y} {g : x ⟶ₒ y} (h : l.relHom m f g)
    {v} (hv : A.FiberVisible m v) : A.FiberVisible l (g.comap v) :=
  transfer l _ g.continuous_comap
    (fun V => by rw [← (h.comap (m.rel_cut V)).eq]; exact cut ..) hv

theorem iff_root (l : A.η.Link X x) (u) :
    A.FiberVisible l u ↔
      A.FiberVisible (A.η.root X) (l.iso.symm.hom.map u) := by
  have h : (A.η.root X).relIso l (.refl _) l.iso := by
    apply (AddFun.Link.relHom_iff ..).mpr
    rw [Iso.refl_hom, A.η.map_id]
    rfl
  refine ⟨map h.symm.hom, fun hu => ?_⟩
  rw [← l.iso.hom_symm_map u]
  exact map h.hom hu

theorem of_dense [A.Dense] (m : A.η.Link Y y) (v : y.Cut) :
    A.FiberVisible m v := by
  obtain ⟨W, hw, f, hf⟩ := A.exists_cover Y
  let B := Bundle.mkObj A W hw
  have h := B.link.rel_map m f
  rw [← Hom.map_comap_of_surjective (h.surjective hf) v]
  exact map h ((B.visible_iff _).mp (B.visible _))

theorem tens [A.Tensor] {u v} (hu : A.FiberVisible l u) (hv : A.FiberVisible m v) :
    A.FiberVisible (l.tens m) (u ⊗ₛ v) := by
  rw [Cut.tens_eq_inf, ← tensRight_cut, ← tensLeft_cut]
  apply inf
  · refine transfer _ _ (y.embed_tensRight x).toPush.continuous ?_ hu
    intro U
    rw [tensRight_cut, ← m.cut_top, ← l.cut_tens]
    exact cut ..
  · refine transfer _ _ (x.embed_tensLeft y).toPush.continuous ?_ hv
    intro V
    rw [tensLeft_cut, ← l.cut_top, ← l.cut_tens]
    exact cut ..

theorem map_cut {F : Map A A'} [F.G.Scaling]
    {Y' : A'.C.Obj} {y' : A'.G.Obj} {m : A'.η.Link Y' y'}
    {t : F.C.Link X Y'} {s : F.G.Link x y'}
    (h : F.sq.Compat l m t s)
    {u} (hu : A.FiberVisible l u) : A'.FiberVisible m (s.cut u) :=
  transfer m _ s.exists_embed.choose_spec.toPush.continuous
    (fun U => by rw [← h.cut]; exact cut ..) hu

end FiberVisible

namespace Bundle

variable {B D : A.Bundle}

theorem visible_bot (B : A.Bundle) : B.Visible ⊥ :=
  (B.visible_iff _).mpr (.bot _)

theorem visible_top (B : A.Bundle) : B.Visible ⊤ :=
  (B.visible_iff _).mpr (.top _)

namespace Visible

theorem fiber {u} (hu : B.Visible u) : A.FiberVisible B.link u :=
  (B.visible_iff _).mp hu

theorem inf {u v} (hu : B.Visible u) (hv : B.Visible v) : B.Visible (u ⊓ v) :=
  (B.visible_iff _).mpr (hu.fiber.inf hv.fiber)

theorem sup {u v} (hu : B.Visible u) (hv : B.Visible v) : B.Visible (u ⊔ v) :=
  (B.visible_iff _).mpr (hu.fiber.sup hv.fiber)

theorem map (f : B ⟶ᵦ D) {u} (hu : B.Visible u) :
    D.Visible (f.fiber.map u) :=
  (D.visible_iff _).mpr (hu.fiber.map f.comm)

theorem comap (f : B ⟶ᵦ D) {v} (hv : D.Visible v) :
    B.Visible (f.fiber.comap v) :=
  (B.visible_iff _).mpr (hv.fiber.comap f.comm)

theorem prod {u v} (hu : B.Visible u) (hv : D.Visible v) :
    (B ×ᵦ D).Visible (u.prod v) :=
  (hu.comap (B.fst D)).inf (hv.comap (B.snd D))

theorem tens [A.Tensor] {u v} (hu : B.Visible u) (hv : D.Visible v) :
    (B ⊗ᵦ D).Visible (u ⊗ₛ v) :=
  ((B ⊗ᵦ D).visible_iff _).mpr (hu.fiber.tens hv.fiber)

end Visible
end Bundle

theorem Map.Link.visible_cut {F : Map A A'} [F.G.Scaling]
    {B : A.Bundle} {D : A'.Bundle} (l : F.Link B D)
    {u} (hu : B.Visible u) : D.Visible (l.fiber.cut u) :=
  (D.visible_iff _).mpr (hu.fiber.map_cut l.comm)

end OAI.NumberTheory.BSD.AC
