module

public import OAI.NumberTheory.BSD.C10.Outer.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.BSD.C08.Slot.Action

/-!
# The visible cuts

Closure under lattice operations (already on the directed union
before taking closure), and under slots and images/preimages.
We may test visibility using any external representative.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

open Filter

variable {e : Engine} {Ω : Sample} {M : Stage} [M.Tensor]
  {X : XSystem e Ω} {P : Carrier e.L M}

namespace Outer

variable (O : Outer X P)
  {I J : Idx} {E F : e.P.External} {A B : e.L.Obj}

theorem embed_mem_image (s : X.Sel) (t : X.Tpl s I E) :
    O.embed s t ∈ O.image I E :=
  Set.mem_iUnion.mpr ⟨s, t, rfl⟩

section
variable [M.Full]

theorem vis_of_mem {u : (P.base I E).Cut} (hu : u ∈ O.image I E) : O.Vis I E u :=
  subset_closure hu

theorem vis_embed (s : X.Sel) (t : X.Tpl s I E) : O.Vis I E (O.embed s t) :=
  O.vis_of_mem (O.embed_mem_image s t)

theorem vis_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (t : Formula e (r.pow I).cfg E) : O.Vis I E (O.start j t) :=
  O.vis_embed s _

theorem isClosed_vis (I : Idx) (E : e.P.External) : IsClosed {u | O.Vis I E u} :=
  isClosed_closure

theorem Visible.vis {O : Outer X P} {u : (P.base I E).Cut} (h : O.Visible I E.lim u) :
    O.Vis I E u :=
  h E.fin E.link

end

variable [O.Good]

theorem range_embed_mono (I : Idx) (E : e.P.External) :
    Monotone (fun s => Set.range (O.embed s (I := I) (E := E))) := by
  rintro s r h u ⟨t, rfl⟩
  exact ⟨_, O.embed_lift h t⟩

variable {u v : (P.base I E).Cut}

theorem eventually_mem_range (hu : u ∈ O.image I E) :
    ∀ᶠ s in atTop, u ∈ Set.range (O.embed s (I := I) (E := E)) := by
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hu
  exact (eventually_ge_atTop r).mono fun _ h => O.range_embed_mono I E h hr

theorem top_mem_image (I : Idx) (E : e.P.External) : ⊤ ∈ O.image I E := by
  rw [← O.embed_top ⊥ I E]
  exact O.embed_mem_image ..

theorem bot_mem_image (I : Idx) (E : e.P.External) : ⊥ ∈ O.image I E := by
  rw [← O.embed_bot ⊥ I E]
  exact O.embed_mem_image ..

theorem inf_mem_image (hu : u ∈ O.image I E) (hv : v ∈ O.image I E) :
    u ⊓ v ∈ O.image I E := by
  obtain ⟨s, ⟨t, rfl⟩, ⟨w, rfl⟩⟩ := ((O.eventually_mem_range hu).and (O.eventually_mem_range hv)).exists
  rw [← embed_inf]
  exact O.embed_mem_image ..

theorem sup_mem_image (hu : u ∈ O.image I E) (hv : v ∈ O.image I E) :
    u ⊔ v ∈ O.image I E := by
  obtain ⟨s, ⟨t, rfl⟩, ⟨w, rfl⟩⟩ := ((O.eventually_mem_range hu).and (O.eventually_mem_range hv)).exists
  rw [← embed_sup]
  exact O.embed_mem_image ..

variable [M.Full]

theorem map_mem_image (f : E.lim ⟶ₒ F.lim) :
    Set.MapsTo (P.map I f).map (O.image I E) (O.image I F) := by
  intro _ hu
  obtain ⟨s, t, rfl⟩ := Set.mem_iUnion.mp hu
  rw [← O.embed_mapLim s f]
  exact O.embed_mem_image ..

theorem comap_mem_image (f : E.lim ⟶ₒ F.lim) :
    Set.MapsTo (P.map I f).comap (O.image I F) (O.image I E) := by
  intro _ hu
  obtain ⟨s, t, rfl⟩ := Set.mem_iUnion.mp hu
  rw [← O.embed_comapLim s f]
  exact O.embed_mem_image ..

theorem slot_mem_image (d : I ↪ J) (p : Slot E.lim F.lim) :
    Set.MapsTo (P.slot I J d p).cut (O.image I E) (O.image J F) := by
  intro _ hu
  obtain ⟨s, t, rfl⟩ := Set.mem_iUnion.mp hu
  rw [← O.embed_pushLim s d p]
  exact O.embed_mem_image ..

theorem vis_top (I : Idx) (E : e.P.External) : O.Vis I E ⊤ :=
  O.vis_of_mem (O.top_mem_image I E)

theorem vis_bot (I : Idx) (E : e.P.External) : O.Vis I E ⊥ :=
  O.vis_of_mem (O.bot_mem_image I E)

section
variable {O}

theorem Vis.inf (hu : O.Vis I E u) (hv : O.Vis I E v) : O.Vis I E (u ⊓ v) :=
  map_mem_closure₂ continuous_inf hu hv fun _ ha _ hb => O.inf_mem_image ha hb

theorem Vis.sup (hu : O.Vis I E u) (hv : O.Vis I E v) : O.Vis I E (u ⊔ v) :=
  map_mem_closure₂ continuous_sup hu hv fun _ ha _ hb => O.sup_mem_image ha hb

theorem Vis.map (hu : O.Vis I E u) (f : E.lim ⟶ₒ F.lim) :
    O.Vis I F ((P.map I f).map u) :=
  (O.map_mem_image f).closure (P.map I f).continuous_map hu

theorem Vis.comap (hu : O.Vis I E u) (f : F.lim ⟶ₒ E.lim) :
    O.Vis I F ((P.map I f).comap u) :=
  (O.comap_mem_image f).closure (P.map I f).continuous_comap hu

theorem Vis.slot [M.TensorVol] [M.TensorFlat] (hu : O.Vis I E u)
    (d : I ↪ J) (p : Slot E.lim F.lim) :
    O.Vis J F ((P.slot I J d p).cut u) :=
  (O.slot_mem_image d p).closure (P.slot I J d p).continuous_cut hu

theorem Vis.visible (hu : O.Vis I E u) : O.Visible I E.lim u := by
  intro a l
  have h := hu.map (F := ⟨a, E.lim, l⟩) E.lim.id
  rw [Carrier.map, AddFun.map_id] at h
  erw [Obj.Hom.id_map] at h
  exact h

end

theorem vis_iff_visible : O.Vis I E u ↔ O.Visible I E.lim u :=
  ⟨Vis.visible, Visible.vis⟩

omit [O.Good] in
theorem isClosed_visible (I : Idx) (A : e.L.Obj) : IsClosed {u | O.Visible I A u} := by
  unfold Visible
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun l => O.isClosed_vis I ⟨a, A, l⟩

theorem visible_embed (s : X.Sel) (t : X.Tpl s I E) :
    O.Visible I E.lim (O.embed s t) :=
  (O.vis_embed s t).visible

theorem visible_start {s : X.Sel} {r : XStage .unit Ω} (j : r.Emb (X.stage s))
    (t : Formula e (r.pow I).cfg E) : O.Visible I E.lim (O.start j t) :=
  (O.vis_start j t).visible

theorem visible_top (I : Idx) (A : e.L.Obj) : O.Visible I A ⊤ :=
  fun _ _ => O.vis_top _ _

theorem visible_bot (I : Idx) (A : e.L.Obj) : O.Visible I A ⊥ :=
  fun _ _ => O.vis_bot _ _

variable {O} {x y : (P.cube I A).Cut}

theorem Visible.inf (hx : O.Visible I A x) (hy : O.Visible I A y) : O.Visible I A (x ⊓ y) :=
  fun _ l => (hx _ l).inf (hy _ l)

theorem Visible.sup (hx : O.Visible I A x) (hy : O.Visible I A y) : O.Visible I A (x ⊔ y) :=
  fun _ l => (hx _ l).sup (hy _ l)

theorem Visible.map (hx : O.Visible I A x) (f : A ⟶ₒ B) :
    O.Visible I B ((P.map I f).map x) :=
  fun a l => (hx.vis (E := .ofLim e.ultra A)).map (F := ⟨a, B, l⟩) f

theorem Visible.comap (hx : O.Visible I A x) (f : B ⟶ₒ A) :
    O.Visible I B ((P.map I f).comap x) :=
  fun a l => (hx.vis (E := .ofLim e.ultra A)).comap (F := ⟨a, B, l⟩) f

theorem Visible.slot [M.TensorVol] [M.TensorFlat] (hx : O.Visible I A x)
    (d : I ↪ J) (p : Slot A B) :
    O.Visible J B ((P.slot I J d p).cut x) :=
  fun a l => (hx.vis (E := .ofLim e.ultra A)).slot (F := ⟨a, B, l⟩) d p

end Outer
end OAI.NumberTheory.BSD.C10
