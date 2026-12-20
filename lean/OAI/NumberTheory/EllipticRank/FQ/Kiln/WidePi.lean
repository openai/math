module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.WideStamp
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Internal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

open Extend
open scoped OAI.NumberTheory.EllipticRank.FQ
variable {z : Input}

structure FramePi {I : Obj} {D : I → Obj.{0}} [∀ i, z.G.Small (D i)]
    (a : ∀ i, D i → z.sig.Wire) : Prop where
  d : IsInternal D
  legal (i) : Legal (a i)
  cells : Framed (fun p => a (index p) (d.slot p))
  roof : Framed (fun i => pi (a i))
  arrows : Boxed (fun p => single (a (index p)) (d.slot p))

theorem framePi {I : Obj} {P : Probe} {D : P → Obj.{0}} [∀ p, z.G.Small (D p)]
    {a : ∀ p, D p → z.sig.Wire} {g : I → P}
    (hg : IsInternal g) (hD : Legal D) (ha : Legal a) :
    FramePi (fun i => a (g i)) := by
  have k := hD.internal
  have l := k.comp hg
  have := k.testable_extend
  have hs := k.boxed_slot.legal
  have hi := k.index_internal.legal
  have hc : Legal (fun p : Extend D => a (index p) (k.slot p)) :=
    legal_fun fun _ _ h => Plot.app (ha.map (hi.map h)) (hs.map h)
  have hroof : Legal (fun p => z.many (a p)) := by
    legal_intro Q p hp
    have hsmall : Plot (fun j => (inferInstance : z.G.Small (D (p j)))) := by legal
    exact Plot.app (Plot.app (Plot.app z.legal_many.plot (hD.map hp)) hsmall) (ha.map hp)
  have hsingle : Legal (fun p => @Input.single z (D p) (a p)) := by
    legal_intro Q p hp
    have hsmall : Plot (fun j => (inferInstance : z.G.Small (D (p j)))) := by legal
    exact Plot.app (Plot.app (Plot.app z.legal_single.plot (hD.map hp)) hsmall) (ha.map hp)
  have hb : Legal (fun p : Extend D => single (a (index p)) (k.slot p)) :=
    legal_fun fun _ _ h => Plot.app (hsingle.map (hi.map h)) (hs.map h)
  exact ⟨l, fun i => ha.app (by legal),
    k.internal_slot_pull (F := fun p j => (a p j).val) (local_frame hc)
      (hg.comp l.index_internal) l.boxed_slot,
    (local_frame (a := fun p => pi (a p)) hroof).pull hg,
    k.boxed_slot_pull (y := fun p => single (a p)) hb.isBoxed
      (hg.comp l.index_internal) l.boxed_slot⟩

namespace FramePi

variable {I : Obj} {D : I → Obj.{0}} [∀ i, z.G.Small (D i)]
    {a : ∀ i, D i → z.sig.Wire}
variable (h : FramePi a)

omit [∀ i, z.G.Small (D i)] in
private theorem gather {a : I → z.sig.Wire} (ha : Framed a) (hd : IsInternal D)
    {v : ∀ i, D i ⟶ᵢ Batch.vault z} (hv : Boxed v) :
    Boxed (fun i => Batch.gather (v i) (Batch.pad (a i))) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,rfl⟩ := hd
  obtain ⟨_,_,rfl⟩ := hv.sections
  unfold Boxed; is_internal

theorem stamps {s : ∀ i j, Stamp (a i j)}
    (hs : Boxed (fun p => s (index p) (h.d.slot p))) :
    Boxed (fun i => Stamp.many (s i)) :=
  Batch.box_press h.roof (gather h.roof h.d
    (Boxed.pack h.d (by is_internal)
      (Batch.box_wrap h.cells (Stamp.box_batch h.cells hs))))

private theorem launch {a : I → z.sig.Wire} (ha : Framed a) (hd : IsInternal D)
    {x : ∀ i, D i ⟶ᵢ exprs (socket (a i))} (hx : Boxed x) :
    Boxed (fun i =>
      haveI := z.G.small_hFinite (D i)
      Expr.sum (HFinset.univ (D i)) (x i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,rfl⟩ := hd
  obtain ⟨_,_,rfl⟩ := hx.sections
  unfold Boxed; is_internal

omit [∀ i, z.G.Small (D i)] in
private theorem glaunch (hd : IsInternal D)
    {g : ∀ i, D i ⟶ᵢ HFinset (claims (abc z))} (hg : Boxed g) :
    IsInternal (fun i => Engine.gather (g i)) := by
  obtain ⟨_,rfl⟩ := hd
  obtain ⟨_,_,rfl⟩ := hg.sections
  is_internal

theorem plan {E : ∀ i j, Plan (a i j)}
    (L : ∀ i, Legal (E i)) (he : Wide (fun p => E (index p) (h.d.slot p))) :
    Wide (fun i => planPi (E i) (h.legal i) (L i)) := by
  have ch : IsInternal (fun p => channel (abc z) (h.d.slot p)) := by
    have := h.d
    obtain ⟨_,rfl⟩ := this
    is_internal
  refine ⟨glaunch h.d (Boxed.pack h.d (by is_internal) (Wide.enter_guard he.g ch).boxed),
    launch h.roof h.d (Boxed.pack h.d ?_
      (Wide.send h.cells (h.roof.pull h.d.index_internal) (Wide.enter h.cells he.x ch) h.arrows))⟩
  suffices aux : ∀ b : I → z.sig.Wire, Framed b → IsInternal (fun i => exprs (socket (b i))) from
    aux _ h.roof
  intro b hb; obtain ⟨_,_,rfl⟩ := hb.pack; is_internal

theorem legal_stamp {s : ∀ i j, Stamp (a i j)}
    (hs : Boxed (fun p => s (index p) (h.d.slot p))) (i) : Legal (s i) :=
  (h.d.boxed_slot_pull hs (u := fun _ => i) (by is_internal)
    (k := fun j => j) (by unfold Boxed; is_internal)).legal

theorem legal_plan {E : ∀ i j, Plan (a i j)}
    (he : Wide (fun p => E (index p) (h.d.slot p))) (i) : Legal (E i) :=
  Wide.legal (h.legal i)
    ⟨h.d.internal_slot_pull (F := fun i j => (E i j).g) he.g (u := fun _ => i) (by is_internal)
      (k := fun j => j) (by unfold Boxed; is_internal),
    h.d.boxed_slot_pull (y := fun i j => (E i j).x) he.x (u := fun _ => i) (by is_internal)
      (k := fun j => j) (by unfold Boxed; is_internal)⟩
