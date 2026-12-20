module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Glass
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical HX

@[internal] def Inside (p : z.P) (i : z.loc) : Prop :=
  ★[F := z.f](p ∈ F.labels ∧ i ∈ F.group p)

@[internal] def outside (p : z.P) : IPred z.loc := ★[F := z.f](fun i => ¬ (p ∈ F.labels ∧ i ∈ F.group p))

namespace Batch
variable (x : Batch a) (p : z.P)

/-- Pan reduction, muted outside the chosen group. -/
def pan (h : x.Ready) : Plan a :=
  x.smelt h.sings _ (Input.valid_blind (outside p))

@[legal] theorem legal_pan : Legal (@pan z) := by unfold pan; legal

@[simp] theorem pan_local (h : x.Ready) (i : z.loc) :
    (localAt i).zone (x.pan p h) =
      if Inside p i then x.pane Oracle.master (hot z i) h else ⊥ := by
  change x.molten _ _ _ _ _ = _
  rw [molten_blind _ _ _ h.clear]
  have e : i ∈ outside p ↔ ¬Inside p i := by standardize; rfl
  simp only [e,ite_not]

end Batch

/-- Integrated reduction (local pane on group, zero elsewhere). -/
def red (p : z.P) {a : z.sig.Wire} (U : (C z).Zone a) : (H z).Zone a :=
  (ambient z).zone ((emblem U).batch.pan p (emblem_ready U))

theorem Batch.red_eq (x : Batch a) (p : z.P) (h : x.Ready) :
    red p (x.zone h) = (ambient z).zone (x.pan p h) := by
  apply ambient_eq; intro i
  rw [pan_local,pan_local,pane_eq _ _ _ (zone_emblem _)]

@[legal] theorem legal_red : Legal (@red z) := by
  legal_intro P p hp a ha U hu
  obtain ⟨x,h,hx,rfl⟩ := present_batch (U:=U) (by legal) (by legal)
  simp only [Batch.red_eq]
  legal

theorem red_off {p : z.P} (hp : p ∉ z.marks) (U : (C z).Zone a) :
    red p U = ⊥ := by
  rw [← (ambient z).zone_nil]
  apply ambient_eq; intro i
  have : ¬ Inside p i := by standardize with hp; simp [hp]
  simp [this]

theorem red_carries (p : z.P) (U : (C z).Zone a) (f : z.sig.Arr a b) (V : (C z).Zone b)
    (l : U.image f ≤ V) :
    (red p U).image f ≤ red p V := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [Batch.red_eq,Batch.red_eq,← Lab.zone_map]
  apply ambient_le; intro i
  rw [Lab.zone_map,Batch.pan_local,Batch.pan_local]
  split_ifs
  · exact Batch.vectors _ h k f l _
  · rw [Zone.image_bot]
