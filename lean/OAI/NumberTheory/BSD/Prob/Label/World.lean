module

public import OAI.NumberTheory.BSD.Prob.Access
public import OAI.NumberTheory.BSD.Prob.Label.Covers

/-!
## Boolean contexts

Given any set of compatible cells, there is a single label displaying
all of them (in fact a world space of truth assignments).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

universe u

variable {L : Type u} [RankLat L]
variable {α : Type*} [MeasurableSpace α]

namespace Stone

structure IsBoolean (D : Stone L) : Prop where
  isClosed : IsClosed (D : Set L)
  compl {x : L} : x ∈ D → ∃ y ∈ D, IsCompl x y

variable {D : Stone L}

namespace IsBoolean

lemma compl_truth {x y : L} (hx : x ∈ D) (hy : y ∈ D) (hc : IsCompl x y) :
    (D.truth x)ᶜ = D.truth y := by
  have h : IsCompl (D.truth x) (D.truth y) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · change _ ∩ _ = ∅
      rw [← D.truth_inf hx hy, hc.inf_eq_bot, D.truth_bot]
    · change _ ∪ _ = univ
      rw [← D.truth_sup hx hy, hc.sup_eq_top, D.truth_top]
  exact h.compl_eq

variable (h : D.IsBoolean)
include h

lemma accessible (s : Set D.Ω) (hs : MeasurableSet s) : D.Accessible s := by
  refine D.event_induction (P := D.Accessible) (fun x _ => D.accessible_truth x)
    ?_ (fun _ _ H => Accessible.iUnion H h.isClosed) s hs
  rintro t _ ⟨x, hx, e⟩
  obtain ⟨y, hy, hc⟩ := h.compl hx
  exact ⟨y, hy, by rw [← compl_truth hx hy hc]; exact e.compl⟩

lemma obs : D.Observable id :=
  ⟨measurable_id, fun s hs => h.accessible s hs⟩

def world : Label L D.Ω := h.obs.label

lemma world_mass : h.world.mass = D.mass :=
  h.obs.label_mass.trans Measure.map_id

lemma ev_mem (s : Set D.Ω) : h.world.ev s ∈ D := h.obs.ev_mem s

lemma ev_truth {x : L} (hx : x ∈ D) : h.world.ev (D.truth x) = x :=
  (h.obs.represents_ev (D.truth_meas x)).unique (D.represents_truth hx)

lemma cell_truth {p : Cell L} (hy : p.yes ∈ D) (hn : p.no ∈ D) :
    h.world.cell (D.truth p.yes) = p := by
  refine Cell.ext (h.ev_truth hy) ?_
  rw [Label.no_cell _ (D.truth_meas _), compl_truth hy hn p.isCompl, h.ev_truth hn]

lemma covers_iff {x : Label L α} : h.world.Covers x ↔ ∀ s, x.ev s ∈ D := by
  rw [Label.covers_iff_ev]
  constructor
  · intro hx s; obtain ⟨t,e⟩ := hx (mem_range_self s); exact e ▸ h.ev_mem t
  · rintro hx _ ⟨s,rfl⟩; exact ⟨_,h.ev_truth (hx s)⟩

end IsBoolean

end Stone

namespace Cell

def Compatible (S : Set (Cell L)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.Comm q

namespace Compatible

variable {S : Set (Cell L)} (h : Compatible S)

def stone : Stone L where
  carrier := yes '' {p | hull S p}
  bot_mem := ⟨⊥, (closed_hull S).bot, rfl⟩
  top_mem := ⟨⊤, (closed_hull S).top, rfl⟩
  supClosed' := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hc := comm_hull h hp hq
    exact ⟨_, (closed_hull S).join hc hp hq, hc.yes_join⟩
  infClosed' := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have hc := comm_hull h hp hq
    exact ⟨_, (closed_hull S).meet hc hp hq, hc.yes_meet⟩
  distrib := by
    rintro _ _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩
    simpa only [inf_comm _ p.yes] using (comm_hull h hp hq).1.sup_inf_yes (comm_hull h hp hr).1

lemma isBoolean : h.stone.IsBoolean where
  isClosed := isClosed_image_yes (fun _ hp _ hq => comm_hull h hp hq) (closed_hull S).isClosed
  compl := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_, ⟨pᶜ,(closed_hull S).compl hp,rfl⟩, p.isCompl⟩

lemma yes_mem {p : Cell L} (hp : p ∈ S) : p.yes ∈ h.stone :=
  ⟨_, hull_of_mem hp, rfl⟩

lemma no_mem {p : Cell L} (hp : p ∈ S) : p.no ∈ h.stone :=
  ⟨pᶜ, (closed_hull S).compl (hull_of_mem hp), rfl⟩

lemma cell_truth {p : Cell L} (hp : p ∈ S) :
    h.isBoolean.world.cell (h.stone.truth p.yes) = p :=
  h.isBoolean.cell_truth (h.yes_mem hp) (h.no_mem hp)

lemma subset_range_cell : S ⊆ range h.isBoolean.world.cell :=
  fun _ hp => ⟨_, h.cell_truth hp⟩

lemma world_all : h.isBoolean.world.All (hull S) := by
  intro t
  obtain ⟨p,hp,he⟩ := h.isBoolean.ev_mem t
  have e := h.isBoolean.cell_truth (p := p) ⟨_,hp,rfl⟩
    ⟨pᶜ,(closed_hull S).compl hp,rfl⟩
  have hc : p.Comm (h.isBoolean.world.cell t) := by rw [← e]; exact Label.cell_comm ..
  exact (hc.eq_of_yes he) ▸ (show hull S p from hp)

include h in
lemma exists_label : ∃ (α : Type u) (_ : MeasurableSpace α) (z : Label L α),
    S ⊆ range z.cell ∧ z.All (hull S) :=
  ⟨_, _, _, h.subset_range_cell, h.world_all⟩

end Compatible

end Cell

namespace Label

lemma compatible (x : Label L α) : Cell.Compatible (range x.cell) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact x.cell_comm s t

lemma Comm.compatible {β : Type*} [MeasurableSpace β] {x : Label L α} {y : Label L β}
    (h : x.Comm y) : Cell.Compatible (range x.cell ∪ range y.cell) := by
  rintro _ (⟨s,rfl⟩|⟨s,rfl⟩) _ (⟨t,rfl⟩|⟨t,rfl⟩)
  · exact x.cell_comm s t
  · exact h s t
  · exact h.symm s t
  · exact y.cell_comm s t

lemma compatible_iUnion {ι : Sort*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    {x : ∀ i, Label L (A i)} (h : ∀ i j, (x i).Comm (x j)) :
    Cell.Compatible (⋃ i, range (x i).cell) := by
  intro _ hp _ hq
  obtain ⟨i,s,rfl⟩ := mem_iUnion.mp hp
  obtain ⟨j,t,rfl⟩ := mem_iUnion.mp hq
  exact h i j s t

end Label

end OAI.NumberTheory.BSD
