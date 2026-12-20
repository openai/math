module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Pane
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Seal

/-!
The **dock** at each tick: global cut made of
* current prefix
* padding for markers.

Padding on a positive axis is redundant but harmless.
On axis zero, the marker column only occurs in certain bands, with membership constant
across bands of a bin; and the prefix column depends on the selected bin but is
contained in every band of that bin. Thus the axis-zero dock events are clear.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Set OAI.NumberTheory.HeckeWeil.AR

variable {g n k : ℕ} {i : Axis g}

namespace Ruler

variable (r : Ruler n k i)

def padding (s : Finset (Fin n)) : Set (Coord g n) :=
  r.core.event ∪ ⋃ b ∈ s, (r.mark b).event

def dockage (b : Fin n) (t : ℕ) : Set (Coord g n) :=
  r.padding Finset.univ ∪ (r.pre b t).event

lemma mem_padding {s} {c} : c ∈ r.padding s ↔
    c ∈ r.core.event ∨ ∃ b ∈ s, c ∈ (r.mark b).event := by
  simp [padding]

namespace Ready

variable {r} (h : r.Ready)
include h

lemma padding_apron (s) : r.padding s ⊆ r.apron.event := by
  intro c hc
  rcases (r.mem_padding).mp hc with m|⟨b,-,m⟩
  · exact h.core_apron m
  · exact h.mark_apron b m

lemma cell_diff (b : Fin n) (a : Fin k) :
    (r.cell b a).event = (r.pre b (a+1)).event \ r.dockage b a := by
  ext c
  constructor
  · intro cc
    refine ⟨r.cell_pre b a cc, ?_⟩
    rintro (pad|start)
    · exact cc.2.1.not_ge ((h.padding_apron _ pad).2.trans (h.tick_mono (Nat.zero_le a)))
    · exact cc.2.1.not_ge start.2
  · rintro ⟨e,no⟩
    exact ⟨e.1, lt_of_not_ge (fun le => no (.inr ⟨e.1,le⟩)), e.2⟩

lemma not_padding (e : i = 0) (b) {c} (m : c ∈ (r.mark b).event) :
    c ∉ r.padding (Finset.Iio b) := by
  intro cc
  rcases r.mem_padding.mp cc with mem | ⟨d,lt,mem⟩
  · exact h.mark_not_core e b m mem
  · exact h.mark_not_before e m (Finset.mem_Iio.mp lt) mem

end Ready
end Ruler

lemma EnvJ.clear {j : Scale g} (h : EnvJ n k j) (b t) :
    Clear j b ((ruler n k j 0).dockage b t) := by
  intro c cc m m' col
  rcases cc with pad|edge
  · rcases (ruler n k j 0).mem_padding.mp pad with core|⟨d,-,mem⟩
    · exact h.pre_band ((h.ready 0).core_pre b t core) m'
    · exact (h.mark_band mem b m').mpr ((h.mark_band mem b m).mp col)
  · exact h.pre_band edge m'

namespace Layout

variable {L : Type 1} (p : Layout g n k L) (r : Frame g n k)

def hub (i : Axis g) : L :=
  p.A.put r.lab (p.rule i).core

def shield (i : Axis g) : L :=
  p.A.put r.lab (p.rule i).outer

def edge (i : Axis g) (t : ℕ) : L :=
  p.A.put r.lab ((p.rule i).pre r.bin t)

variable [RankLat L]

def pad (i : Axis g) (s : Finset (Fin n)) : L :=
  stack (p.hub r i) (fun b => p.A.put r.lab ((p.rule i).mark b)) s

def dock (i : Axis g) (t : ℕ) : L :=
  p.pad r i Finset.univ ⊔ p.edge r i t

lemma hub_pad (i s) : p.hub r i ≤ p.pad r i s := le_sup_left

lemma pad_mono (i) : Monotone (p.pad r i) :=
  fun _ _ => stack_mono

lemma mark_pad (i) {b} {s : Finset (Fin n)} (mem : b ∈ s) :
    p.A.put r.lab ((p.rule i).mark b) ≤ p.pad r i s :=
  le_stack (P := fun b => p.A.put r.lab ((p.rule i).mark b)) mem

lemma edge_dock (i t) : p.edge r i t ≤ p.dock r i t := le_sup_right

lemma pad_dock (i s t) : p.pad r i s ≤ p.dock r i t :=
  (p.pad_mono r i (Finset.subset_univ s)).trans le_sup_left

lemma hub_dock (i t) : p.hub r i ≤ p.dock r i t :=
  (p.hub_pad r i Finset.univ).trans le_sup_left

namespace Valid

variable {p} (h : p.Valid)
include h

lemma edge_match {m} (e : Match i r.lab m) {t} (le : t ≤ k) :
    p.A.Has m ((p.rule i).pre r.bin t).event (p.edge r i t) :=
  h.atlas.shape_match e ((h.ready i).pre_ok _ le)

lemma pad_match {m} (e : Match i r.lab m) (s) :
    p.A.Has m ((p.rule i).padding s) (p.pad r i s) :=
  h.atlas.sup (h.atlas.shape_match e (h.ready i).core_ok)
    (h.atlas.sup_finset s _ _ (fun _ _ => h.atlas.shape_match e ((h.ready i).mark_ok _)))

lemma dock_match {m} (e : Match i r.lab m) {t} (le : t ≤ k) :
    p.A.Has m ((p.rule i).dockage r.bin t) (p.dock r i t) :=
  h.atlas.sup (h.pad_match r e _) (h.edge_match r e le)

lemma shield_has (i) : p.A.Has r.lab (p.rule i).outer.event (p.shield r i) :=
  h.atlas.shape _ (h.ready i).outer_ok

lemma pad_has (i s) : p.A.Has r.lab ((p.rule i).padding s) (p.pad r i s) :=
  h.pad_match r .refl _

lemma edge_has (i) {t} (le : t ≤ k) :
    p.A.Has r.lab ((p.rule i).pre r.bin t).event (p.edge r i t) :=
  h.edge_match r .refl le

lemma dock_has (i) {t} (le : t ≤ k) :
    p.A.Has r.lab ((p.rule i).dockage r.bin t) (p.dock r i t) :=
  h.dock_match r .refl le

lemma edge_mono (i) {t u} (le : t ≤ u) (bound : u ≤ k) :
    p.edge r i t ≤ p.edge r i u :=
  h.atlas.mono (h.edge_has _ _ (le.trans bound)) (h.edge_has _ _ bound)
    ((h.ready i).pre_mono _ le)

lemma dock_mono (i) {t u} (le : t ≤ u) (bound : u ≤ k) :
    p.dock r i t ≤ p.dock r i u :=
  sup_le_sup le_rfl (h.edge_mono r i le bound)

lemma dock_step (i) (a : Fin k) :
    p.dock r i a ⊔ p.edge r i (a+1) = p.dock r i (a+1) := by
  unfold dock
  rw [sup_assoc, sup_eq_right.mpr (h.edge_mono r i (Nat.le_succ a.val) a.isLt)]

lemma dock_apron (i) : p.dock r i 0 ≤ p.A.put r.lab (p.rule i).apron :=
  h.atlas.mono (h.dock_has _ _ k.zero_le) (h.atlas.shape _ (h.ready i).apron_ok)
    (union_subset ((h.ready i).padding_apron _) ((h.ready i).pre_apron _))

lemma edge_shield (i) {t} (le : t ≤ k) : p.edge r i t ≤ p.shield r i :=
  h.atlas.mono (h.edge_has _ _ le) (h.shield_has ..) ((h.ready i).pre_outer _ le)

lemma pad_shield (i s) : p.pad r i s ≤ p.shield r i :=
  h.atlas.mono (h.pad_has ..) (h.shield_has ..)
    (((h.ready i).padding_apron _).trans (h.ready i).apron_outer)

lemma dock_shield (i) {t} (le : t ≤ k) : p.dock r i t ≤ p.shield r i :=
  sup_le (h.pad_shield ..) (h.edge_shield _ _ le)

lemma patch_hub (i x t) : p.A.put r.lab (p.patch i x t) ≤ p.hub r i :=
  h.atlas.put_mono _ (h.patch_ok ..) (h.ready i).core_ok (h.patch_core ..)

lemma hub_shield (i) : p.hub r i ≤ p.shield r i :=
  (p.hub_dock ..).trans (h.dock_shield _ _ k.zero_le)

lemma panels (m : Fin (grids g n)) : ∃ X, p.A.Has r.lab (panel n p.j r.bin m) X := by
  have col := h.atlas.west r.lab (h.band_ok r.bin m) (right_mem_Icc.mpr (by positivity))
  simp only [Coord.zero_le, and_true] at col
  exact ⟨_, col⟩

open OAI.NumberTheory.ShaFiniteness

variable [FlagTheory.{1}] {f : Target g n L} (law : ShapeLaw p.A p.j f)
include law

lemma protected_by (i m) {t} (ht : t ∈ UnitBand) :
    cut (f r.lab r.bin m) t ≤ p.shield r i :=
  h.atlas.mono (law.level _ _ _ ht) (h.shield_has ..) (h.cover i r.bin m ht.1)

lemma seal_dock {E : L} (room : Window.root.Room E (p.shield r 0)) {t} (le : t ≤ k) :
    Seal (range (f r.lab r.bin)) (E ⊔ p.dock r 0 t) := by
  have hood : Hood p.A p.j f r.lab r.bin E (p.shield r 0) :=
    ⟨h.atlas, law, room, h.protected_by r law 0, h.panels r⟩
  exact hood.seal (h.dock_has r 0 le) (h.shield_has ..) (h.dock_shield _ _ le)
    (h.toEnvJ.clear r.bin t)

end Valid

/-! ### Locality -/

variable {p r} {q : Layout g n k L} {s : Frame g n k}

lemma pad_congr (atlas : p.A = q.A) (scale : p.rule i = q.rule i)
    (e : Match i r.lab s.lab) (bins) :
    p.pad r i bins = q.pad s i bins := by
  unfold pad hub
  rw [atlas, scale]
  exact stack_congr (e.put _) (fun _ _ => e.put _)

end Layout

lemma Frame.Before.pair {r s : Frame g n k} (e : r.Before s (i.val + 1)) :
    Match i r.lab s.lab :=
  ⟨(e.2 _ (Nat.zero_lt_succ _)).lab, (e.2 _ (Nat.lt_succ_self _)).lab⟩

namespace Layout.Before

variable {L : Type 1} {p q : Layout g n k L} {r s : Frame g n k}
  (h : p.Before q (i.val + 1)) (e : r.Before s (i.val + 1))
include h e

lemma edge (t) : p.edge r i t = q.edge s i t := by
  unfold Layout.edge
  rw [h.atlas, h.ruler (Nat.lt_succ_self i.val), e.1 (Nat.zero_lt_succ _)]
  exact e.pair.put _

lemma dock [RankLat L] (t) : p.dock r i t = q.dock s i t :=
  congrArg₂ _ (pad_congr h.atlas (h.ruler (Nat.lt_succ_self _)) e.pair _) (h.edge e _)

end Layout.Before

/-! ### Transition in the presence of room -/

namespace Layout.Valid

variable {L : Type 1} [RankLat L] {p : Layout g n k L} {r : Frame g n k}
  {W : Window L} {c : Set (Coord g n)} {ρ} {E : L}
  (h : p.Valid) (pane : Pane p.A r i.val W c ρ)
  (room : W.Room E (W.view (p.shield r i)))
include h pane

lemma roof_step (E) (a : Fin k) :
    (W.zoom E (p.dock r i a) (p.edge r i (a+1))).roof =
      E ⊔ W.view (p.dock r i (a+1)) := by
  rw [(pane.chart (r.agrees_lab _)).roof (h.dock_has r i a.isLt.le) (h.edge_has r i a.isLt),
    h.dock_step]

include room

lemma descend (a : Fin k) {m} (e : r.Agrees (i.val + 1) m) :
    Descent p.A m W (W.view (p.shield r i))
      (W.zoom E (p.dock r i a) (p.edge r i (a+1)))
      (c ∩ ((p.rule i).cell r.bin a).event) :=
  (pane.chart e.prev).zoom room (h.dock_match r e.pair a.isLt.le) (h.edge_match r e.pair a.isLt)
    (W.view_mono (h.dock_shield _ _ a.isLt.le)) (W.view_mono (h.edge_shield _ _ a.isLt))
    (by rw [(h.ready i).cell_diff, inter_sdiff_assoc])

lemma next (a : Fin k) :
    Pane p.A r (i.val + 1)
      (W.zoom E (p.dock r i a) (p.edge r i (a+1)))
      (c ∩ ((p.rule i).cell r.bin a).event) (ρ * (η k * v n p.j i)) := by
  have box := pane.box.next (h.cell_box i r.bin a)
  have step {m} (e : r.Agrees (i.val + 1) m) := h.descend pane room a e
  refine ⟨by simp, box,
    (step (r.agrees_lab _)).rank_box box (zero_mem_early _ (Nat.zero_lt_succ _)),
    fun e => (step e).chart, fun _ _ e => (step e).full, fun _ => ?_⟩
  have ok := (h.ready i).pre_ok r.bin a.isLt
  by_cases pos : 0 < i.val
  · obtain ⟨d,w,b,cap⟩ := pane.shadow pos
    exact ⟨_,_, b.next_shape ok, fun e =>
      h.atlas.inf (cap e.prev) (h.edge_match r e.pair a.isLt)⟩
  · have start : i.val = 0 := Nat.eq_zero_of_not_pos pos
    have eq : early g (i.val + 1) = {i} := by rw [early_succ, start, early_zero]; rfl
    refine ⟨_,_, eq ▸ Box.shape ok, ?_⟩
    intro m e
    rw [pane.start start]
    simpa only [Window.zoom, Window.root, top_inf_eq] using h.edge_match r e.pair a.isLt

end Layout.Valid
end OAI.NumberTheory.BSD.RADCOM.Find.Search
