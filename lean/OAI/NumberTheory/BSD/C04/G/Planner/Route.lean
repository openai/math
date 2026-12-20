module
public import OAI.NumberTheory.BSD.C04.G.Planner.Script

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

variable (r) in
/-- System of scripts at one scale vector. -/
abbrev Course := (i : Fin b.D) → Fin r.n → r.Cells → r.Script i

namespace Course

variable {j : r.J} (C : r.Course) {P : r.Plan j}

/-- Still going forward: all earlier cells have been central. -/
def Live (bin : Fin r.n) (m : r.Cells) (i : Fin b.D) : Prop :=
  ∀ a < i, m a ∈ (C a bin m).center

instance (bin m i) : Decidable (C.Live bin m i) := by unfold Live; infer_instance

lemma live_zero (bin m) : C.Live bin m 0 := fun a ha ↦ False.elim (by simp at ha)

lemma dead_nonzero {bin m i} (h : ¬ C.Live bin m i) : i ≠ 0 := by
  rintro rfl
  exact h (C.live_zero _ _)

/-- Observation mask from a script probe. -/
def mask (bin : Fin r.n) (i : Fin b.D) (p : r.Pos) : Finset r.Cells :=
  {m | C.Live bin m i ∧ m i ∈ (C i bin m).probe p}

/-- A course supports a plan. -/
structure Covers (P : r.Plan j) : Prop where
  good (i bin m) : (C i bin m).Good
  history {i bin m m'} : (∀ a < i, m a = m' a) → C i bin m = C i bin m'
  start (i bin m) : (C i bin m).start = r.initial j i
  seq_zero (bin bin' m) : (C 0 bin m).seq = (C 0 bin' m).seq
  balanced : P.Balanced
  mask : P.mask = C.mask
  col_unique {i : Fin b.D} : i ≠ 0 → ∀ x y : r.Cell i, x.col = y.col

variable {C} {bin bin' : Fin r.n} {m m' : r.Cells} {i a : Fin b.D} {p : r.Pos}

lemma mem_mask :
    m ∈ C.mask bin i p ↔ C.Live bin m i ∧ m i ∈ (C i bin m).probe p := by simp [mask]

lemma Covers.on_mask (h : C.Covers P) (hm : m ∈ P.mask bin i p) :
    C.Live bin m i ∧ m i ∈ (C i bin m).probe p :=
  mem_mask.mp (h.mask ▸ hm)

lemma Covers.live_congr (h : C.Covers P) (e : ∀ a < i, m a = m' a) :
    C.Live bin m i ↔ C.Live bin m' i := by
  unfold Live
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ ?_
  rw [e a ha, h.history (i := a) (fun d hd ↦ e d (hd.trans ha))]

lemma Covers.dead (h : C.Covers P) (hmi : m i ∈ r.initial j i) (ha : i < a) :
    ¬ C.Live bin m a := by
  intro hl
  have hx := (h.good _ _ _).not_start (hl i ha)
  rw [h.start] at hx
  exact hx hmi

variable (C)

/-- Trial choice for one axis (if any). -/
def action (i : Fin b.D) : Option (Fin b.D × r.Pos) → Option r.Pos
  | none => none
  | some (a,p) => if a = i then some p else none

lemma action_some {tag} : action i tag = some p ↔ tag = some (i,p) := by
  rcases tag with _ | ⟨x,q⟩ <;> simp [action]

variable {C} {l l' : P.Leaf}

lemma Covers.action_spec (h : C.Covers P) (i)
    {f tag} (hact : (f,tag,m) ∈ l.active) :
    (C i l.choice.bin m).Allowed (l.track f i) (m i) (action i tag) ∧
      (¬ C.Live l.choice.bin m i → action i tag = none) := by
  cases ho : action i tag with
  | none => exact ⟨trivial,fun _ ↦ rfl⟩
  | some p =>
    obtain rfl := action_some.mp ho
    obtain ⟨hpos,hm,hwin⟩ := hact
    obtain ⟨hl,hp⟩ := h.on_mask hm
    exact ⟨⟨hpos,hp,mt (h.balanced.query_selected_iff ..).mp hwin⟩,
      fun hn ↦ (hn hl).elim⟩

variable [r.Room] (C)

/-- Canonical placements (for all cells central). -/
def canonical (bin : Fin r.n) (m : r.Cells) (u : r.Blocks) : r.Addr :=
  fun i ↦ (C i bin m).canonical (u i) (m i)

/-- Address for an atom. -/
def route (l : P.Leaf) : r.Atom → r.Addr
  | (f,tag,m) => fun i ↦
    if C.Live l.choice.bin m i then
      (C i l.choice.bin m).take (l.track f i) (m i) (action i tag)
    else .rev (m i)

lemma cells (l : P.Leaf) (x) : (C.route l x).cells = x.2.2 := by
  rcases x with ⟨f,tag,m⟩
  ext1 i
  unfold Addr.cells
  simp only [route]
  split
  · exact Script.take_cell ..
  · rfl

lemma tracks (l : P.Leaf) (f) (m) :
    (C.route l (f,none,m)).Tracks l.choice.labels := by
  intro i s label h
  simp only [route, action, Script.take] at h
  split at h
  · obtain ⟨_,he⟩ := (C i l.choice.bin m).target_label (l.track f i) (m i)
    exact (Prod.mk.inj (Option.some.inj (h.symm.trans he))).2
  · cases h

variable {C} {x y : r.Atom}

lemma Covers.central (h : C.Covers P) (l : P.Leaf) (f)
    (hm : ∀ i, m i ∈ (C i l.choice.bin m).center) :
    C.route l (f,none,m) =
      (C.canonical l.choice.bin m l.choice.blocks).move (fun i ↦ (l.track f i).perm) := by
  funext i
  have hl : C.Live l.choice.bin m i := fun a _ ↦ hm a
  simp only [route, hl, ↓reduceIte]
  exact (h.good ..).target_center (h.balanced.track_good ..) (hm i)

lemma Covers.valid (h : C.Covers P) (hx : x ∈ l.active) :
    (C.route l x).Valid := by
  rcases x with ⟨f,tag,m⟩
  intro i
  simp only [route]
  split
  · exact (h.good ..).valid (h.balanced.track_good ..) (h.action_spec _ hx).1
  · exact C.dead_nonzero ‹_›

omit [r.Room] in
lemma action_inj {tag tag' : Option (Fin b.D × r.Pos)}
    (h : ∀ i, action i tag = action i tag') : tag = tag' := by
  have this (i p) : tag = some (i,p) ↔ tag' = some (i,p) := by
    simp only [←action_some, h]
  exact Option.ext fun (i,p) ↦ this i p

lemma Covers.route_inj (h : C.Covers P)
    (hx : x ∈ l.active) (hy : y ∈ l.active)
    (hf : x.1 = y.1) (he : C.route l x = C.route l y) : x = y := by
  have hm := congrArg Addr.cells he
  rw [cells, cells] at hm
  rcases x with ⟨f,tag,m⟩
  rcases y with ⟨_,tag',_⟩
  cases hf; cases hm
  suffices tag = tag' by rw [this]
  apply action_inj
  intro i
  obtain ⟨hx₁,hx₂⟩ := h.action_spec i hx
  obtain ⟨hy₁,hy₂⟩ := h.action_spec i hy
  have hi := congrFun he i
  simp only [route] at hi
  split at hi
  · exact Script.take_inj (h.balanced.track_good ..) hx₁ hy₁ hi
  · rw [hx₂ ‹_›, hy₂ ‹_›]

lemma Covers.before (h : C.Covers P)
    (hx : x ∈ l.active) (hy : y ∈ l.active) (hf : x.1 = y.1) (hne : x ≠ y) :
    (C.route l x).Before (C.route l y) ∨ (C.route l y).Before (C.route l x) := by
  refine Addr.before_or_before (mt (h.route_inj hx hy hf) hne) ?_
  intro i earlier
  change ∀ a < i, (C.route l x).cells a = (C.route l y).cells a at earlier
  rw [cells, cells] at earlier
  rcases x with ⟨f,tag,m⟩
  rcases y with ⟨_,tag',m'⟩
  cases hf
  change ∀ a < i, m a = m' a at earlier
  have hx₁ := (h.action_spec i hx).1

  rw [h.history earlier] at hx₁
  simp only [route, h.live_congr earlier, h.history earlier]
  split
  · exact (h.good ..).compat (h.balanced.track_good ..) hx₁ (h.action_spec _ hy).1
  · exact Step.compat_rev _ _ (h.col_unique (C.dead_nonzero ‹_›) ..)

/-! ### Key causality -/

variable {f : Fin r.copies}

lemma Covers.tap_here (h : C.Covers P) (hm : m ∈ P.mask l.choice.bin i p) :
    C.route l (l.tap i p f m) i =
      (C i l.choice.bin m).trial (l.track f i) p (m i) := by
  obtain ⟨hl,hp⟩ := h.on_mask hm
  simp only [Plan.Leaf.tap, route, hl, ↓reduceIte]
  split
  · exact (Script.trial_eq_target (h.balanced.track_good ..)
      ((h.balanced.query_selected_iff ..).mpr ‹_›) hp).symm
  · simp [action, Script.take]

lemma tap_else (hai : a ≠ i) :
    C.route l (l.tap i p f m) a = C.route l (f,none,m) a := by
  by_cases h : l.win i p f
  · simp [Plan.Leaf.tap, h]
  · simp [Plan.Leaf.tap, h, route, action, Ne.symm hai]

lemma Covers.tap_later (h : C.Covers P) (hm : m ∈ P.mask l.choice.bin i p)
    (ha : i < a) : C.route l (l.tap i p f m) a = .rev (m a) := by
  rw [tap_else ha.ne']
  simp only [route, h.dead (P.initial hm) ha, ↓reduceIte]

lemma target_congr (hb : l.choice.bin = l'.choice.bin) (hi : l.Match l' i) :
    C.route l (f,none,m) i = C.route l' (f,none,m) i := by
  simp only [route, hb, hi.track_eq (fun _ ↦ hb)]

lemma Covers.causal (h : C.Covers P) :
    P.Causal (fun l x ↦ (x.1, C.route l x)) where
  tap l l' i p f _ _ hb ha hs hh m hm := by
    have hm' : m ∈ P.mask l'.choice.bin i p := by
      obtain rfl|hi := eq_or_ne i 0
      · rwa [P.mask_zero _ l.choice.bin]
      · rwa [← hb hi]
    refine Prod.ext rfl (funext fun a ↦ ?_)
    simp only
    rcases lt_trichotomy a i with hai|rfl|hia
    · rw [tap_else hai.ne, tap_else hai.ne]
      exact target_congr (hb (ne_zero_of_lt hai)) (ha a hai)
    · rw [h.tap_here hm, h.tap_here hm']
      apply Script.trial_congr
      · obtain rfl | hi := eq_or_ne a 0
        · exact h.seq_zero ..
        · rw [hb hi]
      · intro q hq
        apply Plan.Leaf.query_eq hb
        rcases hq.lt_or_eq with hqp | rfl
        · rw [hs q hqp]
        · exact hh f le_rfl
    · rw [h.tap_later hm hia, h.tap_later hm' hia]
  ruler l l' e f m hm := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    simp only
    obtain rfl|hi := eq_or_ne i 0

    · simp only [route, live_zero, ↓reduceIte, action, Script.take,
        e.track_eq (by simp)]
      apply Script.target_congr_start (h.seq_zero ..)
      · simp only [h.start]
      · rwa [h.start]
    · have hi' : 0 < i := Fin.pos_of_ne_zero hi
      simp only [route, h.dead hm hi', ↓reduceIte]
  target l l' hc ht f m := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have e : l.Match l' i := ⟨by rw [hc], by rw [hc], by rw [ht]⟩
    exact target_congr (by rw [hc]) e

end Course

end OAI.NumberTheory.BSD.C04.G.Round
