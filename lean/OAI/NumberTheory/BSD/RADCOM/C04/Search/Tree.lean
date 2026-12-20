module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Dock

/-!
Central tree of windows.

Nodes are histories (words on Fin k). At a node of length i, we use the ruler
and plan on axis i, operating in the window obtained by descending through the
cells of the history on earlier axes. In particular we build **piles** of token
shapes, installed on separate labels and viewed through this window. The pile
through the selected block serves as a new baseline for the endpoints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR

variable {g n k l : ℕ}

namespace Hist

def nil : Hist k 0 := Fin.elim0

def start (g : ℕ) : Hist k (0 : Axis g).val := nil

lemma start_eq (x : Hist k (0 : Axis g).val) : start g = x :=
  @Subsingleton.elim (Hist k 0) _ _ _

def push (x : Hist k l) (a : Fin k) : Hist k (l+1) := Fin.snoc x a

lemma pop (x : Hist k (l+1)) : ∃ (y : Hist k l) (a : Fin k), y.push a = x :=
  ⟨_,_, Fin.snoc_init_self x⟩

lemma push_lt (x : Hist k l) (a) {j} (hj : j < l) :
    x.push a ⟨j,hj.trans (Nat.lt_succ_self _)⟩ = x ⟨j,hj⟩ :=
  Fin.snoc_castSucc (α := fun _ => Fin k) a x ⟨j,hj⟩

lemma push_self (x : Hist k l) (a) :
    x.push a ⟨l,Nat.lt_succ_self _⟩ = a :=
  Fin.snoc_last (α := fun _ => Fin k) a x

lemma induct {P : ∀ {l}, Hist k l → Prop}
    (root : P nil)
    (next : ∀ (i : Axis g) (x : Hist k i.val), P x → ∀ a, P (x.push a)) :
    ∀ {l}, l ≤ g + 1 → ∀ x : Hist k l, P x := by
  intro l
  induction l with
  | zero => exact fun _ x => (Subsingleton.elim nil x) ▸ root
  | succ l ih =>
    intro le x
    obtain ⟨y,a,rfl⟩ := pop x
    exact next ⟨l,le⟩ y (ih (Nat.le_of_succ_le le) y) a

end Hist

namespace Layout

variable {L : Type 1} (p : Layout g n k L) (r : Frame g n k)

def cell (x : Hist k l) : Set (Coord g n) :=
  {c | ∀ (i : Axis g) (lt : i.val < l), c ∈ ((p.rule i).cell r.bin (x ⟨i.val,lt⟩)).event}

def ρ (l : ℕ) : ℝ :=
  ∏ i ∈ early g l, (η k * v n p.j i)

lemma cell_zero (x : Hist k 0) : p.cell r x = Set.univ := by simp [cell]

lemma cell_next (i : Axis g) (x : Hist k i.val) (a) :
    p.cell r (x.push a) = p.cell r x ∩ ((p.rule i).cell r.bin a).event := by
  ext c
  constructor
  · intro h
    exact ⟨fun j lt => by rw [← Hist.push_lt x a lt]; exact h _ _,
      by rw [← Hist.push_self x a]; exact h _ _⟩
  · intro h j lt
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq | prev
    · obtain rfl : j = i := Fin.ext eq
      rw [Hist.push_self]
      exact h.2
    · rw [Hist.push_lt _ _ prev]
      exact h.1 _ _

lemma ρ_zero : p.ρ 0 = 1 := by rw [ρ, early_zero, Finset.prod_empty]

lemma ρ_next (i : Axis g) : p.ρ (i.val+1) = p.ρ i.val * (η k * v n p.j i) := by
  unfold ρ
  rw [early_succ, Finset.prod_insert (not_mem_early i), mul_comm]

/-- Shape installed on the extra label of a token. -/
def token (i : Axis g) (x : Hist k i.val) (t : Token n k) : L :=
  p.A.onLabel r (r.tag i x t) (p.patch i x t)

variable [RankLat L]

lemma Valid.ρ_pos {p : Layout g n k L} (h : p.Valid) (l) : 0 < p.ρ l :=
  Finset.prod_pos (fun _ _ => mul_pos h.ηpos (v_pos h.pos _ _))

/-- Window at a history. -/
def win : {l : ℕ} → Hist k l → Window L
  | 0, _ => .root
  | l+1, y =>
    if hi : l < g+1 then
      let i : Axis g := ⟨l,hi⟩
      let a := y (Fin.last l)
      let x : Hist k l := Fin.init y
      let W := win x
      W.zoom (stack W.base (fun t => W.view (p.token r i x t)) (r.keep i))
        (p.dock r i a) (p.edge r i (a+1))
    else .root

def showToken (i : Axis g) (x : Hist k i.val) (t : Token n k) : L :=
  (p.win r x).view (p.token r i x t)

def pile (i : Axis g) (x : Hist k i.val) : Finset (Token n k) → L :=
  stack (p.win r x).base (p.showToken r i x)

/-- Baseline: pile through the selected block. -/
def baseline (i : Axis g) (x : Hist k i.val) : L :=
  p.pile r i x (r.keep i)

/-- Endpoint at tick t in this node. -/
def tip (i : Axis g) (x : Hist k i.val) (t : ℕ) : L :=
  p.baseline r i x ⊔ (p.win r x).view (p.dock r i t)

def peak : L := p.tip r 0 (.start g) k

lemma win_zero (x : Hist k 0) : p.win r x = .root := by rw [win]

lemma win_first (x : Hist k (0 : Axis g).val) : p.win r x = .root :=
  p.win_zero r x

lemma win_next (i : Axis g) (x : Hist k i.val) (a) :
    p.win r (x.push a) =
      (p.win r x).zoom (p.baseline r i x) (p.dock r i a) (p.edge r i (a+1)) := by
  rw [win, dite_eq_left i.isLt]
  simp only [Hist.push, Fin.init_snoc, Fin.snoc_last]
  rfl

lemma base_next (i : Axis g) (x : Hist k i.val) (a) :
    (p.win r (x.push a)).base = p.tip r i x a := by rw [p.win_next r i]; rfl

lemma base_pile (i x s) : (p.win r x).base ≤ p.pile r i x s := le_sup_left

lemma pile_roof (i x s) : p.pile r i x s ≤ (p.win r x).roof :=
  stack_le (Window.le_roof _) (fun _ _ => Window.view_le ..)

lemma inside_next (i : Axis g) (x : Hist k i.val) (a) :
    (p.win r (x.push a)).step.Inside (p.win r x).step := by
  rw [p.win_next r i]
  exact Window.zoom_inside _ (p.pile_roof r i x _) _ _

lemma pile_empty (i x) : p.pile r i x ∅ = (p.win r x).base := stack_empty ..

lemma pile_mono (i x) : Monotone (p.pile r i x) := fun _ _ => stack_mono

lemma le_pile (i x) {t} {s : Finset (Token n k)} (mem : t ∈ s) :
    p.showToken r i x t ≤ p.pile r i x s := le_stack mem

lemma baseline_tip (i x t) : p.baseline r i x ≤ p.tip r i x t := le_sup_left

lemma tip_roof (i x t) : p.tip r i x t ≤ (p.win r x).roof :=
  sup_le (p.pile_roof ..) (Window.view_le ..)

/-! ### The invariant -/

/-- Family including token cuts and the shield. -/
def shown (i : Axis g) (x : Hist k i.val) (t : Option (Token n k)) : L :=
  t.elim ((p.win r x).view (p.shield r i)) (p.showToken r i x)

namespace Setup

variable {p r} (h : p.Setup r)
include h

lemma free_shown (i : Axis g) (x : Hist k i.val)
    (ih : Pane p.A r i.val (p.win r x) (p.cell r x) (p.ρ i.val)) :
    Free (p.win r x).base (p.shown r i x) := by
  let lab (t) := Option.elim t (r.lab i) (r.tag i x)
  let shape (t) := Option.elim t (p.rule i).outer (p.patch i x)
  have eq : p.shown r i x = fun t => (p.win r x).view (p.A.onLabel r (lab t) (shape t)) := by
    funext t
    cases t with
    | none =>
      change _ = (p.win r x).view (p.A.onLabel r (r.lab i) (p.rule i).outer)
      rw [Atlas.onLabel_lab]
      rfl
    | some t => rfl
  rw [eq]
  refine ih.free_labels lab (h.frame.tags i x) shape ?_ ?_
  · rintro (_|t)
    · exact (h.ready i).outer_ok
    · exact h.patch_ok i x t
  · rw [Fintype.sum_option]
    exact (add_le_add (h.ready i).outer_small (h.tokens_hi i x)).trans (by linarith)

lemma open_room (i : Axis g) (x : Hist k i.val)
    (ih : Pane p.A r i.val (p.win r x) (p.cell r x) (p.ρ i.val)) (s) :
    (p.win r x).Room (p.pile r i x s) ((p.win r x).view (p.shield r i)) :=
  ⟨p.pile_roof .., (h.free_shown i x ih).apart (P := p.showToken r i x) (fun _ => rfl) s⟩

lemma pane : ∀ {l}, l ≤ g + 1 → ∀ x : Hist k l,
    Pane p.A r l (p.win r x) (p.cell r x) (p.ρ l) := by
  refine @Hist.induct g k _ ?_ ?_
  · rw [p.win_zero, p.cell_zero, p.ρ_zero]
    exact .root h.atlas h.one
  · intro i x ih a
    rw [p.win_next r i, p.cell_next r i, p.ρ_next]
    exact h.next ih (h.open_room i x ih (r.keep i)) a

lemma node (i : Axis g) (x : Hist k i.val) :
    Pane p.A r i.val (p.win r x) (p.cell r x) (p.ρ i.val) :=
  h.pane i.isLt.le x

lemma room (i x s) :
    (p.win r x).Room (p.pile r i x s) ((p.win r x).view (p.shield r i)) :=
  h.open_room i x (h.node i x) s

lemma free_tokens (i x) : Free (p.win r x).base (p.showToken r i x) :=
  (h.free_shown i x (h.node i x)).restrict .some (fun _ => rfl)

lemma room_token (i x) {s : Finset (Token n k)} {t} (m : t ∉ s) :
    (p.win r x).Room (p.pile r i x s) (p.showToken r i x t) :=
  ⟨p.pile_roof .., (h.free_tokens i x).meet m⟩

lemma token_rank (i x t) : len (p.showToken r i x t) - len (p.win r x).base =
    p.ρ i.val * (p.patch i x t).amount :=
  (h.node i x).view_len_label _ (h.patch_ok ..)

lemma pile_rank (i x s) : len (p.pile r i x s) - len (p.win r x).base =
    p.ρ i.val * ∑ t ∈ s, (p.patch i x t).amount := by
  rw [pile, (h.free_tokens i x).rank]
  simp only [h.token_rank, Finset.mul_sum]

lemma roof_next (i : Axis g) (x : Hist k i.val) (a) :
    (p.win r (x.push a)).roof = p.tip r i x (a+1) := by
  rw [p.win_next r i]
  exact h.roof_step (h.node i x) _ _

lemma tip_mono (i x) {s t} (le : s ≤ t) (bound : t ≤ k) :
    p.tip r i x s ≤ p.tip r i x t :=
  sup_le_sup le_rfl ((p.win r x).view_mono (h.dock_mono _ _ le bound))

open OAI.NumberTheory.ShaFiniteness

variable [FlagTheory.{1}] {f : Target g n L} (law : ShapeLaw p.A p.j f)
include law

lemma seal_peak : Seal (Set.range (f r.lab r.bin)) (p.peak r) := by
  rw [peak, tip, p.win_first, Window.root_view]
  refine h.seal_dock r law ?_ le_rfl
  have rm := h.room (i := 0) (.start g) (r.keep 0)
  rw [p.win_first, Window.root_view] at rm
  exact rm

lemma direct (m) {t} (ht : t ∈ UnitBand) :
    ∀ {l}, l ≤ g + 1 → ∀ x : Hist k l, (p.win r x).Direct (cut (f r.lab r.bin m) t) := by
  refine @Hist.induct g k _ ?_ ?_
  · rw [p.win_zero]
    exact Window.root_direct _
  · intro i x ih a
    rw [p.win_next r i]
    exact (h.descend (h.node i x) (h.room i x (r.keep i)) a (r.agrees_lab _)).direct
      (law.level _ _ _ ht) ih ((p.win r x).view_mono (h.protected_by r law i m ht))

end Setup

/-! ### Locality -/

namespace Before

variable {p r} {q : Layout g n k L} {s : Frame g n k} {i : Axis g}

omit [RankLat L] in
lemma token (h : p.Before q i.val) (e : r.Before s i.val) (x t)
    (plan : p.plan i t.1 = q.plan i t.1)
    (tag : r.tag i x t = s.tag i x t) :
    p.token r i x t = q.token s i x t := by
  unfold Layout.token Atlas.onLabel
  rw [h.atlas, patch_congr x t plan]
  exact (e.withLab tag).put _

lemma pile_aux (h : p.Before q i.val) (e : r.Before s i.val)
    {x} (eq : p.win r x = q.win s x) (ts : Finset (Token n k))
    (plan : ∀ t ∈ ts, p.plan i t.1 = q.plan i t.1)
    (tag : ∀ t ∈ ts, r.tag i x t = s.tag i x t) :
    p.pile r i x ts = q.pile s i x ts := by
  refine stack_congr (congrArg Window.base eq) ?_
  intro t mem
  rw [showToken, showToken, eq, h.token e x t (plan t mem) (tag t mem)]

lemma baseline_aux (h : p.Before q (i.val+1)) (e : r.Before s i.val)
    (here : r.At s i) {x} (eq : p.win r x = q.win s x) :
    p.baseline r i x = q.baseline s i x := by
  rw [baseline, baseline, here.keep]
  exact (h.mono (Nat.le_succ _)).pile_aux e eq _ (fun _ _ => congrFun (h.plan i (by omega)) _)
    (fun _ _ => here.tag ..)

lemma win_aux :
    ∀ {l}, l ≤ g + 1 → ∀ x : Hist k l, p.Before q l → r.Before s l → p.win r x = q.win s x := by
  refine @Hist.induct g k _ ?_ ?_
  · intros; rw [p.win_zero, q.win_zero]
  · intro i x ih a h e
    have e' := e.mono (Nat.le_succ _)
    have eq := ih (h.mono (Nat.le_succ _)) e'
    rw [p.win_next r i, q.win_next s i, eq, h.dock e, h.edge e,
      h.baseline_aux e' (e.2 _ (Nat.lt_succ_self _)) eq]

lemma win (h : p.Before q i.val) (e : r.Before s i.val) (x : Hist k i.val) :
    p.win r x = q.win s x := win_aux i.isLt.le x h e

lemma pile (h : p.Before q i.val) (e : r.Before s i.val) (x) (ts : Finset (Token n k))
    (plan : ∀ t ∈ ts, p.plan i t.1 = q.plan i t.1)
    (tag : ∀ t ∈ ts, r.tag i x t = s.tag i x t) :
    p.pile r i x ts = q.pile s i x ts :=
  h.pile_aux e (h.win e x) ts plan tag

omit [RankLat L] in
lemma ρ (h : p.Before q l) : p.ρ l = q.ρ l := by
  unfold Layout.ρ v
  exact Finset.prod_congr rfl (fun j m => by rw [h.scale j (mem_early.mp m)])

end Before

section

variable {r} {s : Frame g n k} {i : Axis g}

lemma win_congr (e : r.Before s i.val) (x : Hist k i.val) :
    p.win r x = p.win s x :=
  Before.win .refl e x

lemma pile_congr (e : r.Before s i.val) (x) (ts : Finset (Token n k))
    (tag : ∀ t ∈ ts, r.tag i x t = s.tag i x t) :
    p.pile r i x ts = p.pile s i x ts :=
  Before.pile .refl e x ts (fun _ _ => rfl) tag

lemma baseline_congr (e : r.Before s i.val) (here : r.At s i) (x) :
    p.baseline r i x = p.baseline s i x :=
  Before.baseline_aux .refl e here (p.win_congr e x)

end

/-! ### Alignment of the tree -/

/-- Front part before all children. All probes demanded at this history
will be placed in here. -/
def foyer (i : Axis g) (x : Hist k i.val) : Step L :=
  ⟨(p.win r x).base, p.tip r i x 0⟩

lemma foyer_inside (i x) : (p.foyer r i x).Inside (p.win r x).step :=
  ⟨le_rfl,p.tip_roof ..⟩

namespace Setup

variable {p r} (h : p.Setup r)
include h

lemma push_lt (i : Axis g) (x : Hist k i.val) {a b : Fin k} (lt : a < b) :
    (p.win r (x.push a)).roof ≤ (p.win r (x.push b)).base := by
  rw [h.roof_next i, p.base_next r i]
  exact h.tip_mono i x lt b.isLt.le

lemma apart_aux :
    ∀ {l}, l ≤ g + 1 → ∀ x y : Hist k l, x ≠ y →
      (p.win r x).step.Apart (p.win r y).step := by
  refine @Hist.induct g k (fun {_} x => ∀ y, x ≠ y →
    (p.win r x).step.Apart (p.win r y).step) ?_ ?_
  · intro y ne; exact (ne (Subsingleton.elim ..)).elim
  · intro i x ih a z
    obtain ⟨y,b,rfl⟩ := z.pop
    intro ne
    by_cases eq : x = y
    · subst y
      exact Or.imp (h.push_lt i x) (h.push_lt i x)
        (lt_or_gt_of_ne (show a ≠ b from ne ∘ congrArg _))
    · exact ((ih y eq).left (p.inside_next r i x a)).right (p.inside_next r i y b)

lemma apart_win (le : l ≤ g + 1) {x y : Hist k l} (ne : x ≠ y) :
    (p.win r x).step.Apart (p.win r y).step :=
  h.apart_aux le x y ne

lemma cross_aux :
    ∀ {l}, l ≤ g+1 → ∀ (y : Hist k l) (i : Axis g), i.val < l →
      ∀ x, (p.foyer r i x).Apart (p.win r y).step := by
  refine @Hist.induct g k (fun {l} y => ∀ i : Axis g, i.val < l → ∀ x,
    (p.foyer r i x).Apart (p.win r y).step) (by simp) ?_
  intro j y ih a i lt x
  rcases (show i ≤ j from Nat.le_of_lt_succ lt).lt_or_eq with earlier|rfl
  · exact (ih i earlier x).right (p.inside_next r j y a)
  · by_cases eq : x = y
    · subst y
      left
      change p.tip r i x 0 ≤ (p.win r (x.push a)).base
      rw [p.base_next r i]
      exact h.tip_mono i x (Nat.zero_le _) a.isLt.le
    · exact ((h.apart_win i.isLt.le eq).left (p.foyer_inside r i x)).right
        (p.inside_next r i y a)

lemma cross_full (i x) (y : Hist k (g+1)) : (p.foyer r i x).Apart (p.win r y).step :=
  h.cross_aux le_rfl y i i.isLt x

lemma cross {i j : Axis g} (ne : i ≠ j) (x y) :
    (p.foyer r i x).Apart (p.foyer r j y) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (h.cross_aux j.isLt.le y i lt x).right (p.foyer_inside ..)
  · exact ((h.cross_aux i.isLt.le x j gt y).right (p.foyer_inside ..)).symm

lemma apart_foyer (i) {x y} (ne : x ≠ y) :
    (p.foyer r i x).Apart (p.foyer r i y) :=
  ((h.apart_win i.isLt.le ne).left (p.foyer_inside ..)).right (p.foyer_inside ..)

lemma tip_peak_zero (x) {t} (le : t ≤ k) : p.tip r 0 x t ≤ p.peak r := by
  rw [← Hist.start_eq x]
  exact h.tip_mono _ _ le le_rfl

lemma roof_peak :
    ∀ {l}, l ≤ g+1 → ∀ x : Hist k l, 0 < l → (p.win r x).roof ≤ p.peak r := by
  refine @Hist.induct g k (fun {l} x => 0 < l → (p.win r x).roof ≤ p.peak r)
    (by simp) ?_
  intro i x ih a _
  rw [h.roof_next i]
  by_cases z : i = 0
  · subst i; exact h.tip_peak_zero x a.isLt
  · exact (p.tip_roof ..).trans (ih (Fin.pos_of_ne_zero z))

lemma foyer_peak (i x) : (p.foyer r i x).hi ≤ p.peak r := by
  by_cases z : i = 0
  · subst i; exact h.tip_peak_zero x k.zero_le
  · exact (p.foyer_inside r i x).2.trans (h.roof_peak i.isLt.le x (Fin.pos_of_ne_zero z))

end Setup
end Layout
end OAI.NumberTheory.BSD.RADCOM.Find.Search
