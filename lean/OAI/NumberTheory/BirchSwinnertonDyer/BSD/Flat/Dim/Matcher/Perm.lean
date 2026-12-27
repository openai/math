module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Matcher.Expansion

/-!
# Matcher correctness

Color by a pair of bits. Its slots of distinct bits are called red
and blue (the other two colors are inactive). A solver finds an involution
fixing inactive slots and, in the balanced case (equally many red
and blue), exchanging red and blue.

Two reductions:
* Greedily match along the edges of a connecting graph. Reduces the
  problem to the sparse case.
* Using peeling, pack leftover active slots into a smaller array.
  This reduces the sparse case to the general case with fewer slots.

The communication cost charged later is for the action of the
chosen involution on a vector of payloads. Here we verify correctness
of the recursive payload rule.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Matcher
open Finset

abbrev Color := Bool × Bool

def red : Color := (true,false)
def blue : Color := (false,true)
def blank : Color := (false,false)

def active (x : Color) : Bool := x.1 ^^ x.2

@[simp] lemma active_red : active red = true := rfl
@[simp] lemma active_blue : active blue = true := rfl
@[simp] lemma active_blank : active blank = false := rfl

lemma inactive_swap (x : Color) (h : active x = false) : x = x.swap := by
  rcases x with ⟨_|_,_|_⟩ <;> first | rfl | contradiction

lemma active_iff (x : Color) : active x = true ↔ x = red ∨ x = blue := by
  rcases x with ⟨_|_,_|_⟩ <;> decide

variable {I J A α : Type}

def lit (c : I → Color) : I → Bool := fun i ↦ active (c i)

structure Safe (c : I → Color) (p : I → I) : Prop where
  inv : Function.Involutive p
  fixes : ∀ i, active (c i) = false → p i = i

def Reverses (c : I → Color) (p : I → I) : Prop :=
  ∀ i, c i = (c (p i)).swap

abbrev Action (I : Type) := (I → Color) → I → I

section

variable [Fintype I]

def Balanced (c : I → Color) : Prop :=
  (fiber c red).card = (fiber c blue).card

lemma balanced_of_sum (c : I → Color)
    (h : (∑ i, (c i).1.toNat) = ∑ i, (c i).2.toNat) :
    Balanced c := by
  have e : (fiber c red).card + ∑ i, (c i).2.toNat =
           (fiber c blue).card + ∑ i, (c i).1.toNat := by
    rw [fiber, card_filter, ← sum_add_distrib, fiber, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases c i with ⟨_|_,_|_⟩ <;> decide
  rw [h] at e
  exact Nat.add_right_cancel e

lemma active_count (c : I → Color) :
    (support (lit c)).card = (fiber c red).card + (fiber c blue).card := by
  rw [support, card_filter, fiber, card_filter, fiber, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold lit
  rcases c i with ⟨_|_,_|_⟩ <;> decide

structure Sound (f : Action I) : Prop where
  safe : ∀ c, Safe c (f c)
  rev : ∀ c, Balanced c → Reverses c (f c)

structure SparseSound (f : Action I) : Prop where
  safe : ∀ c, Safe c (f c)
  rev : ∀ c, Balanced c → Sparse (lit c) → Reverses c (f c)

lemma sound_tiny (h : Fintype.card I ≤ 1) : Sound (fun _ i ↦ i : Action I) where
  safe _ := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  rev c hc i := by
    refine inactive_swap _ (Bool.eq_false_iff.mpr fun ha ↦ ?_)
    have ne : (support (lit c)).Nonempty := ⟨i, (mem_support ..).mpr ha⟩
    have := card_pos.mpr ne
    have := card_le_univ (support (lit c))
    have := active_count c
    unfold Balanced at hc
    omega

end

/-! ## Greedy matching -/

def accept (e : I × I) (c : I → Color) : Bool :=
  decide ((c e.1, c e.2) = (red,blue))

@[simp] lemma accept_eq_true (e : I × I) (c : I → Color) :
    accept e c = true ↔ c e.1 = red ∧ c e.2 = blue := by simp [accept]

section

variable [DecidableEq I]

def Touched (e : I × I) (c : I → Color) (i : I) : Prop :=
  accept e c = true ∧ (i = e.1 ∨ i = e.2)

instance (e : I × I) (c : I → Color) (i : I) : Decidable (Touched e c i) := by
  unfold Touched; infer_instance

def mute (e : I × I) (c : I → Color) (i : I) : Color :=
  if Touched e c i then blank else c i

def switch (e : I × I) (c : I → Color) (i : I) : I :=
  if Touched e c i then Equiv.swap e.1 e.2 i else i

variable {e : I × I} {c : I → Color} {i : I} {p : I → I}

lemma Touched.switched (h : Touched e c i) : Touched e c (switch e c i) := by
  rw [switch, _root_.ite_eq_left h]
  refine ⟨h.1, ?_⟩
  rcases h.2 with rfl|rfl <;> simp

omit [DecidableEq I] in
lemma Touched.active (h : Touched e c i) : active (c i) = true := by
  obtain ⟨h₁,h₂⟩ := (accept_eq_true ..).mp h.1
  rcases h.2 with rfl|rfl <;> simp [h₁,h₂]

lemma Touched.swap (h : Touched e c i) : c i = (c (switch e c i)).swap := by
  rw [switch, _root_.ite_eq_left h]
  obtain ⟨h₁,h₂⟩ := (accept_eq_true ..).mp h.1
  rcases h.2 with rfl|rfl
  · rw [Equiv.swap_apply_left,h₁,h₂]; rfl
  · rw [Equiv.swap_apply_right,h₁,h₂]; rfl

lemma Touched.inv (h : Touched e c i) : switch e c (switch e c i) = i := by
  rw [switch, _root_.ite_eq_left h.switched, switch, _root_.ite_eq_left h]
  simp

lemma untouched (h : ¬ Touched e c i) : switch e c i = i := _root_.ite_eq_right h

lemma Safe.fixes_touched (s : Safe (mute e c) p) (h : Touched e c i) :
    p i = i := s.fixes i (by rw [mute, _root_.ite_eq_left h]; rfl)

lemma Safe.untouched (s : Safe (mute e c) p) (h : ¬ Touched e c i) :
    ¬ Touched e c (p i) := by
  intro h'
  rw [← s.fixes_touched h', s.inv] at h'; exact h h'

lemma safe_step (s : Safe (mute e c) p) :
    Safe c (fun j ↦ p (switch e c j)) where
  inv j := by
    change p (switch e c (p (switch e c j))) = j
    by_cases h : Touched e c j
    · rw [s.fixes_touched h.switched, h.inv, s.fixes_touched h]
    · rw [untouched h, untouched (s.untouched h), s.inv]
  fixes j h := by
    have no : ¬ Touched e c j := fun t ↦ by rw [t.active] at h; contradiction
    rw [untouched no]
    exact s.fixes _ (by rw [mute,_root_.ite_eq_right no]; exact h)

lemma reverses_step (s : Safe (mute e c) p) (r : Reverses (mute e c) p) :
    Reverses c (fun j ↦ p (switch e c j)) := by
  intro j; dsimp only
  by_cases h : Touched e c j
  · rw [s.fixes_touched h.switched]; exact h.swap
  · rw [untouched h]
    have := r j
    rw [mute,_root_.ite_eq_right h, mute,_root_.ite_eq_right (s.untouched h)] at this; exact this

lemma mute_active {x : Color} (hx : active x = true) (h : mute e c i = x) :
    c i = x ∧ ¬ Touched e c i := by
  unfold mute at h
  split at h
  · subst x; contradiction
  · exact ⟨h, ‹_›⟩

lemma mute_removes [Fintype I] {x : Color}
    (hx : active x = true)
    (hi : Touched e c i) (old : c i = x)
    (unq : ∀ j, Touched e c j → c j = x → j = i) :
    (fiber (mute e c) x).card = (fiber c x).card - 1 := by
  have eq : fiber (mute e c) x = (fiber c x).erase i := by
    ext j
    simp only [mem_fiber, mem_erase]
    constructor
    · intro h
      obtain ⟨hj,no⟩ := mute_active hx h
      exact ⟨by rintro rfl; exact no hi,hj⟩
    · rintro ⟨hne,hj⟩
      have no : ¬ Touched e c j := fun t ↦ hne (unq j t hj)
      rw [mute, _root_.ite_eq_right no]; exact hj
  rw [eq, card_erase_of_mem ((mem_fiber ..).mpr old)]

lemma Balanced.mute_step [Fintype I] (hc : Balanced c) (e : I × I) :
    Balanced (mute e c) := by
  by_cases h : accept e c = true
  · obtain ⟨h₁,h₂⟩ := (accept_eq_true ..).mp h
    have t₁ : Touched e c e.1 := ⟨h,.inl rfl⟩
    have t₂ : Touched e c e.2 := ⟨h,.inr rfl⟩
    have u₁ : ∀ j, Touched e c j → c j = red → j = e.1 := by
      intro j t hj
      rcases t.2 with rfl|rfl
      · rfl
      · rw [h₂] at hj; contradiction
    have u₂ : ∀ j, Touched e c j → c j = blue → j = e.2 := by
      intro j t hj
      rcases t.2 with rfl|rfl
      · rw [h₁] at hj; contradiction
      · rfl
    unfold Balanced at *
    rw [mute_removes active_red t₁ h₁ u₁, mute_removes active_blue t₂ h₂ u₂, hc]
  · have eq : mute e c = c := funext fun _ ↦ _root_.ite_eq_right (fun t ↦ h t.1)
    rwa [eq]

/-- Colors remaining after greedy. -/
def residual : List (I × I) → (I → Color) → (I → Color)
  | [], v => v
  | e :: es, v => residual es (mute e v)

lemma Balanced.residual [Fintype I] (hc : Balanced c) (es : List (I × I)) :
    Balanced (residual es c) := by
  induction es generalizing c with
  | nil => exact hc
  | cons _ _ ih => exact ih (hc.mute_step _)

lemma was_before {es : List (I × I)} {x} (hx : active x = true)
    (h : residual es c i = x) : c i = x := by
  induction es generalizing c with
  | nil => exact h
  | cons e es ih =>
    rw [residual] at h
    exact (mute_active hx (ih h)).1

lemma no_edge {es : List (I × I)} {j : I}
    (r : residual es c i = red) (b : residual es c j = blue) : (i,j) ∉ es := by
  induction es generalizing c with
  | nil => simp
  | cons e es ih =>
    rw [residual] at r b
    intro h
    rcases List.mem_cons.mp h with rfl|h'
    · obtain ⟨ri,no⟩ := mute_active active_red (was_before active_red r)
      obtain ⟨bj,_⟩ := mute_active active_blue (was_before active_blue b)
      exact no ⟨(accept_eq_true ..).mpr ⟨ri,bj⟩,.inl rfl⟩
    · exact ih r b h'

lemma sparse_residual [Fintype I] {es : List (I × I)}
    (hc : Balanced c) (conn : Connects es) : Sparse (lit (residual es c)) := by
  have bal := hc.residual es
  unfold Balanced at bal
  rw [Sparse, active_count]
  by_contra! h
  obtain ⟨i,hi,j,hj,edge⟩ :=
    conn (fiber (residual es c) red) (fiber (residual es c) blue)
      (by omega) (by omega)
  exact no_edge ((mem_fiber ..).mp hi) ((mem_fiber ..).mp hj) edge

/-- Greedily match, then apply `f` to what's left. -/
def greedy (f : Action I) : List (I × I) → Action I
  | [] => f
  | e :: es => fun v j ↦ greedy f es (mute e v) (switch e v j)

lemma greedy_safe {f : Action I} (hf : ∀ c, Safe c (f c))
    (es : List (I × I)) (v : I → Color) :
    Safe v (greedy f es v) := by
  induction es generalizing v with
  | nil => exact hf _
  | cons _ _ ih => exact safe_step (ih _)

lemma greedy_reverses {f : Action I} (hf : ∀ c, Safe c (f c))
    {es : List (I × I)} (h : Reverses (residual es c) (f (residual es c))) :
    Reverses c (greedy f es c) := by
  induction es generalizing c with
  | nil => exact h
  | cons _ _ ih => exact reverses_step (greedy_safe hf ..) (ih h)

theorem greedy_sound [Fintype I] {f : Action I} (hf : SparseSound f)
    {es : List (I × I)} (conn : Connects es) :
    Sound (greedy f es) where
  safe := greedy_safe hf.safe _
  rev _ hc :=
    greedy_reverses hf.safe (hf.rev _ (hc.residual _) (sparse_residual hc conn))

end

/-! ## Packing -/

/-- For a fixed priority list, take value at the first true flag. -/
def pick (flags : A → Bool) (x : A → α) (d : α) : List A → α
  | [] => d
  | a :: es => if flags a then x a else pick flags x d es

section

variable (flags : A → Bool) (x : A → α) (d : α)

lemma pick_miss (es : List A) (h : ∀ a ∈ es, flags a ≠ true) :
    pick flags x d es = d := by
  induction es with
  | nil => rfl
  | cons b es ih =>
    rw [pick, _root_.ite_eq_right (h b (by simp))]
    exact ih fun _ ha ↦ h _ (List.mem_cons_of_mem _ ha)

lemma pick_hit (es : List A) {a : A} (ha : flags a = true) (mem : a ∈ es)
    (unq : ∀ b ∈ es, flags b = true → b = a) :
    pick flags x d es = x a := by
  induction es with
  | nil => simp at mem
  | cons b es ih =>
    rw [pick]; split
    next hb => rw [unq b (by simp) hb]
    next hb =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact (hb ha).elim
      exact ih mem fun _ hh ↦ unq _ (List.mem_cons_of_mem _ hh)

end

def Hit (dst : A → J) (used : A → Bool) (j : J) : Prop :=
  ∃ a, used a = true ∧ dst a = j

noncomputable section

variable [Fintype A] [DecidableEq J]

/-- Move values along used arcs. Assume at most one used arc per
destination for semantics. For circuits, use a fixed priority in general. -/
def move (src : A → I) (dst : A → J) (used : A → Bool)
    (x : I → α) (d : J → α) (j : J) : α :=
  pick used (fun a ↦ x (src a)) (d j) (fiber dst j).toList

def packed (src : A → I) (dst : A → J) (used : A → Bool)
    (c : I → Color) : J → Color :=
  move src dst used c (fun _ ↦ blank)

variable {src : A → I} {dst : A → J} {used : A → Bool} {c : I → Color}

lemma move_miss (x : I → α) (d : J → α) {j : J} (h : ¬ Hit dst used j) :
    move src dst used x d j = d j :=
  pick_miss _ _ _ _ fun a ha use ↦
    h ⟨a,use, (mem_fiber ..).mp (mem_toList.mp ha)⟩

lemma move_hit (sep : Separates dst used) (x : I → α) (d : J → α)
    {a} (ha : used a = true) :
    move src dst used x d (dst a) = x (src a) :=
  pick_hit _ _ _ _ ha (by simp) fun _ mem hb ↦
    sep hb ha ((mem_fiber ..).mp (mem_toList.mp mem))

lemma packed_miss {j} (h : ¬ Hit dst used j) :
    packed src dst used c j = blank := move_miss _ _ h

lemma packed_hit (sep : Separates dst used) {a} (ha : used a = true) :
    packed src dst used c (dst a) = c (src a) := move_hit sep _ _ ha

lemma packed_count [Fintype I] [Fintype J]
    (v : Valid src dst (lit c) used) (cov : Covers src (lit c) used)
    {x} (hx : active x = true) :
    (fiber (packed src dst used c) x).card = (fiber c x).card := by
  let arcs := univ.filter fun a ↦ used a = true ∧ c (src a) = x
  have mem {a} : a ∈ arcs ↔ used a = true ∧ c (src a) = x := by simp [arcs]
  trans arcs.card
  · symm
    refine card_bij (fun a _ ↦ dst a) (fun a ha ↦ ?_)
      (fun _ ha _ hb ↦ v.dst_sep (mem.mp ha).1 (mem.mp hb).1) ?_
    · rw [mem_fiber, packed_hit v.dst_sep (mem.mp ha).1]
      exact (mem.mp ha).2
    · intro j hj
      rw [mem_fiber] at hj
      by_cases h : Hit dst used j
      · obtain ⟨a,ha,rfl⟩ := h
        rw [packed_hit v.dst_sep ha] at hj
        exact ⟨a,mem.mpr ⟨ha,hj⟩,rfl⟩
      rw [packed_miss h] at hj
      rw [← hj] at hx; contradiction
  · refine card_bij (fun a _ ↦ src a) (fun _ ha ↦ (mem_fiber ..).mpr (mem.mp ha).2)
      (fun _ ha _ hb ↦ v.src_sep (mem.mp ha).1 (mem.mp hb).1) ?_
    intro i hi
    rw [mem_fiber] at hi
    obtain ⟨a,ha,rfl⟩ := cov i (by rw [lit,hi]; exact hx)
    exact ⟨a,mem.mpr ⟨ha,hi⟩,rfl⟩

lemma Balanced.packed_color [Fintype I] [Fintype J]
    (hc : Balanced c) (v : Valid src dst (lit c) used) (cov : Covers src (lit c) used) :
    Balanced (packed src dst used c) := by
  rw [Balanced, packed_count v cov active_red, packed_count v cov active_blue]
  exact hc

/-- The lifted permutation on I associates i and i' when their
outputs are associated by p on J; outside the used set it's identity. -/
inductive Rel (src : A → I) (dst : A → J) (used : A → Bool) (p : J → J) : I → I → Prop
  | misses (i) (h : ¬ Hit src used i) : Rel src dst used p i i
  | via (a b) (ha : used a = true) (hb : used b = true) (e : p (dst a) = dst b) :
      Rel src dst used p (src a) (src b)

variable {p : J → J}

lemma rel_total (h : Safe (packed src dst used c) p) (i : I) :
    ∃ i', Rel src dst used p i i' := by
  by_cases hi : Hit src used i
  · obtain ⟨a,ha,rfl⟩ := hi
    have hdest : Hit dst used (p (dst a)) := by
      by_contra miss
      have e := h.fixes (p (dst a)) (by rw [packed_miss miss]; rfl)
      rw [h.inv] at e
      exact miss ⟨a,ha,e⟩
    obtain ⟨b,hb,e⟩ := hdest
    exact ⟨_, .via a b ha hb e.symm⟩
  exact ⟨i, .misses i hi⟩

variable [DecidableEq I]

/-- Compress, permute, decompress. Outside used arcs leave x. -/
def around (src : A → I) (dst : A → J) (used : A → Bool)
    (p : J → J) (x : I → α) (d : J → α) : I → α :=
  move dst src used (fun j ↦ move src dst used x d (p j)) x

lemma Rel.around_apply (v : Valid src dst (lit c) used)
    {i i'} (r : Rel src dst used p i i') (x : I → α) (d : J → α) :
    around src dst used p x d i = x i' := by
  cases r with
  | misses i h => exact move_miss _ _ h
  | via a b ha hb e =>
    rw [around, move_hit v.src_sep _ _ ha, e, move_hit v.dst_sep _ _ hb]

omit [Fintype A] [DecidableEq I] [DecidableEq J] in
lemma Rel.symm (inv : Function.Involutive p) {i i'} (r : Rel src dst used p i i') :
    Rel src dst used p i' i := by
  cases r with
  | misses i h => exact .misses i h
  | via a b ha hb e => exact .via b a hb ha (by rw [← e, inv])

def lifted (src : A → I) (dst : A → J) (used : A → Bool) (p : J → J) (i : I) : I :=
  around src dst used p id (fun _ ↦ i) i

lemma Rel.lifted_apply (v : Valid src dst (lit c) used)
    {i i'} (r : Rel src dst used p i i') :
    lifted src dst used p i = i' :=
  r.around_apply v id (fun _ ↦ i)

lemma lifted_rel (v : Valid src dst (lit c) used)
    (h : Safe (packed src dst used c) p) (i : I) :
    Rel src dst used p i (lifted src dst used p i) := by
  obtain ⟨i',r⟩ := rel_total h i
  rwa [r.lifted_apply v]

lemma lifted_safe (v : Valid src dst (lit c) used)
    (h : Safe (packed src dst used c) p) :
    Safe c (lifted src dst used p) where
  inv i := ((lifted_rel v h i).symm h.inv).lifted_apply v
  fixes i hi := by
    refine Rel.lifted_apply v (.misses i ?_)
    rintro ⟨a,ha,rfl⟩
    have := v.active a ha
    rw [lit, hi] at this; contradiction

omit [DecidableEq I] in
lemma Rel.color_swap (v : Valid src dst (lit c) used) (cov : Covers src (lit c) used)
    (rev : Reverses (packed src dst used c) p)
    {i i'} (r : Rel src dst used p i i') :
    c i = (c i').swap := by
  cases r with
  | misses i h =>
    exact inactive_swap _ (Bool.eq_false_iff.mpr fun hi ↦ h (cov i hi))
  | via a b ha hb e =>
    have := rev (dst a)
    rwa [e, packed_hit v.dst_sep ha, packed_hit v.dst_sep hb] at this

end

noncomputable section

variable [Fintype I] [DecidableEq I] [DecidableEq J] (g : I × Fin 4 → J)

def viaPeel (f : Action J) : Action I :=
  fun c ↦ lifted Prod.fst g (selected g (lit c))
            (f (packed Prod.fst g (selected g (lit c)) c))

variable [Fintype J] {f : Action J}

theorem viaPeel_sound (h : Peelable g) (hf : Sound f) :
    SparseSound (viaPeel g f) where
  safe _ := lifted_safe (selected_valid ..) (hf.safe _)
  rev c hc hs i := by
    have v := selected_valid g (lit c)
    have cov := selected_covers g _ h hs
    exact (lifted_rel v (hf.safe _) i).color_swap v cov (hf.rev _ (hc.packed_color v cov))

theorem viaPeel_act (hf : Sound f) (c : I → Color) (x : I → α) (d : J → α) (i : I) :
    x (viaPeel g f c i) = around Prod.fst g (selected g (lit c))
      (f (packed Prod.fst g (selected g (lit c)) c)) x d i := by
  have v := selected_valid g (lit c)
  exact ((lifted_rel v (hf.safe _) i).around_apply v x d).symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Matcher
