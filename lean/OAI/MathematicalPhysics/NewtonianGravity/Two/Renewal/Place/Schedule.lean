module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Job
import OAI.MathematicalPhysics.NewtonianGravity.Bound

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place

set_option maxSynthPendingDepth 3

open Exec Job Set Filter Metric

/-- Settings independent of `n`. `R` bounds frame arguments. -/
structure Setup (d : ℕ) where
  k : ℕ
  C : ℕ
  D : ℕ
  L : Bool → Layout d
  R : ℝ

variable {d : ℕ}

local notation "P" => PC d
local notation "Chart" => PC d ≃ PC d

section

def Setup.cfg (s : Setup d) (n : ℕ) : Config d :=
  ⟨s.k, resolution n, n ^ 2, s.R, (radix s.C n ^ s.D)⁻¹, s.L⟩

/-- An allowance of `a` placement-level calls. Up to 10 per exposure
will fit the virtual word length budget of `Job.Event.Legal`. -/
structure Cost (c : Config d) (a : ℕ) (w : Word d) : Prop where
  virtual : ∀ i ∈ w, Virtual c.bits i
  length : (w.length : ℝ) ≤ a * c.N ^ 38

/-- Translate after a chart. -/
def tr (f : Chart) (u : P) : Chart := f.trans (Equiv.addRight u)

/-- Chart in chamber units. -/
def chamber (N : ℝ) (f : Chart) : Chart := f.trans (dil ((N ^ 24)⁻¹))

/-- Data-unit movement by a chamber-unit word on a domain `K`. -/
structure Moves (c : Config d) (K : Set P) (f g : Chart) (w : Word d) : Prop where
  endpoint : (chamber c.N f).trans w.equiv = chamber c.N g
  small : ∀ x ∈ K, ∀ v : Word d, v <+: w →
    CBound (c.k + 1) ((chamber c.N f).trans v.equiv) x c.N⁻¹

def Small (c : Config d) (K : Set P) (f : Chart) (r : ℝ) : Prop :=
  ∀ x ∈ K, CBound (c.k + 1) f x r

/-! ## Placement -/

/-- Arrangement at the seeds and the destinations.
`I` indexes the demands (inputs). `J` indexes lanes.

Seed of input `i` is `z` translated by the berth for its role and bay for its lane.
Destination has a tag according to lane and layout chart according to role.
Neither roles nor lanes need be all used. -/
structure Pattern (L : Layout d) (I J : Type) where
  patch : I → Set P
  role : I → Fin L.n
  lane : I → J
  berth : Fin L.n → P
  bay : J → P
  tag : J → P

variable {L : Layout d} {I J : Type}

namespace Pattern

def seed (A : Pattern L I J) (i : I) : P :=
  A.berth (A.role i) + A.bay (A.lane i)

def offset (A : Pattern L I J) (N : ℝ) (i : I) : P :=
  N ^ 8 • A.tag (A.lane i)

/-- Inputs are disjoint, and different roles use disjoint disks even after
removing the bay offsets. -/
structure Valid (A : Pattern L I J) : Prop where
  patches : ∀ i, IsPatch (A.patch i)
  separate {i i'} : i ≠ i' →
    ∀ z ∈ A.patch i, ∀ z' ∈ A.patch i', z + A.seed i ≠ z' + A.seed i'
  berths : ∃ r > 0, (∀ i, ∀ z ∈ A.patch i, ‖z‖ ≤ r) ∧
    Pairwise (fun a b => 2 * r < dist (A.berth a) (A.berth b))
  lanes : Function.Injective A.tag
  seeds : ∀ i, DyadPoint (A.seed i)
  tags : ∀ j, DyadPoint (A.tag j)

end Pattern

/-- Shapes actually obtained by a single placement word. -/
structure Drawing (d : ℕ) (I : Type) where
  word : Word d
  shape : I → PC d ≃ PC d

structure Draws (c : Config d) (A : Pattern L I J) (d' : Drawing d I) : Prop where
  cost : Cost c 1 d'.word
  exact_shape : ∀ i, Exact (d'.shape i)
  shape (i : I) (f : Chart) (x : P) :
    CBound (c.k + 1) f x c.R → f x ∈ A.patch i →
      CBound (c.k + 1) (f.trans (d'.shape i)) x (c.N ^ 5) ∧
      L.Close c.k c.N c.δ f (A.role i) (f.trans (d'.shape i)) x
  move (i : I) (f : Chart) {K : Set P} :
    Small c K f c.R → MapsTo f K (A.patch i) →
      Moves c K (tr f (A.seed i)) (tr (f.trans (d'.shape i)) (A.offset c.N i)) d'.word

def Placement : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (s : Setup d)
    {L : Layout d} {I J : Type} [Finite I] [Finite J] (A : Pattern L I J), A.Valid →
    ∀ᶠ n in atTop, ∃ drawing, Draws (s.cfg n) A drawing

/-! ## Other primitive motions -/

/-- A word translating arbitrary drawn data by `v`. -/
def CanShift (c : Config d) (v : P) : Prop :=
  ∃ w, Cost c 1 w ∧ ∀ (f : Chart) (K : Set P),
    Small c K f (c.N ^ 5) → Moves c K f (tr f v) w

/-- A word running a data-unit instruction on data of bounded size. -/
def CanRun (c : Config d) (R : ℝ) (v : Word d) : Prop :=
  ∃ w, Cost c 1 w ∧ ∀ (f : Chart) (K : Set P),
    Small c K f R → Moves c K f (f.trans v.equiv) w

/-- The two other motions needed for packet jobs. -/
structure Motions : Prop where
  shift {d : ℕ} (s : Setup d) (u tag : PC d) :
    DyadPoint u → DyadPoint tag →
      ∀ᶠ n in atTop, CanShift (s.cfg n) (u + (s.cfg n).N ^ 8 • tag)
  play {d : ℕ} (s : Setup d) (B : ℕ) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ v : Word d, v.length ≤ B →
      (∀ a ∈ v, |a.2| ≤ B ∧ DyadAt (B * n) a.2) →
      CanRun (s.cfg n) R v

end

variable {l : Lanes d} {c : Config d}

/-! ## Movement and costs -/

section
variable {v w : Word d} {a b : ℕ}

theorem Moves.trans {K : Set P} {f g h : Chart}
    (h₁ : Moves c K f g v) (h₂ : Moves c K g h w) :
    Moves c K f h (v ++ w) where
  endpoint := by rw [Word.equiv_append, ← Equiv.trans_assoc, h₁.endpoint, h₂.endpoint]
  small x hx u hu := by
    rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append ..) with hu' | ⟨p, rfl⟩
    · exact h₁.small x hx u hu'
    rw [Word.equiv_append, ← Equiv.trans_assoc, h₁.endpoint]
    refine h₂.small x hx p ?_
    obtain ⟨q, hq⟩ := hu
    rw [List.append_assoc] at hq
    exact ⟨q, List.append_cancel_left hq⟩

theorem Moves.rev {K : Set P} {f g : Chart} (h : Moves c K f g w) :
    Moves c K g f w.rev where
  endpoint := by
    rw [← h.endpoint, Word.equiv_rev, Equiv.trans_assoc, Equiv.self_trans_symm,
      Equiv.trans_refl]
  small x hx u hu := by
    obtain ⟨q, hq⟩ := hu
    let q' : Word d := Word.rev q
    have hw : q' ++ u.rev = w := by
      rw [show q' = Word.rev q from rfl, ← Word.rev_append, hq, Word.rev_rev]
    rw [← h.endpoint, ← hw, Word.equiv_append, Word.equiv_rev u, Equiv.trans_assoc,
      Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
    exact h.small x hx q' ⟨_, hw⟩

theorem Cost.append (hv : Cost c a v) (hw : Cost c b w) : Cost c (a + b) (v ++ w) where
  virtual := List.forall_mem_append.mpr ⟨hv.virtual, hw.virtual⟩
  length := by
    rw [List.length_append, Nat.cast_add, Nat.cast_add, add_mul]
    exact add_le_add hv.length hw.length

private theorem virtual_rev (hw : ∀ i ∈ w, Virtual c.bits i) :
    ∀ i ∈ w.rev, Virtual c.bits i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  obtain ⟨h, h'⟩ := hw j (List.mem_reverse.mp hj)
  exact ⟨(abs_neg j.2).le.trans h, h'.neg⟩

theorem Cost.rev (hw : Cost c a w) : Cost c a w.rev where
  virtual := virtual_rev hw.virtual
  length := by rw [Word.length_rev]; exact hw.length

private theorem Cost.legal (hw : Cost c a w) (hc : 4 ≤ c.N) (ha : a ≤ 10)
    (bins : Set l.Bin) :
    (Event.mk bins w).Legal c where
  virtual := hw.virtual
  length := hw.length.trans (by
    rw [show 40 = 2 + 38 from rfl, pow_add]
    have hN : 0 ≤ c.N := (by norm_num : (0 : ℝ) ≤ 4).trans hc
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hN _)
    calc
      (a : ℝ) ≤ 10 := by exact_mod_cast ha
      _ ≤ 4 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hc _)
end

/-- Stone position in data units (so that `place` is `chamber` of this). -/
def pos (c : Config d) (s : Stone l) : Chart :=
  tr s.draw (c.N ^ 8 • l.tag s.bin)

/-! ## Executions -/

variable {ρ V : Type}

section
variable {s t : List (Event l)}
  {x y z : ρ → Stone l} {K : Set (PC d)} {balance : Prop}

private theorem append_played (h : Played c K balance s x y)
    (g : Played c K balance t y z) :
    Played c K balance (s ++ t) x z := by
  induction h with
  | nil => exact g
  | cons good acts _ ih => exact .cons good acts (ih g)

private def flip (e : Event l) : Event l := ⟨e.bins, e.word.rev⟩

private theorem flip_acts {e : Event l} {u v : Stone l} (h : e.Acts c K u v) :
    (flip e).Acts c K v u := by
  have hr (hv : v.bin ∈ e.bins) : Moves c K (pos c v) (pos c u) e.word.rev :=
    Moves.rev ⟨h.endpoint (h.bins.mpr hv), h.small (h.bins.mpr hv)⟩
  exact
    { bins := h.bins.symm
      wait := fun hv => (h.wait (h.bins.not.mpr hv)).symm
      endpoint := fun hv => (hr hv).endpoint
      small := fun hv => (hr hv).small }

private theorem start_played (h : Played c K balance s x y) :
    Good c K balance x := by cases h <;> assumption

private theorem flip_played (h : Played c K balance s x y) :
    Played c K balance (s.reverse.map flip) y x := by
  induction h with
  | nil good => exact .nil good
  | cons good acts tail ih =>
    rw [List.reverse_cons, List.map_append]
    exact append_played ih
      (.cons (start_played tail) (fun i => flip_acts (acts i)) (.nil good))

private theorem flip_short {n : ℕ} (h : Short c n s) : Short c n (s.reverse.map flip) where
  legal e he := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hf' := h.legal f (List.mem_reverse.mp hf)
    refine ⟨virtual_rev hf'.virtual, ?_⟩
    change (f.word.rev.length : ℝ) ≤ _
    rw [Word.length_rev]
    exact hf'.length
  length := by rw [List.length_map, List.length_reverse]; exact h.length

end

/-! ## Schedules -/

/-- Conditions for each version of the job. -/
structure Model (d : ℕ) (V : Type) where
  domain : V → Set (PC d)
  balance : V → Prop

/-- Safety of an ensemble of states. -/
def Safe (m : Model d V) (c : Config d) (x : V → ρ → Stone l) : Prop :=
  ∀ v, Good c (m.domain v) (m.balance v) (x v)

/-- One script working in all versions to jointly get between ensembles. -/
def Schedule (m : Model d V) (c : Config d) (n : ℕ) (x y : V → ρ → Stone l) : Prop :=
  ∃ s, Short c n s ∧ ∀ v, Played c (m.domain v) (m.balance v) s (x v) (y v)

variable {m : Model d V} {x y z : V → ρ → Stone l} {n n' : ℕ}

namespace Schedule

private theorem refl (h : Safe m c x) : Schedule m c 0 x x :=
  ⟨[], ⟨by simp, le_rfl⟩, fun v => .nil (h v)⟩

theorem symm (h : Schedule m c n x y) : Schedule m c n y x := by
  obtain ⟨s, hs, play⟩ := h
  exact ⟨_, flip_short hs, fun v => flip_played (play v)⟩

theorem trans (h : Schedule m c n x y) (h' : Schedule m c n' y z) :
    Schedule m c (n + n') x z := by
  obtain ⟨s, hs, play⟩ := h
  obtain ⟨t, ht, play'⟩ := h'
  refine ⟨s ++ t, ⟨List.forall_mem_append.mpr ⟨hs.legal, ht.legal⟩, ?_⟩,
    fun v => append_played (play v) (play' v)⟩
  rw [List.length_append]
  exact Nat.add_le_add hs.length ht.length

theorem mono (h : Schedule m c n x y) (hn : n ≤ n') : Schedule m c n' x y := by
  obtain ⟨s, hs, play⟩ := h
  exact ⟨s, ⟨hs.legal, hs.length.trans hn⟩, play⟩

private theorem one (hx : Safe m c x) (hy : Safe m c y)
    {e : Event l} (he : e.Legal c)
    (act : ∀ v i, e.Acts c (m.domain v) (x v i) (y v i)) :
    Schedule m c 1 x y :=
  ⟨[e], ⟨fun _ hg => (List.mem_singleton.mp hg).symm ▸ he, le_rfl⟩,
    fun v => .cons (hx v) (act v) (.nil (hy v))⟩

/-- Action on a single bin. -/
theorem bin (hx : Safe m c x) (hy : Safe m c y)
    (same : ∀ v i, (x v i).bin = (y v i).bin)
    (b : l.Bin) (rest : ∀ v i, (x v i).bin ≠ b → x v i = y v i)
    (hc : 4 ≤ c.N) {w : Word d} {a : ℕ} (cost : Cost c a w) (ha : a ≤ 10)
    (move : ∀ v i, (x v i).bin = b →
      Moves c (m.domain v) (pos c (x v i)) (pos c (y v i)) w) :
    Schedule m c 1 x y :=
  one hx hy (cost.legal hc ha {b}) fun v i =>
    { bins := by rw [same]
      wait := rest v i
      endpoint := fun h => (move v i h).endpoint
      small := fun h => (move v i h).small }

/-! ### Serial binwise actions

Done one bin after another, provided no role changes bin throughout the subroutine.
Each intermediate state is safe by inheriting the safety properties bin by bin.
-/

/-- Test safety bin-by-bin by comparing to other ensembles. -/
private theorem safe_local
    (h : ∀ b : l.Bin, ∃ y, Safe m c y ∧
      (∀ v i, (x v i).bin = (y v i).bin) ∧
      (∀ v i, (x v i).bin = b → x v i = y v i)) :
    Safe m c x := by
  intro v
  constructor
  · intro i
    obtain ⟨y, hy, -, hit⟩ := h (x v i).bin
    rw [hit v i rfl]
    exact (hy v).valid i
  · rintro hv b ⟨i, hi⟩
    obtain ⟨y, hy, same, hit⟩ := h b
    obtain ⟨p, f, a, ha⟩ := (hy v).balanced hv b ⟨i, (same v i).symm.trans hi⟩
    let e : {i // (x v i).bin = b} ≃ {i // (y v i).bin = b} :=
      Equiv.subtypeEquivRight (fun i => by rw [same])
    refine ⟨p, f, e.trans a, fun j => ?_⟩
    rw [hit _ _ j.prop]
    exact ha (e j)

/-- If roles stay in their bins, to implement an update we can supply one word per bin. -/
theorem serial (hx : Safe m c x) (hy : Safe m c y)
    (same : ∀ v i, (x v i).bin = (y v i).bin)
    {J : Type} [Finite J] (bins : J ↪ l.Bin)
    (cover : ∀ v i, (x v i).bin ∈ range bins ∨ x v i = y v i)
    (hc : 4 ≤ c.N) (a : ℕ) (ha : a ≤ 10)
    (move : ∀ j, ∃ w, Cost c a w ∧ ∀ v i, (x v i).bin = bins j →
      Moves c (m.domain v) (pos c (x v i)) (pos c (y v i)) w) :
    Schedule m c (Nat.card J) x y := by
  classical
  let B (s : Finset J) := (bins '' (s : Set J))
  let mix s v i := if (x v i).bin ∈ B s then y v i else x v i
  have eqn s v i : (mix s v i).bin = (x v i).bin := by
    unfold mix
    split
    · exact (same v i).symm
    · rfl
  have safe s : Safe m c (mix s) := by
    apply safe_local
    intro b
    by_cases hb : b ∈ B s
    · exact ⟨y, hy, fun v i => (eqn s v i).trans (same v i), fun v i hi =>
        ite_eq_left (by rw [← eqn s, hi]; exact hb)⟩
    · exact ⟨x, hx, eqn s, fun v i hi => ite_eq_right (by rw [← eqn s, hi]; exact hb)⟩
  have go (s : Finset J) : Schedule m c s.card x (mix s) := by
    induction s using Finset.induction_on with
    | empty =>
      have : mix ∅ = x := by simp only [mix, B, Finset.coe_empty, image_empty,
        notMem_empty, ↓reduceIte]
      rw [this]
      exact refl hx
    | @insert j s hj ih =>
      obtain ⟨w, hw, movej⟩ := move j
      have hB (b) : b ∈ B (insert j s) ↔ b = bins j ∨ b ∈ B s := by
        unfold B
        rw [Finset.coe_insert, image_insert_eq]
        rfl
      rw [Finset.card_insert_of_notMem hj]
      refine ih.trans (bin (safe s) (safe _) (by intros; rw [eqn, eqn])
        (bins j) ?_ hc hw ha ?_)
      · intro v i hi
        rw [eqn] at hi
        simp only [mix, hB, hi, false_or]
      · intro v i hi
        rw [eqn] at hi
        have hno : (x v i).bin ∉ B s := by
          rintro ⟨k, hk, hk'⟩
          have : k = j := bins.injective (hk'.trans hi)
          exact hj (this ▸ hk)
        unfold mix
        rw [ite_eq_right hno, ite_eq_left ((hB _).mpr (.inl hi))]
        exact movej v i hi
  let := Fintype.ofFinite J
  have : mix Finset.univ = y := by
    funext v i
    unfold mix
    split
    · rfl
    · next h =>
      unfold B at h
      rw [Finset.coe_univ, image_univ] at h
      exact (cover v i).resolve_left h
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← this]
  exact go _

end Schedule

/-! ## Joint placements -/

/-- Safe ensemble, obtainable by one word from the seeds. -/
structure Placed (m : Model d V) (c : Config d) (a : ℕ)
    (seeds : V → ρ → Chart) (x : V → ρ → Stone l) : Prop where
  safe : Safe m c x
  move : ∃ w, Cost c a w ∧ ∀ v i, Moves c (m.domain v) (seeds v i) (pos c (x v i)) w

theorem Placed.change {seeds : V → ρ → Chart} {a b : ℕ}
    (hx : Placed m c a seeds x) (hy : Placed m c b seeds y)
    (hc : 4 ≤ c.N) (hab : a + b ≤ 10) :
    Schedule m c 1 x y := by
  obtain ⟨s, hs, moves⟩ := hx.move
  obtain ⟨t, ht, movet⟩ := hy.move
  refine Schedule.one hx.safe hy.safe ((hs.rev.append ht).legal hc hab univ) fun v i => ?_
  have move := (moves v i).rev.trans (movet v i)
  exact
    { bins := Iff.rfl
      wait := fun h => (h (mem_univ _)).elim
      endpoint := fun _ => move.endpoint
      small := fun _ => move.small }

/-! ## Verifying safety -/

/-- Complete packets in distinct bins, each packet with role set `Fin k`. -/
def Rows {k : ℕ} (role : ρ → Fin k) (bin : ρ → l.Bin) : Prop :=
  ∃ (J : Type) (e : ρ ≃ J × Fin k) (bins : J ↪ l.Bin),
    (∀ i, role i = (e i).2) ∧ ∀ i, bin i = bins (e i).1

theorem Rows.one {k : ℕ} (b : l.Bin) {bin : Fin k → l.Bin} (h : ∀ i, bin i = b) :
    Rows id bin :=
  ⟨Unit, (Equiv.punitProd _).symm, ⟨fun _ => b, fun _ _ _ => Subsingleton.elim ..⟩,
   fun _ => rfl, h⟩

private theorem Rows.fiber {k : ℕ} {role : ρ → Fin k} {bin : ρ → l.Bin}
    (h : Rows role bin) (b : l.Bin) (hb : ∃ i, bin i = b) :
    Function.Bijective (fun i : {i // bin i = b} => role i.val) := by
  obtain ⟨J, e, bins, hr, hbin⟩ := h
  constructor
  · rintro ⟨i, hi⟩ ⟨i', hi'⟩ (he : role i = role i')
    rw [hr, hr] at he
    rw [hbin] at hi hi'
    exact Subtype.ext (e.injective (Prod.ext (bins.injective (hi.trans hi'.symm)) he))
  · obtain ⟨i, hi⟩ := hb
    intro j
    obtain ⟨i', hi'⟩ := e.surjective ((e i).1, j)
    have : bin i' = b := by rw [← hi, hbin, hbin i, hi']
    exact ⟨⟨i', this⟩, show role i' = j by rw [hr, hi']⟩

/-- Scale bounds and patch condition on a frame. -/
structure Frame (c : Config d) (K : Set P) (f : Chart) (D : Set P) : Prop where
  exact_map : Exact f
  small : Small c K f c.R
  maps : MapsTo f K D

/-- Shape condition for a single role relative to its frame. -/
structure Suits (c : Config d) (K : Set P) (p : Bool) (f : Chart)
    (j : Fin (c.size p)) (s : Stone l) : Prop where
  valid : s.Valid c K
  frame : s.frame = f
  close (x : P) : x ∈ K → (c.L p).Close c.k c.N c.δ f j s.draw x

theorem good {K : Set P} {balance : Prop} {s : ρ → Stone l} {p : Bool} {f : Chart}
    {role : ρ → Fin (c.size p)}
    (hs : ∀ i, Suits c K p f (role i) (s i))
    (rows : balance → Rows role (fun i => (s i).bin)) :
    Good c K balance s where
  valid i := (hs i).valid
  balanced h b hb :=
    ⟨p, f, Equiv.ofBijective _ ((rows h).fiber b hb),
      fun i => ⟨(hs i.val).frame, (hs i.val).close⟩⟩

/-- A single shape. -/
def Shape (c : Config d) (D : Set P) (p : Bool) (j : Fin (c.size p)) (g : Chart) : Prop :=
  Exact g ∧ ∀ (f : Chart) (x : P),
    CBound (c.k + 1) f x c.R → f x ∈ D →
      CBound (c.k + 1) (f.trans g) x (c.N ^ 5) ∧
      (c.L p).Close c.k c.N c.δ f j (f.trans g) x

variable {p : Bool}

theorem Shape.suits {K D : Set P} {f g : Chart} {j : Fin (c.size p)}
    (hg : Shape c D p j g) (hf : Frame c K f D) (b : l.Bin) :
    Suits c K p f j (l := l) ⟨b, f.trans g, f⟩ where
  valid :=
    { exact_draw := hf.exact_map.trans hg.1
      draw := fun x hx => (hg.2 f x (hf.small x hx) (hf.maps hx)).1
      exact_frame := hf.exact_map
      frame := hf.small }
  frame := rfl
  close x hx := (hg.2 f x (hf.small x hx) (hf.maps hx)).2

theorem Draws.isShape {I J : Type} {A : Pattern (c.L p) I J} {d' : Drawing d I}
    (hd : Draws c A d') (i : I) :
    Shape c (A.patch i) p (A.role i) (d'.shape i) :=
  ⟨hd.exact_shape i, hd.shape i⟩

/-- Seed ensemble: copy the frame, adding the seed offsets. -/
def seeded (u : ρ → P) (f : V → Chart) (v : V) (i : ρ) : Chart := tr (f v) (u i)

/-- Using a pattern: each role/version picks a demand; bins encode the lanes.
If the bins form complete packets where needed, this gives a joint placement. -/
theorem Draws.placed {I J : Type} (p : Bool) {A : Pattern (c.L p) I J} {d' : Drawing d I}
    (hd : Draws c A d') (f : V → Chart) (u : ρ → P) (pick : V → ρ → I) (bins : J ↪ l.Bin)
    (hf : ∀ v i, Frame c (m.domain v) (f v) (A.patch (pick v i)))
    (seed : ∀ v i, A.seed (pick v i) = u i)
    (tags : ∀ j, A.tag j = l.tag (bins j))
    (rows : ∀ v, m.balance v → Rows (fun i => A.role (pick v i))
      (fun i => bins (A.lane (pick v i)))) :
    ∃ x, Placed m c 1 (seeded u f) x ∧
      (∀ v i, (x v i).bin = bins (A.lane (pick v i))) ∧
      (∀ v i, (x v i).frame = f v) := by
  refine ⟨fun v i => (⟨bins (A.lane (pick v i)), (f v).trans (d'.shape (pick v i)), f v⟩ :
      Stone l),
    ⟨?_, d'.word, hd.cost, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro v
    exact good (fun i => (hd.isShape _).suits (hf v i) _) (rows v)
  · intro v i
    have h := hd.move _ _ (hf v i).small (hf v i).maps
    rw [seed, Pattern.offset, tags] at h
    exact h

/-! ## Frames and shifts -/

variable {K D : Set (PC d)} {f : PC d ≃ PC d} {r R : ℝ} {s : Setup d}

theorem Frame.repatch (h : Frame c K f D) {D' : Set P} (h' : MapsTo f K D') :
    Frame c K f D' :=
  ⟨h.exact_map, h.small, h'⟩

theorem Frame.refl (h : 1 ≤ c.R) (hr : r ≤ c.R) (hK : K ⊆ closedBall 0 r) :
    Frame c K (.refl _) (closedBall 0 r) :=
  ⟨Exact.refl, fun _ hx =>
    CBound.id.mono (max_le h ((mem_closedBall_zero_iff.mp (hK hx)).trans hr)),
   fun _ hx => hK hx⟩

theorem Small.mono (h : Small c K f r) (hr : r ≤ R) :
    Small c K f R :=
  fun x hx => (h x hx).mono hr

theorem Frame.small_shift (h : Frame c K f D) {u : P} (hu : c.R + ‖u‖ ≤ R) :
    Small c K (tr f u) R :=
  fun x hx => ((h.small x hx).add (CBound.const u)).mono hu

theorem tr_zero (f : Chart) : tr f 0 = f :=
  Equiv.ext (fun _ => add_zero _)

theorem tr_tr (f : Chart) (u v : P) :
    tr (tr f u) v = tr f (u + v) :=
  Equiv.ext (fun _ => add_assoc ..)

theorem Motions.shift_const (hm : Motions) (s : Setup d) {u : P} (hu : DyadPoint u) :
    ∀ᶠ n in atTop, CanShift (s.cfg n) u := by
  simpa only [smul_zero, add_zero] using hm.shift s u 0 hu DyadPoint.zero

theorem resolution_limit : Tendsto (fun n => (resolution n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16 : ℕ)))

theorem Setup.room (s : Setup d) (R : ℝ) :
    ∀ᶠ n in atTop, R ≤ (s.cfg n).N ^ 5 :=
  ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp resolution_limit).eventually
    (eventually_ge_atTop R)

/-! ## Seed spacing and patch separation -/

/-- Separated offsets for positioning translated patches. -/
structure Yard (R : ℝ) (u : ρ → P) : Prop where
  dyad (i : ρ) : DyadPoint (u i)
  space : Pairwise (fun i j => 2 * R < dist (u i) (u j))

/-- Separated test patches (typically per version). -/
structure Shells (R : ℝ) (D : V → Set P) : Prop where
  pos : 0 < R
  patch (v : V) : IsPatch (D v)
  bound (v : V) : ∀ z ∈ D v, ‖z‖ ≤ R
  separate : Pairwise (fun v v' => Disjoint (D v) (D v'))

/-- Closed disk. -/
theorem disk_shell (hr : 0 < r) (hR : r ≤ R) :
    Shells R (fun _ : Unit => (closedBall 0 r : Set P)) where
  pos := hr.trans_le hR
  patch _ := .convex (isCompact_closedBall ..) (convex_closedBall ..)
  bound _ _ hz := (mem_closedBall_zero_iff.mp hz).trans hR
  separate _ _ h := (h (Subsingleton.elim ..)).elim

theorem eQ_ne (i : Fin d) : eQ i ≠ 0 := by
  intro h
  have e := congrArg (fun x : P => x.1 i) h
  simp only [eQ, Prod.fst_zero, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at e

theorem seed_ne {x y u v : P} (gap : 2 * R < dist u v)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    x + u ≠ y + v := by
  intro eq
  apply gap.not_ge
  rw [two_mul, dist_eq_norm, show u - v = y - x from sub_eq_sub_iff_add_eq_add.mpr
    ((add_comm u x).trans eq)]
  exact (norm_sub_le ..).trans (add_le_add hy hx)


theorem Shells.valid {D : V → Set P} (h : Shells R D)
    {J : Type} {L : Layout d} {A : Pattern L (V × ρ) J}
    (patch : ∀ i, A.patch i = D i.1)
    {u : ρ → P} (hu : Yard R u) (seed : ∀ i, A.seed i = u i.2)
    (berth : Yard R A.berth)
    (inj : Function.Injective A.tag) (dyad : ∀ j, DyadPoint (A.tag j)) :
    A.Valid where
  patches i := patch i ▸ h.patch i.1
  berths := ⟨R, h.pos, fun i => patch i ▸ h.bound i.1, berth.space⟩
  lanes := inj
  seeds i := seed i ▸ hu.dyad i.2
  tags := dyad
  separate {i i'} hi := by
    rw [patch, patch, seed, seed]
    intro z hz z' hz' eq
    by_cases he : i.2 = i'.2
    · rw [he] at eq
      cases add_right_cancel eq
      exact disjoint_left.mp (h.separate (fun h' => hi (Prod.ext h' he))) hz hz'
    · exact seed_ne (hu.space he) (h.bound _ z hz) (h.bound _ z' hz') eq

/-- Equally spaced offsets starting at zero. -/
def line (H : P) {k : ℕ} (i : Fin k) : P :=
  (i.val : ℝ) • H

theorem line_yard {H : P} (dyad : DyadPoint H) (space : 2 * R < ‖H‖) (k : ℕ) :
    Yard R (line H : Fin k → P) where
  dyad i := dyad.smul (IsDyad.natCast i.val)
  space := by
    suffices h : ∀ i j : Fin k, j < i → 2 * R < dist (line H i) (line H j) by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hij | hji
      · rw [dist_comm]; exact h _ _ hij
      exact h _ _ hji
    intro i j hij
    rw [dist_eq_norm, line, line, ← sub_smul, norm_smul, Real.norm_eq_abs]
    refine space.trans_le (le_mul_of_one_le_left (norm_nonneg _) (le_trans ?_ (le_abs_self _)))
    rw [le_sub_iff_add_le', ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr hij

theorem stretch {v : P} (dyad : DyadPoint v) (hv : v ≠ 0) (R : ℝ) :
    ∃ t : ℝ, DyadPoint (t • v) ∧ R < ‖t • v‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖v‖)
  refine ⟨n, dyad.smul (IsDyad.natCast n), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hv)).mp hn

/-- Make many copies of a row of offsets, translated along an axis.
Used for through transfer, with columns parallel to the sliding direction. -/
theorem Yard.grid {J : Type} [Finite J] {u : J → P} (hu : Yard R u)
    {v : P} (dyad : DyadPoint v) (hv : v ≠ 0) {k : ℕ} (e : ρ ≃ Fin k × J) :
    ∃ y : Fin k → P, Yard R y ∧ (∀ i, ∃ t : ℝ, y i = t • v) ∧
      Yard R (fun i : ρ => u (e i).2 + y (e i).1) := by
  obtain ⟨B, hB⟩ := (finite_range (fun p : J × J => dist (u p.1) (u p.2))).bddAbove
  let R' := R + max 0 B
  have gap : 2 * R + B ≤ 2 * R' := by
    rw [show R' = R + max 0 B from rfl, mul_add, two_mul (max ..)]
    exact add_le_add le_rfl
      ((le_max_right ..).trans (le_add_of_nonneg_left (le_max_left ..)))
  obtain ⟨t, dt, ht⟩ := stretch dyad hv (2 * R')
  let y : Fin k → P := line (t • v)
  have hy : Yard R' y := line_yard dt ht k
  refine ⟨y, ⟨hy.dyad, ?_⟩, (fun i => ⟨_, (mul_smul _ t v).symm⟩),
    ⟨fun i => (hu.dyad _).add (hy.dyad _), ?_⟩⟩
  · exact fun _ _ hij => lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left ..)) zero_le_two)
      (hy.space hij)
  · intro i j hij
    by_cases he : (e i).1 = (e j).1
    · rw [he, dist_add_right]
      exact hu.space (fun h => hij (e.injective (Prod.ext he h)))
    · by_contra! hc
      apply (hy.space he).not_ge
      rw [← dist_add_left (u (e i).2)]
      refine (dist_triangle _ _ _).trans ((add_le_add hc ?_).trans gap)
      rw [dist_add_right]
      exact hB (mem_range_self ((e j).2, (e i).2))

/-! ## Addressing basic packets -/

variable {count rows k : ℕ} {b : Basics d}

/-- Consecutive rows of size `k`. -/
def grid (h : count = rows * k) : Fin count ≃ Fin rows × Fin k :=
  (finCongr h).trans finProdFinEquiv.symm

/-- Compatible with equally spaced offsets. -/
theorem grid_line (h : count = rows * k) (H : P) (i : Fin count) :
    line H (grid h i).2 + line ((k : ℝ) • H) (grid h i).1 = line H i := by
  rw [line, line, line, ← mul_smul, ← add_smul, ← Nat.cast_mul, ← Nat.cast_add]
  have : (grid h i).2.val + (grid h i).1.val * k = i.val := by
    rw [mul_comm]
    exact Nat.mod_add_div i.val k
  rw [this]

/-- First few bin indices. -/
def initial (hw : rows ≤ l.w) : Fin rows ↪ l.Bin :=
  Fin.castLEEmb (hw.trans (Nat.le_succ _))

/-- The stack as an ensemble. -/
def stack (l : Lanes d) (c : Config d) (b : Basics d) (p : Bool) (f : V → Chart) :
    V → Fin count → Stone l :=
  fun v => b.stack c p (f v)

/-- Individual entry in a basic packet. -/
def entry (b : Basics d) (p : Bool) (f : Chart) (bin : l.Bin) (j : ℕ) : Stone l :=
  ⟨bin, f.trans (b.chart p j), f⟩

theorem stack_entry (hc : count = rows * c.size p) (hw : rows ≤ l.w)
    (f : V → Chart) (v : V) (i : Fin count) :
    stack l c b p f v i =
      entry b p (f v) (initial hw (grid hc i).1) (grid hc i).2.val := by
  have eq : Fin.ofNat _ (i.val / c.size p) = initial hw (grid hc i).1 :=
    Fin.ext (Nat.mod_eq_of_lt (initial hw (grid hc i).1).isLt)
  rw [← eq]
  rfl

theorem stack_single (f : V → Chart) (v : V) (i : Fin (c.size p)) :
    stack l c b p f v i = entry b p (f v) 0 i.val := by
  unfold stack Basics.stack
  rw [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  have : Fin.ofNat (l.w + 1) 0 = 0 := Fin.ext (Nat.zero_mod _)
  rw [this]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Place
