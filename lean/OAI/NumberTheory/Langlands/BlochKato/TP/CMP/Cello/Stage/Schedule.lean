module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Stage

/-!
# Concrete paths of settings

* `probe` k: at baseline geometry, increasing depth to recover
  the full version.
* `grow` c k: collar c, full depth, increase budget and horizon.
  Two collars thin and wide, linked at each k via an intermediate
  one.
* `retire` k: working at the initial polynomial depth, increase
  caps on three vertices from zero to standard. Used to bound the
  potentially troublesome last few degrees via single-state changes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


namespace Stage

inductive Collar
  | thin
  | mid
  | wide

variable {D : Deck}

def low (D : Deck) : Collar → ℝ
  | .thin => 0
  | _ => -D.ρ

def tie (D : Deck) : Collar → ℝ
  | .wide => -D.ρ
  | _ => 0

lemma low_tie (D : Deck) (c : Collar) :
    -D.ρ ≤ low D c ∧ low D c ≤ tie D c ∧ tie D c ≤ 0 := by
  cases c <;> simp [low, tie, D.ρ_pos.le]

def trig (c : Collar) (A : Pack D) := tie D c + D.η * A.q

lemma trig_bounds (c : Collar) (A : Pack D) :
    tie D c + D.η ≤ trig c A ∧ trig c A ≤ tie D c + D.ρ / 100 := by
  constructor
  · exact add_le_add le_rfl (le_mul_of_one_le_right D.η_pos.le (by exact_mod_cast A.q_pos))
  · rw [← D.η_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast A.q_le) D.η_pos.le)

lemma trig_gap (c : Collar) {A B : Pack D} (h : B.q < A.q) :
    trig c B + D.η ≤ trig c A := by
  rw [trig,trig, add_assoc, ← mul_add_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast h) D.η_pos.le)

@[ext]
structure Plan (D : Deck) (toll : ℝ) where
  c : Collar
  budget : ℝ
  cap : ℕ → ℝ
  z : WithTop ℝ
  rich : D.quota ≤ budget
  deep : ↑(D.threshold toll) ≤ z
  base : z ≠ ⊤ → budget = D.quota ∧ ∀ i, cap i ≤ Free.T + 1

namespace Plan

variable {toll : ℝ}

def dial (s : Plan D toll) (A : Pack D) : Dial D where
  cap := s.cap
  budget := s.budget
  low := low D s.c
  trig := trig s.c A
  rich := s.rich
  low_lb := (low_tie _ _).1
  low_ub := (low_tie _ _).2.1.trans (low_tie _ _).2.2
  trig_lb := by linarith [trig_bounds s.c A, low_tie D s.c,D.η_pos]
  trig_ub := by linarith [trig_bounds s.c A, low_tie D s.c,D.ρ_pos]

def run (s : Plan D toll) : Stage D toll where
  seat A := ⟨s.dial A,s.z,s.deep,fun h => ⟨(s.base h).1,(s.base h).2⟩⟩
  link A _ := ⟨fun _ => le_add_of_nonneg_right D.η_pos.le,
    le_add_of_nonneg_right D.η_pos.le,
    (add_le_add (low_tie D s.c).2.1 le_rfl).trans (trig_bounds s.c A).1,
    trig_gap s.c, le_add_of_nonneg_right zero_le_one⟩

variable {s t : Plan D toll}

lemma fixed (hc : ∀ i, Free.T + 1 ≤ s.cap i) : s.run.Fixed := by
  intro A
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_false_of_mem (fun i _ => (hc i).not_gt)

lemma advance (hc : s.cap ≤ t.cap) (hb : s.budget ≤ t.budget)
    (hz : s.z ≤ t.z) (hl : low D t.c ≤ low D s.c) (ht : tie D t.c ≤ tie D s.c) :
    s.run ≤ t.run :=
  fun _ => ⟨hc,hb,hl,add_le_add ht le_rfl,hz⟩

lemma route {p : Seat D toll → Prop}
    (hs : ∀ A, p (s.run.seat A)) (ht : ∀ A, p (t.run.seat A))
    (hc : s.cap ≤ t.cap) (hc' : ∀ i, t.cap i ≤ s.cap i + D.η)
    (hb : s.budget ≤ t.budget) (hb' : t.budget ≤ s.budget + D.η)
    (hz : s.z ≤ t.z) (hz' : t.z ≤ s.z + 1)
    (hl : low D t.c ≤ low D s.c) (he : tie D s.c = tie D t.c) :
    Route (fun U => ∀ A, p (U.seat A)) Seat.Flood s.run t.run (Fintype.card (Pack D)) := by
  have hw : Wave s.run t.run :=
    ⟨advance hc hb hz hl he.symm.le,fun _ _ => hc',fun _ _ => hb',fun A _ =>
      (add_le_add ((low_tie D s.c).2.1.trans_eq he) le_rfl).trans (trig_bounds t.c A).1,
      fun _ _ => hz'⟩
  exact hw.route p hs ht (fun A => ⟨mono hw.le A, congrArg (· + D.η * A.q) he⟩)

end Plan

/-- k-th step, definitionally x at zero. -/
def boost (x a : ℝ) (k : ℕ) := if k = 0 then x else x + a*k

lemma boost_eq (x a : ℝ) (k : ℕ) : boost x a k = x + a*k := by
  cases k <;> simp [boost]

lemma boost_ge {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (k : ℕ) : x ≤ boost x a k := by
  rw [boost_eq]
  exact le_add_of_nonneg_right (by positivity)

lemma boost_step (x a : ℝ) (k : ℕ) : boost x a (k+1) = boost x a k + a := by
  rw [boost_eq, boost_eq,Nat.cast_add,Nat.cast_one]; ring

lemma boost_up {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (k : ℕ) :
    boost x a k ≤ boost x a (k+1) := by
  rw [boost_step]; exact le_add_of_nonneg_right ha

lemma boost_cofinal {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    ∃ k, y ≤ boost x a k := by
  obtain ⟨k,h⟩ := exists_nat_gt ((y-x)/a)
  refine ⟨k,?_⟩
  rw [boost_eq]
  linarith [(div_lt_iff₀ ha).mp h]

variable (D) (toll : ℝ)

def probePlan (k : ℕ) : Plan D toll :=
  ⟨.thin,D.quota,fun _ => Free.T+1,↑(boost (D.threshold toll) 1 k),
    le_rfl,WithTop.coe_le_coe.mpr (boost_ge zero_le_one _ _),fun _ => ⟨rfl,fun _ => le_rfl⟩⟩

def probe (k : ℕ) := (probePlan D toll k).run

lemma probe_fixed (k : ℕ) : (probe D toll k).Fixed := Plan.fixed (fun _ => le_rfl)

lemma probe_zero : (probe D toll 0).Counting :=
  fun A => ⟨rfl,(probe_fixed D toll 0 A).le.trans (Nat.zero_le _)⟩

lemma probe_route (k : ℕ) :
    Route Fixed Seat.Flood (probe D toll k) (probe D toll (k+1)) (Fintype.card (Pack D)) := by
  refine Plan.route (p:=Seat.Fixed) (probe_fixed D toll _) (probe_fixed D toll _)
    le_rfl (fun _ => le_add_of_nonneg_right D.η_pos.le)
    le_rfl (le_add_of_nonneg_right D.η_pos.le)
    (WithTop.coe_le_coe.mpr (boost_up zero_le_one _ _)) ?_ le_rfl rfl
  exact (congrArg (WithTop.some : ℝ → WithTop ℝ) (boost_step _ _ _)).le

def growPlan (c : Collar) (k : ℕ) : Plan D toll :=
  ⟨c,boost D.quota D.η k,fun _ => boost (Free.T+1) D.η k,⊤,
    boost_ge D.η_pos.le _ _,le_top,fun h => (h rfl).elim⟩

def grow (c : Collar) (k : ℕ) := (growPlan D toll c k).run

lemma grow_fixed (c : Collar) (k : ℕ) : (grow D toll c k).Fixed :=
  Plan.fixed (fun _ => boost_ge D.η_pos.le _ _)

lemma grow_full (c : Collar) (k : ℕ) : (grow D toll c k).Full := fun _ => rfl

lemma probe_le_grow (k : ℕ) : probe D toll k ≤ grow D toll .thin 0 :=
  Plan.advance le_rfl le_rfl le_top le_rfl le_rfl

lemma grow_route (c : Collar) (k : ℕ) :
    Route Fixed Seat.Flood (grow D toll c k) (grow D toll c (k+1))
      (Fintype.card (Pack D)) :=
  Plan.route (p:=Seat.Fixed) (grow_fixed D toll _ _) (grow_fixed D toll _ _)
    (fun _ => boost_up D.η_pos.le _ _) (fun _ => (boost_step _ _ _).le)
    (boost_up D.η_pos.le _ _) (boost_step _ _ _).le le_rfl
    (le_add_of_nonneg_right zero_le_one) le_rfl rfl

lemma grow_mono (c : Collar) : Monotone (grow D toll c) :=
  monotone_nat_of_le_succ (fun k => (grow_route D toll c k).le)

lemma widen (k : ℕ) :
    Route Fixed Seat.Flood (grow D toll .thin k) (grow D toll .mid k)
      (Fintype.card (Pack D)) :=
  Plan.route (p:=Seat.Fixed) (grow_fixed D toll _ _) (grow_fixed D toll _ _)
    le_rfl (fun _ => le_add_of_nonneg_right D.η_pos.le)
    le_rfl (le_add_of_nonneg_right D.η_pos.le)
    le_rfl (le_add_of_nonneg_right zero_le_one) (neg_nonpos.mpr D.ρ_pos.le) rfl

lemma tighten (k : ℕ) :
    Route Fixed Seat.Tie (grow D toll .mid k) (grow D toll .wide k)
      (Fintype.card (Pack D)) := by
  have hw : Wave (grow D toll .mid k) (grow D toll .wide k) :=
    ⟨Plan.advance le_rfl le_rfl le_rfl le_rfl (neg_nonpos.mpr D.ρ_pos.le),
      fun _ _ _ => le_add_of_nonneg_right D.η_pos.le,
      fun _ _ => le_add_of_nonneg_right D.η_pos.le,
      fun A _ => (trig_bounds .wide A).1, fun _ _ => le_add_of_nonneg_right zero_le_one⟩
  exact hw.route Seat.Fixed (grow_fixed D toll _ _) (grow_fixed D toll _ _)
    (fun A => ⟨mono hw.le A, rfl, fun _ =>
      ⟨fun h => ⟨h.pack,h.root,h.leaves,h.fee⟩,
       fun h => ⟨h.pack,h.root,h.leaves,h.fee⟩⟩⟩)

/-! ## Deletion -/

def retireCap (V : Finset ℕ) (k : ℕ) (i : ℕ) :=
  if i ∈ V then min (Free.T + 1) (D.η*k) else Free.T+1

lemma retireCap_le (V : Finset ℕ) (k i : ℕ) : retireCap D V k i ≤ Free.T+1 := by
  unfold retireCap
  split
  · exact min_le_left _ _
  · exact le_rfl

def retirePlan (V : Finset ℕ) (k : ℕ) : Plan D toll :=
  ⟨.thin,D.quota, retireCap D V k,↑(D.threshold toll),le_rfl,le_rfl,
    fun _ => ⟨rfl,retireCap_le D V k⟩⟩

def retire (V : Finset ℕ) (k : ℕ) := (retirePlan D toll V k).run

variable {V : Finset ℕ}

lemma retire_count (hv : V.card ≤ 3) (k : ℕ) : (retire D toll V k).Counting := by
  refine fun A => ⟨rfl, (Finset.card_le_card (fun i hi => ?_)).trans hv⟩
  have hc : retireCap D V k i < Free.T + 1 := (Finset.mem_filter.mp hi).2
  by_contra hn
  simp [retireCap,hn] at hc

lemma retire_start {A : Pack D} {J : Finset ℕ} {q : Query A J}
    (hq : ((retire D toll V 0).seat A).d.X q) :
    Disjoint J V := by
  refine Finset.disjoint_left.mpr fun i hi hv => ?_
  have hp : 0 < retireCap D V 0 i := hq.cap_pos hi
  simp [retireCap,hv] at hp

def rounds := ⌈(Free.T+1)/D.η⌉₊

lemma rounds_slow : Slow (fun D => rounds D) :=
  ((Slow.const (by linarith [Free.T_ge])).div Slow.η_inv).ceil

lemma retire_end : retire D toll V (rounds D) = probe D toll 0 := by
  refine congrArg Plan.run (Plan.ext rfl rfl (funext fun i => ?_) rfl)
  change retireCap D V (rounds D) i = Free.T + 1
  unfold retireCap
  split
  · exact min_eq_left ((div_le_iff₀' D.η_pos).mp (Nat.le_ceil _))
  · rfl

lemma retire_step (hv : V.card ≤ 3) (k : ℕ) :
    Route Counting Seat.Flood (retire D toll V k) (retire D toll V (k+1))
      (Fintype.card (Pack D)) := by
  refine Plan.route (p:=Seat.Counting) (retire_count D toll hv _) (retire_count D toll hv _)
    (fun i => ?_) (fun i => ?_) le_rfl (le_add_of_nonneg_right D.η_pos.le)
    le_rfl (le_add_of_nonneg_right zero_le_one) le_rfl rfl
  · change retireCap D V k i ≤ retireCap D V (k+1) i
    unfold retireCap
    split
    · have := D.η_pos
      gcongr
      omega
    · exact le_rfl
  · change retireCap D V (k+1) i ≤ retireCap D V k i + D.η
    unfold retireCap
    split
    · rw [Nat.cast_add, Nat.cast_one, mul_add_one, ← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right D.η_pos.le) le_rfl
    · exact le_add_of_nonneg_right D.η_pos.le

lemma retire_route (hv : V.card ≤ 3) :
    Route Counting Seat.Flood (retire D toll V 0) (probe D toll 0)
      (rounds D * Fintype.card (Pack D)) := by
  rw [← retire_end (V:=V)]
  generalize rounds D = k
  induction k with
  | zero =>
    rw [zero_mul]
    exact .nil (retire_count D toll hv 0)
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.trans (retire_step D toll hv k)

end Stage

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
