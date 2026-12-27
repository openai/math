module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Playlist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum.Wald

/-!
# Libretto

Construct a playlist from search tapes and show that it's rich.

The leaves keep tapes even for the unused seats: we charge zero
and use the empty event unless these tapes are blank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto

open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set

attribute [local instance_reducible] Stage.race

set_option maxHeartbeats 20000

section Game

variable {k : ℕ} {g : Game k} (c : g.Candidate)

/-- Terminal state at this seat, or `none` also on unused seats. -/
def terminal (p : g.Seat) : Option (g.Bid p) :=
  if h : c.1 = p then some (h ▸ c.2) else none

lemma terminal_last : terminal c c.1 = some c.2 := by simp [terminal]

lemma terminal_other {p} (h : p ≠ c.1) : terminal c p = none := by
  rw [terminal,_root_.dite_eq_right (Ne.symm h)]

lemma terminal_some (p : g.Seat) (b : g.Bid p) :
    terminal c p = some b ↔ @Eq g.Candidate ⟨p,b⟩ c := by
  constructor
  · intro h
    have he : p = c.1 := by
      by_contra k
      rw [terminal_other _ k] at h
      cases h
    subst p
    rw [terminal_last] at h
    cases h
    rfl
  · intro h
    subst c
    exact terminal_last _

lemma used_iff (p : g.Seat) : p ≤ c.1 ↔ ∀ q < p, terminal c q = none := by
  constructor
  · intro h q hq
    exact terminal_other _ (hq.trans_le h).ne
  · intro h
    by_contra! k
    simpa [terminal_last] using h _ k

lemma terminal_ext {c c' : g.Candidate} (h : ∀ p, terminal c p = terminal c' p) :
    c = c' :=
  (terminal_some c' c.1 c.2).mp ((h _).symm.trans (terminal_last c))

private lemma active_iff (x : g.Slip) (p) :
    x.active p ↔ terminal x.won p ≠ none ∧ x.play p = terminal x.won p := by
  unfold Game.Slip.active
  cases x.play p with
  | none =>
    exact ⟨fun h => (by cases h), fun ⟨ne,e⟩ => (ne e.symm).elim⟩
  | some b =>
    change @some g.Candidate ⟨p,b⟩ = some x.won ↔ _
    rw [Option.some.injEq]
    rw [← terminal_some]
    constructor
    · intro h
      simp [h]
    · exact fun h => h.2.symm

end Game

variable {ι : Type} [Fintype ι] {r : Round ι} {s : Stage r}
variable {X : Type} [CompleteLattice X] {u : Issue s.race X}
variable {n : ℕ}

section Drum

variable (u) (n)

def drum (i : WithBot ι) (p : (u.g i).Seat) : Drum n ((u.g i).count p) :=
  ⟨(u.g i).info p, r.ε, (r.N:ℝ)^3, ⌈(r.N:ℝ)^4 / ((u.g i).info p / n)⌉₊, r.ε_pos, by positivity⟩

abbrev Tape (i : WithBot ι) (p : (u.g i).Seat) :=
  Drum.Tape n ((u.g i).count p)

abbrev Crew := (i : WithBot ι) → (p : (u.g i).Seat) → Tape u n i p

abbrev Leaf := u.Tag × Crew u n

end Drum

def cue (l : Leaf u n) : Queue u n :=
  ⟨l.1, fun j i p => l.2 i p j⟩

abbrev endAt (l : Leaf u n) (i p) := terminal ((cue l).won i) p

abbrev Used (l : Leaf u n) (i p) := p ≤ ((cue l).won i).1

lemma cue_active (l : Leaf u n) (i p j) :
    (((cue l).page j).slip i).active p ↔ j ∈ Drum.active (endAt l i p) (l.2 i p) := by
  rw [active_iff, Drum.active, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

def fare (tag : u.Tag) (i) (p) (z : Tape u n i p) :=
  if p ≤ (tag.2.2 i).1 then (drum u n i p).pay (terminal (tag.2.2 i) p) z
  else if z = fun _ => none then 1 else 0

lemma fare_nonneg (tag : u.Tag) (i p) (z : Tape u n i p) : 0 ≤ fare tag i p z := by
  unfold fare
  split
  · exact Drum.pay_nonneg ..
  · split <;> norm_num

abbrev ticket (l : Leaf u n) (i p) := fare l.1 i p (l.2 i p)

lemma ticket_used (l : Leaf u n) {i p} (hp : Used l i p) :
    ticket l i p = (drum u n i p).pay (endAt l i p) (l.2 i p) :=
  _root_.ite_eq_left hp

lemma ticket_unused (l : Leaf u n) {i p} (hp : ¬ Used l i p) :
    ticket l i p = if l.2 i p = fun _ => none then 1 else 0 :=
  _root_.ite_eq_right hp

def playlist (u : Issue s.race X) (n : ℕ) : Playlist u n (Leaf u n) where
  queue := cue
  price l := s.net (cue l).cell * ∏ i, ∏ p, ticket l i p
  nonneg _ := mul_nonneg (s.net_nonneg _) (Finset.prod_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => fare_nonneg ..)

variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

structure SetUp (u : Issue s.race X) (n : ℕ) : Prop where
  hr : r.Ok
  hs : r.slack ≤ 1/2
  hu : u.Active
  large : s.T^10 ≤ (n:ℝ)
  small : (n:ℝ) ≤ 2*s.T^10

namespace SetUp

variable (h : SetUp u n)
include h

lemma ready (i) : Ready s.race i (u.g i) r.slack :=
  let ⟨_,_,hu⟩ := h.hu
  hu.ready i

lemma gain : (r.N:ℝ)^2 ≤ u.gain :=
  let ⟨_,_,hu⟩ := h.hu
  hu.gain

lemma drum_ready (i p) : (drum u n i p).Ready s := by
  have low := (h.ready i).price_lower p
  refine ⟨h.hr,h.large,h.small,rfl,rfl,rfl,low,(h.ready i).price_upper p,?_⟩
  have hi : 0 ≤ (u.g i).info p := (h.hr.T_pos s).le.trans low
  have hk : (1:ℝ) ≤ r.k := by exact_mod_cast r.k_pos
  change ((u.g i).count p : ℝ) * r.ε ≤ (1-r.ε)*(u.g i).info p
  calc
    _ ≤ ((r.k:ℝ)-1) * (u.g i).info p * r.ε :=
      mul_le_mul_of_nonneg_right
        (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hk) hi)) r.ε_pos.le
    _ = _ := by
      rw [Round.ε]
      have : (0:ℝ)<r.k := by linarith only [hk]
      field_simp

private lemma win (tag : u.Tag) (i) :
    r.ε*(1-r.ε)^3 ≤
      ∑ z : Tape u n i (tag.2.2 i).1, fare tag i _ z := by
  simpa only [fare, _root_.ite_eq_left le_rfl,terminal_last] using
    (h.drum_ready i (tag.2.2 i).1).success (tag.2.2 i).2

private lemma other (tag : u.Tag) (i) (P : Finset (u.g i).Seat)
    (hp : ∀ p ∈ P, p ≠ (tag.2.2 i).1) :
    1 - r.ε ≤ ∏ p ∈ P, ∑ z : Tape u n i p, fare tag i p z := by
  let e := exp (-(r.N:ℝ))
  have he : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.hr.N_pos.le)
  have size : (P.card : ℝ) ≤ (r.N:ℝ)^8 := by
    have : P.card ≤ r.N^8 := (Finset.card_le_univ P).trans (h.ready i).total_seats
    exact_mod_cast this
  calc
    _ ≤ 1 - P.card * e := by
      exact sub_le_sub_left ((mul_le_mul_of_nonneg_right size (exp_pos _).le).trans h.hr.seat_margin) _
    _ ≤ (1-e)^P.card := by
      rw [sub_eq_add_neg, ← mul_neg]
      exact one_add_mul_le_pow (by linarith only [he]) _
    _ ≤ _ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr he) (fun p hmem => ?_)
      by_cases k : p ≤ (tag.2.2 i).1
      · simp only [fare, _root_.ite_eq_left k,terminal_other _ (hp p hmem)]
        exact (h.drum_ready i p).all_rejected
      · simpa [fare,k] using sub_le_self (1:ℝ) (exp_pos (-(r.N:ℝ))).le

private lemma axis (tag : u.Tag) (i) :
    (1-r.slack)*r.ε ≤ ∏ p, ∑ z : Tape u n i p, fare tag i p z := by
  have e := r.ε_pos
  have a := sub_nonneg.mpr r.ε_lt.le
  have v : 0 ≤ r.ε*(1-r.ε)^3 := by positivity
  calc
    _ ≤ (1-r.ε)^4 * r.ε := by
      refine mul_le_mul_of_nonneg_right ?_ e.le
      rw [sub_eq_add_neg (1:ℝ) r.ε]
      refine le_trans ?_ (one_add_mul_le_pow (by linarith only [a]) _)
      push_cast
      linarith only [r.hundred_eps,e]
    _ = (r.ε*(1-r.ε)^3)*(1-r.ε) := by ring
    _ ≤ _ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (tag.2.2 i).1)]
      exact mul_le_mul (h.win tag i)
        (h.other tag i _ fun _ hm => (Finset.mem_erase.mp hm).1)
        a (v.trans (h.win tag i))

private lemma ensemble (tag : u.Tag) :
    ((1-r.slack)*r.ε)^r.D ≤ ∑ z : Crew u n, ∏ i, ∏ p, fare tag i p (z i p) := by
  calc
    _ = ∏ _ : WithBot ι, (1-r.slack)*r.ε := by
      rw [Finset.prod_const,Finset.card_univ]
      change _ = _ ^ Fintype.card (Option ι)
      simp [Round.D,Nat.card_eq_fintype_card]
    _ ≤ ∏ i, ∏ p, ∑ z : Tape u n i p, fare tag i p z :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith only [h.hs]) r.ε_pos.le)
        (fun i _ => h.axis tag i)
    _ = ∏ i, ∑ z : ((p : _) → Tape u n i p), ∏ p, fare tag i p (z p) :=
      Finset.prod_congr rfl fun i _ => Fintype.prod_sum _
    _ = _ := Fintype.prod_sum _

omit h in
private lemma fiber {A B : Type} [Fintype A] [Fintype B]
    (a : A) [DecidablePred (fun p : A × B => p.1 = a)] (f : A × B → ℝ) :
    ∑ l with l.1 = a, f l = ∑ b, f (a,b) := by
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp
  · intro t _ ne
    simp [ne]
  · simp

lemma rich : (playlist u n).Rich := by
  intro tag
  erw [fiber]
  change _ ≤ ∑ z : Crew u n, s.net tag.2.1 * ∏ i, ∏ p, fare tag i p (z i p)
  rw [← Finset.mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.ensemble tag) (s.net_nonneg _)

end SetUp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Libretto
