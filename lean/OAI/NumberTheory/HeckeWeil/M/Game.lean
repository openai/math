module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

/-! # Branch game for adaptive rank bounds (WM)

A lower-bounding game on score queries with superadditive budget. Payoffs
here are signed measures; a payoff is achievable on keys Q if it lies
under budget on every history restricted to Q. We show one can then split
on arbitrary events readable from Q, choosing an achievable payoff
separately on each side. This allows adaptive score tests even on *differences*
of scores, although our lattice operations only branch directly on
one-sided thresholds of single coordinates. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M

open Gauss Set MeasureTheory Filter

/-- A key threshold question with outcome. -/
structure Ask (ι : Type*) where
  key : ι
  t : ℝ
  yes : Bool

/-- Newest question first. -/
abbrev History (ι : Type*) := List (Ask ι)

variable {ι : Type*}

/-- Uses only keys in `Q`. -/
def History.uses (h : History ι) (Q : Set ι) : Prop := ∀ q ∈ h, q.key ∈ Q

/-- Event of sample consistency with this answer. -/
def Ask.event (q : Ask ι) : Set (Sample ι) :=
  if q.yes then {ω | q.t ≤ ω q.key} else {ω | q.t ≤ ω q.key}ᶜ

/-- Event of sample consistency with all answers. -/
def History.event : History ι → Set (Sample ι)
  | [] => univ
  | q :: h => History.event h ∩ q.event

lemma History.meas {h : History ι} {Q : Set ι} (hq : h.uses Q) :
    MeasurableSet[fields Q] (History.event h) := by
  induction h with
  | nil => exact MeasurableSet.univ
  | cons q h ih =>
    refine (ih (fun i hi => hq i (List.mem_cons_of_mem _ hi))).inter ?_
    have a := measurableSet_le (measurable_const (a := q.t)) (fields_eval (hq q List.mem_cons_self))
    unfold Ask.event
    split
    · exact a
    · exact a.compl

/-- Superadditive budget on histories. -/
structure Game (ι : Type*) where
  budget : History ι → ℝ
  nonneg (h) : 0 ≤ budget h
  branch (h) (i : ι) (t : ℝ) :
    budget (⟨i, t, true⟩ :: h) + budget (⟨i, t, false⟩ :: h) ≤ budget h

/-- Finite signed measure in a form convenient for combinations of `Measure.real`: values on
all sets with additivity splitting on measurable events, and continuity from below. -/
structure Charge {α : Type*} [MeasurableSpace α] (p : Set α → ℝ) : Prop where
  split (s) {t} : MeasurableSet t → p (s ∩ t) + p (s \ t) = p s
  cont {f : ℕ → Set α} : Monotone f → Tendsto (fun n => p (f n)) atTop (nhds (p (⋃ n, f n)))

namespace Charge

variable {α : Type*} [MeasurableSpace α] {p q : Set α → ℝ}

lemma empty (h : Charge p) : p ∅ = 0 := by
  simpa using h.split ∅ MeasurableSet.empty

lemma add (hp : Charge p) (hq : Charge q) : Charge (fun s => p s + q s) where
  split s _ mt := by linarith [hp.split s mt, hq.split s mt]
  cont hf := (hp.cont hf).add (hq.cont hf)

lemma sub (hp : Charge p) (hq : Charge q) : Charge (fun s => p s - q s) where
  split s _ mt := by linarith [hp.split s mt, hq.split s mt]
  cont hf := (hp.cont hf).sub (hq.cont hf)

lemma mul (hp : Charge p) (a : ℝ) : Charge (fun s => p s * a) where
  split s _ mt := by rw [← add_mul, hp.split s mt]
  cont hf := (hp.cont hf).mul_const _

lemma restrict (hp : Charge p) (a : Set α) : Charge (fun s => p (s ∩ a)) where
  split s t mt := by
    rw [inter_right_comm, show (s \ t) ∩ a = (s ∩ a) \ t by grind]
    exact hp.split _ mt
  cont {f} hf := by
    rw [iUnion_inter]
    exact hp.cont (fun _ _ h => inter_subset_inter_left _ (hf h))

lemma zero : Charge (fun _ : Set α => 0) where
  split _ _ _ := by simp
  cont _ := tendsto_const_nhds

lemma sum {β : Type*} {s : Finset β} {r : β → Set α → ℝ}
    (h : ∀ i ∈ s, Charge (r i)) :
    Charge (fun A => ∑ i ∈ s, r i A) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (α := α))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma measure (μ : Measure α) [IsFiniteMeasure μ] : Charge μ.real where
  split _ _ mt := measureReal_inter_add_sdiff mt
  cont hf := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hf)

end Charge

namespace Game

/-- Payoff achievable (available) on Q. Charge property kept separate. -/
def Gets (g : Game ι) (Q : Set ι) (p : Set (Sample ι) → ℝ) :=
  ∀ (h : History ι), h.uses Q → p h.event ≤ g.budget h

variable {g : Game ι} {Q R : Set ι} {p q : Set (Sample ι) → ℝ} {a b : Set (Sample ι)}

lemma Gets.mono (h : g.Gets Q p) (s : R ⊆ Q) : g.Gets R p :=
  fun _ u => h _ (fun i hi => s (u i hi))

/-- Event permits pasting two achievable payoffs. Such events form a σ-algebra by nested
pasting and increasing limits. -/
private structure CanSplit (g : Game ι) (Q : Set ι) (a : Set (Sample ι)) : Prop where
  meas : MeasurableSet a
  gets {p q : Set (Sample ι) → ℝ} (cp : Charge p) (cq : Charge q)
      (hp : g.Gets Q p) (hq : g.Gets Q q) : g.Gets Q (fun s => p (s ∩ a) + q (s \ a))

private lemma CanSplit.empty : CanSplit g Q ∅ where
  meas := MeasurableSet.empty
  gets cp _ _ hq := by simpa [cp.empty] using hq

private lemma CanSplit.compl (h : CanSplit g Q a) : CanSplit g Q aᶜ where
  meas := h.meas.compl
  gets cp cq hp hq k u := by
    dsimp only
    rw [sdiff_compl, add_comm]
    exact h.gets cq cp hq hp k u

private lemma CanSplit.union (ha : CanSplit g Q a) (hb : CanSplit g Q b) :
    CanSplit g Q (a ∪ b) where
  meas := ha.meas.union hb.meas
  gets {p q} cp cq hp hq k u := by
    let r := fun s => p (s ∩ b) + q (s \ b)
    have cr : Charge r := (cp.restrict b).add (cq.restrict bᶜ)
    have h := ha.gets cp cr hp (hb.gets cp cq hp hq) k u
    let s := k.event
    dsimp only
    rw [← cp.split _ ha.meas,
      show s ∩ (a ∪ b) ∩ a = s ∩ a by grind,
      show (s ∩ (a ∪ b)) \ a = (s \ a) ∩ b by grind,
      show s \ (a ∪ b) = (s \ a) \ b by grind, add_assoc]
    exact h

private lemma CanSplit.limit {f : ℕ → Set (Sample ι)} (hm : Monotone f)
    (h : ∀ n, CanSplit g Q (f n)) : CanSplit g Q (⋃ n, f n) where
  meas := .iUnion fun n => (h n).meas
  gets {p q} cp cq hp hq k u := by
    let s := k.event
    have ht (r) (cr : Charge r) :
        Tendsto (fun n => r (s ∩ f n)) atTop (nhds (r (s ∩ ⋃ n, f n))) := by
      rw [inter_iUnion]
      exact cr.cont (fun _ _ i => inter_subset_inter_right _ (hm i))
    have eq (t) (mt : MeasurableSet t) : q (s \ t) = q s - q (s ∩ t) := by
      linarith [cq.split s mt]
    apply le_of_tendsto _ (Eventually.of_forall (f := atTop) (fun n => (h n).gets cp cq hp hq k u))
    refine (ht p cp).add ?_
    rw [eq _ (.iUnion (fun n => (h n).meas))]
    exact ((tendsto_const_nhds (x := q s)).sub (ht q cq)).congr'
      (Eventually.of_forall fun n => (eq _ (h n).meas).symm)

private lemma CanSplit.unionNat (f : ℕ → Set (Sample ι)) (h : ∀ n, CanSplit g Q (f n)) :
    CanSplit g Q (⋃ n, f n) := by
  rw [← iUnion_accumulate]
  apply CanSplit.limit monotone_accumulate
  intro n
  induction n with
  | zero => simpa [accumulate] using h 0
  | succ n ih => rw [accumulate_succ]; exact ih.union (h _)

/-- Thus reduce to threshold events, directly by budget branching. -/
private lemma fields_split (h : MeasurableSet[fields Q] a) : CanSplit g Q a := by
  let m : MeasurableSpace (Sample ι) :=
    ⟨CanSplit g Q, .empty, fun _ => CanSplit.compl, CanSplit.unionNat⟩
  suffices fields Q ≤ m from this a h
  apply sees_le
  intro i
  apply measurable_of_Ici
  intro t
  refine ⟨measurableSet_le measurable_const (measurable_pi_apply i.val), ?_⟩
  intro p q _ _ hp hq k uk
  have u (b) : History.uses (⟨i.val, t, b⟩ :: k) Q := by
    rintro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact i.property
    · exact uk j hj
  exact (add_le_add (hp _ (u true)) (hq _ (u false))).trans (g.branch k i.val t)

/-- Splitting play on an event readable from allowed keys. -/
lemma fork (ha : MeasurableSet[fields Q] a) (cp : Charge p) (cq : Charge q)
    (hp : g.Gets Q p) (hq : g.Gets Q q) :
    g.Gets Q (fun s => p (s ∩ a) + q (s \ a)) :=
  (fields_split ha).gets cp cq hp hq

lemma gets_zero : g.Gets Q (fun _ => 0) := fun _ _ => g.nonneg _

lemma Gets.restrict (hp : g.Gets Q p) (ha : MeasurableSet[fields Q] a) (cp : Charge p) :
    g.Gets Q (fun s => p (s ∩ a)) := by
  simpa using fork ha cp .zero hp gets_zero

/-- Adaptive stops indexed by a finite ordered set. At increasing key sets,
use payoffs `r i` on disjoint stop events; otherwise terminal payoff `p`
itself supported off those stops. Paste backwards. -/
lemma stops {J : Type*} [LinearOrder J] (s : Finset J)
    {K : J → Set ι} {E : J → Set (Sample ι)} {r : J → Set (Sample ι) → ℝ}
    (hp : g.Gets R p) (cp : Charge p)
    (hm : ∀ i ∈ s, MeasurableSet[fields (K i)] (E i))
    (hd : (s : Set J).PairwiseDisjoint E)
    (hr : ∀ i ∈ s, g.Gets (K i) (r i))
    (cr : ∀ i ∈ s, Charge (r i))
    (term : ∀ i ∈ s, ∀ t, p (t \ E i) = p t)
    (hK : MonotoneOn K s)
    (hR : ∀ i ∈ s, K i ⊆ R)
    (sub : Q ⊆ R)
    (sub' : ∀ i ∈ s, Q ⊆ K i) :
    g.Gets Q (fun t => p t + ∑ i ∈ s, r i (t ∩ E i)) := by
  induction s using Finset.induction_on_min generalizing Q with
  | empty => simpa using hp.mono sub
  | insert i s hi ih =>
    have ii : i ∈ insert i s := Finset.mem_insert_self ..
    have hs : (s : Set J) ⊆ (insert i s : Finset J) := Finset.subset_insert ..
    let q (t) := p t + ∑ j ∈ s, r j (t ∩ E j)
    have hq : g.Gets (K i) q :=
      ih (fun _ h => hm _ (hs h)) (hd.subset hs) (fun _ h => hr _ (hs h))
        (fun _ h => cr _ (hs h)) (fun _ h => term _ (hs h))
        (hK.mono hs) (fun _ h => hR _ (hs h)) (hR _ ii)
        (fun _ h => hK ii (hs h) (hi _ h).le)
    have cq : Charge q := cp.add
      (Charge.sum (fun j hj => (cr _ (hs hj)).restrict (E j)))
    have h := (fork (hm _ ii) (cr _ ii) cq (hr _ ii) hq).mono (sub' _ ii)
    convert! h using 1
    funext t
    unfold q
    rw [Finset.sum_insert (fun e => lt_irrefl i (hi i e)), term i ii, add_left_comm]
    congr 2
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have : Disjoint (E i) (E j) := hd ii (hs hj) (hi j hj).ne
    rw [show (t \ E i) ∩ E j = t ∩ E j by grind]

end Game
end OAI.NumberTheory.HeckeWeil.M
