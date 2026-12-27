module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CoreImpl

/-!
# Bulk accounting

For the main comparison use a *single* budget from joint inputs, not
separate budgets for intermediate states.

Align inputs at a common port, in **successive blocks** of scales. Through
bulk promotion, reveals, and copying out an answer, we have:

* A common account. The sum of input rebates is quoted throughout at the
  original cut (just after input scales); charges unchanged.
* Deficits nondecreasing. Gains for individual places and steps can be
  counted towards the total gain.
* At the end: close the account by the single-output height principle.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open H

variable {K : Type} [Field K] [NumberField K] [Places K]
  {A B C : Type}

abbrev deficit (X : Stock K A) (v : FPlace K) := X.state.gap (.full v)

/-- Aggregate deficit. -/
@[expose] def total (X : Stock K A) := ∑' v, wf v * deficit X v

/-- Account with a fixed input rebate credit r at the original cut b.
w is the total charge minus r (initial heights plus initial total deficit). -/
def Account (b : ℕ) (r w : ℝ) (X : Stock K A) : Prop :=
  b ≤ X.bound ∧ X.state.Quote b X.sym r ∧ X.state.charge - r = w

section
open PState

variable {X : Stock K A} {Y : Stock K B} {Z : Stock K C} {e : Axis}

lemma Account.close {b r w} (a : Account b r w X) : X.height ≤ w - total X := by
  obtain ⟨hb, h, rfl⟩ := a
  rw [Stock.height_def, sub_right_comm _ r]
  exact sub_le_sub le_rfl (X.rebate_bound hb h)

structure Link (X : Stock K A) (Y : Stock K B) : Prop where
  carry {b r w} : Account b r w X → Account b r w Y
  gap (v) : deficit X v ≤ deficit Y v

lemma Link.trans (h : Link X Y) (g : Link Y Z) : Link X Z :=
  ⟨fun a => g.carry (h.carry a), fun v => (h.gap v).trans (g.gap v)⟩

lemma Link.gain (h : Link X Y) (s : Finset (FPlace K)) :
    ∑ v ∈ s, wf v * (deficit Y v - deficit X v) ≤ total Y - total X := by
  have y : Summable (fun v => wf v * deficit Y v) := Y.state.summable_gap
  have x : Summable (fun v => wf v * deficit X v) := X.state.summable_gap
  rw [total, total, ← y.tsum_sub x]
  simp only [mul_sub]
  exact (y.sub x).sum_le_tsum _ (fun v _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.gap v) (wf_pos _).le))

lemma Link.mono (h : Link X Y) : total X ≤ total Y := by simpa using h.gain ∅

/-- Reveal at the port, returning to the port (the retained leg). -/
abbrev reveal (e : Axis) (X : Stock K A) (f : A → B) :=
  X.adjoin {Obs.record e.val.place f}

lemma link_map (X : Stock K A) (f : A → B) : Link X (X.map f) :=
  ⟨fun a => ⟨a.1, a.2.1.read (Reads.of X.sym f), a.2.2⟩, fun _ => le_rfl⟩

lemma link_reveal (e : Axis) (X : Stock K A) (f : A → B) : Link X (reveal e X f) := by
  have r := X.plant_later {Obs.record e.val.place f}
  have cut := X.state_cut
  constructor
  · rintro b _ _ ⟨hb, q, rfl⟩
    refine ⟨hb.trans (Nat.le_succ _), q.add (r.mono hb (Reads.self _)), ?_⟩
    have eq := cut.charge r
    rw [X.supp.face, X.plant_extra, X.bill_record, add_zero] at eq
    exact congrArg (· - _) eq
  · intro v
    have h := cut.gap_le r (.full v)
    rw [X.supp.face] at h
    exact h

open Set PState in
lemma link_promote (X : Stock K A) (e : Axis) : Link X (X.promote e) := by
  -- As in CoreImpl.height_promote; here carry the original account.
  let v := -(Finsupp.single X.bound e.val)
  let R : PState K X.Label := {DynObs.record 0 X.sym}
  have g : Coeff.Supp v (Ici X.bound) := (Coeff.supp_single le_rfl _).neg
  have r : R.Later X.bound X.sym := .record (Coeff.supp_zero _) (Reads.self _)
  have eq : (X.state.shift v).face X.bound = X.state := by
    rw [face_shift, X.supp.face, g.face_eq_zero, shift_zero]
  have cut : (X.state.shift v).Cut X.bound X.sym :=
    ⟨by simp [X.supp.front], by rw [eq]; exact X.holds⟩
  constructor
  · rintro b _ _ ⟨hb, q, rfl⟩
    refine ⟨hb.trans (Nat.le_succ _), (q.shift (g.mono (Ici_subset_Ici.mpr hb))).add
      (r.mono hb (Reads.self _)), ?_⟩
    have c := cut.charge r
    rw [eq, (free_record _ _).extra, add_zero] at c
    exact congrArg (· - _) c
  · intro w
    have h := cut.gap_le r (.full w)
    rw [eq] at h
    exact h

end

/-! ## Strings of reveals -/

section
variable {e : Axis}

/-- Path of reveals, tracking the total revealed entropy. -/
inductive Path (e : Axis) : Stock K A → Stock K A → ℝ → Prop
  | nil (X) : Path e X X 0
  | one (X) {B : Type} (f : A → B) :
      Path e X (reveal e X f) ((X.map f).entropy e.val)
  | join {X Y Z R Q} : Path e X Y R → Path e Y Z Q → Path e X Z (R + Q)

variable {X Y : Stock K A} {R : ℝ}

lemma Path.continues (h : Path e X Y R) : X.Continues e Y := by
  induction h with
  | nil => exact .refl ..
  | one => exact Stock.continues_adjoin ..
  | join _ _ a b => exact a.trans b

lemma Path.ready (h : Path e X Y R) (hr : X.Ready e) : Y.Ready e := by
  induction h with
  | nil => exact hr
  | one => exact Stock.ready_residual _ hr _
  | join _ _ a b => exact b (a hr)

lemma Path.split (h : Path e X Y R) (hr : X.Ready e) :
    R + Y.entropy e.val = X.entropy e.val := by
  induction h with
  | nil => rw [zero_add]
  | one => rw [reveal, Stock.entropy_residual _ hr, add_sub_cancel]
  | join p _ a b => rw [add_assoc, b (p.ready hr), a hr]

lemma Path.link (h : Path e X Y R) : Link X Y := by
  induction h with
  | nil => exact ⟨id, fun _ => le_rfl⟩
  | one => exact link_reveal ..
  | join _ _ a b => exact a.trans b

end

/-! ## Placing blocks of inputs -/

open PState Scales

private def delay (d : ℕ) (X : Stock K A) : Stock K A where
  Label := X.Label
  state := X.state.delay d
  bound := d + X.bound
  supp := X.delay_supp le_rfl
  sym := X.sym
  holds := fun s => by rw [eval_delay]; exact X.holds _

private lemma delay_entropy (d) (X : Stock K A) (u) :
    (delay d X).entropy u = X.entropy u := by
  let W : Config K A := {Obs.record u.place id}
  let bill (S : Config K X.Label) := price none (S + W.pull X.sym) - price none S
  refine tendsto_nhds_unique ((delay d X).tendsto_through none W) ?_
  change Filter.Tendsto (fun s => bill ((X.state.delay d).eval s)) _ _
  simp only [eval_delay]
  exact ((X.state.short.map bill).tendsto_drop d).mpr (X.tendsto_through none W)

private lemma delay_continues (d) (X : Stock K A) (e) :
    X.Continues e (delay d X) := by
  constructor
  · apply Relation.ReflTransGen.single
    refine ⟨d, id, 0, 0, Function.surjective_id, rfl, Coeff.supp_zero _, Coeff.supp_zero _, ?_⟩
    intro s
    constructor
    · change Config.shift _ (Config.pull id (X.state.eval (drop d s))) ≤ (X.state.delay d).eval s
      simp
    · simpa using (delay d X).holds s
  exact fun f u => (delay_entropy d (X.map f) u).le

variable {I : Type} [Fintype I] {D : I → Type}
  (X : (i : I) → Stock K (D i))

/-- Block i starts at (an enumeration index for i) × (a common
upper bound for block length); unused scales are harmless. -/
private def start (i : I) :=
  (Fintype.equivFin I i).val * Finset.univ.sup (fun j => (X j).bound)

/-- Align at zero with inputs on successive scale blocks. -/
def align : Stock K ((i : I) → D i) :=
  Stock.pi (fun i => delay (start X i) (X i))

lemma continues_align (i : I) (e) :
    (X i).Continues e ((align X).map (fun a => a i)) :=
  (delay_continues ..).trans (Stock.continues_pi (fun i => delay (start X i) (X i)) i _)

lemma entropy_align (u) : (align X).entropy u = ∑ i, (X i).entropy u := by
  rw [align, Stock.entropy_pi]
  simp only [delay_entropy]

private abbrev rack := Rack.pi (fun i => (X i).Label)
private abbrev placed (i) := (X i).state.delay (start X i)

lemma deficit_align (v) : deficit (align X) v = ∑ i, deficit (X i) v := by
  change ((rack X).pile (placed X)).gap (.full v) = _
  rw [Rack.gap_pile]
  simp only [placed, gap_delay, deficit]

lemma account_align :
    ∃ b r, Account b r ((∑ i, (X i).height) + total (align X)) (align X) := by
  let b := (align X).bound
  let r := ∑ i, (X i).rebate
  refine ⟨b, r, le_rfl, ?_, ?_⟩
  · have post i : start X i + (X i).bound ≤ b :=
      Finset.le_sup (f := fun i => start X i + (X i).bound) (Finset.mem_univ i)
    exact (rack X).pile_quote (S := placed X) (fun i =>
      by simpa only [Stock.send_zero] using Quote.send (X i) (post i) (Coeff.supp_zero _))
  · have eq : (align X).state.charge - total (align X) = ∑ i, (X i).state.potential := by
      change ((rack X).pile (placed X)).potential = _
      rw [Rack.potential_pile]
      simp only [placed, potential_delay]
    simp only [Stock.height_def, Finset.sum_sub_distrib, ← eq, r]
    abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
