module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Plant

/-!
# Evaluate the fast machine in parallel

Each trial guesses one database, scratch, a public accelerator
choice, and local guesses in each lane. Queries and checks priced
in the next file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale}

/-- All worker inputs for a command. -/
def input (m : c.Cmd) (x : c.Exterior) (z : c.Scratch) : c.Tick → c.Input :=
  fun t => (m.setting t, m.socket x z t)

/-- Command weight. -/
def weight (f : (c.Tick → c.Input) → ℚ) (x : c.Exterior) (m : c.Cmd) : ℚ :=
  2 ^ m.exponent.val * ∑ z, f (input m x z)

/-- Exponent index for combined weights. -/
def addIndex (c : Scale) (a : Signed c.shellExp) (b : Signed c.fastExp) : c.GraphIndex :=
  ⟨a.val + b.val, (Int.natAbs_add_le ..).trans (by oom)⟩

@[wire_rule] lemma addIndex_cost :
    Gates (fun p : _ × _ => addIndex c p.1 p.2) (c.E / c.H) := by
  wire [addIndex]; oom

/-- Checks-and-guesses representation of the local computation. -/
structure Engine (f : c.Fast) where
  k : ℕ
  size : k ≤ c.fastCost
  judge : ((Bits f.b × (Batch c → c.Input)) × Bits k) → SignType
  gates : Gates judge c.fastCost
  valid s : f.localSum s = ∑ w, (judge (s, w) : ℚ)

attribute [oom_hint] Engine.size

lemma engine (f : c.Fast) : Nonempty (Engine f) := by
  obtain ⟨k, h, judge, hg, hv⟩ := f.cheap
  exact ⟨⟨k, h, judge, hg, hv⟩⟩

variable {f : c.Fast} (e : Engine f)

/-- Fallback instance. -/
def rest (f : c.Fast) : c.FastInst f.b :=
  ⟨default, default, fun _ _ => ⟨0, by oom⟩⟩

/-- One lane's sign, given trial guesses (only own guesses needed from local engine). -/
def trial (p : Software c) (x : c.Exterior) (j : c.GraphIndex)
    (d : Base c) (z : c.Scratch) (a : Bits f.a) (w : Bits e.k) (i : Col c) : SignType :=
  let ctrl := control d
  let ok := checkColumn d i (stripeOf p i)
  let opt := f.inst a
  let t := opt.getD (rest f)
  let y := hydrate x z (pullFields d (t.read i))
  if (ok ∧ ctrl.1) ∧ opt.isSome ∧ j = addIndex c ctrl.2 t.exponent then
    e.judge ((t.code i, y), w)
  else 0

/-- Trial guesses. -/
@[oom_inline] abbrev Witness := Base c × c.Scratch × Bits f.a × (c.Lane → Bits e.k)

/-- Trial value. -/
def runTrial (p : Software c) (x : c.Exterior) (j : c.GraphIndex) (w : Witness e) : ℚ :=
  ∏ l, (trial e p x j w.1 w.2.1 w.2.2.1 (w.2.2.2 l) (laneCode c l) : ℚ)

/-- Product of indicators cuts by the conjunction. -/
lemma prod_guard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → SignType) :
    (∏ i, ((if p i then g i else 0 : SignType) : ℚ)) =
      if ∀ i, p i then ∏ i, (g i : ℚ) else 0 := by
  split
  · rename_i h; simp [h]
  rename_i h
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [ite_eq_right hi]; simp

lemma trial_total (p : Software c) (x : c.Exterior) :
    (∑ j : c.GraphIndex, 2 ^ j.val * ∑ w, runTrial e p x j w) =
      machine p (weight f.eval x) := by
  have form (d : Base c) (z : c.Scratch) (a : Bits f.a)
      (w : c.Lane → Bits e.k) (j : c.GraphIndex) :
      runTrial e p x j (d, z, a, w) =
        let t := (f.inst a).getD (rest f)
        if runs p d ∧ (f.inst a).isSome ∧
            j = addIndex c (command d).exponent t.exponent then
          ∏ l,
            (e.judge ((t.code (laneCode c l),
              input (command d) x z ∘ t.read (laneCode c l)), w l) : ℚ)
        else 0 := by
    simp only [runTrial, trial]
    rw [prod_guard]
    unfold stripeOf
    simp only [forall_and, forall_const, checkColumn_iff, runs]
    congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Witness, Fintype.sum_prod_type, form]
  unfold machine
  apply Finset.sum_congr rfl
  intro d _
  by_cases ok : runs p d
  case neg => simp [ok]
  rw [ite_eq_left ok]
  simp only [weight, Fast.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro a _
  cases f.inst a with
  | none => simp
  | some t =>
    simp [ok]
    rw [← Finset.mul_sum, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    apply congrArg (_ * ·)
    rw [← (laneCode c).prod_comp (fun i =>
      f.localSum (t.code i, input (command d) x z ∘ t.read i))]
    simp_rw [e.valid]
    rw [Fintype.prod_sum]

end OAI.NumberTheory.HeckeWeil.Flats.Diag
