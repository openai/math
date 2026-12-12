module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitOps
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.BinGeometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

/-- Unit increment of log width. -/
def step : ℝ := Real.log p.B ^ 4 / 10

/-- Birth error allowed for one vector fan split. -/
def fanFee (n : ℕ) : ℝ := n * (1 / p.W + 1 / p.W)

/-- Birth error allowed for one vector gap split (or for a whole branch). -/
def fee (n : ℕ) : ℝ := n * (1 / p.B ^ 160 + 1 / p.B ^ 160)

/-- Large-`B` assumption for width estimates. -/
def Room : Prop := 10 ^ 8 ≤ Real.log p.B

theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity

variable {p}

namespace Room
variable (h : Room p)
include h

theorem log : Real.log p.B ≤ step p := by
  scl -generic unfold [step, Room] only [h]

theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  pulse_bound p unfold [step, Room] [h]

theorem gap : 1000 * Real.log p.B ≤ step p := by
  scl -generic unfold [step, Room] only [h]

theorem two : Real.log 2 ≤ step p := by
  exact le_trans (by pulse_bound p) h.log

theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  exact p.card_bin_le.trans (by pulse_bound p unfold [step, Room] [h])

theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  pulse_bound p unfold [step, Room] [h, hd]

end Room

variable (p)

theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity

theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  pulse_bound p unfold [fanFee, fee] [p.card_bin_le]

theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  pulse_bound p unfold [fee]

/-- Log width allowance of `d` units. -/
def allowance (d : ℕ) : ℝ := d * step p

theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)

theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)

theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]

variable {n : ℕ} {E R : Type} [Ring R]

/-- Width budget for a paired signal. -/
def Width (x : Sig n E (R × R)) (d : ℕ) : Prop :=
  Narrow x (allowance p d)

namespace Width

variable {p} {x y : Sig n E (R × R)} {a b : ℕ}

theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]

theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j

theorem sub (hx : Width p x a) (hy : Width p y a) (h : Room p) :
    Width p (x - y) (a + 1) := by
  have e := add_le_add_right h.two (allowance p a)
  intro i j
  rw [allowance_succ]
  exact ⟨((hx i j).1.sub_same (hy i j).1).mono e,
    ((hx i j).2.sub_same (hy i j).2).mono e⟩

theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩

end Width
end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K

abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K

/-- Unpack a packet. -/
def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l

def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l

def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f

structure Packets (W : Walls p) (S : State) (U : Cell) (x : Sig n S.E (Duo K))
    (d : ℕ) (y : S.E → p.Bin → Vec K n) : Prop where
  total : ∑ i, packet y i = x
  held (i) : Held S.view (U ⊔ W.poly i) (packet y i)
  width (i) : Width p (packet y i) d

/-- The two split rules with a common geometry. -/
structure Toolkit (K : Type) [Field K] (W : Walls p) : Prop where
  room : Room p
  fan {S : State} {U n x d} : Held S.view U x → Width p x d → d ≤ 10 * p.k →
    Can S (fanFee p n) fun T f (y : T.E → p.Bin → Vec K n) =>
      Packets W T U (pull f x) (d + 1) y
  gap {S : State} {n x d} : Held S.view p.Kcom x → Width p x d → d ≤ 10 * p.k →
    Can S (fee p n) fun T f (y : T.E → Vec K n × Vec K n) =>
      Gap p T.view (pull f x) (vec₁ y) (vec₂ y) ∧
        Width p (vec₁ y) (d + 1) ∧ Width p (vec₂ y) (d + 1)

theorem toolkit [NumberField K] (hr : Room p)
    (hf : Fan.Splitting K p.W) (hg : Fan.Splitting K p.B) :
    ∃ W : Walls p, Toolkit K W := by
  have hc : p.count ≤ p.W := by pulse_bound p [p.card_bin, p.card_bin_le]
  obtain ⟨wall, hwall, split⟩ := hf.split p.fan hc
  refine ⟨⟨wall, hwall⟩, hr, ?_, ?_⟩
  · intro S U n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans (by pulse_bound p)
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    -- Fan split both components lane by lane.
    have pair (i) :=
      (split S U (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (split S U (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fanFee, mul_add])).map
      (fun _ z j i => ((z i).1 j, (z i).2 j)) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    -- Likewise for a gap split.
    have pair (i) :=
      (hg.gap S p.Kcom (lead x i) hl hu (fun e => (wx i e).1) (hx.lead i)).prod
        (hg.gap S p.Kcom (full x i) hl hu (fun e => (wx i e).2) (hx.full i))
    refine ((Can.pi pair).mono (by simp [fee, mul_add])).map
      (fun _ z => (fun i => ((z i).1.1, (z i).2.1), fun i => ((z i).1.2, (z i).2.2))) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩

/-! ### One branch -/

variable {W : Walls p} {d : ℕ}

/-- Width bound used for the final fork, but we meet it even at earlier stages. -/
def target (p : Params q) : ℝ := p.k * Real.log p.B ^ 4

/-- A sum over bins adds one unit of log width. -/
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)

/-- One fee suffices to reach the filtered output of a branch.
At stage `d+1`, inputs have widths at most `2` and `10d`, in step units.
The factor packets have widths `3` and `10d+1`, the packets of
their product `10d+5`, and the branch output `10d+8`. -/
theorem Toolkit.branch (tk : Toolkit K W) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    (hX : Held S.view U X) (hY : Held S.view p.Kup Y)
    (wX : Width p X 2) (wY : Width p Y (10 * d)) :
    Can S (fee p n) fun T f (z : T.E → Vec K n) =>
      Width p (Function.swap z) (10 * d + 8) ∧
      ∃ b : Branch p n T.E (Duo K),
        b.Valid T.view W U (pull f X) (pull f Y) ∧
        b.out (d + 1) = Function.swap z ∧ BranchNarrow b (target p) := by
  -- Split the factors.
  refine ((tk.fan hX wX (by omega)).prod (tk.fan hY wY (by omega))).thenDo ?_
  intro T f xy hxy
  obtain ⟨hx, hy⟩ := hxy T (.id T)
  -- Split each product.
  have prod (ij : p.Bin × p.Bin) := tk.fan
    (((hx.held ij.1).mono (hU.trans le_sup_left)).mul
      ((hy.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left)))
    (((hx.width ij.1).mul (hy.width ij.2)).mono
      (show _ ≤ 10 * d + 4 by omega))
    (by omega)
  -- Assemble the branch; return the retained sum.
  refine ((Can.pi prod).mono ?_).map
    (fun _ w => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, w (i, j) l) ?_
  · simpa using fee_branch p n
  intro T' g z hz
  obtain ⟨hx', hy'⟩ := hxy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (fun e => (xy (g e)).1), packet (fun e => (xy (g e)).2),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j => (hz (i, j)).total,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ∑ i, ∑ j, ∑ l ∈ retained (d + 1) i j, z e (i, j) l) := by
    funext k e
    simp [b, Branch.out, packet, Function.swap]
  refine ⟨?_, b, v, out, ?_, ?_⟩
  · rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

/-- Setup seen in an extension. -/
def later (s : Setup p S.view n (Duo K)) (f : Hom S T) : Setup p T.view n (Duo K) :=
  ⟨s.walls, s.ctrl ∘ f, pull f s.Y, s.hctrl.pull f.map, fun i => (s.hY i).pull f.map⟩

def CanRun (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n)) fun T f (av : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ av) 2 ∧ Width p (vec₂ av) (10 * d) ∧
      ∃ u, Run (later s f) u (vec₁ av) d (vec₂ av)

def CanEnd (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Can S (d * (3 * fee p n) + 2 * fee p n) fun T f (ar : T.E → Vec K n × Vec K n) =>
    Width p (vec₁ ar) 2 ∧ Width p (vec₂ ar) (10 * d + 9) ∧
      ∃ (u v : Sig n T.E (Duo K)) (b : Fork p n T.E (Duo K)),
        Run (later s f) u (vec₁ ar) d v ∧ b.Valid (later s f) (vec₁ ar) v ∧
        b.raw (later s f).ctrl (d + 1) = vec₂ ar ∧
        BranchNarrow b.fst (target p) ∧ BranchNarrow b.snd (target p)

namespace Toolkit
variable {s : Setup p S.view n (Duo K)}

theorem start (tk : Toolkit K s.walls) (w : Width p s.Y 1) :
    CanRun s 1 := by
  refine ((tk.gap s.held_b (w.scramble _) (by have := p.k_pos; omega)).mono ?_).map
    (fun _ z => (z.2, z.1)) ?_
  · push_cast
    linarith [fee_nonneg p n]
  · rintro T f z ⟨hz, w₁, w₂⟩
    exact ⟨w₂, w₁.mono (by decide), _, .start hz⟩

theorem fork (tk : Toolkit K s.walls) (w : Width p s.Y 1) (hd : d < p.k)
    (h : CanRun s d) : CanEnd s d := by
  refine Can.bind h (2 * fee p n) le_rfl ?_
  intro T f av hav
  obtain ⟨wa, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  -- Run both branches, and compute the difference.
  have first := tk.branch hd p.Kcom_le_Kin t.hY
    (hr.held.scramble hc) (wy.mono (by decide)) (wv.scramble _)
  have second := tk.branch hd p.Kcom_le_Kdown hr.initial.held_down hr.held wa wv
  rw [two_mul]
  refine (first.prod second).map
    (fun e z => ((av e).1, fun i => z.1 ((t.ctrl e).symm i) - z.2 i)) ?_
  rintro U g z ⟨⟨w₁, b₁, h₁, e₁, n₁⟩, w₂, b₂, h₂, e₂, n₂⟩
  obtain ⟨wa', -, u, hr'⟩ := hav U g
  let π := (later s (f.trans g)).ctrl
  refine ⟨wa', (w₁.scramble π).sub w₂ tk.room, u, _, ⟨b₁, b₂⟩, hr', ⟨h₁, h₂⟩, ?_, n₁, n₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl

theorem split_raw (tk : Toolkit K s.walls) (hd : d < p.k)
    (h : CanEnd s d) : CanRun s (d + 1) := by
  refine Can.bind h (fee p n) (by push_cast; exact le_of_eq (by ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (vec₂ ar) := e ▸ hb.held_raw (d + 1)
  refine (tk.gap held wr (by omega)).map (fun t z => ((ar t).1, z.1)) ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨wa, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨wa, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz

theorem run (tk : Toolkit K s.walls) (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.start w
  | succ d _ ih => exact tk.split_raw hd (tk.fork w hd (ih (by omega)))

end Toolkit
end Build

open Build Birth

/-- For large pulse scale (depending on the number field only),
we build a pulse on top of any state with the required input data. -/
public theorem construct (split : Fan.SplittingThm) : Construction := by
  intro K _ _
  obtain ⟨C, splitK⟩ := split K
  refine ⟨max C (Real.exp (10 ^ 8)), ?_⟩
  intro q p hp n S ctrl Y hc hy wy
  have hr : Room p := (Real.le_log_iff_exp_le p.B_pos).mpr ((le_max_right ..).trans hp)
  have hB : C ≤ p.B := (le_max_left ..).trans hp
  have hW : C ≤ p.W := hB.trans (by pulse_bound p)
  obtain ⟨W, tk⟩ := toolkit hr (splitK _ hW) (splitK _ hB)
  let s : Setup p S.view n (Duo K) := ⟨W, ctrl, Y, hc, hy⟩
  have w : Width p s.Y 1 := .start hr wy
  let d := p.k - 1
  have hk := p.k_ge
  have hd : d < p.k := by omega
  have de : d + 1 = p.k := by omega
  -- Through degree k−1; then a final multiplication.
  have run : CanRun s d := Toolkit.run tk w (by omega) hd.le
  have ending : CanEnd s d := Toolkit.fork tk w hd run
  obtain ⟨T, f, hf, ar, har⟩ := ending
  obtain ⟨-, wr, u, v, b, run', hb, e, n₁, n₂⟩ := har T (.id T)
  refine ⟨T, f, hf.mono ?_, later s f, rfl, rfl, b, ⟨u, _, v, run', hb⟩, ?_, n₁, n₂⟩
  · refine le_trans ?_ (fee_total p n)
    rw [← de]
    push_cast
    linarith only [fee_nonneg p n]
  · rw [de] at e
    rw [← e] at wr
    exact (wr.mono (by omega)).finish

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
