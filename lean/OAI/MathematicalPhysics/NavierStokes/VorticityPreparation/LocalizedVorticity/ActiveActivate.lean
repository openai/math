module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketScoreEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reliable blocks

## Composition

How to account for costs along a sequence whose full subchains are sup-stable.
See `Assembly`. We don't multiply all the costs!

* Tails: allowance depends on length and gain.
* Given a live evolution on a prefix, we show each part meets the launch
  conditions in turn and hence gives its guarantees.
* Passive gain over an arbitrary time interval: handle at most two end
  pieces; the middle uses the subchain bound.

## Activation

Final step of the continuation principle. Reliability already supplies a
guarantee on any *prefix* carrying a live bundle. Here we verify that each
successful prefix of the chamber equation indeed gives such a bundle just
by running probes. We get an a priori bound on vorticity, hence existence
on the whole block. The bookkeeping includes

* The gain for passive tests. Even with arbitrarily many strokes this has a
  coarse polynomial bound. In particular, it allows starting at any time,
  as needed in the stability analysis for removing cuts.
* A final C¹ bound by parabolic smoothing.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

open Set Filter
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector StrokePay FastVorticity
open Chamber Analysis.AsymptoticField

section Composition

variable {p : Cell} {A A' : Set R3} {R R' Q Q' r : ℝ} {z : R3} {f : VF}

public theorem Cell.SeatedIn.mono (h : p.SeatedIn A z) (hA : A ⊆ A') :
    p.SeatedIn A' z := ⟨h.loc, h.buffer.trans hA⟩

namespace Block
open Cert
variable {seat seat' : R3 → Prop} {S T : MotionSchedule} {ι : Type}

/-! ## Restrictions and monotonicity -/

public section

namespace Cert

theorem penalty_pos (p r) : 0 < penalty p r := Real.exp_pos _

theorem Tight.mono [StrokeCash p] (h : Tight p z f r) {r'} (hr : r ≤ r') :
    Tight p z f r' := by
  intro x hx
  have : 0 ≤ fuel p := by pay []
  have h1 : radius p r ≤ radius p r' :=
    mul_le_mul_of_nonneg_right (by gcongr) (by pay [])
  exact (h x (h1.trans hx)).trans (by unfold penalty; gcongr)

theorem Launch.mono (h : Launch p z f r Q) (h' : 1 ≤ Q') (hQ : Q' ≤ Q) :
    Launch p z f r Q' :=
  { h with
    margin := (add_le_add_right hQ r).trans h.margin
    bound := h.bound.mono (by pay [h', hQ, h.nonneg, h.margin]) }

variable {t : ℝ} {D : Bundle ι}

theorem Starts.mono (h : Starts p t Q D) (h' : 1 ≤ Q') (hQ : Q' ≤ Q) :
    Starts p t Q' D := fun i =>
  (h i).imp fun _ hr => hr.mono h' hQ

variable [Fintype ι]

theorem Live.restrict {s} (h : Live p seat S t D)
    (hs : s ∈ T.I) (ha : S.a ≤ T.a) (hst : s ≤ t)
    (he : EqOn S.H T.H (Icc T.a s)) : Live p seat T s D := by
  have hI := Icc_subset_Icc ha hst
  have he' : EqOn (S.drift D.e) (T.drift D.e) (Icc T.a s) := by
    intro u hu
    simp only [MotionSchedule.drift, Pi.add_apply, he hu]
  exact
    { time := hs
      env := h.env.mono hI
      layout := h.layout
      fields := fun i => (h.fields i).restrict ha hst
      sumTest := h.sumTest.restrict ha hst
      eqn := fun u hu => (h.eqn u (hI hu)).trans
        (induced_congr _ he' (eqOn_refl ..) hu)
      total := fun u hu => h.total u (hI hu)
      reg := h.reg.mono hI
      sol := fun u hu => h.sol u (hI hu) }

theorem Live.cut (h : Live p seat S t D) {s} (hs : s ∈ Icc S.a t) :
    Live p seat S s D :=
  h.restrict ⟨hs.1, hs.2.trans h.time.2⟩ le_rfl hs.2 (eqOn_refl ..)

theorem Live.enlarge (h : Live p seat S t D) (hseat : seat ≤ seat') :
    Live p seat' S t D :=
  { h with layout := { h.layout with region := fun i => hseat _ (h.layout.region i) } }

end Cert

variable {B : Block}

private theorem ReliableOn.mono [StrokeCash p] (h : ReliableOn p seat R Q B)
    (hseat : seat' ≤ seat) (hR : R ≤ R') (hQ : Q ≤ Q') :
    ReliableOn p seat' R' Q' B where
  toSteady := h.toSteady
  one_le := h.one_le.trans hQ
  stable hr hM := (h.stable hr hM).mono (mul_le_mul_of_nonneg_right hQ hM.nonneg)
  tails hz hr hl := (h.tails (hseat _ hz) hr (hl.mono h.one_le hQ)).mono
    (add_le_add_right hQ _)
  covers hl hs :=
    have c := h.covers (hl.enlarge hseat) (hs.mono h.one_le hQ)
    { c with
      guard := fun i x hx => c.guard i x (hR.trans_lt hx)
      finish := fun he =>
        ⟨(c.finish he).reach, fun hX hab hY hu hM =>
          ((c.finish he).gain hX hab hY hu hM).mono
            (by pay [hX.one, hY.one, h.one_le, hQ, hM.nonneg])⟩ }

/-! ## Joining scores -/

variable {t : ℕ → ℝ} {P : ℕ → Block} {n : ℕ}

theorem slot_eq {i : ℕ} (hl : (P i).score.a = t i) (hr : (P i).score.b = t (i + 1)) :
    slot t P i = P i := by
  rw [slot, ← hl, ← hr]

/-- Payments compose too. -/
theorem performs_fold {cost : ControlBudget} (good : cost.Good)
    (hl : ∀ i < n, (P i).score.a = t i) (hr : ∀ i < n, (P i).score.b = t (i + 1))
    (hp : ∀ i < n, (P i).score.Performs cost) :
    (fold p t P n).score.Performs cost := by
  have part i (hi : i < n) : (slot t P i).score.Performs cost :=
    (slot_eq (hl i hi) (hr i hi)).symm ▸ hp i hi
  clear hl hr hp
  induction n with
  | zero => exact MotionSchedule.performs_zero good le_rfl fun _ _ => rfl
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    exact (ih fun i hi => part i (hi.trans hn)).seq (part n hn) rfl

namespace Steady

private theorem base : Steady p (fold p t P 0).score where
  le := le_refl _
  H := CxRPer.zero
  div _ _ := coordDivergence_op.zero
  speed _ _ _ _ := JetBoundAt.zero.weaken (sq_nonneg _)
  rest := ⟨rfl, rfl⟩

theorem left (h : Steady p S) (g : Steady p T) (he : S.b = T.a) :
    EqOn (S.seq T).H S.H S.I := by
  intro t ht
  simp only [MotionSchedule.seq]
  rcases ht.2.lt_or_eq with htb | rfl
  · exact ite_eq_left htb
  · rw [ite_eq_right (lt_irrefl _), h.rest.2, he, g.rest.1]

theorem right (he : S.b = T.a) : EqOn (S.seq T).H T.H T.I :=
  fun _ ht => ite_eq_right (not_lt_of_ge (he.trans_le ht.1))

theorem seq (h : Steady p S) (g : Steady p T) (he : S.b = T.a) :
    Steady p (S.seq T) where
  le := (h.le.trans_eq he).trans g.le
  H := splice_reg he h.H g.H
  div := splice_all he (fun _ f => coordDivergence f = 0) h.div g.div
  speed := splice_all he (fun _ f => JetBoundOn 1 1 1 f univ (p.V ^ 2)) h.speed g.speed
  rest := ⟨(h.left g he (left_mem_Icc.mpr h.le)).trans h.rest.1,
    (right he (right_mem_Icc.mpr g.le)).trans g.rest.2⟩

end Steady

end

variable {t : ℕ → ℝ} {P : ℕ → Block} {n : ℕ}

/-! ## The assembly lemma -/

/-- Hypotheses for assembly, using scheduled endpoints throughout.
`Assembly.reliable` gives reliability of the fold;
`Assembly.openPart` lets us look inside. -/
public structure Assembly (p : Cell) (seat : R3 → Prop) (R Q : ℝ) (t : ℕ → ℝ) (P : ℕ → Block)
    (n : ℕ) : Prop where
  pos : 0 < n
  parts {i} : i < n → ReliableOn p seat R Q (slot t P i)
  stable : Stable p.L Q P n

theorem assemble (hn : 0 < n)
    (h : ∀ i < n, ReliableOn p seat R Q (P i))
    (hl : ∀ i < n, (P i).score.a = t i) (hr : ∀ i < n, (P i).score.b = t (i + 1))
    (hs : Stable p.L Q P n) :
    Assembly p seat R Q t P n :=
  ⟨hn, fun hi => (slot_eq (hl _ hi) (hr _ hi)).symm ▸ h _ hi, hs⟩

/-- For very short blocks one can afford to multiply all costs. -/
public theorem assemble_crude [StrokeCash p] (hn : 0 < n)
    (h : ∀ i < n, ReliableOn p seat R Q (P i))
    (hl : ∀ i < n, (P i).score.a = t i) (hr : ∀ i < n, (P i).score.b = t (i + 1)) :
    Assembly p seat R (Q ^ n) t P n := by
  have hq := (h 0 hn).one_le
  refine assemble hn (fun i hi => (h i hi).mono le_rfl le_rfl (le_self_pow₀ hq hn.ne')) hl hr ?_
  rintro i j hij hj f - hr M hM
  suffices SupLe (f j) (Q ^ j * M) from this.mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hj) hM.nonneg)
  induction j, hij using Nat.le_induction with
  | base => exact hM.mono (le_mul_of_one_le_left hM.nonneg (one_le_pow₀ hq))
  | succ j hij ih =>
    have hj' : j < n := hj
    rw [pow_succ', mul_assoc]
    exact (h j hj').stable (hr j ⟨hij, Nat.lt_succ_self _⟩)
      (ih hj'.le (fun k hk => hr k ⟨hk.1, Nat.lt_succ_of_lt hk.2⟩))

namespace Assembly

variable {i j : ℕ}
variable (h : Assembly p seat R Q t P n)

include h

theorem mono (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (h.parts hj).le

theorem first (hi : i ≤ n) : t 0 ≤ t i := h.mono (Nat.zero_le _) hi

theorem last (hi : i ≤ n) : t i ≤ t n := h.mono hi le_rfl

theorem score {m} (hm : m ≤ n) :
    Steady p (fold p t P m).score ∧
      ∀ i < m, EqOn (fold p t P m).score.H (P i).score.H (Icc (t i) (t (i + 1))) := by
  induction m with
  | zero => exact ⟨.base, by simp⟩
  | succ m ih =>
    have hm' := Nat.le_of_succ_le hm
    obtain ⟨s, eq⟩ := ih hm'
    have s' := (h.parts hm).toSteady
    refine ⟨s.seq s' rfl, fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with lt | rfl
    · exact ((s.left s' rfl).mono (Icc_subset_Icc (h.first (lt.le.trans hm'))
        (h.mono lt hm'))).trans (eq i lt)
    · exact Steady.right (S := (fold p t P i).score) (T := (slot t P i).score) rfl

/-- Use the first piece ending no earlier than the given time.
If looking inside the block at positive elapsed time, we can thus have
positive elapsed time in the piece as well. -/
theorem locate {s} (hs : s ∈ Icc (t 0) (t n)) :
    ∃ i < n, s ∈ Icc (t i) (t (i + 1)) ∧ (t 0 < s → t i < s) ∧
      ∀ j, s ≤ t (j + 1) → i ≤ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have end_ : ∃ j, s ≤ t (j + 1) := ⟨k, hs.2⟩
  have first (j) : s ≤ t (j + 1) → Nat.find end_ ≤ j := Nat.find_min' end_
  have right := Nat.find_spec end_
  generalize Nat.find end_ = i at first right
  refine ⟨i, Nat.lt_succ_of_le (first k hs.2), ?_⟩
  cases i with
  | zero => exact ⟨⟨hs.1, right⟩, id, first⟩
  | succ i =>
    have lt : t (i + 1) < s := lt_of_not_ge fun he => lt_irrefl i (first i he)
    exact ⟨⟨lt.le, right⟩, fun _ => lt, first⟩

/-! ### Reserves through full chains -/

theorem one : 1 ≤ Q := (h.parts h.pos).one_le

theorem cost : Q ≤ (n + 1 : ℝ) * Q ^ 3 := by pay [h.one]

variable {path : ℕ → VF}

theorem prefix_gain (hi : i ≤ n) (hw : ∀ k ≤ i, WellField p.L (path k))
    (hr : ∀ k < i, (P k).Reach (path k) (path (k + 1))) {M} :
    SupLe (path 0) M → SupLe (path i) (Q * M) :=
  h.stable 0 i (Nat.zero_le _) hi path (fun k hk => hw k hk.2) (fun k hk => hr k hk.2) M

/-- A launch for the whole is enough for a launch (at single-part
cost) at every junction reached along the way. -/
theorem launch [StrokeCash p] (hz : seat z) (hl : Launch p z (path 0) r ((n + 1 : ℝ) * Q ^ 3))
    (hi : i ≤ n) (hw : ∀ k ≤ i, WellField p.L (path k))
    (hr : ∀ k < i, (P k).Reach (path k) (path (k + 1))) :
    Launch p z (path i) (r + i * Q) Q := by
  induction i with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_zero] using hl.mono h.one h.cost
  | succ i ih =>
    have before := ih (Nat.le_of_succ_le hi) (fun k hk => hw k (Nat.le_succ_of_le hk))
      (fun k hk => hr k (Nat.lt_succ_of_lt hk))
    refine ⟨by pay [hl.nonneg, h.one], ?_, ?_, ?_⟩
    · rw [add_assoc, ← add_one_mul]
      refine le_trans (add_le_add_right ?_ _) hl.margin
      have le : (i.succ : ℝ) ≤ n := by exact_mod_cast hi
      exact mul_le_mul (add_le_add_left le _) (by pay [h.one]) (by pay [h.one]) (by pay)
    · exact (h.prefix_gain hi hw hr hl.bound).mono (by pay [h.one])
    · rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      exact (h.parts hi).tails hz (hr i (Nat.lt_succ_self i)) before

/-! ### Activating in sequence -/

variable [Fintype ι] {D : Bundle ι} {s τ : ℝ}

theorem live (hl : Live p seat (fold p t P n).score s D)
    (hi : i < n) (hτ : τ ∈ Icc (t i) (t (i + 1))) (ht : τ ≤ s) :
    Live p seat (slot t P i).score τ D :=
  hl.restrict hτ (h.first hi.le) ht
    (((h.score le_rfl).2 i hi).mono (Icc_subset_Icc_right hτ.2))

/-- Restart at any junction reached by the live evolution. -/
theorem restart [StrokeCash p] (hl : Live p seat (fold p t P n).score s D)
    (hs : Starts p (t 0) ((n + 1 : ℝ) * Q ^ 3) D)
    (hi : i ≤ n) (ht : t i ≤ s) : Starts p (t i) Q D := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro k
    obtain ⟨_, hk⟩ := hs k
    refine ⟨_, h.launch (path := D.w k ∘ t) (hl.layout.region k) hk hi
      (fun j hj => (hl.fields k).slice ⟨h.first (hj.trans hi), (h.mono hj hi).trans ht⟩) ?_⟩
    -- Each earlier part could start, so gave its Reach guarantee.
    intro j hj
    have hj' : j < n := hj.trans_le hi
    have l := h.live hl hj' ⟨(h.parts hj').le, le_rfl⟩ ((h.mono hj hi).trans ht)
    have b := ih j hj hj'.le ((h.mono hj.le hi).trans ht)
    exact (((h.parts hj').covers l b).finish rfl).reach (l.fields k)

/-- Inside any part when the whole ran. -/
public theorem openPart [StrokeCash p] (hl : Live p seat (fold p t P n).score (t n) D)
    (hs : Starts p (t 0) ((n + 1 : ℝ) * Q ^ 3) D)
    (hi : i < n) :
    Live p seat (slot t P i).score (t (i + 1)) D ∧ Starts p (t i) Q D :=
  ⟨h.live hl hi ⟨(h.parts hi).le, le_rfl⟩ (h.last hi),
    h.restart hl hs hi.le (h.last hi.le)⟩

/-! ### Full-block guarantees -/

section
omit [Fintype ι]

variable (done : ∀ {i}, i < n → Finish p Q (slot t P i) D) {u : ℝ → VF}
include done

theorem middle (hij : i ≤ j) (hj : j ≤ n)
    (hu : Advects p.L D.e.ν D.v u (Icc (t i) (t j))) {M} :
    SupLe (u (t i)) M → SupLe (u (t j)) (Q * M) :=
  h.stable i j hij hj (u ∘ t)
    (fun _ hk => hu.slice ⟨h.mono hk.1 (hk.2.trans hj), h.mono hk.2 hj⟩)
    (fun _ hk => (done (hk.2.trans_le hj)).reach
      (hu.restrict (h.mono hk.1 (hk.2.le.trans hj)) (h.mono hk.2 hj)))
    M

theorem finish : Finish p ((n + 1 : ℝ) * Q ^ 3) (fold p t P n) D where
  reach {u} hu :=
    ⟨u ∘ t, rfl, rfl,
      fun _ hi => hu.slice ⟨h.first hi, h.last hi⟩,
      fun _ hi => (done hi).reach (hu.restrict (h.first hi.le) (h.last hi))⟩
  gain {a b X Y u M} hx hab hy hu hM := by
    obtain ⟨i, hi, ha, -, hi'⟩ := h.locate ⟨hx.le, hab.trans hy.le⟩
    obtain ⟨j, hj, hb, -⟩ := h.locate ⟨hx.le.trans hab, hy.le⟩
    have hx' : Edge p (t i) a X :=
      ⟨ha.1, hx.one, fun lt => hx.high ((h.first hi.le).trans_lt lt)⟩
    have hy' : Edge p b (t (j + 1)) Y :=
      ⟨hb.2, hy.one, fun lt => hy.high (lt.trans_le (h.last hj))⟩
    rcases (hi' j (hab.trans hb.2)).eq_or_lt with rfl | hij
    · -- Whole test fits in one piece.
      exact ((done hi).gain hx' hab hy' hu hM).mono (by pay [hx.one, hy.one, hM.nonneg, h.one])
    -- Two end pieces and a stable middle. Only the outermost edges cost.
    have le := h.mono hij hj.le
    have free {t} : Edge p t t 1 := ⟨le_rfl, le_rfl, fun lt => (lt_irrefl _ lt).elim⟩
    have front := (done hi).gain hx' ha.2 free (hu.restrict le_rfl (le.trans hb.1)) hM
    have mid := h.middle done hij hj.le (hu.restrict ha.2 hb.1) front
    have back := (done hj).gain free hb.1 hy' (hu.restrict (ha.2.trans le) le_rfl) mid
    exact back.mono (by pay [hx.one, hy.one, hM.nonneg, h.one])

end

/-- Assembly at cost `(n+1) Q³`. -/
public theorem reliable [StrokeCash p] :
    ReliableOn p seat R ((n + 1 : ℝ) * Q ^ 3) (fold p t P n) where
  toSteady := (h.score le_rfl).1
  one_le := h.one.trans h.cost
  stable he hM := by
    obtain ⟨_, rfl, rfl, hw, hr⟩ := he
    exact (h.prefix_gain le_rfl hw hr hM).mono (mul_le_mul_of_nonneg_right h.cost hM.nonneg)
  tails hz he hl := by
    obtain ⟨_, rfl, rfl, hw, hr⟩ := he
    exact (h.launch hz hl le_rfl hw hr).tight.mono
      (add_le_add_right (by pay [h.one]) _)
  covers hl hs := by
    obtain ⟨i, hi, ht, lt, -⟩ := h.locate hl.time
    have c := (h.parts hi).covers (h.live hl hi ht le_rfl) (h.restart hl hs hi.le ht.1)
    refine ⟨c.bound, fun ha => c.thru (lt ha), c.guard, ?_⟩
    rintro rfl
    apply h.finish
    intro j hj
    obtain ⟨l, b⟩ := h.openPart hl hs hj
    exact ((h.parts hj).covers l b).finish rfl

end Assembly
end Block
end Composition

@[expose] public noncomputable section
namespace Block
open Cert

/-! ## Tails from compact support -/

namespace Cert

/-- Smaller than the final tail cost, with room to cover stretching
by the frame. -/
def fee (p : Cell) := Real.exp (-(p.E ^ (0.00002 : ℝ)))

end Cert

section
variable {p : Cell} [cash : StrokeCash p]

omit cash in
theorem tailFee_eq : p.tailFee = Real.exp (-fuel p) := rfl

-- The different exponentials are spaced widely. Use `tailFee` itself
-- to cover the polynomial factors in comparing the rest.
@[scoped trop_rule]
theorem pay_fee :
    Trop.Trigger (fee p) (0 < fee p ∧ p.V * fee p ≤ p.tailFee) := by
  have h : 2 * fuel p ≤ p.E ^ (0.00002 : ℝ) := by pay []
  unfold fee
  refine ⟨Real.exp_pos _, ?_⟩
  pay [lin% h, tailFee_eq (p := p)]

theorem penalty_fee {r} (hr : 0 ≤ r) (h : r ≤ fuel p) :
    8 * penalty p r ≤ fee p := by
  have g : fuel p + fuel p * r + p.E ^ (0.00002 : ℝ) ≤ p.E ^ (0.00003 : ℝ) := by
    pay [hr, h]
  unfold penalty fee
  pay [lin% g, tailFee_eq (p := p)]

variable {seat : R3 → Prop} {R Q : ℝ} {B : Block}

/-- Compactly supported inputs have the initial reserve. -/
theorem launch_supported (hq : 1 ≤ Q) (hQ : Q ≤ p.allowance) {z f}
    (hs : p.Supported z f) (hb : SupLe f p.allowance) :
    Launch p z f 0 Q :=
  ⟨le_rfl, by pay [hq, hQ], hb.mono (by pay [hq, hQ]), fun x hx => by
    rw [hs x ((show p.startRad < radius p 0 by pay []).trans_le hx), norm_zero]
    exact (penalty_pos ..).le⟩

theorem ReliableOn.tail (h : ReliableOn p seat R Q B) (hQ : Q ≤ p.allowance)
    {z f g} (hz : seat z) (hfg : B.Reach f g) (hs : p.Supported z f)
    (hb : SupLe f p.allowance) (x) (hx : p.tailRad ≤ perDist p.L z x) :
    ‖g x‖ ≤ p.tailFee := by
  have ht := h.tails hz hfg (launch_supported h.one_le hQ hs hb)
  rw [zero_add] at ht
  have hq : 0 ≤ Q := zero_le_one.trans h.one_le
  exact (ht x ((show radius p Q ≤ p.tailRad by pay [hq, hQ]).trans hx)).trans
    (by pay [penalty_fee hq (show Q ≤ fuel p by pay [hq, hQ]), penalty_pos p Q])

/-! ## Chamber continuation and smoothing -/

variable {S : MotionSchedule} {e : Env} {t : ℝ}

theorem Steady.through [ViscousTheory] [KernelTheory] {F}
    (h : Steady p S) (he : e.Allowed p S.I) (hf : WellField p.L F)
    (bound : ∀ t, RunPrefix p.toRoom S e F t → SupLe (run p.toRoom S e F t) (p.V ^ 8)) :
    RunPrefix p.toRoom S e F S.b :=
  have hv := (near_of_ζ he.ν he.viscosity (by pay []) (by pay [])).visc
  have course : Transport.Course p.L e.ν (S.drift e) S.a S.b :=
    ⟨cash.L_pos, h.le, hv, S.drift_regular cash.L_pos h.H he.toRegular⟩
  have pre {t} (ht : t ∈ S.I)
      (hz : Transport.Ride p.L e.ν (wind p.toRoom S e F) S.a t F (run p.toRoom S e F)) :
      RunPrefix p.toRoom S e F t :=
    have sub : Icc S.a t ⊆ S.I := Icc_subset_Icc_right ht.2
    ⟨hz.toAdvects, course.pos, ht, h.H.mono sub, fun s hs => h.div s (sub hs),
      he.toRegular.mono sub, hv⟩
  pre course.right (course.chamber_ride hf _ fun t ht hr => bound t (pre ht hr))

private theorem drift_bc (h : Steady p S) (he : e.Allowed p (Icc S.a t))
    (ht : t ≤ S.b) {s τ : ℝ} (hs : s ∈ Icc S.a t)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (half : τ / 2 ≤ s - S.a) :
    bcNorm 1 (S.drift e s) ≤ p.V ^ 9 * τ ^ (-0.125 : ℝ) := by
  have ha : S.a < s := sub_pos.mp ((half_pos hτ).trans_le half)
  have ht' := left_mem_Icc.mpr (hs.1.trans hs.2)
  have hr := Icc_subset_Icc_right ht hs
  refine JetBoundOn.sup_le (fun x hx => ?_) univ_nonempty
  have j : JetBoundAt 1 1 1 (e.w s) x (p.V * τ ^ (-0.125 : ℝ)) := by
    have g := he.grad ht' hs ha x
    unfold linger at g
    refine ⟨(he.reg.slice s hs).smooth.contDiffAt.of_le (by decide), ?_⟩
    rw [jetNorm_one]
    pay [hτ, hτ', half, g, he.speed s hs x]
  have i := (h.speed s hr x hx).map_of_le_one (ofRealVec ℂ) norm_ofRealVec_le_one
  exact (i.add j).weaken (by pay [hτ, hτ'])

/-- Crude smoothing estimate, used for the exit guarantee as well
as in internal bootstraps. On the right, `M` is any uniform sup
bound on the test vorticity (which can be the active one). -/
def Smoothing (p : Cell) : Prop :=
  ∀ {S : MotionSchedule} {e : Env} {v J u : ℝ → VF} {t},
    Steady p S → t ∈ Ioc S.a S.b → t - S.a ≤ 1 → e.Allowed p (Icc S.a t) →
    Advects p.L e.ν v J (Icc S.a t) →
    (∀ s ∈ Icc S.a t, v s = induced p.L (S.drift e) J s) →
    (∀ s ∈ Icc S.a t, SupLe (J s) (p.V ^ 8)) →
    Advects p.L e.ν v u (Icc S.a t) → ∀ {M}, (∀ s ∈ Icc S.a t, SupLe (u s) M) →
      JetBoundOn 1 1 1 (u t) univ (p.V ^ (100 : ℝ) * M / (t - S.a))

theorem eventually_smoothing [SmoothCore] [Scale] {p : RepresentativeSequence Cell}
    (hp : StrokeScale p) : Ev i, Smoothing (p i) := by
  obtain ⟨C, hC, grad⟩ := vorts_gradient (𝕜 := ℂ)
  filter_upwards [hp.cash, hp.large.huge C zero_lt_one] with i cash hC'
  intro S e v J u t h ht hl he hJ hv hb hu M hM
  -- Start halfway through, to absorb the ambient transient cost.
  let m := S.a + (t - S.a) / 2
  have h0 := sub_pos.mpr ht.1
  have hm : S.a ≤ m := le_add_of_nonneg_right (half_pos h0).le
  have gap : t - m = (t - S.a) / 2 := by unfold m; ring
  have hmt := sub_pos.mp (gap.symm ▸ half_pos h0)
  have sub : Icc m t ⊆ Icc S.a t := Icc_subset_Icc_left hm
  have hn := (he.near (by pay []) (by pay [])).mono sub
  have hd := S.drift_regular cash.L_pos
    (h.H.mono (Icc_subset_Icc_right ht.2)) he.toRegular
  have ve : EqOn (induced (p i).L (S.drift e) J) v (Icc m t) :=
    fun _ hs => (hv _ (sub hs)).symm
  have test := (hu.mono sub).congr (eqOn_refl ..) ve (eqOn_refl ..)
  have active := (hJ.mono sub).congr (eqOn_refl ..) ve (eqOn_refl ..)
  let K := (p i).V ^ 9 * (t - S.a) ^ (-0.125 : ℝ)
  have hK : (p i).V ^ 8 ≤ K := by unfold K; pay [h0, hl]
  have ha := (hM t ⟨ht.1.le, le_rfl⟩).nonneg
  have boot := (grad (K := K) (by pay [hK]) ha cash.L_pos (by pay [hK]) hmt.le hn
    (by pay [hK]) ((hd.mono sub).of_le (by decide)) active.reg₂ test.reg₂
    active.pde test.pde
    (fun _ hs => drift_bc h he ht.2 (sub (Ioo_subset_Icc_self hs)) h0 hl
      (le_sub_iff_add_le'.mpr hs.1.le))
    (fun _ hs => (hb _ (sub hs)).mono hK) (fun _ hs => hM _ (sub hs))).1 t
      ⟨hmt, le_rfl⟩
  rw [gap] at boot
  have slice := (hu.reg.slice _ ⟨ht.1.le, le_rfl⟩).of_le (nat_le_infty 1)
  exact (slice.jetOn cash.L_pos).weaken (boot.trans (by unfold K; pay [ha, hC, hC', h0, hl]))

variable {ι : Type} [Fintype ι] {w : Wire ι} {z : ι → R3}

variable [KernelTheory] [ViscousTheory]

/-- Exit guarantees, common with activation of dark material. -/
theorem exit (smooth : Smoothing p)
    (hs : Steady p S) (hd : S.b - S.a ∈ Icc (p.V ^ (-5 : ℝ)) 1)
    (he : e.Allowed p S.I)
    (hw : ∀ i, WellField p.L (w.f i)) (hi : ∀ i, SupLe (w.f i) (p.V ^ (10 : ℝ)))
    (h : RunPrefix p.toRoom S e w.total S.b)
    (hb : ∀ s ∈ S.I, SupLe (run p.toRoom S e w.total s) (p.V ^ 8))
    (hg : Gain p.L e.ν (wind p.toRoom S e w.total) S.a S.b (p.V ^ (100 : ℝ))) :
    ArrayRun p.toRoom S e w (p.V ^ (1000 : ℝ)) ∧
      Gain p.L e.ν (wind p.toRoom S e w.total) S.a S.b (p.V ^ (1000 : ℝ)) := by
  refine ⟨⟨h, fun s h' => (hb s h').mono (by pay []),
    fun i => (h.test (hw i)).slice h.time, fun i => ?_⟩, hg.mono (by pay [])⟩
  have ht : S.b ∈ Ioc S.a S.b := ⟨sub_pos.mp (lt_of_lt_of_le (by pay []) hd.1), le_rfl⟩
  have test := h.test (hw i)
  exact (smooth hs ht hd.2 he h.toAdvects (fun _ _ => rfl) hb test.toAdvects
    (fun _ => hg.bound_at test.toAdvects (test.start ▸ hi i))).weaken (by pay [hd.1])

/-! ## Activation -/

omit [KernelTheory] [ViscousTheory] in
theorem starts_actual (hq : 1 ≤ Q) (hQ : Q ≤ p.allowance) (hw : p.ReadyOn seat z w) :
    Starts p S.a Q (actual p S e z w) :=
  fun i => ⟨0, by
    simp only [actual, tested_start]
    exact launch_supported hq hQ (hw.supp i) (hw.bound i)⟩

omit cash in
theorem live_actual (he : e.Allowed p S.I) (hw : p.ReadyOn seat z w)
    (h : RunPrefix p.toRoom S e w.total t) :
    Live p seat S t (actual p S e z w) where
  time := h.time
  env := he.mono (Icc_subset_Icc_right h.time.2)
  layout := hw.toLayoutOK
  fields i := (h.test (hw.well i)).toAdvects
  sumTest := h.toAdvects
  eqn _ _ := rfl
  total _ := h.total hw.well
  reg := h.course.reg
  sol := h.div_wind

/-- Activate an uncut block. -/
theorem ReliableOn.activate (smooth : Smoothing p)
    (h : ReliableOn p seat R Q B) (hQ : Q ≤ p.allowance)
    (hd : B.score.b - B.score.a ∈ Icc (p.V ^ (-5 : ℝ)) 1)
    (he : e.Allowed p B.score.I) (hw : p.ReadyOn seat z w) :
    Success p R B e w := by
  let D := actual p B.score e z w
  have start : Starts p B.score.a Q D := starts_actual h.one_le hQ hw
  have run := h.through he (WellField.total hw.well)
    (fun _ hr => (h.covers (live_actual he hw hr) start).bound)
  have covers (t) (ht : t ∈ B.score.I) : Covered p R Q B t D :=
    h.covers ((live_actual he hw run).cut ht) start
  have finish := (covers _ run.time).finish rfl
  obtain ⟨session, gain⟩ := exit smooth h.toSteady hd he hw.well
    (fun i => (hw.bound i).mono (by pay [])) run (fun t ht => (covers t ht).bound)
    ⟨by pay [], fun ha hab hb hu hM =>
      have edge {a b} (hle : a ≤ b) : Edge p a b p.V := ⟨hle, by pay [], fun _ => le_rfl⟩
      (finish.gain (edge ha) hab (edge hb) hu hM).mono
        (by pay [hM.nonneg, h.one_le, hQ])⟩
  refine ⟨session, ?_, gain, fun i t ht => (covers t ht).guard i, ?_⟩
  · -- The internal emission estimate only has to handle positive elapsed time.
    intro small
    have lt := sub_pos.mp (lt_of_lt_of_le (by pay []) hd.1)
    have cl : closure (Ioc B.score.a B.score.b) = B.score.I := closure_Ioc lt.ne
    rw [← cl]
    exact Through.on_closure cash.L_pos (by rw [cl]; exact run.reg)
      fun t ht => (covers t (Ioc_subset_Icc_self ht)).thru ht.1 small
  · intro f hf
    have hr := finish.reach (run.test hf).toAdvects
    rwa [probe_start] at hr

theorem law (smooth : Smoothing p) : Law p where
  mono h hA := h.mono (fun _ hz => hz.mono hA)
  fold hn hr hl hr' hs := (assemble hn hr hl hr' hs).reliable
  tail h := h.tail
  activate h hQ hd _ _ _ he hw := h.activate smooth hQ hd he hw

end

theorem theory [KernelTheory] [ViscousTheory] : Theory where
  eventual p h := by
    filter_upwards [h.cash, eventually_smoothing h] with i _ smooth using law smooth

end Block

/-! ## A common induction tool for a priori bounds -/

open scoped Topology

/-- Bounds with a spatially varying allowance. For the stroke bootstrap we
use this both near and far from each packet's center. -/
theorem bootstrap {L a b ε : ℝ} {ι : Type} [Finite ι]
    {u : ι → ℝ → VF} {m : ι → R3 → ℝ}
    (hL : 0 < L)
    (hu : ∀ i, CxPer ∞ L (u i) (Icc a b)) (hε : 0 < ε) (hm : ∀ i x, ε ≤ m i x)
    (hi : ∀ i x, ‖u i a x‖ ≤ m i x)
    (step : ∀ t ∈ Icc a b,
      (∀ s ∈ Icc a t, ∀ i x, ‖u i s x‖ ≤ m i x) →
        ∀ i x, ‖u i t x‖ ≤ m i x / 2) :
    ∀ t ∈ Icc a b, ∀ i x, ‖u i t x‖ ≤ m i x := by
  let S := {t | ∀ i x, ‖u i t x‖ ≤ m i x}
  have hs : IsClosed (S ∩ Icc a b) := by
    refine isClosed_of_closure_subset (fun t ht => ?_)
    have hint : closure (S ∩ Icc a b) ⊆ Icc a b := closure_minimal inter_subset_right isClosed_Icc
    refine ⟨fun i x => ?_, hint ht⟩
    have c : ContinuousOn (fun s => ‖u i s x‖) (closure (S ∩ Icc a b)) :=
      ((hu i).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ h => ⟨hint h, trivial⟩)).norm
    exact ContinuousWithinAt.closure_le ht ((c t ht).mono subset_closure)
      continuousWithinAt_const fun _ hs => hs.1 i x
  suffices Icc a b ⊆ S by exact fun _ ht => this ht
  apply hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hi
  intro t ht hsub
  have ht' := Ico_subset_Icc_self ht
  have hright : Icc a b ∈ 𝓝[>] t :=
    mem_of_superset (Ioc_mem_nhdsGT ht.2) (fun _ h => ⟨ht.1.trans h.1.le, h.2⟩)
  change ∀ᶠ s in 𝓝[>] t, ∀ i x, ‖u i s x‖ ≤ m i x
  refine eventually_all.mpr fun i => ?_
  obtain ⟨d, hd, hb⟩ := sup_change hL (hu i) ht'
  replace hd := hd.mono_left (nhdsWithin_le_iff.mpr hright)
  filter_upwards [hright, hd.eventually (gt_mem_nhds (half_pos hε))] with s hs hds x
  exact calc
    _ ≤ ‖u i s x - u i t x‖ + ‖u i t x‖ := norm_le_norm_sub_add ..
    _ ≤ m i x / 2 + m i x / 2 := add_le_add
      (((hb s hs).symm x).trans (hds.le.trans (by gcongr; exact hm i x)))
      (step t ht' (fun _ h => hsub h) i x)
    _ = _ := add_halves _

end
end VorticityPreparation.LocalizedVorticity

end OAI.MathematicalPhysics.NavierStokes
