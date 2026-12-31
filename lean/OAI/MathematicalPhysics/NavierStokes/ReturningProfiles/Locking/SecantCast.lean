module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantSensitivity
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantStretch

/-!
# Passing a comparison to stability

Construct a third row by stretching. For a sender / receiver pair,
only the **actual** packet deliveries need to match: a low test on
the sender earns high incoming cargo on the receiver by the matches
and straightness, not by any regularity induction along a chain.

For whole chains this earns physical secants at any birth except the
first one. Also stretch with L = 1: that chain has near-matches,
within the stability tolerance. So we can use the one-chain result
(itself using calibration and Taylor, in absolute errors only).

As in `Stretch`, `y` is the base, `x` the short tip; for linked-row
chains we order hypotheses like that too (so `hy`, `hx` in that order).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.Calendar StableCascade.Mesh ReturningProfiles
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS FastPort

namespace Ruler

variable [Scale] [p : Params]
variable (r : Ruler) {i : ℕ}

/-! ## Prices and tolerance -/

theorem radius_nonneg : 0 ≤ Mesh.outer i := (scalePower_pos ..).le

/-- Second-row price after packet transport. -/
abbrev full (i : ℕ) := (r.early i).scale (high 946 i) (scalePower_pos ..)

abbrev tolerance (i : ℕ) := scalePower (-3 * ControllerOperation.radiusLog / 2) i

section
variable [Separated p]

theorem relax [Tropical.Funded i] : (r.early i).Relax 1 (r.full i) 1 :=
  .into (by bank []) (by bank [])

theorem tiny [Tropical.Funded i] : (r.full i).Relax 1 r.price (high 951.2 i)⁻¹ := by
  refine (Sec.Relax.out (N := high 947 i) (by bank []) (by bank [])).trans ?_
  exact .out (by unfold Mesh.outer; bank []) (by unfold Mesh.outer; bank [])

theorem short [Tropical.Funded i] : (r.full i).Fine i r.σ r.L := by
  obtain ⟨_, c, d⟩ := (r.tiny (i := i)).trans (.mono (show _ ≤ 1 by bank []))
  simp only [mul_one] at c d
  refine ⟨⟨r.pos, r.pair, r.cap, rfl, c .fst, c .snd, d⟩, ?_⟩
  rw [div_eq_mul_inv, ← mul_one ((r.full i).cost .fst)]
  exact r.tiny.cost .fst

theorem small_of [Tropical.Funded i] {P : Sec} (h : P.Relax 1 (r.full i) 1) :
    P.Small (high 951 i)⁻¹ := by
  have take := (h.trans r.tiny).trans (.mono (show _ ≤ (high 951 i)⁻¹ by bank []))
  have nn := inv_nonneg.mpr (scalePower_pos (Expo.visc * p.B 951) i).le
  exact
    { cost := fun l => (mul_one _).symm.trans_le ((take.cost l).trans
        (mul_le_of_le_one_left nn (r.small.cost _)))
      d := (mul_one _).symm.trans_le (take.d.trans (mul_le_of_le_one_left nn r.small.d)) }

theorem slack [Tropical.Funded i] :
    (r.full i).d * high 949.2 i ≤ (r.σ / r.L) * tolerance i := by
  unfold full early price Sec.scale tolerance Mesh.outer
  dsimp only
  bank [r.L_pos, r.pos, r.cap]

end

section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- This is how near-ties will be generated from actual ties. -/
theorem near [Separated p] [Tropical.Funded i] {f : Fork → E}
    (bill : (r.full i).Bill (high 949.2 i) f)
    {y x} (sy : y = f .base) (sx : x = f (.tip .fst)) :
    ‖r.far y x - f (.tip .snd)‖ ≤ tolerance i := by
  apply (mul_le_mul_iff_right₀ (div_pos r.pos r.L_pos)).mp
  have eq : (r.σ / r.L) • (r.far y x - f (.tip .snd)) = bend (r.full i).t f := by
    rw [far, sy, sx, add_comm (f .base), add_sub_assoc,
      ← neg_sub (f (.tip .snd)), ← sub_eq_add_neg, smul_sub, smul_smul,
      ← inv_div r.σ, mul_inv_cancel₀ (div_pos r.pos r.L_pos).ne', one_smul]
    rfl
  exact (show (r.σ / r.L) * _ = ‖bend _ f‖ by
    rw [← eq, norm_smul, Real.norm_of_nonneg (div_pos r.pos r.L_pos).le]).trans_le
      (bill.defect.trans r.slack)

theorem tighten {y x : E}
    (one : r.L = 1)
    (small : ‖y‖ ≤ Mesh.outer i / 100)
    (also : ‖r.far y x‖ ≤ Mesh.outer i / 100) :
    ‖x - y‖ ≤ r.σ / 2 * (Mesh.outer i / 4) := by
  rw [div_mul_eq_mul_div, mul_div_assoc, ← inv_mul_le_iff₀ r.pos]
  have e := norm_sub_le_of_le also small
  rw [far, add_sub_cancel_left, norm_smul, one, one_div,
    Real.norm_of_nonneg (inv_pos.mpr r.pos).le] at e
  exact e.trans (by linarith only [radius_nonneg (i := i)])

end

variable [Width]

/-! ## From a sender to a receiver -/

section
open StableCascade.CapsuleExposure StableCascade.CascadeTransport

/-- Incoming triple straight, agreeing with an outgoing triple on the
actual pair. No higher norms of a near-match are required. -/
theorem receive [Separated p] [Tropical.Funded i]
    {f g : Fork → (Boarding .late .issue).raw i}
    (st : r.Straight f)
    (h₀ : f .base = g .base)
    (h₁ : f (.tip .fst) = g (.tip .fst))
    (sent : (r.early i).Cargo .late .issue (m+2) (m+1) (high 929.6 i) (high 946 i) g) :
    (r.full i).Cargo .late .issue (m+2) (m+1) (high 929.8 i) 1 f := by
  have hs : (r.early i).Relax (high 946 i) (r.full i) 1 := .into (by bank []) (by bank [])
  refine Sec.Cargo.relax ?_ (show high 929.6 i ≤ _ by bank []) hs
  intro j
  refine Straight.jets ?_ le_rfl (scalePower_pos ..).le ?_ ?_ le_rfl
  · unfold Straight
    dsimp only
    rw [st, far, map_add, map_smul, map_sub]
    rfl
  · rw [h₀]
    exact (sent j).base
  · rw [chg, h₀, h₁, ← mul_assoc]
    exact (sent j).diff .fst

end

variable [Calendar] [Almanac]

/-- The long-tip row. -/
def extend (y x : Row i) : Row i :=
  (r.far y.1 x.1, fun a j => r.probe i a j (y.2 a j) (x.2 a j))

theorem extend_same (e : r.L = r.σ) (y x : Row i) : r.extend y x = x :=
  Prod.ext (r.far_same e ..) (funext fun _ => funext fun _ => r.probe_same e ..)

def cast (y x : Row i) : Fork → Row i :=
  Fork.triple y x (r.extend y x)

variable [Markers]

/-- A comparison ready for the plain sensitivity test, also recording
that effective controls were extended exactly. -/
structure Entry (y x : Row i) : Prop where
  test : (r.early i).Test (r.cast y x)
  affine (a) : a ≤ maxAge → ∀ j,
    CtrlAffine i a j (r.σ / r.L) (fun b => (r.cast y x b).2 a j)

section
variable [Separated p] [Tropical.Funded i] {y x : Row i}

theorem enter (hy : Hot y)
    (hn : ∀ b, ‖(r.cast y x b).1‖ ≤ Mesh.outer i)
    (h : RowTest i r.σ x y) :
    r.Entry y x := by
  have eq a j : (fun b => (r.cast y x b).2 a j) =
      Fork.triple (y.2 a j) (x.2 a j) (r.probe i a j (y.2 a j) (x.2 a j)) := by
    funext b; rcases b with _ | (_ | _) <;> rfl
  have st : r.Straight (fun b => (r.cast y x b).1) := rfl
  have c a ha j := r.control (hy a ha j) (h.ctrl a ha j)
  refine ⟨⟨r.small_of r.relax, hn, st.bill zero_le_one h.port ?_, ?_⟩, ?_⟩
  · rw [mul_one]
    exact div_le_self radius_nonneg (by norm_num)
  · intro a ha j; rw [eq]; exact (c a ha j).1
  · intro a ha j; rw [eq]; exact (c a ha j).2

variable [Engine] [Sensitive i]

/-- Run the receiver, using the sender to pay for its high input. -/
theorem landed {Y X : Row i} (send : r.Entry Y X) (recv : r.Entry y x)
    (tie₀ : y.1.b = (Engine.give Y).b) (tie₁ : x.1.b = (Engine.give X).b) :
    (r.full i).Score (r.cast y x) := by
  apply Sensitive.score (recv.test.upsize r.relax (r.small_of (.mono le_rfl)))
  refine r.receive ?_ (congrArg (_ + ·) tie₀) (congrArg (_ + ·) tie₁)
    (Sensitive.sends send.test)
  show (Engine.chair i).b + r.far y.1.b x.1.b =
    r.far ((Engine.chair i).b + y.1.b) ((Engine.chair i).b + x.1.b)
  rw [far, far, add_sub_add_left_eq_sub, add_assoc]

end

/-! ## Diagonal comparison for bootstrapping -/

section
abbrev unit : Ruler := ⟨1, 1, by norm_num, le_rfl, le_rfl⟩

omit [Markers] in
theorem diagonal (x : Row i) (b) : unit.cast x x b = x :=
  match b with
  | .base | .tip .fst => rfl
  | .tip .snd => unit.extend_same rfl x x

variable [Separated p] [Tropical.Funded i]

theorem enter_diagonal {x : Row i} (h : ‖x.1‖ ≤ Mesh.outer i) (hot : Hot x) :
    unit.Entry x x := by
  refine enter unit hot (fun b => by rw [diagonal]; exact h) ⟨?_, ?_⟩
  · rw [sub_self, norm_zero]
    exact mul_nonneg unit.pos.le (div_nonneg radius_nonneg (by norm_num))
  · exact fun a ha j => start (hot a ha j) (hot a ha j)

theorem boost [Engine] [Sensitive i] : Boostable i where
  movie x y hx hy hotx hoty tie := by
    have q := unit.landed (enter_diagonal hx hotx) (enter_diagonal hy hoty) tie tie
    refine ⟨unit.full i, fun a ha => ?_⟩
    simpa only [diagonal] using q.movie a ha

end

/-! ## Linked sequences -/

section
variable [Engine] [Separated p] [Tropical.Funded i]
variable {y x : ℕ → Row i} (hy : LinkedRows i y) (hx : LinkedRows i x)
include hy hx

theorem unit_test (b) : RowTest i 1 (x b) (y b) where
  port := (norm_sub_le_of_le (hx.norm b) (hy.norm b)).trans
    (by linarith only [radius_nonneg (i := i)])
  ctrl a ha j := start (hy.hot b a ha j) (hx.hot b a ha j)

variable (test : ∀ b, RowTest i r.σ (x b) (y b))
include test

theorem entry (b) : r.Entry (y b) (x b) := by
  have c : Mesh.outer i / 100 ≤ Mesh.outer i := div_le_self radius_nonneg (by norm_num)
  refine r.enter (hy.hot _) ?_ (test _)
  rintro (_ | (_ | _))
  · exact (hy.norm b).trans c
  · exact (hx.norm b).trans c
  · exact (r.norm_far (hy.norm b) (test b).port (div_nonneg radius_nonneg (by norm_num))).trans
      (by linarith only [radius_nonneg (i := i)])

variable [Sensitive i]

theorem scored (b) :
    (r.full i).Score (r.cast (y (b + 1)) (x (b + 1))) :=
  r.landed (r.entry hy hx test b) (r.entry hy hx test _) (hy.tie b).b (hx.tie b).b

theorem screen [Cinema] [Certified i] (b) :
    (r.full i).Screen i (fun f => Engine.movie (r.cast (y (b + 1)) (x (b + 1)) f)) where
  paid _ := Certified.paid _
  movie ha := (r.scored hy hx test b).movie _ ha
  affine ha _ := by
    simp only [Certified.ctrl]
    exact (r.entry hy hx test _).affine _ ha _

/-- Matches within tolerance over the entire lives of the third rows. -/
theorem error (b) :
    (Engine.slot i).TieError (tolerance i)
      (r.extend (y (b + 1)) (x (b + 1)))
      (r.extend (y (b + 1 + 1)) (x (b + 1 + 1))) := by
  have h := (r.scored hy hx test b).give
  have k := (r.scored hy hx test (b + 1)).give
  have ty := hy.tie (b + 1)
  have tx := hx.tie (b + 1)
  exact ⟨r.near h.fst ty.k tx.k, r.near k.snd.fst ty.j tx.j, r.near h.snd.snd ty.b tx.b⟩

theorem improve
    (stable : (Engine.slot i).StableAfter (Mesh.outer i) (tolerance i) (i + maxAge))
    (one : r.L = 1) {b} (hb : i + maxAge + 1 ≤ b) :
    ‖(x b).1 - (y b).1‖ ≤ r.σ / 2 * (Mesh.outer i / 4) := by
  obtain _ | b := b
  · omega
  · exact r.tighten one (hy.norm _) (stable (fun b => r.extend (y (b + 1)) (x (b + 1)))
      (fun b => (r.entry hy hx test (b + 1)).test.norm (.tip .snd))
      (r.error hy hx test) b (Nat.le_of_succ_le_succ hb))

end

variable [Engine] [Cinema] [Separated p] [Tropical.Funded i] [Sensitive i] [Certified i]

theorem propagate
    (stable : (Engine.slot i).StableAfter (Mesh.outer i) (tolerance i) (i + maxAge)) :
    Propagate i where
  start hx hy := unit_test hy hx
  bond := by
    intro x y σ hx hy hσ test b hb
    obtain _ | b := b
    · omega
    refine ⟨hσ.1, hσ.2, ?_⟩
    intro L hL
    let r : Ruler := ⟨σ, L, hσ.1, hL.1, hL.2⟩
    refine ⟨_, _, r.short, ?_, ?_, ?_, r.screen hy hx test b⟩
    · rfl
    · rfl
    · exact fun e => congrArg Engine.movie (r.extend_same e ..)
  improve := by
    intro x y σ hx hy hσ test b hb
    let r : Ruler := ⟨σ, 1, hσ.1, hσ.2, le_rfl⟩
    exact r.improve hy hx test stable rfl hb

end Ruler

public theorem cast_step : WStep (Sensitivity Ready) (: Secants) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  filter_upwards [eventually_funded, Sensitivity.good, Ready.good, Ready.calibration.stableAfter]
    with i _ _ _ stable
  exact ⟨Ruler.boost, Ruler.propagate (stable Certified.causal)⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
