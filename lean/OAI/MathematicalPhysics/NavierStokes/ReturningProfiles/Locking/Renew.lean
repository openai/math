module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Generator
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewReading
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Stencil
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Seams

/-!
# Residual comparison (Paper V §14)

Renewing through the film and gaining at issue.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Renew

open Analysis.AsymptoticField StableCascade.PhysicalCascade Lens StableCascade.Calendar Score Chronicle Set Metric
open scoped Analysis.VectorCalculus.FastVector

section

-- Uniform good-index hypotheses in local arguments
variable [Scale] [w : Params] [Calendar] [Almanac] [Markers] [Cinema]
  [Separated w] {i : ℕ} [Funded i] [Stamped i] [Reserves i] [Snapshots i]
  {g : GeoBudget} {c c₀ c₁ : Chronicle} {d : Duet}

/-! ## Initial test at unit score -/

omit [Stamped i] [Snapshots i] in
theorem start (b₀ : c₀.Book i g) (b₁ : c₁.Book i g) : (Duet.mk 1 c₀ c₁).Start i := by
  intro x v bid
  change ‖rise 1 (c₀.y 0 0 x) (c₁.y 0 0 x)‖ ≤ _
  rw [rise, inv_one, one_smul]
  have mild {c : Chronicle} (b : c.Book i g) (hx : x ∈ bay i 0 0 0.081) :=
    (b.aims (Nat.zero_le _) (Nat.zero_le _) x).mild (Nat.zero_le _) (Nat.zero_le _) hx
  suffices x ∈ bay i 0 0 0.081 ∧ baseCap .single i + baseCap .single i ≤ v from
    (norm_sub_le ..).trans ((add_le_add (mild b₁ this.1) (mild b₀ this.1)).trans this.2)
  cases bid with
  | usual _ tar =>
    cases tar with
    | base _ hx =>
      exact ⟨bay_mono (le_trans (by norm_num [Plan.price]) erode_lo) hx,
        le_trans (by bank []) (base_lo ..)⟩
    | deep _ hm => unfold Mature at hm; omega
    | late => omega
  | launch hx => exact ⟨bay_mono (by norm_num) (launch_bay hx), by bank []⟩
  | special spec => exact (lt_irrefl _ spec.pos).elim

/-! ## Induction -/

omit [Separated w] [Funded i] [Stamped i] [Reserves i] in
lemma seam {a x} (b : c.Book i g) (ha : a < maxAge)
    (hx : E i (time i a (K i)) x ≤ 0.95) :
    c.y (a + 1) 0 x = c.y a (K i) x := by
  unfold y Spot.error
  rw [b.seam ha, Snapshots.survive b.paid ha hx]

theorem renew [Redeemable i] [Metered i] [Profile i] [PaidUp i] [Echo.Equipped i]
    (p : d.Pair i g) (m : MovieBond i d.σ d.c₁.film d.c₀.film) (start : d.Start i) :
    d.Settled i := by
  intro a j ha hj
  induction a using Nat.strong_induction_on generalizing j with
  | h a years =>
    induction j using Nat.strong_induction_on with
    | h j knots =>
      rcases j.eq_zero_or_pos with rfl | pj
      · cases a with
        | zero => exact start
        | succ a =>
          intro x
          have old := years a (by omega) (by omega) le_rfl x
          exact onward old ha fun clear => by
            rw [Duet.dy, Duet.dy, rise_apply, rise_apply,
              seam p.fst ha clear, seam p.snd ha clear]
      obtain ⟨ready, z, corr⟩ := Generator.generate p m ha
      refine Redeemable.collects (u := d.c₁.u a) ⟨p.snd.cost, p.snd.roll ha, hj,
        fun h => p.snd.obs ha (h.le.trans hj),
        fun req => knots _ req.lt (req.lt.le.trans hj),
        fun h => ready _ (h.le.trans hj), ?_, ?_⟩ pj
      · rintro _ h rfl
        exact Metered.marked p m (h.trans_le hj)
      · exact ⟨z, fun h => corr.change (h.trans hj), fun h => corr.move (h.trans_le hj)⟩

/-! ## Across the issue seam

Fix the residual input on history zero; move only the frame and
the surviving report. The resulting family has a version on a
longer secant, using slot comparison (it would not do to keep
the varying *physical* input here). Thus we can interpolate
between a crude second order bill and the excellent absolute
accuracy of both terms. This pays also for frame drift acting on
the residual.
-/

variable {x : R3}

def hull (i : ℕ) := closedBall (0 : R3) (acr 1062 i)

omit [Reserves i] in
lemma enters {f} (hx : 0.06 ≤ Almanac.Q i 0 x) (hf : Cinema.paid i f) :
    (arm i f).space x ∈ hull i :=
  mem_closedBall_zero_iff.mpr <|
    Stamped.e.small (time_pockets one_ne_zero) (le_trans (by norm_num) (tap hx hf))

omit [Markers] [Cinema] [Funded i] [Reserves i] [Snapshots i] in
lemma hull_ok : hull i ⊆ bay i 0 (K i) 0.11 := by
  intro x hx
  have h := Stamped.inscribed (time_season i 0 (K i))
    ((mem_closedBall_zero_iff.mp hx).trans (by bank []))
  exact ⟨le_trans (by norm_num) h, by simp⟩

omit [Almanac] [Markers] [Cinema] [Separated w] [Funded i] [Stamped i] [Reserves i] [Snapshots i] in
lemma gather_eq (s : c₀.Sends i c₁) :
    c₁.y 0 0 = gather i (c₀.y 0 (K i)) c₀.film := by
  unfold y Spot.error
  rw [s.vort]
  exact gather_vort s.report _

omit [Almanac] [Markers] [Cinema] [Separated w] [Funded i] [Stamped i] [Reserves i] [Snapshots i] in
lemma gather_sub (y z : Flow) (f : Film) :
    gather i y f - gather i z f = (arm i f).vort (y - z) := by
  rw [gather, gather, ← Frame.vort_sub, add_sub_add_right_eq_sub]

section

local notation "frozen" => gather i (c.y 0 (K i))

variable (b : c.Book i g) (hx : 0.06 ≤ Almanac.Q i 0 x)
include b hx

omit [Reserves i] in
lemma small {f : Film} (hf : Cinema.paid i f) :
    ‖frozen f x‖ ≤ Real.exp (-xFund i) := by
  have h := (b.aims (Nat.zero_le _) le_rfl _).mild (Nat.zero_le _) (Nat.zero_le _)
    (bay_mono (by norm_num [Plan.price]) (hull_ok (enters hx hf)))
  apply (gather_le hx hf _).trans
  bank [h, (Eyelet.length (position hf)).2, (arm i f).pos]

omit [Reserves i] in
lemma bill {P : Sec} {f : Fork → Film} (h : P.Screen i f) :
    P.Bill (high 953 i) (fun b => frozen (f b) x) := by
  have map : ForksTo (fun b => (arm i (f b)).space) {x} (hull i) :=
    .convex (convex_closedBall ..) (by rintro b y (rfl : y = x); exact enters hx (h.paid b))
  have rad : ∀ y ∈ ({x} : Set R3), ‖y‖ ≤ big 282 i := by
    rintro y (rfl : y = x)
    exact Stamped.q.small ((time_origin i) ▸ time_season ..) (le_trans (by norm_num) hx)
  have frame := ((h.movie (Nat.zero_le _)).node le_rfl).arm
  have q := ((h.movie (Nat.succ_pos _)).node (Nat.zero_le _)).q
  have res : JetBoundOn 2 1 1 (c.y 0 (K i)) (hull i) (pigment i) :=
    fun _ mask => ((b.reading (Nat.zero_le _) le_rfl).bound
      (bay_arena (bay_mono (by norm_num) (hull_ok mask)))).order (by decide)
  have sub := (q.order (show 2 ≤ _ by decide) (show 1 ≤ _ by decide) (Nat.zero_le _)).subset
    (subset_univ (hull i))
  have both := ((Sec.Jets.same res).add sub).act frame.vort (by decide) rad map
  exact (both.eval (mem_singleton _)).weaken (by bank [])

omit [Reserves i] in
lemma interpolate {σ f₀ f₁} (m : MovieBond i σ f₁ f₀) :
    ‖rise σ (frozen f₀ x) (frozen f₁ x)‖ ≤ Real.exp (-0.02 * xFund i) := by
  obtain ⟨L, P, f₂, len, scr⟩ := m.probe (ε := Real.exp (-0.5 * xFund i))
    (by bank []) (by bank [])
  have err := (bill b hx scr).rise_probe (len.map fun f => frozen f x) (by bank [])
  apply ((norm_le_norm_sub_add ..).trans (add_le_add err le_rfl)).trans
  rw [norm_rise _ _ _ len.toShort.long_pos.le]
  bank [len.floor, Renew.small b hx (scr.paid (.tip .snd)), Renew.small b hx (scr.paid .base)]

end

theorem issue (p : d.Pair i g) (m : MovieBond i d.σ d.c₁.film d.c₀.film)
    (h : d.Settled i) (s₀ : d.c₀.Sends i c₀) (s₁ : d.c₁.Sends i c₁) :
    (Duet.mk (d.σ / 2) c₀ c₁).Start i := by
  intro x v bid
  change ‖rise (d.σ / 2) (c₀.y 0 0 x) (c₁.y 0 0 x)‖ ≤ _
  rw [rise, inv_div, div_eq_mul_inv, mul_smul, norm_smul_of_nonneg zero_le_two]
  refine issue_cover (position p.snd.paid) (h (Nat.zero_le _) le_rfl _) (fun hx => ?_) bid
  rw [gather_eq s₀, gather_eq s₁]
  refine (norm_le_norm_sub_add ..).trans (add_le_add ?_ (interpolate p.fst hx m))
  rw [rise, ← smul_sub, sub_sub_sub_cancel_right, ← Pi.sub_apply, gather_sub,
    norm_smul, Frame.norm_vort, Duet.dy, rise_apply, rise, norm_smul,
    Pi.sub_apply, mul_left_comm]

end

public theorem recipe :
    WStep (HarmonicTransfer.FarApart Classic Moored Recorded Redemption MeterKit
      Profiled Invoiced Echo.Licensed)
      (: Renewal) := by
  filter_upwards with w
  intros
  constructor
  filter_upwards [Classic.good, Moored.good, Recorded.good, eventually_funded,
    Redemption.good, MeterKit.good, Profiled.good, Invoiced.good, Echo.Licensed.good] with i
  intros
  exact ⟨start, renew, issue⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Renew
