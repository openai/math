module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens

/-!
# Paying across seams

Residual prices (Paper IV GV, Paper V §14). Both for the ordinary and
the secant test, payment at a final knot in a year also pays when we
advance to the next year, provided our values are unchanged on the
relevant footprints. For transfers to new children, give a sufficient
condition on vorticity unit conversion and errors.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set Calendar
open scoped Analysis.VectorCalculus.FastVector

variable {i a s : ℕ} {x : R3} {v : ℝ}

variable [Scale] [P : Params] [Calendar]

lemma stage_zero (st : Stage i a 0 s) :
    a = 0 ∧ s = 0 ∨ a ≠ 0 ∧ s = a + 8 := by
  cases st <;> omega

lemma finished : Stage i a (K i) (a + 9) := by
  have := marker_order i
  exact .finish (by unfold restart; split <;> omega)

variable [Almanac] {d : Plan}

/-! ## Age seam -/

lemma bay_seam {r} (hx : x ∈ bay i (a + 1) 0 r) : x ∈ bay i a (K i) r := by
  rw [bay, time_seam]
  exact ⟨hx.1, fun _ => hx.2 (by omega)⟩

variable [Markers] [Separated P] [Funded i]

lemma tariff_seam {η} (old : hits d i a (K i) x η)
    (ha : a < maxAge) (st : Stage i (a + 1) 0 s) (t : Tariff d i (a + 1) 0 s x v) :
    ‖η‖ ≤ v := by
  have eq : s = a + 9 := by have := stage_zero st; omega
  subst s
  cases t with
  | base activeNext hx =>
      exact old (.usual finished (.base (by omega) (bay_seam hx)))
  | deep activeNext _ hx =>
      have mature : Mature i a (K i) := Or.inr ((Nat.lt_succ_self _).trans (assign_lt _))
      rw [← time_seam] at hx
      exact old (.usual finished (.deep (by omega) mature hx))
  | late _ hx =>
      rcases lt_or_ge active a with late | activeHere
      · exact old (.usual finished (.late late (bay_seam hx)))
      · have bill := old (.usual finished (.base activeHere (bay_seam hx)))
        have hs := (finished (i := i)).bound ha.le
        exact (((bill.trans (base_hi d i hs)).trans (by cases d <;> bank [])).trans (late_lo ..))

variable [Stamped i]

public lemma onward {η η'} (old : hits d i a (K i) x η) (ha : a < maxAge)
    (clear : E i (time i a (K i)) x ≤ 0.95 → η' = η) :
    hits d i (a + 1) 0 x η' := by
  intro v bid
  cases bid with
  | usual st t =>
    rw [clear (by rw [time_seam]; exact (t.bay.2 (by omega)).trans (by norm_num))]
    exact tariff_seam old ha st t

public lemma survives [Cinema] [Snapshots i] {f : Film} (hf : Cinema.paid i f) (ha : a < maxAge) :
    (f.site i a (K i)).Survives (f.site i (a + 1) 0) := by
  refine ⟨Snapshots.seam hf ha, ?_⟩
  intro x w
  change aim _ _ _ _ (w - (f a (K i)).q x) → aim _ _ _ _ (w - (f (a + 1) 0).q x)
  exact fun old => onward old ha fun clear => by rw [Snapshots.survive hf ha clear]

/-! ## Issue -/

/-- Paying for conversion to a child slot, with some room for error.
We pay **twice** the cost here to expose a strict gain for the contraction. -/
public lemma issue_cover [Reserves i] {F : Frame} (pos : Position i 1 F)
    {η η' : R3} (old : hits d i 0 (K i) (F.space x) η)
    (err : 0.06 ≤ Almanac.Q i 0 x → ‖η'‖ ≤ F.l ^ 2 * ‖η‖ +
      Real.exp (d.price (-3 * yFund i) (-0.02 * xFund i)))
    (bid : Bid d i x 0 0 v) :
    2 * ‖η'‖ ≤ v := by
  have sq := pow_le_pow_left₀ F.pos.le (Eyelet.length pos).2 2
  have bound {v} (hx : 0.06 ≤ Almanac.Q i 0 x) (bid : Special d i (F.space x) (K i) v) :=
    mul_le_mul_of_nonneg_left ((err hx).trans (add_le_add
      (mul_le_mul sq (old (.special bid)) (norm_nonneg _) (sq_nonneg _)) le_rfl)) zero_le_two
  have hx : 0.06 ≤ Almanac.Q i 0 x := by
    rw [← time_origin i]
    exact le_trans (by norm_num) bid.bay.1
  cases bid with
  | @usual _ _ s _ st t =>
      have eq : s = 0 := by have := stage_zero st; omega
      subst s
      cases t with
      | base =>
          exact (bound hx (.send (Lens.send pos hx))).trans (by cases d <;> bank [])
      | deep _ hm => unfold Mature at hm; omega
      | late => omega
  | launch hit =>
      exact (bound hx (.packet (Lens.packet pos hit))).trans (by cases d <;> bank [])
  | special spec => exact (lt_irrefl _ spec.pos).elim

/-! ### Conversion formula -/

variable {f g : Film}

@[expose] public def arm (i : ℕ) (f : Film) : Frame := (f 0 (K i)).arm

/-- Residual in a child, from final parent residual y. Also cover the
surviving report from the pocket. -/
@[expose] public def gather (i : ℕ) (y : Flow) (f : Film) : Flow :=
  (arm i f).vort (y + (f 1 0).q)

omit [Almanac] [Markers] [Separated P] [Funded i] [Stamped i] in
public lemma gather_vort (h : relayed i f g) (w : Flow) :
    (arm i f).vort w - (g 0 0).q = gather i (w - (f 0 (K i)).q) f := by
  rw [h, gather, arm, ← Frame.vort_sub, sub_add]

variable [Cinema] [Snapshots i]

omit [Separated P] [Funded i] [Stamped i] in
public lemma position (hf : Cinema.paid i f) : Position i 1 (arm i f) := by
  have h := (Snapshots.armed ((Roll.mk hf (Nat.zero_le _)).seen le_rfl)).place (.inr rfl)
  rwa [time_issue] at h

public lemma tap (hx : 0.06 ≤ Almanac.Q i 0 x) (hf : Cinema.paid i f) :
    0.002 ≤ E i (time i 1 0) ((arm i f).space x) := by
  rw [← time_seam, time_issue]
  exact le_trans (by norm_num : (0.002 : ℝ) ≤ 0.03) (Lens.send (position hf) hx)

public lemma gather_le (hx : 0.06 ≤ Almanac.Q i 0 x) (hf : Cinema.paid i f) (y : Flow) :
    ‖gather i y f x‖ ≤ (arm i f).l ^ 2 * ‖y ((arm i f).space x)‖ + Real.exp (-3 * yFund i) := by
  rw [gather, Frame.norm_vort, Pi.add_apply]
  have tail := Snapshots.tail ((Roll.mk hf (Nat.succ_pos _)).seen (Nat.zero_le _))
    Nat.one_pos (tap hx hf)
  apply (mul_le_mul_of_nonneg_left (norm_add_le_of_le le_rfl tail) (sq_nonneg _)).trans
  rw [mul_add]
  exact add_le_add le_rfl (by bank [(Eyelet.length (position hf)).2, (arm i f).pos])

public lemma issues [Reserves i] (hf : Cinema.paid i f) (r : relayed i f g) :
    (f.site i 0 (K i)).Issues (g.site i 0 0) := by
  intro x w old v bid
  change aim i 0 (K i) ((arm i f).space x) (w - _) at old
  change ‖((arm i f).vort (fun _ => w) - (g 0 0).q) x‖ ≤ v
  rw [gather_vort r]
  exact (le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans
    (issue_cover (position hf) old (fun hx => gather_le hx hf _) bid)

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score
