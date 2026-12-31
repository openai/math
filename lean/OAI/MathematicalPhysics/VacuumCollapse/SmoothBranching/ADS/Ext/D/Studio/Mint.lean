module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.RescueIncome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Cost of an edit

The prescription interface charges almost nothing for a reply to a demand,
after subtracting the cost of the waves realizing it. Here we estimate the
result of activating the prescription, using the surrogate equation.

`Mint.edit`: through `q + y.x * c 200` after an edit at cost `q`, only
`response` matters. This is irrespective of the size of `q`, and irrespective
of both kinds of waves (transaction and solo) occurring together.

For the terms with just one program marker, we use the integer wave-count
test `Fat` to identify exactly which terms to keep (`Front`), getting a
`slope`-sized bonus on the remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open scoped Classical

variable [Zoom] [Request] [Design] [Forecast]
  {s : Studio} {y : Year} {k : Year.Rank}
  {drive : Set s.Stamp}
  {a : Sky} {g g' : MF} {f f' : s.Program}
  {q : ℝ}

variable (m : s.Mint y k drive)
include m

private theorem reserve :
    y.x * c 194 + 50*s.fee + y.x * c 200 ≤ slope y := by
  rw [m.fee]; eprice [y.pos]

private theorem space [RawTheory] [Logic.Theory]
    (h1 : (s.single a g f).Fine)
    (w1 : (s.single a g f).Warm y)
    (h2 : (s.single a g' f).Fine)
    (w2 : (s.single a g' f).Warm y)
    (cost : Price (q - y.x * c 194) (g' - g)) :
    Price (q + y.x * c 200)
      ((s.single a g' f).F1 - (s.single a g f).F1 - Raw.L s.Λ (s.venue a) (g' - g)) := by
  have shift : (s.single a g' f).Shift (s.single a g f)
      (s.base y) (q - y.x * c 194 - (slope y + s.fee)) :=
    shift_single
      (by rw [base_basis, add_sub_cancel]; exact cost)
      (fun _ => by rw [sub_self]; exact Price.zero)
  have diff := (m.lip h2 h1 (m.paid w2) (m.paid w1) shift).eff (m.upright h2) (m.upright h1)
  refine edit_space m.toWorks h2 h1 fun d hd hs =>
    (diff hd (by rintro rfl; simp at hs)).mono ?_
  have hs' : slope y * 2 ≤ s.base y d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (slope_pos y).le
  linarith only [hs', m.reserve, m.w_pos, m.fee_bound]

/-! ## The marker count test -/

variable {d : MI (s.Tag Unit)}

/-- With just one marker, there are enough admittedly expensive waves to
cover the fee; and unless all other stamps are these waves, there is an
extra stamp. -/
private theorem count (hm : s.count s.marker d = 1) (fat : s.Fat drive d) :
    (s.count drive d = 0 ∧ s.count (s.mark drive) d = 1 ∧
      24 ≤ s.count s.txn d ∧ 24 ≤ s.count s.wave d) ∨
    (s.count drive d = 1 ∧ s.count (s.mark drive) d = 0 ∧
      2 ≤ s.count s.solo d ∧ 2 ≤ s.count s.wave d) := by
  have add : s.count (s.mark drive) d + s.count drive d = 1 :=
    (s.count_split m.drive_marker d).symm.trans hm
  by_cases h : s.count drive d = 0
  · have req := fat.one (by omega)
    exact .inl ⟨h, by omega, req, req.trans (s.count_mono_set m.txn_wave d)⟩
  · have req := fat.solo (by omega)
    exact .inr ⟨by omega, by omega, req, req.trans (s.count_mono_set (fun _ hi => hi.1) d)⟩

/-- A Front coefficient satisfying the count test uses no metric tag. -/
theorem front (h : s.Front drive d) (fat : s.Fat drive d) :
    ¬ MI.basis (.inl ()) ≤ d := by
  have cover : d.size ≤ s.count s.wave d + s.count s.marker d := by
    obtain ⟨hm,sz⟩ := h
    rcases m.count hm fat with ⟨hz,-,-,hw⟩ | ⟨hz,-,-,hw⟩
    · rw [ite_eq_left hz] at sz; omega
    · rw [ite_eq_right (by omega)] at sz; omega
  intro bad
  obtain ⟨e,rfl⟩ := exists_add_of_le bad
  simp only [count_add, count_basis_inl, zero_add, MI.size_add, MI.size_basis] at cover
  have := s.count_bound m.distinct e
  omega

theorem eff_front (hd : d.size ≤ s.cap) (h : s.Front drive d)
    (ht : (s.single a g f).Fine)
    (ht' : (s.single a g' f).Fine) :
    (s.single a g f).eff d = (s.single a g' f).eff d := by
  by_cases fat : s.Fat drive d
  · exact eff_eq_right a f (m.front h fat)
  exact (not_ne_iff.mp (mt (m.fat ht hd) fat)).trans
    (not_ne_iff.mp (mt (m.fat ht' hd) fat)).symm

local notation "tx" q:max => q - y.x * c 194 - 24 * y.p k
local notation "dr" q:max => q - y.x * c 194 - 2 * y.cheap k

private theorem rate (q : ℝ) (hm : s.count s.marker d = 1) (fat : s.Fat drive d)
    (h : ¬ s.Front drive d) :
    q + y.x * c 200 ≤ s.quote y k k drive s.txn (tx q) (dr q) d := by
  have sz : d.size ≠ if s.count drive d = 0 then 25 else 3 := fun e => h ⟨hm,e⟩
  have bound := s.count_bound m.distinct d
  rcases m.count hm fat with ⟨hz,h1,h2,hw⟩ | ⟨hz,h1,h2,hw⟩
  · rw [ite_eq_left hz] at sz
    refine le_trans ?_ (m.quote_lower k _ _ 26 24 0 1 0 (by omega) h2 (Nat.zero_le _)
      (.inl h1.symm) (.inl hz.symm))
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
    linarith only [m.reserve, m.fee_pos]
  · rw [ite_eq_right (by omega)] at sz
    refine le_trans ?_ (m.quote_lower k _ _ 4 0 2 0 1 (by omega) (Nat.zero_le _) h2
      (.inl h1.symm) (.inl hz.symm))
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
    linarith only [m.reserve, m.fee_pos]

theorem clearTriangle (a) : s.ClearTriangle a :=
  m.clear (fun _ i => ⟨a i, 0, Price.zero, by intro; simp⟩)

private theorem warmMetric (w : (s.single a g f).Warm y) :
    Price (cool y) (g - s.venue a) := by
  have hd : (MI.basis (σ := s.Tag Unit) (.inl ())).size ≤ s.cap := by
    rw [MI.size_basis]; exact m.cap_pos
  simpa only [single_entry, MI.size_basis, Nat.cast_one, mul_one] using
    w.g hd (MI.basis_ne_zero _)

/-! ## Edit estimate -/

variable [RawTheory] [HullTheory] [Logic.Theory]

private theorem program
    (h1 : (s.single a g f).Fine) (w : (s.single a g f).Warm y)
    (h2 : (s.single a g f').Fine)
    {h u}
    (cost : Rescue.Cost drive y k q h u) (df : f' - f = u) :
    Price (q + y.x * c 200)
      ((s.single a g f').F1 - (s.single a g f).F1 - s.head drive a u) := by
  have pu : (s.single a g u).Fine := {
    head := h1.head
    g_uniform := h1.g_uniform
    g_bounded := h1.g_bounded
    f_uniform := by
      rw [← df]
      exact fun i => (h2.f_uniform i).sub (h1.f_uniform i)
    f_bounded := fun i => ⟨_, cost.program i⟩ }
  have pu' : (s.single a (s.venue a) u).Fine :=
    m.fine_single (m.venue_uniform a) ⟨_, m.venue_price a⟩ pu.f_uniform pu.f_bounded
  have paid : (s.single a g u).Paid (s.quote y k k drive s.txn (tx q) (dr q)) := by
    refine m.quote_paid m.fancy (m.warmMetric w) fun i => ?_
    by_cases hi : s.stamp i ∈ drive
    · simpa only [ask, Rescue.charge, ite_eq_left hi] using cost.program i
    · simpa only [ask, Rescue.charge, ite_eq_right hi] using cost.program i
  rw [show f' = f + u by rw [← df, add_sub_cancel]] at h2 ⊢
  refine edit_program m.toWorks m.toRecordable (m.clearTriangle a) h1 pu h2 fun d hd hm => ?_
  by_cases he : s.Front drive d
  · rw [ite_eq_left he, m.eff_front hd he pu pu', sub_self]
    exact Price.zero
  rw [ite_eq_right he, sub_zero]
  by_cases hz : (s.single a g u).eff d = 0
  · rw [hz]; exact Price.zero
  have hn : d ≠ 0 := by rintro rfl; simp at hm
  exact ((m.payoff pu paid).eff (m.upright pu) hd hn).mono
    ((m.rate q hm (m.fat pu hd hz) he).trans (by linarith only [m.fee_bound, m.w_pos]))

/-- Leading-response estimate for one correction, with both calls warm. -/
theorem edit {a g g' f f' h u q}
    (h1 : (s.single a g f).Fine)
    (w1 : (s.single a g f).Warm y)
    (h2 : (s.single a g' f').Fine)
    (w2 : (s.single a g' f').Warm y)
    (cost : Rescue.Cost drive y k q h u)
    (dg : g' - g = h) (df : f' - f = u) :
    Price (q + y.x * c 200)
      ((s.single a g' f').F1 - (s.single a g f).F1 - s.response drive a h u) := by
  have hmid : (s.single a g f').Fine := {
    head := h1.head
    g_uniform := h1.g_uniform
    g_bounded := h1.g_bounded
    f_uniform := h2.f_uniform
    f_bounded := h2.f_bounded }
  have wmid : (s.single a g f').Warm y := ⟨w1.g, w2.f⟩
  subst h
  rw [← sub_add_sub_cancel (s.single a g' f').F1 (s.single a g f').F1, response, add_sub_add_comm]
  exact (m.space hmid wmid h2 w2 cost.metric).add (m.program h1 w1 hmid cost df)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint
