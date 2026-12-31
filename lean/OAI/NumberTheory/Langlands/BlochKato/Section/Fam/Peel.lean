module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Angle
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SectorBase.Sector
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Recover
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene

/-!
# Unary restriction of the proximal dictionary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open _root_.Filter _root_.Topology S7
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} {i : Bool} (u : F.UnaryLaws i)

variable [F.Sound] [AxisAPI]

open Model

include u
private lemma clear (x) : F.ClearCut i x ↔ F.Thin i x ∧ F.Good x := by
  constructor
  · intro h
    exact ⟨((u.finite x F.free).mp h).1,(u.actual h).2⟩
  · rintro ⟨t,h⟩
    refine (u.finite x F.free).mpr ⟨t,ne_of_gt ?_⟩
    apply lt_of_lt_of_le _ (F.ax.charge_le_axis F.free i h.1)
    rw [← F.ax.good_charge F.free i h]
    simp

variable [BasicAPI]
variable {M : F.Model} (m : M.OneDim i) {x y : F.Generic}
include m

private lemma other (hx : F.ClearCut i x) : M.charge (!i) x = 0 :=
  (u.actual hx).1.charge_off m

private lemma zero (hx : F.Thin i x) (gx : F.Good x) :
    (M.charge (!i) x).toReal = 0 := by
  rw [other u m ((clear u x).mpr ⟨hx,gx⟩), EReal.toReal_zero]

private lemma note (h : x ≤ y) (hx : F.ClearCut i x) (hy : F.ClearCut i y) :
    Note F i M h := by
  have a := ((u.finite x M).mp hx).2
  have b := ((u.finite y M).mp hy).2
  let d := (M.axis i).slice' h
  constructor
  · exact d.hn_l1
  · rw [Degree.mean_hn, Degree.total_slice' _ _ a b, chargesOn, u.charge hx,u.charge hy]
  · intro t
    have z : F.ClearCut i (d.hn.ge t).val := by simpa using (u.hilbert m hx hy h (-t)).1
    refine ⟨d.profit_eq_callPayoff t,z,?_⟩
    rw [← EReal.coe_eq_coe_iff, EReal.coe_sub, chargesOn, EReal.coe_sub,
      F.ax.good_charge M i (u.actual hx).2,F.ax.good_charge M i (u.actual z).2,
      u.charge hx,u.charge z]
    have e := d.net_hn_ge t
    rw [Degree.net, show d = (M.axis i).slice' h from rfl, Degree.slice'_apply _ a b] at e
    exact e.symm
  · intro z g k good t
    constructor
    · rw [← EReal.coe_le_coe_iff, EReal.coe_sub, chargesOn,EReal.coe_sub,
        F.ax.good_charge M i (u.actual hx).2,F.ax.good_charge M i good,u.charge hx]
      refine le_trans ?_ (d.net_le_profit t ⟨z,g,k⟩)
      rw [Degree.net, show d = (M.axis i).slice' h from rfl, Degree.slice'_apply _ a b]
      exact add_le_add_left (add_le_add_left (F.ax.charge_le_axis M i good.1) _) _
    · rw [chargesOn,other u m hx,EReal.toReal_zero,sub_zero,← EReal.coe_le_coe_iff,
        F.ax.good_charge M (!i) good,EReal.coe_zero]
      apply (F.ax.charge_le_axis _ _ good.1).trans
      rw [(u.clean m).off]
      exact (F.neutral _).1 _

private lemma calls (h : x ≤ y) (tx : F.Thin i x) (ty : F.Thin i y)
    (gx : F.Good x) (gy : F.Good y) (t : ℝ) :
    let d := (whole M 1 1).d none
    ∃ z, x ≤ z ∧ z ≤ y ∧ F.Thin i z ∧ F.Good z ∧
      ∀ w, x ≤ w → w ≤ y → F.Good w →
        d w - t * rk w ≤ d z - t * rk z := by
  intro d
  have k := note u m h ((clear u _).mpr ⟨tx,gx⟩) ((clear u _).mpr ⟨ty,gy⟩)
  let z := ((M.axis i).slice' h).hn.ge t
  obtain ⟨hz,e⟩ := (k.profit t).2
  obtain ⟨tz,gz⟩ := (clear u z.val).mp hz
  refine ⟨z.val,z.lower,z.upper,tz,gz,?_⟩
  have both w : d w = (M.charge i w).toReal + (M.charge (!i) w).toReal := by
    cases i <;> simp [d,whole, Desk.d, add_comm]
  intro w a b c
  obtain ⟨l,p⟩ := k.upper a b c t
  rw [e] at l
  rw [chargesOn,zero u m tx gx] at p
  rw [both,both,zero u m tz gz]
  unfold chargesOn at l
  linarith

-- Free-floating kernel effect proof accessed in final activation only.
private lemma feeWhole (x) (tx : F.Thin i x) (gx : F.Good x) :
    let d := (whole M 1 1).d
    d none x = d i x ∧ d (!i) x = 0 := by
  have z := zero u m tx gx
  cases i <;> simp at z <;> simp [whole,Desk.d,z]

omit u m [F.Sound] [BasicAPI] [AxisAPI] in
private lemma win (h : x ≤ y) (w : RankIcc h) (k) :
    (window M 1 1 h).d k w = (whole M 1 1).d k w.val - (whole M 1 1).d k x := by
  cases k
  · simp [window,whole,Desk.d,chargesOn]; ring
  · rfl

variable (n : F.NullityFacts)
include n

private lemma cell (c : F.Cell x y) (tx : F.Thin i x) (ty : F.Thin i y)
    (gx : F.Good x) :
    SectorBase (window M 1 1 c.le) (fun z => F.Thin i z.val) i where
  bot := tx
  top := ty
  closed := (n.closed_thin i).preimage (RankIcc.isometry_val _).continuous
  fee z tz gz := by
    obtain ⟨a,b⟩ := feeWhole u m x tx gx
    obtain ⟨d,e⟩ := feeWhole u m z.val tz gz
    rw [win,win,win,a,b,d,e]
    simp
  calls {l r} h tl tr gl gr t := by
    obtain ⟨z,a,b,tz,gz,k⟩ := calls u m (show l.val ≤ r.val from h) tl tr gl gr t
    refine ⟨⟨z,l.lower.trans a,b.trans r.upper⟩,a,b,tz,gz,?_⟩
    intro w p q g
    rw [win,win]
    rw [RankIcc.rk_eq, RankIcc.rk_eq]
    dsimp only
    linarith [k w.val p q g]
  kernel := by
    dsimp [Desk.φ,Desk.val,Desk.D,window]
    rw [one_smul,one_smul]
    exact (n.kernel (u.clean m) c tx ty).2

omit m

theorem peel (suite : Suite F)
    (kernel : ∀ M : F.Model, M.OneDim i →
      KernelEffects (sector (F.Thin i)) (M.axis i).potential (M.axis (!i)).potential
        (M.axis false + M.axis true).potential) : F.Peel i where
  good := clear u
  other _ := other u
  note _ hm := note u hm
  cellAngle M hm _ _ c tx ty := by
    have finite : M.FiniteChi := by rw [FiniteChi,u.intercept_zero hm]; simp
    have e := (suite M zero_lt_one zero_lt_one).prox_cell finite c
    exact (cell u hm n c tx ty (e.neat_ok e.neat_bot)).angle e
  wholeAngle M hm := by
    have finite : M.FiniteChi := by rw [FiniteChi,u.intercept_zero hm]; simp
    apply SectorBase.angle _ ((suite M zero_lt_one zero_lt_one).prox finite)
    exact
      { bot := (F.free.axis _).bot
        top := (F.neutral _).2
        closed := by rw [← metric_eq_ranked]; exact n.closed_thin _
        fee := feeWhole u hm
        calls := calls u hm
        kernel := by
          dsimp [Desk.φ,Desk.val,Desk.D,whole]
          rw [one_smul,one_smul]
          exact kernel M hm }

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
