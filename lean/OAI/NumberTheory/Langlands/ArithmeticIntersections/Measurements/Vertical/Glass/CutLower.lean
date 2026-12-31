module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.TurnDefault
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.KitDefault
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteCaps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
Cut lower bound by extrapolation, assuming liveness on an auxiliary slide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

variable {o : Var} {r x y : Port} {Z : Signal p L} {W : Weights}

omit [Finite L] in
private theorem xready {K : Kit s p N L} (hz : K.Ready r Z)
    (hw : NearSlides W r x y) : K.Ready x Z :=
  ⟨hw.xgood, fun l ↦ by simpa only [hw.xlevel] using hz.prior l,
    fun l ↦ (hz.gauss l).mono (by linarith [hw.xbase]),
    by rw [hw.xcut]; exact hz.live⟩

variable [Nontrivial N]

private theorem extrapolate {M : Osc p L}
    (hp : CenterPort W x (two y r))
    (ho : o ∉ M.dom) {d : Penalty} (hd : d o = none)
    (hx : allSafe c (M.insert o x Z) d T) (hy : allSafe c (M.insert o y Z) d T)
    (hr : allSafe c (M.insert o r Z) d T)
    {A : State c.D.data L} (ha : Realized A)
    {P : Probe c.D.data L} (hfin : ∀ bg, P.eval bg < ⊤)
    (xlo : A.val * P ≤ A.val * c.frame.damp c.reader (M.insert o x Z) d T)
    (yhi : A.val * c.frame.damp c.reader (M.insert o y Z) d T ≤ A.val * P) :
    P ≤ A.val * c.frame.damp c.reader (M.insert o r Z) d T := by
  apply le_trans (show P ≤ A.val * P from ?_)
  swap
  · simpa using mul_le_mul_left A.one_le P
  refine Probe.le_iff.mpr fun bg ↦ ?_
  obtain ⟨b,hb⟩ := ha.eval bg
  have xl := Probe.eval_mono xlo bg
  have yh := Probe.eval_mono yhi bg
  simp only [hb] at xl yh ⊢
  by_contra! he
  have hc := slide_convex hp ho hd hx (by rintro (_|_); exact hy; exact hr) b
  exact not_lt_of_ge (xl.trans hc) (W.mix_lt (hfin b)
    (by rintro (_|_); exact yh; exact he.le) true he)

variable [Process] [Helpers]

private theorem lower_damp (h : K.Good) (ho : o ∉ K.osc.dom) (hz : K.Ready r Z)
    (hlt : r.bPower < r.bRow)
    (hw : NearSlides W r x y) (live : K.Live x.power Z)
    (ht : T.Legal K.osc) {d : Penalty} (hd : d o = none) (full : Penalty.Full d K.osc) :
    (c.frame.damp c.reader K.osc d T).shift (cutPrice c.frame r) ≤
      bill c (K.insert o r Z) T := by
  have gr := h.insert ho hz
  have tr := ins_legal h gr ht
  have gx := h.insert ho (xready hz hw)
  have tx := ins_legal h gx ht
  have gy := h.insert ho (Kit.ready_zero hw.ygood)
  have ty := ins_legal h gy ht
  let sx := insert x.power (cuts (K.insert o x Z).osc)
  let sy := insert y.power (cuts (K.insert o y 0).osc)
  obtain ⟨A,ha,keeps,absorb⟩ := exists_memory gr tr (sx ∪ sy)
  have px : Parallel r x := (hw.center.par true).symm
  have py : Parallel r y := px.trans (hw.center.par false)
  have rx : Rotation .power K o x 0 Z (-Z) :=
    ⟨h,ho,gx,live.neg,(add_neg_cancel _).symm⟩
  have ry : Rotation .power K o y Z 0 Z :=
    ⟨h,ho,gy,show K.Live y.power Z by rw [hw.ypower]; exact hz.isLive,(zero_add _).symm⟩
  have xlo := (rx.power hd (fun l ↦ ((hz.gauss l).mono hw.xrate).neg) tx ha
    (fun t ht ↦ keeps t (Finset.mem_union_left _ ht))).2
  obtain ⟨sy',yhi⟩ := ry.power hd (fun l ↦ (hz.gauss l).mono hw.yrate) ty ha
    (fun t ht ↦ keeps t (Finset.mem_union_right _ ht))
  rw [independent h ho hw.xgood (px.strict hlt) ht hd, px.price] at xlo
  rw [independent h ho hw.ygood (py.strict hlt) ht hd, py.price] at yhi
  refine (extrapolate hw.center ho hd (safe gx.toValid tx d) sy'
    (safe gr.toValid tr d) ha ?_ xlo yhi).trans ?_
  · intro bg
    rw [Probe.eval_shift]
    exact EReal.add_lt_top (Frame.damp_finite c.readerLaw h.toValid ht full bg).ne
      (EReal.coe_ne_top _)
  · rw [←absorb]
    exact mul_le_mul_right ((Frame.damp_le_quote c.readerLaw gr.toValid tr).trans
      quote_le_bill) A.val

theorem lower_near (h : K.Good) (ho : o ∉ K.osc.dom) (hz : K.Ready r Z)
    (hlt : r.bPower < r.bRow)
    (hw : NearSlides W r x y) (live : K.Live x.power Z)
    (ht : T.Legal K.osc) :
    (bill c K T).shift (cutPrice c.frame r) ≤ bill c (K.insert o r Z) T := by
  rw [bill]
  simp only [Frame.quote, Frame.damp, Probe.iSup_shift]
  refine iSup_le fun w ↦ iSup_le fun hw' ↦ iSup_le fun q ↦ ?_
  have ht' := hw'.roll_legal h.legal ht
  rw [←Frame.cap_fill c.readerLaw h.toValid ht']
  let d := Penalty.fill noPenalty q
  let d' (a) := if a ∈ K.osc.dom then d a else none
  have e a (ha : a ∈ K.osc.dom) : d a = d' a := by simp [d',ha]
  have full : Penalty.Full d' K.osc := by
    intro a ha; rw [←e a ha]; exact Penalty.full_fill _ _ _ _ ha
  refine (Probe.shift_mono Frame.cap_le le_rfl).trans ?_
  rw [Frame.damp_congr c.readerLaw h.toValid ht' e]
  exact (lower_damp h ho hz hlt hw live ht' (by simp [d',ho]) full).trans
    (bill_roll_le hw')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
