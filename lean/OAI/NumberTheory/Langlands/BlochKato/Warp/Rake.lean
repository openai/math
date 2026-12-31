module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Probe
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepRank
public import OAI.NumberTheory.Langlands.BlochKato.Warp.Cap
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisGlue
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# From sweep to two-price probes

Disjoint painted modifications: sweep enforces exact convolution of their
changed laws. Use this as a call budget against tests of the free degree
with two pairing bonuses (and already budget each painted law using the
grid on its own factor).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open ArithmeticGeometry.Langlands

open ArithmeticIntersections.Packet Mark Square _root_.MeasureTheory Section Section.Fam

variable {D : DivSys} {F : Fam D}
variable {M N W : F.Model}

private theorem to_free (hm : M ≤ F.free) : M.val ≤ F.scalar 0 :=
  (show M.val ≤ F.free.val from hm).trans_eq F.val_free

variable [F.Sound]

section
variable [Scene F] [AxisAPI]

private theorem envelope
    (s : Sweep F.ell (fun d => F.cut d) (F.scalar 0) Apart)
    (hm : M ≤ F.free) (i) :
    CdfBetween (M.axis i).hn.law (fun t => rk (F.gen (s.gen i M.val t))) := by
  have f := to_free hm
  have opt (u) : (M.axis i).IsOpt (-u) (F.gen (s.gen i M.val u)) :=
    F.ax.sweep_opt (s.le i f u) (s.spans i f u) (fun w => s.full i f w)
  intro t u h
  simp only [cdfNeg, Score.law_real_Ici]
  exact ⟨rk_mono ((opt u).anti ((M.axis i).opt_hn_ge (-t)) (neg_lt_neg h)),
    rk_mono (((M.axis i).opt_hn_ge (-u)).anti (opt t) (neg_lt_neg h))⟩

end

private theorem nonpos [AxisAPI] (hm : M ≤ F.free) (i) :
    ∀ᵐ t ∂(M.axis i).hn.law, t ≤ 0 := by
  rw [Score.ae_le_iff, Degree.hn_le_constant_iff]
  intro x
  simpa using F.ax.axis_upper (show M ≤ F.line 0 from hm) i x

private theorem charge [AxisAPI] (M : F.Model) (i) :
    (∫ t, t ∂(M.axis i).hn.law) = M.charges i := by
  change (M.axis i).hn.mean = _
  rw [Degree.mean_hn,F.ax.axis_total]

variable [Scene F] [AxisAPI] [BasicAPI]

private theorem law (hs : F.Swept) (i) (hm : M ≤ F.free) (hn : N ≤ F.free)
    (ha : Apart M N) (h : (M ⊓ N).charges = M.charges + N.charges) :
    (((M ⊓ N).axis i).hn.law) = convolve (M.axis i).hn.law (N.axis i).hn.law := by
  refine (exact_law (first (M.axis i).hn_l1 (N.axis i).hn_l1) (Degree.hn_l1 _) ?_ ?_ ?_).symm
  · simp [F.basic.rk_top]
  · rw [mean (M.axis i).hn_l1 (N.axis i).hn_l1, charge, charge, charge, h]
    simp [F.basic.rk_top]
  obtain ⟨s⟩ := hs
  have a : Apart M.val N.val :=
    ((ha.map Model.val (fun _ => rfl)).symm.map Model.val (fun _ => rfl)).symm
  have hw : M ⊓ N ≤ F.free := inf_le_left.trans hm
  have k := s.sweep_rank (r := fun x => rk (F.gen x)) (fun _ => tendsto_sweep)
    i (to_free hm) (to_free hn) (to_free hw) le_rfl a
  intro x
  have j := (k.cdf (envelope s hm i) (envelope s hn i) (envelope s hw i)).cdf_prod_le
    (nonpos hm i) (nonpos hn i) (-x)
  rw [cdfNeg, neg_neg] at j
  rw [convolve_eq, Measure.real, Measure.map_apply measurable_add measurableSet_Ici]
  exact j

omit [AxisAPI] [BasicAPI] in
private theorem two (D : DivSys) (i : Bool) :
    ∃ d e, D.deg d i = 1 ∧ D.deg e i = 1 ∧ 0 ≤ d ∧ 0 ≤ e ∧ d ⊓ e = 0 := by
  obtain ⟨d,hd,h₁⟩ := D.axis i zero_le_one
  obtain ⟨e,he,h,h₂⟩ := D.fresh i (show 0 ≤ (d:D) from hd) zero_le_one
  exact ⟨d,e,by rw [h₁,wp_self],by rw [h₂,wp_self],hd,he,h⟩

variable {n m : ℕ} {A : FlagChain F.Generic n} {B : FlagChain F.Generic m}
  {s : Fin n → ℝ} {t : Fin m → ℝ}

omit [AxisAPI] in
private theorem fixed {d} (hd : 0 ≤ d) (g : Sym) (hg : g • A.cut = A.cut) :
    g • F.free.paint d (A.point s) = F.free.paint d (A.point s) := by
  have k (t) : (F.ren g).generic ((A.point s).ge t) = (A.point s).ge t := congrFun hg _
  refine Model.ext ?_
  rw [val_sym, F.free.val_paint hd (A.finiteStep_point s).bounded, smul_eq_ren,
    (F.ren g).bd, OrderIso.map_iSup]
  refine congrArg F.bd (iSup_congr fun t => ?_)
  rw [OrderIso.map_inf, ← (F.ren g).val_model,
    FamSym.twist_model, FamSym.model_free, FamSym.rep, k]

omit [AxisAPI] [Scene F] in
private theorem below {d} (hd : 0 ≤ d) (h : s ≤ 0) : F.free.paint d (A.point s) ≤ F.free := by
  have h' : (A.point s).toScore ≤ Score.constant 0 :=
    (A.point_const 0) ▸ (A.point_mono h)
  simpa using F.free.paint_upper hd (A.finiteStep_point s).bounded h'

omit [AxisAPI] [BasicAPI] [Scene F] [F.Sound] in
private theorem bound (E G : Degree F.Generic)
    {p q : ℝ} {x} (hx : G x ≠ ⊥)
    (h : G x + p + (G x + q) ≤ E x + G x) (z) :
    G.netR z x + p + q ≤ E.profit z := by
  rw [← Degree.net_zero E x, E.net_shift 0 z] at h
  have a := h.trans (add_le_add (add_le_add (E.net_le_profit z x) le_rfl) le_rfl)
  rw [← G.coe_of_ne_bot hx] at a
  simp only [sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at a
  unfold Degree.netR
  linarith only [a]

variable [RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
    [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]

theorem probe (hsweep : F.Swept) (i)
    (a : ∀ j, F.Good (A.cut j)) (b : ∀ j, F.Good (B.cut j))
    (ha : Apart A.cut B.cut) :
    Probe (F.free.axis i) A B := by
  intro s t hs ht hs0 ht0 x hx z
  obtain ⟨d,e,d₁,e₁,hd,he,hde⟩ := two D i
  let M := F.free.paint d (A.point s)
  let N := F.free.paint e (B.point t)
  have hm : M ≤ F.free := below hd hs0
  have hn : N ≤ F.free := below he ht0
  have km : Near d F.free M := F.free.near_paint hd (A.finiteStep_point s).bounded
  have kn : Near e F.free N := F.free.near_paint he (B.finiteStep_point t).bounded
  have kap : Apart M N := ((ha.imp (fixed he)).symm.imp (fixed hd)).symm
  have g : Glue d e M N (M ⊓ N) := by
    refine ⟨?_, ?_⟩
    · simpa only [inf_eq_left.mpr hm] using (Near.refl M).inf kn he
    · simpa only [inf_eq_right.mpr hn] using km.inf (Near.refl N) hd
  have cg := F.ord.charges_glue hde km kn g
  rw [F.ax.charges_free, add_zero] at cg
  refine (bound ((M ⊓ N).axis i) _ hx ?_ z).trans ?_
  · rw [axis_glue hde km kn g]
    exact add_le_add (bonus a hd d₁ s x) (bonus b he e₁ t x)
  rw [Degree.profit_eq_callPayoff, law hsweep i hm hn kap cg, convolve_comm, Fintype.sum_prod_type]
  have left := cap_call a hd d₁ hs
  have right := cap_call b he e₁ ht
  simp_rw [Degree.profit_eq_callPayoff] at left right
  refine (call_sum (v := marginal (F.free.axis i) A)
    (N.axis i).hn_l1 (M.axis i).hn_l1 (fun _ => Degree.hn_l1 _) left _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [convolve_comm]
  exact call_sum (v := marginal (F.free.axis i) B)
    (Degree.hn_l1 _) (N.axis i).hn_l1 (fun _ => Degree.hn_l1 _) right _

theorem bare (hsweep : F.Swept) (hl : F.Localized) : BareProduct F.Generic := by
  have good {x} (h : F.Good x) : ∀ j, F.Good ((FlagChain.two x).cut j) := by
    intro j
    fin_cases j
    · exact F.ax.good_bot
    · exact h
    · exact F.ax.good_top
  have fix (x : F.Generic) (g : Sym) (h : g • x = x) :
      g • (FlagChain.two x).cut = (FlagChain.two x).cut := by
    funext j
    fin_cases j
    · exact (F.ren g).generic.map_bot
    · exact h
    · exact (F.ren g).generic.map_top
  refine bare_of_rk_inf_le hsweep hl fun x y ha hx hy => ?_
  exact (probe hsweep true (good hx) (good hy) (((ha.imp (fix y)).symm.imp (fix x)).symm)).rank
    (finite (F.ax.good_inf hx hy))

end OAI.NumberTheory.Langlands.BlochKato.Warp
