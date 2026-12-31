module

public import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeGain

/-!
# Capturing first-axis lengths by generators

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

variable {n : F} {i : Bool} {u : ℝ}

omit [F.Sound] in
theorem Span.cut (hs : F.Span i u n) (r : D.pr) :
    F.Span i (u + D.deg r i) (F.cut r n) := by
  intro w a ha h
  obtain ⟨p,q,hp,hq,ep,eq,k⟩ := hs (w - D.deg r) ha (by rw [Pi.sub_apply]; linarith)
  refine ⟨p,q,hp,hq,ep,eq,?_⟩
  dsimp only
  rw [F.cut_comm p r, F.cut_comm q r, ← OrderIso.map_sup, F.ell_cut]
  exact k

theorem Small.generate (hx : F.Small n) (w) :
    ∃ m ≤ n, F.ell w n m = 0 ∧ F.Generated w m := by
  obtain ⟨p,hp⟩ := hx
  have h : F.cut (-p) n ≤ F.scalar 0 := by
    rw [F.cut_le_iff, neg_neg, F.cut_scalar, add_zero]; exact hp
  obtain ⟨m,hm,e,sp⟩ := F.valid.generate h (w - D.deg p)
  have le := (F.cut_le_iff ..).mpr hm
  refine ⟨F.cut p m, le, ?_, ⟨⟨p, le.trans hp⟩, fun i => ?_⟩⟩
  · rw [← F.cut_cut_neg p n, F.ell_cut]; exact e
  · simpa using Span.cut (sp i) p

theorem Small.capture (hn : F.Small n) {a c}
    (h : c < (F.band i a n ⊥).toReal) :
    ∃ b, ∃ m ≤ n, F.Generated (wp i a b) m ∧ c < (F.band i a m ⊥).toReal := by
  by_cases hc : c < 0
  · obtain ⟨m,hm,-,gen⟩ := hn.generate (wp i a 0)
    exact ⟨0,m,hm,gen,hc.trans_le ENNReal.toReal_nonneg⟩
  by_contra! no
  apply h.not_ge
  rw [← ENNReal.le_ofReal_iff_toReal_le (F.band_finite i a hn _).ne (not_lt.mp hc)]
  obtain ⟨p,hp⟩ := id hn
  rw [band_mean, (F.unary_ell ..).mean_eq hp, peak]
  refine iSup_le fun b => ?_
  obtain ⟨m,hm,e,gen⟩ := hn.generate (wp i a b)
  have k := (ENNReal.le_ofReal_iff_toReal_le (F.band_finite i a gen.small ⊥).ne
    (not_lt.mp hc)).mpr (no b m hm gen)
  rw [band_mean, (F.unary_ell ..).mean_eq (hm.trans hp), peak] at k
  rw [(F.ell _).congr_left e ((F.ell _).zero hm)]
  exact (iSup_le_iff.mp k) b

namespace Model

variable (M : F.Model) (i : Bool)

theorem capture {x a c} (h : c < M.ribbon i x a) :
    ∃ y ≤ x, F.Good y ∧ ↑(c - rk y*a) ≤ M.charge i y := by
  obtain ⟨b,m,hm,gen,e⟩ := (M.small.mono inf_le_left).capture h
  refine ⟨F.gen m, (F.gen_gc _ _).mpr (hm.trans inf_le_right), gen.good, ?_⟩
  have hs : F.Span i a m := by simpa using gen.span i
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hs.lb (hm.trans inf_le_left) le_rfl)
  linarith

theorem charge_bdd :
    ∃ C : ℝ, ∀ x, F.Actual x → M.charge i x ≤ ↑C := by
  obtain ⟨p,hp,-,hi⟩ := M.bounds
  refine ⟨D.deg p i, fun x hx => (charge_mono hi i x).trans
    ((charge_line_le _ i hx).trans (EReal.coe_le_coe_iff.mpr ?_))⟩
  exact mul_le_of_le_one_right (D.deg_nonneg hp i) ((rk_mono le_top).trans_eq F.rk_top)

theorem ribbon_rate {x} (hx : F.Actual x) : Rate (M.ribbon i x) (rk x) := by
  conv => rhs; rw [← hx.eq, ← top_inf_eq (F.gen (F.rep x)), ← F.basic.gen_model M, ← gen_inf]
  exact F.rate i (M.small.mono inf_le_left)

/-- Good approximation from below with charge control in one axis. -/
theorem improve {x} (hx : F.Actual x) {ε} (he : 0 < ε) :
    ∃ y ≤ x, F.Good y ∧ dist y x < ε ∧ M.charge i x ≤ M.charge i y + ↑ε := by
  obtain ⟨C,k⟩ := M.charge_bdd i
  have l := (M.ribbon_rate i hx).tendsto.sub
    ((tendsto_const_nhds (x := C+ε)).div_atTop tendsto_id)
  rw [sub_zero] at l
  obtain ⟨a,ha,h⟩ := ((eventually_gt_atTop 0).and
    (l.eventually_const_lt (sub_lt_self (rk x) he))).exists
  rw [id_eq, ← sub_div, lt_div_iff₀ ha] at h
  obtain ⟨y,hy,g,b⟩ := M.capture i (sub_lt_self (M.ribbon i x a) he)
  refine ⟨y,hy,g,?_, (M.charge_le i x a).trans (le_trans ?_ (add_le_add_left b _))⟩
  · rw [dist_eq_rdist, rdist_of_le hy, ← mul_lt_mul_iff_left₀ ha]
    linarith [EReal.coe_le_coe_iff.mp (b.trans (k y g.1))]
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [mul_le_mul_of_nonneg_right (rk_mono hy) ha.le]

theorem charge_approx {x} (hx : F.Actual x) :
    ∃ y : ℕ → F.Generic, ∃ c : ℕ → EReal, Tendsto y atTop (𝓝 x) ∧
      Tendsto c atTop (𝓝 (M.charge i x)) ∧
      ∀ n, y n ≤ x ∧ F.Good (y n) ∧ c n ≤ M.charge i (y n) := by
  obtain ⟨ε,-,he,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose y h g d k using fun n => M.improve i hx (he n)
  refine ⟨y, fun n => M.charge i x + ↑(-ε n), ?_, ?_, fun n => ⟨h n,g n,?_⟩⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) l)
  · have t := (EReal.continuousAt_add (p := (M.charge i x, ↑(-(0:ℝ)))) (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr l.neg))
    simpa [Function.comp_def] using t
  · exact (add_le_add_left (k n) _).trans (by rw [add_assoc, ← EReal.coe_add]; simp)

end Model

theorem dense_good (F : Fam D) [F.Sound] : Dense {x | F.Good x} := by
  intro x
  refine F.dense_gen.induction_on x isClosed_closure fun m => ?_
  obtain ⟨y,_,l,-,h⟩ := F.free.charge_approx false (F.actual_gen m)
  exact mem_closure_of_tendsto l (.of_forall fun n => (h n).2.1)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
