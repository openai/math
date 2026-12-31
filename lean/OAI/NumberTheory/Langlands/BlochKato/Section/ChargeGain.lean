module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper

/-!
# Concavity above generating width

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

theorem Rate.concave_step {f : ℝ → ℝ} {s c a b : ℝ} (h : Rate f s)
    (conc : ∀ x d : ℝ, c < x → 0 < d → f (x + d + d) + f x ≤ f (x+d) + f (x+d))
    (mono : Monotone f) (ha : c ≤ a) (hb : a ≤ b) :
    (b-a)*s ≤ f b - f a := by
  have strict {x d : ℝ} (hx : c < x) (hd : 0 < d) : d*s ≤ f (x+d)-f x := by
    rw [← neg_le_neg_iff, ← mul_neg]
    refine h.neg.step hd.le x _ fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have p : c < x + n*d :=
        hx.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hd.le))
      linarith [conc _ _ p hd]
  obtain rfl | ab := hb.eq_or_lt
  · simp
  have l : Tendsto (fun x => b - x) (𝓝[>] a) (𝓝 (b-a)) :=
    tendsto_const_nhds.sub nhdsWithin_le_nhds
  refine le_of_tendsto (l.mul_const s) ?_
  filter_upwards [Ioo_mem_nhdsGT ab] with x hx
  have e := strict (ha.trans_lt hx.1) (sub_pos.mpr hx.2)
  rw [add_sub_cancel] at e
  exact e.trans (sub_le_sub_left (mono hx.1.le) _)

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- A spanning family in one axis. -/
abbrev Span := SpansDir F.ell (fun p => F.cut p)

theorem ell_cut_rep (w p n x) :
    F.ell w (F.cut p n) (F.rep x) = F.ell (w - D.deg p) n (F.rep x) := by
  simpa [cut_rep] using F.ell_cut w p n (F.rep x)

theorem band_cut_rep (i a p n x) :
    F.band i a (F.cut p n) (F.rep x) = F.band i (a - D.deg p i) n (F.rep x) := by
  simpa [cut_rep] using F.band_cut i a p n (F.rep x)

theorem band_rep_mono (i n x) : Monotone (fun a => F.band i a n (F.rep x)) := by
  intro a b h
  obtain ⟨p,hp,e⟩ := D.axis i (sub_nonneg.mpr h)
  simpa only [band_cut_rep, e, wp_self, sub_sub_cancel] using
    (F.band i b).mono_left (z := F.rep x) (F.cut_le hp n)

variable {F} {n : F} {i : Bool} {u a d : ℝ}

theorem Span.conc (hs : F.Span i u n) (ha : u < a) (hd : 0 < d) (x b) :
    F.ell (wp i (a+d+d) b) n (F.rep x) + F.ell (wp i a b) n (F.rep x) ≤
    F.ell (wp i (a+d) b) n (F.rep x) + F.ell (wp i (a+d) b) n (F.rep x) := by
  let w := wp i (a+d+d) b
  obtain ⟨p,q,hp,hq,ep,eq,h⟩ := hs w hd (by unfold w; rw [wp_self]; linarith)
  have l := (F.ell w).cross (F.cut p n) (F.rep x) (F.cut q n) (F.rep x)
  simp only [w,inf_idem,sup_idem,ell_cut_rep,ep,eq,wp_sub,add_sub_cancel_right,sub_zero] at l
  refine le_trans (add_le_add ((F.ell w).mono_left_zero h) ?_) l
  have bnd : F.cut p (F.cut q n) ≤ F.cut p n ⊓ F.cut q n :=
    le_inf ((F.cut p).monotone (F.cut_le hq n)) (F.cut_le hp _)
  refine le_trans ?_ ((F.ell w).mono_left bnd)
  simp only [w,ell_cut_rep,ep,eq,wp_sub,add_sub_cancel_right,sub_zero,le_refl]

/-- Band growth bound from below, exact on spanning families. -/
theorem Span.growth (hs : F.Span i u n) (hn : F.Small n) (x)
    {b} (ha : u ≤ a) (hb : a ≤ b) :
    (b-a) * gap (F.gen n) (F.gen (F.rep x)) ≤
      (F.band i b n (F.rep x)).toReal - (F.band i a n (F.rep x)).toReal := by
  refine Rate.concave_step (F.tendsto_gen i hn _) ?_ ?_ ha hb
  · intro c d hc hd
    have lim := fun t => F.tendsto_band i t hn (F.rep x)
    refine le_of_tendsto_of_tendsto ((lim _).add (lim _)) ((lim _).add (lim _)) ?_
    filter_upwards [eventually_ge_atTop 0] with v hv
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hv
    rw [← ENNReal.toReal_add (hn.finite _ _).ne (hn.finite _ _).ne,
      ← ENNReal.toReal_add (hn.finite _ _).ne (hn.finite _ _).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(hn.finite _ _).ne,(hn.finite _ _).ne⟩) (hs.conc hc hd x v)
  · intro c d h
    exact ENNReal.toReal_mono (F.band_finite i d hn _).ne (F.band_rep_mono i n x h)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Charge gain by adjoining generated families

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

variable {n : F} {M N : F.Model} {i : Bool} {x y : F.Generic} {u a : ℝ}

namespace Model

omit [F.Sound] in
theorem ribbon_gap (M : F.Model) (h : x ≤ y) (i a) :
    M.ribbon i y a - M.ribbon i x a =
      (F.band i a (M.val ⊓ F.rep y) (F.rep x)).toReal := by
  rw [sub_eq_iff_eq_add, ribbon, ribbon, ← ENNReal.toReal_add
      (M.band_fin i a y _) (M.band_fin i a x _),
      ← Gap.add _ (inf_le_inf le_rfl (F.rep_mono h)) bot_le,
      inf_comm _ (F.rep x), inf_comm _ (F.rep y), Gap.inf_diag]

omit [F.Sound] in
theorem filled (h : M ≤ N) (hn : N.val ≤ M.sect x ⊤) :
    N.val = F.bd (M.val ⊔ (N.val ⊓ F.rep x)) := by
  rw [sect_top] at hn
  change M.val ≤ N.val at h
  rw [inf_comm, ← sup_inf_assoc_of_le _ h, bd_inf, N.closed, inf_eq_right.mpr hn]

theorem charge_filled (h : M ≤ N) (hn : N.val ≤ M.sect x ⊤)
    (hx : F.Actual x) (i) :
    N.charge i x = M.charge i x + ↑(N.charges i - M.charges i) := by
  rw [charges_sub h, charge_add h i hx]
  nth_rw 2 [filled h hn]
  rw [F.beta_bd_left, sup_comm, Gap.sup]

end Model

private theorem gain_inside (hs : F.Span i u n) (hn : n ≤ M.val)
    (ha : u ≤ a) (hx : F.Actual x) :
    M.charge i x +
      ↑((F.band i a n (F.rep x)).toReal - a*(rk (x ⊔ F.gen n) - rk x)) ≤
        M.charge i (x ⊔ F.gen n) := by
  let y := x ⊔ F.gen n
  change _ + ↑(_ - a * (rk y - _)) ≤ M.charge i y
  refine le_of_tendsto_of_tendsto
    (add_limit (M.tendsto_charge i hx) tendsto_const_nhds
      (M.charge_ne_top i x) (EReal.coe_ne_top _))
    (M.tendsto_charge i (show F.Actual y from hx.sup (F.actual_gen n))) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [EReal.coe_le_coe_iff]
  have g : gap (F.gen n) x = rk y - rk x := by
    unfold y gap
    rw [inf_comm]
    linarith [Ranked.rk_sup_add_rk_inf x (F.gen n)]
  have h := hs.growth (M.small.mono hn) x ha hb
  rw [hx.eq, g] at h
  have k : (F.band i b n (F.rep x)).toReal ≤ M.ribbon i y b - M.ribbon i x b := by
    rw [M.ribbon_gap le_sup_left]
    exact ENNReal.toReal_mono (M.band_fin i b y _)
      ((F.band i b).mono_left (le_inf hn (F.le_rep_of le_sup_right)))
  linarith

/-- Charge gain. The estimate also works in a quotient section: one can
fill out the model on the denominator, changing numerator and denominator
charges by the same amount. -/
theorem Span.gain (hs : F.Span i u n) (sm : F.Small n) (hn : n ≤ M.sect x ⊤)
    (ha : u ≤ a) (hx : F.Actual x) :
    M.charge i x +
      ↑((F.band i a n (F.rep x)).toReal - a*(rk (x ⊔ F.gen n) - rk x)) ≤
        M.charge i (x ⊔ F.gen n) := by
  let N := Model.of (M.val ⊔ n) (M.small.sup sm) (M.large.mono le_sup_left)
  have h : M ≤ N := (Model.le_def ..).mpr (le_sup_left.trans (F.le_bd _))
  have hN : N.val ≤ M.sect x ⊤ := by
    rw [← M.bd_sect]
    refine F.bd.monotone (sup_le ?_ hn)
    rw [Model.sect_top]
    exact le_sup_left.trans (F.le_bd _)
  have k := gain_inside (M := N) hs (le_sup_right.trans (F.le_bd _)) ha hx
  rw [Model.charge_filled h hN hx, Model.charge_filled h
      (hN.trans (Model.sect_mono le_rfl le_sup_left le_rfl)) (hx.sup (F.actual_gen n)),
      add_right_comm] at k
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp k

variable (F) in
/-- Small spanning family in both axes. -/
structure Generated (w : Width) (n : F) : Prop where
  small : F.Small n
  span (i : Bool) : F.Span i (w i) n

theorem Span.lb (hs : F.Span i u n) (hn : n ≤ M.val) (ha : u ≤ a) :
    ↑((F.band i a n ⊥).toReal - a*rk (F.gen n)) ≤ M.charge i (F.gen n) := by
  simpa [M.charge_bot, F.rep_bot] using gain_inside hs hn ha F.actual_bot

theorem Generated.good {w} (hs : F.Generated w n) : F.Good (F.gen n) := by
  obtain ⟨p,h⟩ := hs.small
  have hn : n ≤ (F.line (-(p:D))).val := by rw [val_line, neg_neg]; exact h
  exact ⟨F.actual_gen n, fun i => (F.free.charge_finite_iff _ i (F.actual_gen n)).mpr
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ((hs.span i).lb hn le_rfl))⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
