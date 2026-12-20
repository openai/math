module
public import OAI.NumberTheory.BSD.C02.Angle.Guide

import OAI.NumberTheory.RankCircuits.Cash

/-!
# Budgets from asymptotic geometry

The track packing and the two band endpoints here are explicitly
chosen at level n. The track budget uses only aggregate packet
estimates. They can afford a logarithmic loss in track size due
to `Scale.slow`.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open Packet Filter Topology

@[expose] public def finalC (c : Constants) := c.C + 2

namespace Asymptote

variable {K : NF} {s : Scale} (P : Stamp K s) (c : Constants)
variable {S : Finset K.Pl}
variable {J L lam : ℝ}

private abbrev R (n : ℕ+) := (rails n).R
private abbrev η (n : ℕ+) := (R n)⁻¹
private def prec (n : ℕ+) := Real.sqrt (R n)

private lemma r_ge (n) : 1 ≤ R n :=
  (show (1 : ℝ) ≤ 10^6 by norm_num).trans (rails n).wide

private lemma prec_ge (n) : 1 ≤ prec n :=
  by simpa only [prec, Real.sqrt_one] using Real.sqrt_le_sqrt (r_ge n)

private lemma tends_r : Tendsto R divF atTop := rails_widen.mono_left divF_le_atTop
private lemma tends_prec : Tendsto prec divF atTop := Real.tendsto_sqrt_atTop.comp tends_r
private lemma tends_eta : Tendsto η divF (𝓝 0) := tends_r.inv_tendsto_atTop

private lemma ev_slow : ∀ᶠ n in divF, (rails n).Slow n :=
  rails_slow.filter_mono divF_le_atTop

private lemma tends_poly : Tendsto (fun n => (prec n)^6 / (n : ℝ)) divF (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ tends_eta
  filter_upwards [ev_slow] with n hn
  have p : 0 < R n := zero_lt_one.trans_le (r_ge n)
  rw [show 6 = 2 * 3 from rfl, pow_mul, prec, Real.sq_sqrt p.le, η, ← one_div,
      div_le_div_iff₀ (by positivity) p, ← pow_succ, one_mul]
  exact hn.panel_pow

private lemma r_small : ∀ᶠ n in divF,
    R n ≤ n ∧ R n ≤ (prec n)^6 := by
  filter_upwards [ev_slow] with n hn
  have p := r_ge n
  refine ⟨le_trans ?_ hn.panel_pow, ?_⟩
  · simpa using pow_le_pow_right₀ p (show 1 ≤ 4 from by decide)
  · rw [show 6 = 2*3 from rfl, pow_mul, prec, Real.sq_sqrt (zero_le_one.trans p)]
    simpa using pow_le_pow_right₀ p (show 1 ≤ 3 from by decide)

private lemma thick {a : ℝ} (h : 0 < a) :
    ∀ᶠ n in divF, (1 : ℝ)/n ≤ η n * a := by
  filter_upwards [r_small, tends_poly.eventually (ge_mem_nhds h)] with n hr ha
  unfold η
  cash only [hr.2,ha,r_ge n, show (0 : ℝ) < n by positivity]

private def band (P : Stamp K s) (a b : ℝ) : RankCircuits.Band :=
  if h : 0 < a ∧ a < b then ⟨a,b,h.1,h.2⟩ else ⟨P.lo,P.hi,P.lo_pos,P.lo_lt_hi⟩

private def bandAt (c : ℝ) (n : ℕ+) :=
  band P ((1+c*η n)*P.lo) ((1-c*η n)*P.hi)

private abbrev inner (P : Stamp K s) := bandAt P 4

private abbrev outer (P : Stamp K s) := bandAt P (-4)

private lemma band_lim (c : ℝ) :
    Tendsto (fun n => (bandAt P c n).a) divF (𝓝 P.lo) ∧
    Tendsto (fun n => (bandAt P c n).b) divF (𝓝 P.hi) ∧
    ∀ᶠ n in divF, (bandAt P c n).a = (1+c*η n)*P.lo ∧
      (bandAt P c n).b = (1-c*η n)*P.hi := by
  have a := ((tends_eta.const_mul c).const_add 1).mul_const P.lo
  have b := ((tends_eta.const_mul c).const_sub 1).mul_const P.hi
  simp only [mul_zero, add_zero, sub_zero, one_mul] at a b
  have e : ∀ᶠ n in divF, (bandAt P c n).a = (1+c*η n)*P.lo ∧
      (bandAt P c n).b = (1-c*η n)*P.hi := by
    filter_upwards [a.eventually (lt_mem_nhds P.lo_pos),
      a.eventually_lt b P.lo_lt_hi] with n ha hb
    rw [bandAt, band, dite_eq_left ⟨ha,hb⟩]; exact ⟨rfl,rfl⟩
  exact ⟨a.congr' (e.mono fun _ h => h.1.symm), b.congr' (e.mono fun _ h => h.2.symm), e⟩

private lemma ev_collar : ∀ᶠ n in divF,
    Collar P.lo P.hi (η n) n (inner P n) (outer P n) ∧
    (outer P n).b ≤ 2 * (outer P n).a := by
  obtain ⟨a,b,o⟩ := band_lim P (-4)
  filter_upwards [thick P.lo_pos, thick one_pos, o, (band_lim P 4).2.2,
    b.eventually_lt (a.const_mul 2) P.hi_lt,
    tends_eta.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with n h₁ h₂ o i r s
  rw [mul_one] at h₂
  refine ⟨⟨⟨inv_pos.mpr (zero_lt_one.trans_le (r_ge n)),s⟩,P.lo_pos,h₁,h₂,
    ⟨i.1.ge,i.2.le⟩, ?_⟩, r.le⟩
  simp only [outer, o.1, o.2, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨le_rfl,le_rfl⟩

private lemma ell_lim (k) : Tendsto (fun n => (bandAt P k n).ell) divF (𝓝 P.t.B.band.ell) := by
  have q := (band_lim P k).2.1.div (band_lim P k).1 P.lo_pos.ne'
  rw [show P.hi / P.lo = Real.exp P.t.B.band.ell by rw [Stamp.hi,Stamp.lo,
    inv_div_inv, Band.exp_ell]] at q
  simpa only [Real.log_exp] using! q.log (Real.exp_pos _).ne'

private lemma mu_lim : Tendsto (fun n => (outer P n).mu) divF
    (𝓝 (P.t.B.band.upper - P.t.B.band.lower)) := by
  obtain ⟨a,b,-⟩ := band_lim P (-4)
  have q := (a.inv₀ P.lo_pos.ne').sub
    (b.inv₀ (P.lo_pos.trans P.lo_lt_hi).ne')
  rw [Stamp.hi, Stamp.lo, inv_inv, inv_inv] at q
  exact q

/-! ### Track widths and counts -/

private def width (J : ℝ) (n : ℕ+) :=
  ((n : ℝ) / feed grid s n) * (P.xi / J)

private lemma width_pos (pos : 0 < P.xi) (hJ : 0 < J) (n) : 0 < width P J n :=
  mul_pos (div_pos (by positivity) (feed_pos ..)) (div_pos pos hJ)

private lemma width_tiny (pos : 0 < P.xi) (hJ : 0 < J) :
    ∀ᶠ n in divF, width P J n ≤ η n / 100 := by
  have t := (tendsto_pow_div_feed grid s (k := 2) (by decide)).mul_const (P.xi / J)
  rw [zero_mul] at t
  filter_upwards [r_small, t.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))]
    with n hr ht
  rw [η, ← one_div, div_right_comm, le_div_iff₀ (zero_lt_one.trans_le (r_ge n))]
  apply (mul_le_mul_of_nonneg_left hr.1 (width_pos P pos hJ n).le).trans
  unfold width
  apply le_trans _ ht
  exact le_of_eq (by ring)

private lemma feed_upper (s : Scale) :
    ∀ᶠ n in divF, feed grid s n ≤ (n : ℝ)^104 * s.M n := by
  filter_upwards [ev_slow, (tendsto_feed grid s).eventually (eventually_ge_atTop 1)]
    with n hn hl
  apply (show feed grid s n ≤ feed grid s n ^ 2 by cash only [hl]).trans
  rw [feed_sq, batches_cast]
  have hc : (Fintype.card (grid n).slot : ℝ) ≤ n := Nat.cast_le.mpr hn.icard
  apply (div_le_self (by positivity) (by norm_num)).trans
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

private def logmax (J : ℝ) (n : ℕ+) :=
  Real.log (8*J/P.xi) + 105 * Real.log n + Real.log (s.M n)

private lemma tends_logmax (J : ℝ) :
    Tendsto (fun n => logmax P J n / n) divF (𝓝 0) := by
  simp only [logmax, add_div, mul_div_assoc]
  have logn : Tendsto (fun n : ℕ+ => Real.log n / n) divF (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_real
  have z := ((tendsto_real.const_div_atTop (Real.log (8*J/P.xi))).add
    (logn.const_mul 105)).add s.slow
  simpa only [mul_div_assoc, mul_zero, add_zero] using z

private lemma count_bound (pos : 0 < P.xi) (hJ : 0 < J) :
    ∀ᶠ n : ℕ+ in divF, ∀ l : ℝ, 0 < l → l ≤ n → ∀ p : ℕ+,
      (p : ℝ) ≤ 2 * R n / (width P J n / l) →
      Real.log ((p : ℝ) + 3) ≤ logmax P J n := by
  filter_upwards [r_small, feed_upper s] with n hr hf
  intro l hl ln p hp
  have hn : (0:ℝ) < n := by positivity
  have pl : (1:ℝ) ≤ p := by exact_mod_cast p.pos
  have w := width_pos P pos hJ n
  have f := feed_pos grid s n
  rw [logmax, show (105:ℝ) = ((105 : ℕ) : ℝ) by norm_num,
    ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    _ ≤ 4 * (p : ℝ) := by cash only [pl]
    _ ≤ 4 * (2*n / (width P J n / n)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply hp.trans
      have r := zero_lt_one.trans_le (r_ge n)
      gcongr
      exact hr.1
    _ = (8*J/P.xi) * n * feed grid s n := by
      unfold width; field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)

/-! ### Normalized budget majorants -/

private def fees (n : ℕ+) : ℝ :=
  P.order n / n * (outer P n).mu *
    (Real.log (P.N.val n) / n + c.overhead P.basis / n +
     (P.order n / n) *
       (2*P.t.F.R + c.C * Real.log (2 / (outer P n).ell)) +
     c.C * (prec n ^ 6 / n) / (outer P n).ell)

private def core : ℝ :=
  P.t.B.M *
    (P.N.w + P.t.B.h * (2*P.t.F.R + c.C * Real.log (2 / P.t.B.band.ell)))

private lemma tends_fees (h : P.Good S) :
    Tendsto (fees P c) divF (𝓝 (core P c)) := by
  have el := P.t.B.band.ell_pos
  have cost := ((((tendsto_const_nhds (x := (2:ℝ))).div (ell_lim P (-4)) el.ne').log
    (by positivity)).const_mul c.C).const_add (2*P.t.F.R)
  have z := (h.tendsto.mul (mu_lim P)).mul <|
    ((P.N.tendsto.add (tendsto_real.const_div_atTop (c.overhead P.basis))).add
      (h.tendsto.mul cost)).add
        ((tends_poly.const_mul c.C).div (ell_lim P (-4)) el.ne')
  rw [add_zero, mul_zero, zero_div, add_zero] at z
  exact z

private def deficit (n : ℕ+) (v : ℝ) : ℝ :=
  P.t.F.deg * (Real.log 2 / n) +
    (P.order n / n) * ((outer P n).ell - (1-8*η n) * (inner P n).ell) +
    P.t.F.deg * (P.order n / n) * Real.exp (-prec n) +
    P.t.F.deg * (v / n)

private lemma tends_deficit (h : P.Good S) (J) :
    Tendsto (fun n => deficit P n (logmax P J n)) divF (𝓝 0) := by
  have save := (tends_eta.const_mul 8).const_sub 1
  have loss := h.tendsto.mul ((ell_lim P (-4)).sub (save.mul (ell_lim P 4)))
  let d : ℝ := P.t.F.deg
  have err := (h.tendsto.const_mul d).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp tends_prec)
  have z := ((((tendsto_real.const_div_atTop (Real.log 2)).const_mul d).add loss).add err).add
    ((tends_logmax P J).const_mul d)
  simp only [mul_zero, sub_zero, one_mul, sub_self, add_zero] at z
  exact z

private def target : ℝ :=
  P.t.B.M *
    (P.N.w + P.t.B.h * (finalC c * (P.t.F.R + Real.log (2 / P.t.B.band.ell))))

private lemma strict : 0 ≤ core P c ∧ core P c < target P c := by
  have w := P.N.w_nonneg
  have pos := P.t.B.pos
  have m := P.t.B.M_pos
  have r := P.t.F.R_nonneg
  have l := P.t.B.band.log_pos
  have big := c.large
  unfold core target finalC
  refine ⟨?_, ?_⟩
  · have : 0 < c.C := by cash
    positivity
  · gcongr
    cash only [big,l,r]

private def len (J L lam : ℝ) (n : ℕ+) : ℝ :=
  (1+4*η n) * (eps J * ((1/lam) * (L*P.xi)))

private lemma budget_lim (h : P.Good S) (W J L lam : ℝ) :
    ∀ᶠ n in divF,
      fees P c n + W * len P J L lam n * deficit P n (logmax P J n) ≤ target P c := by
  have tl := (((tends_eta.const_mul 4).const_add 1).mul_const
    (eps J * ((1/lam) * (L*P.xi)))).const_mul W
  have z := (tends_fees P c h).add (tl.mul (tends_deficit P h J))
  rw [mul_zero, add_zero] at z
  exact z.eventually (ge_mem_nhds (strict P c).2)

/-- For a guide with chosen parameters, budget*l/n² is precisely
the expression in terms of normalized fee and deficit. -/
private lemma budget_eq {n : ℕ+} {l : ℝ} (lp : 0 < l) (W : ℝ) (G : Guide P n)
    (bo : G.band = (outer P n).scale l)
    (bi : G.inner = (inner P n).scale l)
    (save : G.save = 1-8*η n) (g : G.g = prec n)
    (t : G.t = length (eps J) (η n) (P.T n L lam) l) :
    G.budget c W * l =
      (n : ℝ)^2 * (fees P c n + W * len P J L lam n *
        deficit P n (Real.log ((G.p : ℝ) + 3))) := by
  have np : (0:ℝ) < n := by positivity
  have ln : G.t * l = n * len P J L lam n := by
    rw [t, length, div_mul_cancel₀ _ lp.ne', Stamp.T, len]
    ring
  have fee : G.req.fee c G.g * l = (n : ℝ)^2 * fees P c n := by
    simp only [Request.fee, Sleeve.req, bo, g, PNat.mk_coe,
      RankCircuits.Band.mu_scale _ lp, RankCircuits.Band.ell_scale _ lp, fees]
    field_simp
  have de : gross G.req G.inner G.save - G.req.yield (G.p+2) G.g =
      n * deficit P n (Real.log ((G.p : ℝ) + 3)) := by
    have side : (0 : ℝ) < P.N.val n := Nat.cast_pos.mpr (P.N.pos n)
    simp only [gross, Request.yield, Sleeve.req, bo, bi, g, save, PNat.mk_coe,
      RankCircuits.Band.ell_scale _ lp, Nat.cast_add, Nat.cast_ofNat, deficit,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) side.ne']
    rw [add_assoc (G.p : ℝ), show (2:ℝ)+1 = 3 by norm_num]
    field_simp
    ring
  rw [Guide.budget, add_mul, fee, mul_right_comm _ _ l, mul_assoc W _ l, ln, de]
  ring

private def bill (J : ℝ) (n : ℕ+) : ℝ :=
  (1 + 6 * eps J) * width P J n * ((n : ℝ)^2 * target P c)

private lemma prepared (h : P.Good S)
    {W : ℝ} (hw : 0 ≤ W) (hj : 2 ≤ J) (hl : 0 < L) (hlam : 0 < lam) :
    ∀ᶠ n in divF, Prepared P n c W J L lam (bill P c J n) := by
  have jp : 0 < J := by cash
  have ep := eps_pos jp
  have pp := h.pos
  have tp := lt_of_le_of_lt (strict P c).1 (strict P c).2
  filter_upwards [
    budget_lim P c h W J L lam, ev_collar P, ev_slow,
    count_bound P pp jp, width_tiny P pp jp,
    tends_eta.eventually (ge_mem_nhds (by positivity : 0 < eps J/1000)),
    h.tendsto.eventually (lt_mem_nhds P.t.B.pos)] with n bl collar slow count wed tiny ord
  have wp := width_pos P pp jp n
  refine ⟨by unfold bill; positivity, fun j => ?_⟩
  let l : ℝ := (rails n).L j
  have lp : 0 < l := by unfold l; positivity
  have ln : l ≤ n := Nat.cast_le.mpr (slow.L_le j)
  have l1 : 1 ≤ l := by unfold l; exact_mod_cast ((rails n).L j).pos
  obtain ⟨p,narrow,num⟩ := (rails n).spacing ep (eps_le hj) tiny (div_pos wp lp)
    ((div_le_self wp.le l1).trans wed)
  obtain ⟨co,ratio⟩ := collar
  have tt : 0 < P.T n L lam := by unfold Stamp.T; positivity
  let G : Guide P n :=
    { band := (outer P n).scale l
      ratio := by
        rw [RankCircuits.Band.a_scale _ lp, RankCircuits.Band.b_scale _ lp, mul_left_comm]
        exact mul_le_mul_of_nonneg_left ratio lp.le
      pos := Nat.cast_pos.mp (by
        change (0:ℝ) < _
        cash only [ord, show (0:ℝ) < n by positivity])
      e := eps J
      θ := width P J n / l
      p := p
      inner := (inner P n).scale l
      save := 1 - 8 * η n
      subset := (co.slice (wedge 0 1) lp).subset
      bounds := (co.slice (wedge 0 1) lp).bounds
      t := length (eps J) (η n) (P.T n L lam) l
      nonneg := (length_pos ep co.small.1 tt lp).le
      g := prec n
      precision := prec_ge n }
  refine ⟨G, fun i x hs => ?_, ?_⟩
  · have fp := feed_pos grid s n
    have wide : 0 < D grid s n J L lam := by unfold D; positivity
    exact wedge_served co narrow wide (by unfold width Stamp.T D; field_simp; rfl) hs
  have budget : G.budget c W * l ≤ (n : ℝ)^2 * target P c := by
    rw [budget_eq P c (J := J) (L := L) (lam := lam) lp W G rfl rfl rfl rfl rfl]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ bl
    have hlen : 0 ≤ len P J L lam n := by have := co.small.1; unfold len; positivity
    unfold deficit
    gcongr
    exact count l lp ln p num
  have dp : 0 < G.step := (rails n).step_pos p.pos
  have du : G.step * l ≤ (1+6*eps J)*width P J n := by
    rw [← le_div_iff₀ lp, mul_div_assoc]
    exact narrow.spacing.2
  calc
    _ = (G.step*l) * (G.budget c W * l) := by dsimp only [l]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left budget (mul_pos dp lp).le).trans
      (mul_le_mul_of_nonneg_right du (by positivity))

private lemma fee_eq : P.fee (finalC c) = P.t.X.mult * (P.xi * target P c) := by
  unfold Stamp.fee Target.price target
  ring

private lemma allot_lim (hj : 2 ≤ J) :
    Tendsto (fun n => allot P n (bill P c J n) / (feed grid s n / J))
      divF (𝓝 ((1 + 6 * eps J) * P.fee (finalC c))) := by
  have ratio : Tendsto (fun n => 2 * (rails n).coeff) divF (𝓝 1) := by
    have z := ((tends_eta.const_add 1).div
      (((tends_eta.const_mul 2).const_sub 1).const_mul 2) (by norm_num)).const_mul 2
    norm_num at z
    exact z
  have jp : 0 < J := by cash
  have z := (ratio.mul_const (1 + 6 * eps J)).mul
    (P.t.X.tendsto_mult.mul_const (P.xi * target P c))
  rw [one_mul, ← fee_eq] at z
  apply z.congr
  intro n
  simp only [allot, bill, width, Stamp.baseCount]
  have fp := feed_pos grid s n
  field_simp
  rw [feed_sq]
  field_simp

/-- Track preparedness and final budget for a list of stamps. -/
public theorem eventual {ι : Type} [Fintype ι] (P : ι → Stamp K s)
    (h : ∀ i, (P i).Good S)
    {W : ℝ} (hw : 0 ≤ W) (hj : 2 ≤ J) (hl : 0 < L) (hlam : 0 < lam)
    {δ} (hδ : 0 < δ) :
    ∀ᶠ n in divF, ∃ b : ι → ℝ,
      (∀ i, Prepared (P i) n c W J L lam (b i)) ∧
      ∑ i, allot (P i) n (b i) ≤
        feed grid s n / J * ((1 + 1/J) * (∑ i, (P i).fee (finalC c)) + δ) := by
  have price := tendsto_finsetSum Finset.univ (fun i _ => allot_lim (P i) c hj)
  rw [← Finset.mul_sum] at price
  have jp : 0 < J := by cash
  have nonneg : 0 ≤ ∑ i, (P i).fee (finalC c) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [fee_eq]
    have ht := strict (P i) c
    exact mul_nonneg (P i).t.X.mult_nonneg (mul_nonneg (h i).pos.le (ht.1.trans ht.2.le))
  have hi := lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_right (show 1+6*eps J ≤ 1+1/J by cash unfold [eps]) nonneg) hδ
  filter_upwards [eventually_all.mpr (fun i => prepared _ c (h i) hw hj hl hlam),
    price.eventually (ge_mem_nhds hi)] with n g bd
  refine ⟨_, g, ?_⟩
  rw [← Finset.sum_div, div_le_iff₀' (div_pos (feed_pos ..) jp)] at bd
  exact bd

end BSD.C02.Angle.Asymptote
