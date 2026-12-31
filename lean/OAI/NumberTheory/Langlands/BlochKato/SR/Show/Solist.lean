module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Strings
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.SR.Pulp
import Mathlib.Tactic.LinearCombination

/-!
# Endpoint assay

SR §26, saturation by an edited room with
horizontal fill + long band of negative-pitch legs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show.Launch

open EN Lab _root_.MeasureTheory
open scoped GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open Filter

/-! ## Clip rewards -/

variable (s : Solo T) {N : ℕ+}

/-- Area-free leak charge for a vertical ticket. -/
private def debt (x : s.A.g.X s.kit) : s.A.s.Ticket N → ℝ
  | .inl j => (s.ray * s.A.s.d)^2 * s.A.leak (!s.o) x (5*j.1.val)
  | .inr _ => 0

private lemma avg_debt (x : s.A.g.X s.kit) (N : ℕ+) :
    ∑ y, s.A.s.w N 0 y * debt s x y = s.tax x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [debt, Stakes.w, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Solo.tax, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

variable {s} {δ : ℝ} {x : s.A.g.X s.kit} {u : T.Rep s.kit}

private lemma fresh (h : s.Score N δ x u) (y : s.A.s.Ticket N) (j) :
    let k := ticket s y
    (2*s.α - δ) * (s.h.core j).area ≤ (clip s y).feedback s.ray k u j (s.ν N j) ∧
    (clip s y).feedback s.ray k u j (s.C N) =
      (s.voice N j).grad u (s.C N) := by
  have silent (g) (ne : ∀ k, g ≠ (s.r N).stake true k) :
      ((s.r N).chord true y).grad u g = 0 := by
    cases y
    · rw [h.plays.active, ite_eq_right (ne _)]
    · rw [h.plays.vacancy]; rfl
  constructor
  · simp only [Clip.feedback, ticket]
    rw [h.plays.vacancy, silent _ (by nofun)]
    simp
    exact h.discrepancy j
  · simp only [Clip.feedback, ticket]
    rw [h.plays.vacancy, silent _ (by nofun), h.plays.echoLeg_cross j (by nofun)]
    simp
    rfl

private lemma erased (h : s.Score N δ x u) (y : s.A.s.Ticket N) (j) :
    (-(s.ray * temp s y)) *
      (clip s y).feedback s.ray (ticket s y) u j ((s.r N).stake true (stick s y)) =
      (s.h.core j).area * ((s.ray * temp s y)^2 - debt s x y) := by
  rcases y with k | b
  · simp only [Clip.feedback, ticket, temp, stick, debt]
    rw [h.plays.vacancy, h.plays.active, ite_eq_left rfl, Bool.xor_true,
        h.plays.echoLeg_cross j (by nofun)]
    erw [h.unused]
    simp
    ring
  · simp [debt, temp]

private lemma wage (ha : 0 < s.α) (h : s.Score N δ x u) (y : s.A.s.Ticket N) :
    s.h.yield * (s.α^2 - 4*s.α*δ - debt s x y) ≤
      ∑ j, (clip s y).pay s.ray (ticket s y) u j := by
  calc
    _ ≤ s.h.yield * (-(3*s.α^2) - 2*s.α*δ - debt s x y) +
          2*s.α * ∑ j, (s.voice N j).grad u (s.C N) := by
        linear_combination (2*s.α) * h.aux
    _ = ∑ j, ((s.h.core j).area * (-(3*s.α^2) - 2*s.α*δ - debt s x y) +
          2*s.α * (s.voice N j).grad u (s.C N)) := by
        rw [Harvest.yield, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Clip.pay]
      have ne : s.ν N j ≠ s.C N := by nofun
      have w : (clip s y).w j = test3 (s.ν N j) (s.C N) ((s.r N).stake true (stick s y))
          (2*s.α) (2*s.α) (-(s.ray * temp s y)) := rfl
      have b : (clip s y).bill = 6*s.α^2 + (s.ray * temp s y)^2 := rfl
      rw [w, sum_test3 ne (by nofun) (by nofun), erased h, (fresh h y j).2, b]
      linear_combination (2*s.α) * (fresh h y j).1

private lemma collect {Y : Type} [Fintype Y] (w f : Y → ℝ) (hw : ∑ y, w y = 1)
    (a b c : ℝ) : a * (b * (c - ∑ y, w y * f y)) =
      ∑ y, a * w y * (b * (c - f y)) := by
  nth_rw 1 [← one_mul c]
  rw [← hw, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma claim (ha : 0 < s.α) {R} (c : s.Concert R δ) (h : s.Score N δ x u)
    (d : Band s.poster N s.ray x u) {C} (cap : Ceiling (s.r N) u C) :
    (s.A.s.P * (s.A.s.vac * s.fill *
      (s.h.yield * (s.α^2 - 4*s.α*δ - s.tax x)))) / s.ray ≤ C := by
  have hc := d.audition cap d.quiet (ticket := ticket s)
    (fun _ _ e => congrArg Prod.snd e) (valid s ha c h d)
  rw [quiet_spectral, sub_zero] at hc
  apply le_trans _ hc
  apply div_le_div_of_nonneg_right _ (ray_pos s ha).le
  apply mul_le_mul_of_nonneg_left _ s.A.s.p_pos.le
  calc
    _ = ∑ y, (Tickets (s.r N)).w (ticket s y) *
        (s.h.yield * (s.α^2 - 4*s.α*δ - debt s x y)) := by
      simp only [ticket, joint_w]
      rw [← avg_debt s x N]
      exact collect _ _ (s.A.s.lotto N 0).mass _ _ _
    _ ≤ _ := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (wage ha h y) ((Tickets (s.r N)).nonneg _)

/-! ## Slope bound -/

private def load {t : ℝ} (h : Harvest T.music true t) (b : Bool) :=
  ∑ j, bill b (h.pod j).f

/-- Weight choices. Vertical load ≤ 1+ε/2, horizontal ≤ ε/2.
The ray yield in the HS bound is then very close to the maximal 1/(a*b).
Launch price does not scale with the horizontal axis and so can be paid. -/
private structure Scales (s : Solo T) (a b χ ε : ℝ) : Prop where
  apos : 0 < a
  ale : a ≤ 1
  bpos : 0 < b
  ble : b ≤ 1
  horiz : a * (s.A.s.P * (s.A.s.vac * s.fill)) = 1 / s.α
  vert : b * s.h.yield = 1 / s.t
  load : a * load s.h false + b * load s.h true ≤ 1 + ε
  grit : s.h.grit ≤ ε/8
  price : -(ε/8) ≤ a*b*χ

private lemma scales_claim {g a b χ ε C : ℝ} (ha : 0 < s.α) (h : Scales s a b χ ε)
    (c : (s.A.s.P * (s.A.s.vac * s.fill * (s.h.yield * g))) / s.ray ≤ C) :
    g / s.α^2 ≤ a*b*C := by
  have t := s.h.pos
  calc
    _ = ((1 / s.α) * (1 / s.t) * g) / s.ray := by
      rw [Solo.ray]
      field_simp
    _ = a*b*((s.A.s.P * (s.A.s.vac * s.fill * (s.h.yield * g))) / s.ray) := by
      rw [← h.horiz, ← h.vert]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left c (mul_pos h.apos h.bpos).le

variable {a b χ ε R : ℝ}

private lemma no_slope [Assay.Law] (run : s.A.toVenue.Good) (g : s.A.Capital)
    (ha : 0 < s.α) (ep : 0 < ε) (ele : ε ≤ 1/4)
    (tiny : (4*s.α + 1)*δ ≤ s.α^2 * ε/8)
    (c : s.Concert R δ) (price : s.A.Buys s.o s.poster.edit χ)
    (h : Scales s a b χ ε) (hx : dist x (s.A.g.o _) ≤ 2*R) :
    ¬ ((s.A.edited s.o s.poster.edit).mix a b).SlopeLe x (2-ε) := by
  intro slope
  obtain ⟨N, cap⟩ := rounds s.poster g price (by positivity) h.grit
    h.apos h.ale h.bpos h.ble slope
  have z := c.score price.valid N x hx _ (Arena.sees_rep x)
  have q := scales_claim ha h (claim ha c z
    ⟨run, g.gates _ price.valid .., z.plays, c.room⟩ cap)
  have lo : 1 - ε/8 ≤ (s.α^2 - 4*s.α*δ - s.tax x) / s.α^2 := by
    apply (le_div_iff₀ (by positivity : 0 < s.α^2)).mpr
    linarith only [tiny, c.penalty x hx]
  have cancel (v : ℝ) : a*b*(v / (4*a*b)) = v/4 := by
    have a := h.apos
    have b := h.bpos
    field_simp
  rw [mul_sub, cancel] at q
  linarith only [lo, q, h.price, ep, mul_le_mul_of_nonneg_right ele ep.le]

private lemma upper (g : s.A.Capital) (v : s.poster.edit.Valid)
    (base : (s.A.G s.o).Capped (bound n m)) (b : Bool) (x) :
    side (s.A.edited s.o s.poster.edit) b x -
        side (s.A.edited s.o s.poster.edit) b (s.A.g.o _) ≤
      side ((s.A.G s.o).d s.kit) b x +
        (if b then 0 else s.fill * s.A.s.vac * s.A.s.P *
          s.A.axis s.o s.poster.edit.axis x) +
        load s.h b * dist x (s.A.g.o _) := by
  have center : s.A.delta s.o s.poster.edit b (s.A.g.o _) = 0 := by
    simp [Arena.delta, Arena.axis, Arena.relative, Arena.relativeM, Arena.collect,
      show limUnder T.U.f (fun _ => (0:ℝ)) = 0 from tendsto_const_nhds.limUnder_eq]
  rw [g.cost _ v, g.cost _ v, center, show side ((s.A.G s.o).d _) b (s.A.g.o _) = 0
      from base.zero _ _, add_zero, sub_zero, Arena.delta]
  have eqn : s.A.relative s.o b s.poster.edit.age s.poster.edit.rel x = 0 :=
    g.relative_zero _ _ le_rfl zero_short _
  rw [eqn, add_zero, ← add_assoc]
  apply add_le_add le_rfl
  rw [load, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have t := g.priv s.o b (s.poster.edit.meter j)
    (v.nonneg (.some j)) (v.short _) (v.priv j)
  have p := t.lip x (s.A.g.o _)
  rw [t.center, sub_zero] at p
  apply le_trans (le_abs_self _)
  change _ ≤ bill b (s.h.pod j).f * 1 * _ at p
  rw [mul_one] at p
  exact p

private lemma squall [Assay.Law] (st : s.A.Stable) (g : s.A.Capital)
    (ha : 0 < s.α) (ep : 0 < ε) (ele : ε ≤ 1/4)
    (tiny : (4*s.α + 1)*δ ≤ s.α^2 * ε/8)
    (c : s.Concert R δ) (price : s.A.Buys s.o s.poster.edit χ)
    (h : Scales s a b χ ε) :
    Squall ((s.A.G s.o).d _) (s.A.g.o _) (s.A.flame s.o s.l s.α) a b ε R := by
  have base (o) : (s.A.G o).Capped (bound n m) := by
    cases o
    · exact st.capped
    · exact st.capped.flip
  refine ⟨(s.A.edited s.o s.poster.edit).mix a b, (base s.o).mem _, fun x hx => ⟨hx, ?_⟩,
    fun _ => no_slope st.toGood g ha ep ele tiny c price h⟩
  rw [DegreePair.mix_apply _ h.apos h.bpos, DegreePair.mix_apply _ h.apos h.bpos]
  have fl : s.A.flame s.o s.l s.α x =
      (a * (s.A.s.P * (s.A.s.vac * s.fill))) * s.A.axis s.o s.poster.edit.axis x := by
    rw [Arena.flame, h.horiz, one_div_mul_eq_div]
  rw [fl]
  have H := upper g price.valid (base s.o) false x
  have V := upper g price.valid (base s.o) true x
  simp [side] at H V
  have ha := h.apos
  have hb := h.bpos
  linear_combination a*H + b*V + dist x (s.A.g.o _) * h.load

/-! ## Choosing parameters -/

open scoped Topology

private lemma small (k : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t*k ≤ δ := by
  have lim : Tendsto (fun t => t*k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [show (𝓝 (0:ℝ)) = 𝓝 (0*k) by simp]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const k)
  exact lim.eventually (ge_mem_nhds p)

private lemma vertical (T : Screen B S) {t} (tp : 0 < t) (cut L : ℝ) (ep : 0 < ε) :
    ∃ (h : Harvest T.music true t) (b : ℝ),
      h.belt.hi ≤ -cut ∧ L ≤ h.yield ∧ h.grit ≤ ε/8 ∧
      0 < b ∧ b ≤ 1 ∧ b * bound n m ≤ ε/2 ∧
      b * h.yield = 1 / t ∧ b * load h true ≤ 1 + ε/2 := by
  obtain ⟨b,bp,bu,bt,bL⟩ :
      ∃ b, 0 < b ∧ b ≤ 1 ∧ b * bound n m ≤ ε/2 ∧ b * (t*L) ≤ 1 := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    exact Eventually.and self_mem_nhdsWithin
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
        ((small _ (by positivity)).and (small _ zero_lt_one)))
  have u : 1 < 1 + ε/2 := by linarith
  obtain ⟨h, area, y, gr, c⟩ := T.music.podRich.harvest true tp
    (max 0 cut) (le_max_left ..)
    (show 0 < (1 + ε/2)/(b*t) by positivity)
    (show 0 < 1/(1+ε/2) by positivity)
    ((div_lt_one (by positivity)).mpr u) (δ := ε/8) (by positivity)
  have yc : h.yield = 1/(b*t) := y.trans (by field_simp)
  refine ⟨h,b, le_trans (show h.belt.hi ≤ -(max 0 cut) from c) (neg_le_neg (le_max_right ..)),
    ?_, gr, bp, bu, bt, ?_, ?_⟩
  · rw [yc, le_div_iff₀ (by positivity)]
    linarith only [bL]
  · rw [yc]
    field_simp
  · have e : load h true ≤ h.area*t := by
      rw [Harvest.area, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (h.pod j).load
    apply (mul_le_mul_of_nonneg_left e bp.le).trans
    rw [area]
    exact le_of_eq (by field_simp)

private lemma fill (s : Stakes) {α} (hα : 0 < α) (ap : 0 < a) (big : 2/(a*α) ≤ s.P) :
    ∃ u : unitInterval, a * (s.P * (s.vac * u)) = 1/α := by
  have hp := s.p_pos
  have vp : 0 < s.vac := lt_of_lt_of_le (by norm_num) s.vac_ge
  have prod : 1 ≤ s.P * (a*α) * s.vac := by
    rw [div_le_iff₀ (by positivity)] at big
    exact le_trans (by norm_num) (mul_le_mul big s.vac_ge (by norm_num) (by positivity))
  exact ⟨⟨1 / (s.P * (a*α) * s.vac), by positivity, div_le_one_of_le₀ prod (by positivity)⟩,
    by simp only; field_simp⟩

theorem lead [Assay.Law] {Y : Sky T} (y : Y.Ready) (cue : Y.Cue) : Y.Lead := by
  intro o l α hp ε ep ele R rp
  obtain ⟨δ, dp, tiny⟩ : ∃ δ, 0 < δ ∧ (4*α+1)*δ ≤ α^2 * ε/8 := by
    exact ⟨(α^2 * ε/8) / (4*α+1), by positivity, (mul_div_cancel₀ _ (by positivity)).le⟩
  obtain ⟨t,tp,cut,L,hc⟩ := cue o l α hp R rp δ dp
  obtain ⟨h,b,c,yl,gr,bp,bu,bt,yv,bv⟩ := vertical T tp cut L ep
  obtain ⟨pr, ax, works⟩ := hc h c yl
  obtain ⟨M,mx⟩ := finite h
  let χ := launchPrice h (T.spotlight o l) M
  obtain ⟨a,ap,au,atiny,ah,pc⟩ :
      ∃ a, 0 < a ∧ a ≤ 1 ∧ a * bound n m ≤ ε/2 ∧ a * load h false ≤ ε/2 ∧
        a * (-(b*χ)) ≤ ε/8 := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0:ℝ))
    exact Eventually.and self_mem_nhdsWithin
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
        ((small _ (by positivity)).and ((small _ (by positivity)).and (small _ (by positivity)))))
  refine ⟨a,b,ap,bp, by linarith only [bt, atiny], ?_⟩
  filter_upwards [works, y.P.eventually (eventually_ge_atTop (2/(a*α)))] with p concert big
  obtain ⟨u,hu⟩ := fill (Y.A p).s hp ap big
  let s : Solo T := ⟨Y.A p, o, l, α, t, h, pr, ax, u⟩
  have v : a*load h false + b*load h true ≤ 1+ε := by linarith only [ah,bv]
  have scale : Scales s a b χ ε :=
    ⟨ap,au,bp,bu,hu,yv,v,gr,by linarith only [pc]⟩
  exact squall (y.arena p) (y.capital p) hp ep ele tiny (concert u)
    (buy s hp (y.prices p) mx) scale

end OAI.NumberTheory.Langlands.BlochKato.SR.Show.Launch

/-!
# Three runs in a tightness test

Numerical accounting, Paper 9 SR §34. Use three separate applications
of the audition inequality:
* opening: horizontal vacancy / vertical stake j
* step: horizontal stake (j+1) / vertical vacancy
* close: both terminal stake K

Always answer each possible lottery outcome of these types (including
all duplicate ticket indices). Unlike a thinning procedure to match
frequencies, here the step's gain gets its full higher probability. In
the vertical leakage comparisons we can absorb adverse actual horizontal
losses on the opening by favorable actual losses on the step; the
adverse **ordinary** horizontal losses are charged to the mirror
experiment.

The close run's total gain can be scaled back up by a bounded factor
thanks to the terminal odds.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show.Run

open Finset

abbrev Middle (s : Stakes) (m : ℕ) := ↥(Ico m s.K)
abbrev Copy (N : ℕ+) := Fin N.val

variable {I : Type} [Fintype I] (s : Stakes) (area : I → ℝ)

/-- Reward on one trial, summed over audition regions. -/
def winnings (f : I → ℝ) : ℝ := ∑ i, s.P * area i * f i / (1/2)

variable {m : ℕ} {N : ℕ+}

/-- Gains of the three runs, with actual ticket frequencies. -/
def opening (a : Middle s m × Copy N → I → ℝ) : ℝ :=
  ∑ z, (s.vac * (s.π z.1 / N)) * winnings s area (a z)

def step (b : Middle s m × Copy N → I → ℝ) : ℝ :=
  ∑ z, ((s.π (z.1+1 : ℕ) / N) * s.vac) * winnings s area (b z)

def closing (c : Copy N × Copy N → I → ℝ) : ℝ :=
  ∑ z, (s.π s.K / N * (s.π s.K / N)) * winnings s area (c z)

variable {area}

private lemma vp : 0 < s.vac := lt_of_lt_of_le (by norm_num) s.vac_ge

private lemma pair_bound (hn : ∀ i, 0 ≤ area i)
    (a b : Middle s m × Copy N → I → ℝ) (pay : ℕ → ℝ)
    (h : ∀ z i, s.d * pay z.1.val ≤
      s.P * (s.π z.1 * a z i + s.π (z.1+1 : ℕ) * b z i)) :
    2 * s.vac * s.d * (∑ i, area i) * (∑ j ∈ Ico m s.K, pay j)
      ≤ opening s area a + step s area b := by
  have hv := vp s
  let single (z : Middle s m × Copy N) :=
    (2 * s.vac * s.d * (∑ i, area i) * pay z.1) / N
  calc
    _ = ∑ z, single z := by
      simp only [single, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
      rw [← Finset.mul_sum, ← sum_attach (Ico m s.K) pay]
      rfl
    _ ≤ _ := by
      rw [opening, step, ← Finset.sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      unfold single winnings
      rw [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := hn i
      linear_combination 2 * area i * s.vac / N * (h z i)

private lemma close_bound (hn : ∀ i, 0 ≤ area i)
    (c : Copy N × Copy N → I → ℝ) (pay : ℝ)
    (h : ∀ z i, s.d * pay ≤ s.P * (s.π s.K * c z i)) :
    2 * s.π s.K * s.d * (∑ i, area i) * pay ≤ closing s area c := by
  have p := s.π_pos s.K
  calc
    _ = ∑ _ : Copy N × Copy N,
        (2 * s.π s.K * s.d * (∑ i, area i) * pay) / (N*N : ℝ) := by
      simp [Copy]; field_simp
    _ ≤ _ := by
      rw [closing]
      refine sum_le_sum fun z _ => ?_
      rw [winnings, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv,
        Finset.sum_mul, Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := hn i
      linear_combination 2 * area i * s.π s.K / (N*N : ℝ) * (h z i)

private lemma combined (hn : ∀ i, 0 ≤ area i)
    {B : ℝ} (bpos : 0 ≤ B)
    {a b : Middle s m × Copy N → I → ℝ}
    {c : Copy N × Copy N → I → ℝ}
    (ha : opening s area a ≤ B) (hb : step s area b ≤ B) (hc : closing s area c ≤ B)
    (pay : ℕ → ℝ) (endPay : ℝ)
    (hp : ∀ z i, s.d * pay z.1.val ≤
      s.P * (s.π z.1 * a z i + s.π (z.1+1 : ℕ) * b z i))
    (hq : ∀ z i, s.d * endPay ≤ s.P * (s.π s.K * c z i)) :
    s.d * (∑ i, area i) * ((∑ j ∈ Ico m s.K, pay j) + endPay) ≤
      2 * B + 2 * Real.exp 10 * B := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · apply le_of_mul_le_mul_left _ (vp s)
    linear_combination (pair_bound s hn a b pay hp + ha + hb) / 2 +
      2 * B * s.vac_ge
  · have h := (div_le_iff₀ (by positivity)).mp s.terminal
    apply le_of_mul_le_mul_left _ (s.π_pos s.K)
    linear_combination (close_bound s hn c endPay hq + hc + B * h) / 2

/-- Sufficient reward conditions for paired trials at stake j. `x` and
`y` are actual vertical and horizontal losses at the common target
(in temperature units); `v` and `h` are ordinary leakages at the vertical
and horizontal stakes (unitless). -/
def Paired (d E : ℝ) (j : ℕ) (v h a b : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ y ∧ x ≤ y/50 + d * E * Real.exp (-10*j) ∧
    d * (0.45 * (0.5*d*v - x) - 0.95*y) ≤ a ∧
    d * (-0.95*x - 0.05 * (d*h - y)) ≤ b

def Last (d E : ℝ) (j : ℕ) (v h c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ y ∧ x ≤ y/50 + d * E * Real.exp (-10*j) ∧
    d * (0.45 * (0.5*d*v - x) - 0.05 * (d*h - y)) ≤ c

private def scrap (E : ℝ) (j : ℕ) :=
  (2 * Real.exp 10 * E) * (stakeW s.C j * Real.exp (-10*j))

private def pocket (E : ℝ) (v h : ℕ → ℝ) (j k : ℕ) :=
  0.225 * (stakeW s.C j * v j) - 0.05 * (stakeW s.C k * h k) - scrap s E j

variable {E : ℝ} {v h : ℕ → ℝ}

private lemma pair_pickup (e : 0 ≤ E) {j : ℕ} {a b : ℝ}
    (p : Paired s.d E j (v j) (h (j+1)) a b) :
    s.d * pocket s E v h j (j+1) ≤ s.P * (s.π j * a + s.π (j+1) * b) := by
  apply le_of_mul_le_mul_left _ s.dpos
  calc
    _ ≤ stakeW s.C j * a + stakeW s.C (j+1) * b := by
      obtain ⟨x,y,ypos,rel,ha,hb⟩ := p
      set W := stakeW s.C j
      set W' := stakeW s.C (j+1)
      have wp : 0 < W := stakeW.pos s.cpos _
      have wp' : 0 < W' := stakeW.pos s.cpos _
      have n : 0.959 * W ≤ 0.031 * W' := by
        linarith [stakeW.step_lower s.cpos j]
      have m : 0.45 * W + 0.95 * W' ≤ 2 * Real.exp 10 * W := by
        linarith [stakeW.step_lower s.cpos j, stakeW.step_upper s.cpos j]
      have := s.dpos
      unfold pocket scrap
      linear_combination W * ha + W' * hb + (0.45 * W + 0.95 * W') * s.d * rel +
        s.d * y * n + s.d ^ 2 * E * Real.exp (-10*j) * m
    _ = _ := by rw [← s.charge, ← s.charge]; ring

private lemma last_pickup (e : 0 ≤ E) {j : ℕ} {c : ℝ}
    (p : Last s.d E j (v j) (h j) c) :
    s.d * pocket s E v h j j ≤ s.P * (s.π j * c) := by
  apply le_of_mul_le_mul_left _ s.dpos
  calc
    _ ≤ stakeW s.C j * c := by
      obtain ⟨x,y,ypos,rel,hc⟩ := p
      set W := stakeW s.C j
      have wp : 0 < W := stakeW.pos s.cpos _
      have m : 0.45 ≤ 2 * Real.exp 10 := by linarith [Real.add_one_le_exp 10]
      have := s.dpos
      unfold pocket scrap
      linear_combination W * hc + 0.45 * W * s.d * rel +
        0.041 * W * s.d * ypos + s.d ^ 2 * W * E * Real.exp (-10*j) * m
    _ = _ := by rw [← s.charge]; ring

def tail (m : ℕ) (v : ℕ → ℝ) : ℝ := ∑ j ∈ Ico m (s.K+1), stakeW s.C j * v j

/-- Error bound for one orientation. -/
def debris (C E : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.exp 10 * E) * (2 * C / ((m:ℝ)+1))

private lemma buckle (hm : m ≤ s.K) (e : 0 ≤ E) (nn : ∀ j, j ≤ s.K → 0 ≤ h j) :
    0.225 * tail s m v - 0.1 * tail s m h - debris s.C E m ≤
      (∑ j ∈ Ico m s.K, pocket s E v h j (j+1)) + pocket s E v h s.K s.K := by
  have n (j) (hj : j ∈ Ico m (s.K+1)) : 0 ≤ stakeW s.C j * h j :=
    mul_nonneg (stakeW.pos s.cpos _).le (nn _ (Nat.le_of_lt_succ (mem_Ico.mp hj).2))
  have t1 : ∑ j ∈ Ico m s.K, stakeW s.C (j+1) * h (j+1) ≤ tail s m h := by
    rw [sum_Ico_add' (fun j => stakeW s.C j * h j)]
    exact sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (Nat.le_succ _) le_rfl) fun _ hj _ => n _ hj
  have t2 : stakeW s.C s.K * h s.K ≤ tail s m h :=
    single_le_sum n (mem_Ico.mpr ⟨hm, Nat.lt_succ_self _⟩)
  have err : ∑ j ∈ Ico m (s.K+1), scrap s E j ≤ debris s.C E m := by
    unfold scrap debris
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (stakeW.error s.cpos ..) (by positivity)
  unfold pocket
  rw [sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tail,
    sum_Ico_succ_top hm]
  rw [sum_Ico_succ_top hm] at err
  linear_combination err + 0.05 * (t1 + t2)

/-- If the three audition inequalities cap the gains and the rewards meet
their diagonal tests, then vertical tail leakage is controlled (with a
smaller adverse charge on horizontal leakage). -/
lemma control (hm : m ≤ s.K) (e : 0 ≤ E)
    (nn : ∀ j, j ≤ s.K → 0 ≤ h j)
    (hn : ∀ i, 0 ≤ area i) (long : 0 < ∑ i, area i)
    {B : ℝ} (bpos : 0 ≤ B)
    {a b : Middle s m × Copy N → I → ℝ}
    {c : Copy N × Copy N → I → ℝ}
    (ha : opening s area a ≤ B) (hb : step s area b ≤ B) (hc : closing s area c ≤ B)
    (pair : ∀ z i, Paired s.d E z.1.val (v z.1) (h (z.1+1 : ℕ)) (a z i) (b z i))
    (last : ∀ z i, Last s.d E s.K (v s.K) (h s.K) (c z i)) :
    0.225 * tail s m v - 0.1 * tail s m h ≤
      debris s.C E m + (2 * B + 2 * Real.exp 10 * B) / (s.d * ∑ i, area i) := by
  rw [add_comm, ← sub_le_iff_le_add]
  apply (buckle s hm e nn).trans
  rw [le_div_iff₀' (mul_pos s.dpos long)]
  exact combined s hn bpos ha hb hc _ _
    (fun z i => pair_pickup s e (pair z i))
    (fun z i => last_pickup s e (last z i))

lemma mirror {H V E : ℝ}
    (one : 0.225 * V - 0.1 * H ≤ E) (two : 0.225 * H - 0.1 * V ≤ E) :
    V ≤ 8 * E := by linarith

end OAI.NumberTheory.Langlands.BlochKato.SR.Show.Run

/-!
## The three duet auditions
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show.Probe

open Analysis.Langlands

open EN Lab _root_.MeasureTheory
open scoped GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

variable (s : Duet T) {N : ℕ+}

private def area (j) := (s.h.core j).area

/-- Reward for one ticket and slot, normalized by area. -/
private def wage (u : T.Rep T.nil) (a b : Bool) (k l : (s.r N).Stake) (j) :=
  (clip s a b k l).pay (1/2) (ticket s a b k l) u j / area s j

private def short (u : T.Rep T.nil) (k l : (s.r N).Stake) (j) (b : Bool) :=
  s.loss N u j k l b / area s j

/-- Horizontal (false) or vertical (true) ordinary leakage. -/
private def leak (b : Bool) (i : ℕ) :=
  s.A.leak (s.o ^^ b) s.seat (5*i)

section

variable {s} {u : T.Rep T.nil} {C : ℝ} (h : s.Score N C u)
include h

private lemma chord (k : (s.r N).Stake) (a b : Bool) (tag) :
    ((s.r N).chord b (select s a k)).grad u tag =
      if tag = (s.r N).stake b k then temp s a * (1 - leak s b k.1) else 0 := by
  cases a
  · simp only [select, temp, Bool.false_eq_true, ↓reduceIte]
    rw [h.plays.vacancy]
    simp
  · exact h.plays.active ..

private lemma wage_eq (a b : Bool) (k l : (s.r N).Stake) (j) :
    wage s u a b k l j =
      dw s a * (temp s a * leak s false k.1 - short s u k l j false) +
      cw s b * (1/2 * temp s b * leak s true l.1 - short s u k l j true) := by
  have dc : s.D N k ≠ s.C N l := by nofun
  have wd : (clip s a b k l).w j = test2 (s.D N k) (s.C N l) (dw s a) (cw s b) := rfl
  rw [wage, Clip.pay, wd, sum_test2 dc]
  simp only [Clip.feedback, ticket]
  rw [chord h, chord h, ite_eq_left rfl, ite_eq_right dc, h.plays.echoLeg_cross j (by nofun),
    chord h, chord h, ite_eq_right (Ne.symm dc), ite_eq_left rfl, h.plays.echoLeg_cross j (by nofun)]
  have pos := (s.h.core j).area_pos
  simp only [short, area, Duet.loss, clip, dw, cw, Duet.voice, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

private lemma loss (j) (k l : (s.r N).Stake) (near : k.1.val ≤ l.1.val + 1) :
    0 ≤ short s u k l j false ∧
    short s u k l j true ≤ short s u k l j false/50 +
      s.A.s.d * (C / s.A.s.d) * Real.exp (-10*l.1.val) := by
  have n := h.loss_nonneg j k l false
  have p := (s.h.core j).area_pos
  refine ⟨div_nonneg n p.le, ?_⟩
  unfold short area
  rw [mul_div_cancel₀ _ s.A.s.dpos.ne',
    div_right_comm, div_le_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne']
  linear_combination h.absorption j k l near + (19/1000) * n

private lemma pair (g : s.A.toVenue.Good) (k l : (s.r N).Stake) (j)
    (near : k.1.val ≤ l.1.val + 1) :
    Run.Paired s.A.s.d (C / s.A.s.d) l.1 (leak s true l.1) (leak s false k.1)
      (wage s u false true k l j) (wage s u true false k l j) := by
  obtain ⟨nn, e⟩ := loss h j k l near
  rw [wage_eq h, wage_eq h]
  refine ⟨_, _, nn, e, le_of_eq ?_, le_of_eq ?_⟩ <;>
    simp [dw, cw, temp, refrain, g.temp] <;> ring

private lemma last (g : s.A.toVenue.Good) (k l : (s.r N).Stake) (j)
    (near : k.1.val ≤ l.1.val + 1) :
    Run.Last s.A.s.d (C / s.A.s.d) l.1 (leak s true l.1) (leak s false k.1)
      (wage s u true true k l j) := by
  obtain ⟨nn, e⟩ := loss h j k l near
  rw [wage_eq h]
  refine ⟨_, _, nn, e, le_of_eq ?_⟩
  simp [dw, cw, temp, refrain, g.temp]
  ring

private lemma offset :
    0 ≤ probePrice s.h + (album s.poster N u).spectral + 1 := by
  have h' := h.spectral
  rw [album_spectral, probePrice, ← Finset.sum_add_distrib]
  apply le_trans _ (add_le_add (le_refl _) h')
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro j _
  have nn := (s.h.pod j).tile.nonneg
  rw [Spectrum.cost, Age.Score.I_self, Age.Score.Q]
  dsimp only [Duet.solo, Duet.ν, Duet.r]
  linear_combination mul_nonneg (Age.H_nonneg nn) (Age.V_nonneg nn)

private lemma upper {Bnd : ℝ} (c : s.Concert C)
    (d : Band s.poster N (1/2) s.seat u)
    (cap : Ceiling (s.r N) u (Bnd - probePrice s.h))
    {Z : Type} [Fintype Z] (a b : Bool) (k l : Z → (s.r N).Stake) (w : Z → ℝ)
    (inj : Function.Injective fun z => ticket s a b (k z) (l z))
    (chance : ∀ z, (Tickets (s.r N)).w (ticket s a b (k z) (l z)) = w z) :
    ∑ z, w z * Run.winnings s.A.s (area s) (wage s u a b (k z) (l z)) ≤ Bnd + 1 := by
  have hs := d.audition cap d.album inj (fun _ => valid s c h d a b _ _)
  simp_rw [chance] at hs
  refine le_trans ?_ (hs.trans (by linear_combination offset h))
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro z _
  rw [Run.winnings, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have pos : 0 < area s j := (s.h.core j).area_pos
  rw [wage, mul_assoc s.A.s.P, mul_div_cancel₀ _ pos.ne']
  exact le_of_eq (by ring)

end

variable {M : ℕ}

private def high (z : Run.Middle s.A.s M × Run.Copy N) : (s.r N).Stake :=
  (⟨z.1+1, Nat.succ_lt_succ (Finset.mem_Ico.mp z.1.prop).2⟩, z.2)

private def low (z : Run.Middle s.A.s M × Run.Copy N) : (s.r N).Stake :=
  (⟨z.1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp z.1.prop).2⟩, z.2)

private def fin (i : Run.Copy N) : (s.r N).Stake := (Fin.last _, i)

private lemma inject_high : Function.Injective (high s (N := N) (M := M)) := by
  rintro ⟨⟨i,hi⟩,k⟩ ⟨⟨j,hj⟩,l⟩
  simp [high]

private lemma inject_low : Function.Injective (low s (N := N) (M := M)) := by
  rintro ⟨⟨i,hi⟩,k⟩ ⟨⟨j,hj⟩,l⟩
  simp [low]

private lemma estimate {s : Duet T} {C Bnd} (nnC : 0 ≤ C) (nb : 0 ≤ Bnd)
    {u} (c : s.Concert C) (h : s.Score N C u)
    (d : Band s.poster N (1/2) s.seat u)
    (cap : Ceiling (s.r N) u (Bnd - probePrice s.h))
    (nn : ∀ j, 0 ≤ leak s false j)
    (mK : M ≤ s.A.s.K) (long : 0 < s.h.yield) :
    0.225 * Run.tail s.A.s M (leak s true) - 0.1 * Run.tail s.A.s M (leak s false) ≤
      Run.debris s.A.s.C (C / s.A.s.d) M +
        (2*(Bnd+1) + 2*Real.exp 10*(Bnd+1)) / (s.A.s.d * s.h.yield) := by
  refine Run.control s.A.s mK (div_nonneg nnC s.A.s.dpos.le) (fun j _ => nn j)
    (area := area s) (fun j => (s.h.core j).area_pos.le) long (by positivity)
    (N := N)
    (a := fun z => wage s u false true (high s z) (low s z))
    (b := fun z => wage s u true false (high s z) (low s z))
    (c := fun z => wage s u true true (fin s z.1) (fin s z.2))
    ?_ ?_ ?_ ?_ ?_
  · unfold Run.opening
    refine upper h c d cap false true (high s) (low s) _ ?_ ?_
    · exact fun _ _ e => inject_low s (Sum.inl.inj (congrArg Prod.snd e))
    · intro z
      change s.A.s.vac * (1-0) * (s.A.s.π z.1 / N) = _
      rw [sub_zero, mul_one]
  · unfold Run.step
    refine upper h c d cap true false (high s) (low s) _ ?_ ?_
    · exact fun _ _ e => inject_high s (Sum.inl.inj (congrArg Prod.fst e))
    · intro z
      change (s.A.s.π (z.1.val+1) / N) * (s.A.s.vac * (1-0)) = _
      rw [sub_zero, mul_one]
  · unfold Run.closing
    refine upper h c d cap true true (fun z : Run.Copy N × Run.Copy N => fin s z.1)
      (fun z => fin s z.2) _ ?_ ?_
    · intro z w e
      have ez : fin s z.1 = fin s w.1 := Sum.inl.inj (congrArg Prod.fst e)
      have ew : fin s z.2 = fin s w.2 := Sum.inl.inj (congrArg Prod.snd e)
      have p := congrArg Prod.snd ez
      have q := congrArg Prod.snd ew
      exact Prod.ext p q
    · exact fun _ => rfl
  · exact fun z j => pair h d.venue (high s z) (low s z) j le_rfl
  · exact fun z j => last h d.venue (fin s z.1) (fin s z.2) j (Nat.le_succ _)

/-! ## Tightness -/

open Filter
open scoped Topology

private def budget (n m : ℕ) := ((2*bound n m + 1)^2 + 4*1)/(4 * 1 * 1)

private def rent (T : Screen B S) :=
    (2*(budget n m+1) + 2*Real.exp 10*(budget n m+1)) / T.d

private lemma point [Assay.Law] {C} (nnC : 0 ≤ C) (c : s.Concert C)
    (v : s.A.toVenue.Good) (g : s.A.Capital) (price : s.A.toVenue.Prices)
    (nn : ∀ j, 0 ≤ leak s false j)
    (mK : M ≤ s.A.s.K) (long : 0 < s.h.yield) (grit : s.h.grit ≤ 1) :
    0.225 * Run.tail s.A.s M (leak s true) - 0.1 * Run.tail s.A.s M (leak s false) ≤
      Run.debris s.A.s.C (C / T.d) M + rent T / s.h.yield := by
  have buy := buy s v.toRunning price
  obtain ⟨N, cap⟩ := rounds s.poster g buy zero_lt_one grit
    zero_lt_one le_rfl zero_lt_one le_rfl (c.slope buy.valid)
  have h := c.score buy.valid N _ (Arena.sees_rep s.seat)
  have nnB : 0 ≤ budget n m := by unfold budget; positivity
  rw [rent, div_div]
  have e := estimate nnC nnB c h ⟨v, g.gates _ buy.valid .., h.plays, c.room⟩ cap nn mK long
  rw [v.temp] at e
  exact e

private lemma tiny (C E) :
    Tendsto (Run.debris C E) atTop (𝓝 0) := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have q := (t.const_div_atTop (2*C)).const_mul (2 * Real.exp 10 * E)
  unfold Run.debris
  simpa using q

private def trace (A : Arena T) (M : ℕ) (o : Bool) :=
  Run.tail A.s M (fun j => A.leak o (A.g.o T.nil) (5*j))

private lemma side_rate [Assay.Law] {Y : Sky T} (y : Y.Ready) (c : Y.Chorus)
    {ε : ℝ} (ep : 0 < ε) (o : Bool) :
    ∀ᶠ M in atTop, ∀ᶠ p in Y.U.f,
      0.225 * trace (Y.A p) M (o ^^ true) - 0.1 * trace (Y.A p) M (o ^^ false) ≤ ε := by
  have d := (y.arena 0).d_pos
  obtain ⟨cut,r⟩ := c.boundary
  obtain ⟨L, lp, Lgood⟩ : ∃ L, 0 < L ∧ rent T / L ≤ ε/2 := by
    have t := tendsto_id.const_div_atTop (rent T)
    exact ((eventually_gt_atTop (0:ℝ)).and (t.eventually (ge_mem_nhds (by positivity)))).exists
  obtain ⟨h, _, yl, gr, side⟩ := T.music.podRich.harvest false
    (show 0 < refrain T.d by unfold refrain; positivity)
    (max 0 cut) (le_max_left ..)
    (show 0 < 2*L by positivity) (show 0 < (1:ℝ)/2 by norm_num) (by norm_num) zero_lt_one
  obtain ⟨τ,C,nnC,perf⟩ := r o h
    ((le_max_right ..).trans (show max 0 cut ≤ h.belt.lo from side))
  have ye : h.yield = L := by rw [yl]; ring
  filter_upwards [(tiny Y.C (C/T.d)).eventually
    (ge_mem_nhds (show 0 < ε/2 by positivity))] with M hM
  filter_upwards [perf, y.K.eventually (eventually_ge_atTop M)] with p pc mK
  refine (point ⟨Y.A p, o, h, τ⟩ nnC pc (y.arena p).toGood (y.capital p) (y.prices p)
    (fun _ => c.nonneg ..) mK (show 0 < h.yield from ye.symm ▸ lp) gr).trans ?_
  change Run.debris (Y.A p).s.C _ _ + rent T / h.yield ≤ _
  rw [y.w,ye]
  exact (add_le_add hM Lgood).trans (add_halves ε).le

theorem tight [Assay.Law] {Y : Sky T} (y : Y.Ready) (c : Y.Chorus) :
    Y.Tight where
  smooth p o _ _ := c.smooth p o _
  tail ε ep := by
    have w := side_rate y c (show 0 < ε/8 by positivity)
    obtain ⟨l,one,two⟩ := ((w true).and (w false)).exists
    use l
    filter_upwards [one,two] with p h k o
    have e : 8*(ε/8) ≤ ε := by linarith
    cases o
    · exact (Run.mirror h k).trans e
    · exact (Run.mirror k h).trans e

end OAI.NumberTheory.Langlands.BlochKato.SR.Show.Probe

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

/-- Both endpoint assays. -/
theorem solist [Assay.Law] : Solist := by
  intro _ _ _ _ _ _ _ _ _ _ y
  exact ⟨Launch.lead y, Probe.tight y⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
