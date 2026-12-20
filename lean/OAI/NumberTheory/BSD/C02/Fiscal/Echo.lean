module
public import OAI.NumberTheory.BSD.C02.Fiscal.Path
public import OAI.NumberTheory.BSD.C02.Chime.Sensor
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Book a sensor

We book it at cutoff M*t according to an arbitrary constant nonnegative
degree penalty. It dominates its diagonal in the ledger, by histogram
degeneration. The diagonal is a wire. Its price covers the normalization,
even for positive penalty, since the cap is chosen generously.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Transcendence.Tensor Filter RankCircuits
open scoped Classical Topology

lemma val_face {t : ℕ+} (P : Rot.Warm t) {X : Type} [Finite X] {L : Layout Site X}
    {w : X → ℝ} (hw : L.IsScore w) {T U : X → ℂ}
    (hz : ∀ x, w x < 0 → T x = 0)
    (hu : ∀ x, U x = if w x = 0 then T x else 0) :
    P.val L U ≤ P.val L T := by
  have ne x (h : U x ≠ 0) : w x = 0 ∧ T x ≠ 0 := by
    simpa [hu] using h
  by_cases h : U = 0
  · exact (P.general.val_eq_bot.mpr h).trans_le bot_le
  have ht : T ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    exact Function.ne_iff.mpr ⟨x,(ne x hx).2⟩
  rw [← P.general.coe_real _ h, ← P.general.coe_real _ ht, WithBot.coe_le_coe, ← light_zero t U]
  refine Hist.warm_bound P h (.const L _) (fun g hg => ?_)
  have eq : g.slice L U = g.slice L T := by
    funext y
    by_cases hy : y ∈ g.mask L
    · rw [g.slice_on _ hy, g.slice_on _ hy]
      by_cases neg : ∃ i, w (y i) < 0
      · obtain ⟨i,hi⟩ := neg
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show U (y i) = 0 by rw [hu, ite_eq_right hi.ne]),
          Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)]
      push Not at neg
      have he : ∑ i, w (y i) = 0 :=
        (g.sum_eq hy hw).trans (Finset.sum_eq_zero fun _ _ => (ne _ (hg _)).1)
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg i)).mp he
      exact Finset.prod_congr rfl fun _ hi => (hu _).trans (ite_eq_left (hz' _ hi))
    · rw [g.slice_not _ hy, g.slice_not _ hy]
  rw [eq]
  simpa only [light_zero] using g.warm_le P (.const L 0) (fun i => (ne _ (hg i)).2)

variable {α : Type}

lemma beam_diag {X : Ix → Type} [∀ d, Finite (X d)]
    (p q : Site) (T U : BeamData α X X)
    (w : ∀ d, X d → ℝ)
    (hz : ∀ d a i j, w d i < w d j → T d a i j = 0)
    (hu : ∀ d a i j, U d a i j = if w d i = w d j then T d a i j else 0) :
    beam p q U ≤ beam p q T := by
  refine mint_le.mpr (test_of (.of_forall fun d P C => ?_))
  apply val_face P (((Layout.isScore_atom p (w d)).prod
    (Layout.isScore_atom q (fun j => -w d j))).prod (.const C.loc 0))
  · rintro ⟨⟨i,j⟩,k⟩ h
    simp only [add_zero] at h
    have g a := hz d a i j (by cash)
    simp [Post.total, g]
  · rintro ⟨⟨i,j⟩,k⟩
    simp only [add_zero, add_neg_eq_zero]
    split <;> rename_i h <;> simp [Post.total, hu, h]

lemma tendsto_cutoff : Tendsto (fun d => (d.M : ℝ)) tailF atTop := by
  intro s hs
  exact eventually_iff.mpr (Eventually.mono (p := fun M : ℕ+ => (M : ℝ) ∈ s) (tendsto_real hs) fun _ h => .of_forall fun _ => h)

abbrev axis (x : ℝ) : Base := Scene.xy x 0

lemma dist_axis (x y : ℝ) : dist (axis x) (axis y) = dist x y := by
  rw [← rho_loc]; exact step_iff_rho.mp (Scene.Step.core x y)

namespace Echo

open Lens NumberField

abbrev Cell (d : Ix) := Idx d.M d.t

lemma dim : SqrtDim Cell := by
  refine ⟨4,eventually_iff.mpr (.of_forall fun M => ?_)⟩
  filter_upwards [tendsto_real.eventually (eventually_ge_atTop (M + (1 : ℝ)))] with t ht
  simp only [Cell, Idx, Nat.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hs : 0 < Real.sqrt t := by positivity
  refine le_trans (Real.log_le_log (by positivity) (show _ ≤ (Real.sqrt t)^4 from ?_)) ?_
  · cash [Real.sq_sqrt (show 0 ≤ (t : ℝ) by positivity), (show 0 < (M : ℝ) by positivity)]
  rw [Real.log_pow]; norm_num; cash [Real.log_le_sub_one_of_pos hs]

lemma thin : Thin Cell := dim.thin

/-- Log loss factor log(1 − exp(−x)). -/
def knot (x : ℝ) := Real.log (1 - Real.exp (-x))

lemma knot_limit : Tendsto knot atTop (𝓝 0) := by
  unfold knot
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).log (by norm_num)

lemma remainder_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

lemma remainder_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  cash only [Real.add_one_le_exp (-x)]

lemma knot_le {x : ℝ} (hx : 0 < x) : knot x ≤ Real.log x :=
  Real.log_le_log (remainder_pos hx) (remainder_le x)

lemma knot_shift {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    knot (x+y) - knot x ≤ y / x := by
  have h₁ := remainder_pos hx
  have h₂ := remainder_pos (add_pos_of_pos_of_nonneg hx hy)
  rw [knot, knot, ← Real.log_div h₂.ne' h₁.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h₂ h₁)).trans
  rw [neg_add, Real.exp_add, Real.exp_neg x]
  have hx' := Real.add_one_le_exp x
  have hpos : 0 < Real.exp x - 1 := by cash
  have he : (1 - (Real.exp x)⁻¹ * Real.exp (-y)) / (1 - (Real.exp x)⁻¹) - 1 =
      (1 - Real.exp (-y)) / (Real.exp x - 1) := by field_simp; ring
  rw [he]
  gcongr
  · exact remainder_le y
  · cash

lemma log_geom {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    Real.log (∑ j : Fin n, Real.exp (j.val * -x)) = knot (n*x) - knot x := by
  have h := remainder_pos hx
  have h' := remainder_pos (mul_pos (show 0 < (n : ℝ) by positivity) hx)
  rw [knot, knot, ← Real.log_div h'.ne' h.ne', Fin.sum_univ_eq_sum_range
    (fun j => Real.exp (j * -x))]
  simp_rw [Real.exp_nat_mul]
  rw [geom_sum_eq (sub_pos.mp h).ne, ← Real.exp_nat_mul, mul_neg, ← neg_div_neg_eq]
  simp only [neg_sub]

lemma pool_geom (d : Ix) {x w c : ℝ} (hx : 0 < x) (hw : 0 < w) {u : Cell d → ℝ}
    (he : ∀ j, u j = w * (j.val * -x) + c) :
    pool w u = w * (knot ((d.M * d.t + 1 : ℝ)*x) - knot x) + c := by
  rw [pool_pos_width hw]
  simp_rw [he, add_div, mul_div_cancel_left₀ _ hw.ne', Real.exp_add, ← Finset.sum_mul]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ hw.ne',
    log_geom hx _ (by positivity)]
  simp

def fade (a : ℝ) (d : Ix) := knot ((d.M * d.t + 1 : ℝ) * (a / d.t))

lemma fade_limit {a : ℝ} (ha : 0 < a) : Tendsto (fade a) tailF (𝓝 0) := by
  apply knot_limit.comp
  refine tendsto_atTop_mono ?_ (tendsto_cutoff.atTop_mul_const ha)
  intro d
  cash [(show 0 < (d.t : ℝ) by positivity)]

def mid (b : Band) := (b.a + b.b) / 2

lemma a_le_mid (b : Band) : b.a ≤ mid b := by unfold mid; cash only [b.lt]

lemma mid_pos (b : Band) : 0 < mid b := b.pos.trans_le (a_le_mid b)

lemma wire_ge (b : Band) (t : ℕ+) :
    Real.log t - Real.log (mid b) ≤ wire b t := by
  have hm := mid_pos b
  change _ ≤ -knot (mid b / t)
  apply le_trans _ (neg_le_neg (knot_le (by positivity)))
  rw [Real.log_div hm.ne' (by positivity), neg_sub]

variable {K : Type} [Field K] (σ : Arch K) (z : Sensor K α) (lam : ℝ)

lemma cap_ge : (mid z.band)⁻¹ ≤ cap z := by
  have ha := z.band.pos
  have hb := z.band.pos'
  calc
    _ ≤ z.band.a⁻¹ := by simpa using one_div_le_one_div_of_le ha (a_le_mid z.band)
    _ ≤ 10 / z.band.a := by cash only [ha]
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

lemma cap_pos : 0 < cap z := (inv_pos.mpr (mid_pos _)).trans_le (cap_ge z)

def normalD (d : Ix) := normal d.t z

def score : GridScore Cell Cell :=
  fun d x => plusScore d.t z lam x.1 + minusScore d.t z x.2

lemma isGrid : IsGrid (score z lam) :=
  IsGrid.pair (fun d (i : Cell d) => plusScore d.t z lam i) (fun d (i : Cell d) => minusScore d.t z i)

def diagPool (d : Ix) := pool (2*z.size) (fun i => score z lam d (i,i))

lemma diag_ge (hs : 0 ≤ z.size) (hl : 0 ≤ lam) :
    Under (normalD z) (diagPool z lam) := by
  rcases hs.eq_or_lt with hs|hs
  · refine Under.of_eventually (.of_forall fun d => ?_)
    apply le_trans _ (le_pool (by rw [← hs, mul_zero]) _ (0 : Cell d))
    simpa [normalD, normal, score, plusScore, minusScore, ← hs] using mul_nonneg hl (cap_pos z).le
  let m := mid z.band
  have hm : 0 < m := mid_pos _
  let a := m + lam / (2*z.size)
  have ha : 0 < a := by unfold a; positivity
  have hfade : Under (fun _ => 0) (fun d => 2*z.size * fade a d) := by
    simpa using Under.of_limit' ((fade_limit ha).const_mul (2*z.size))
  have h := hfade.add (Under.refl (normalD z))
  simp only [zero_add] at h
  refine h.trans (Under.of_eventually (.of_forall fun d => ?_))
  have ht : 0 < (d.t : ℝ) := by positivity
  have hk : knot (a / d.t) - knot (m / d.t) ≤ lam / (2*z.size) / m := by
    rw [show a / d.t = _ from add_div _ _ _]
    exact (knot_shift (div_pos hm ht) (by positivity)).trans_eq (by field_simp)
  have hb : 2*z.size * (knot (a / d.t) - knot (m / d.t)) ≤ lam * cap z := by
    grw [hk, ← cap_ge z]
    change _ ≤ lam * m⁻¹
    cash only [hs]
  have he (j : Cell d) :
      score z lam d (j,j) = 2*z.size * (j.val * -(a/d.t)) + lam * cap z := by
    simp only [score, plusScore, minusScore, a, m, mid]
    cash only [hs, ht]
  unfold fade
  rw [diagPool, pool_geom d (div_pos ha ht) (by positivity) he,
    show normalD z d = 2*z.size * -knot (m/d.t) from rfl]
  cash only [hb]

def entries : BeamData α Cell Cell :=
  fun _ a j k => pascal (σ (z.read a)) j k

def item : Ledger α :=
  plate (scene.core z.plus) (scene.core z.minus) (entries σ z) (score z lam)

/-- Net booking (after normalization). -/
def net : Ledger α := item σ z lam + bill (-normalD z)

lemma core_width (hs : 0 ≤ z.size) : dist z.plus z.minus = 2*z.size := by
  rw [Sensor.plus, Sensor.minus, Real.dist_eq, show _ - (z.center - z.size) = 2*z.size from by ring,
    abs_of_nonneg (by positivity)]

lemma item_ge (hs : 0 ≤ z.size) :
    bill (diagPool z lam) ≤ item σ z lam := by
  have e := beam_wire (α := α) (axis z.plus) (axis z.minus)
    (fun d i => score z lam d (i,i)) thin
  rw [dist_axis, core_width z hs] at e
  refine e.symm.trans_le (beam_diag _ _ _ _ (fun _ i => i.val) ?_ ?_)
  · intro d a i j h
    have : i.val < j.val := by exact_mod_cast h
    simp [entries, pascal, Nat.choose_eq_zero_of_lt this]
  · intro d a i j
    by_cases h : i = j
    · simp [entries, pascal, h]
    · simp [h, Fin.val_inj]

lemma net_nonneg (hs : 0 ≤ z.size) (hl : 0 ≤ lam) : 0 ≤ net σ z lam := by
  apply (cash_move bill (normalD z)).mp
  rw [zero_add]
  exact (diag_ge z lam hs hl).bill_le.trans (item_ge σ z lam hs)

def netScore : GridScore Cell Cell := fun d i => score z lam d i + - normalD z d

lemma netScore_grid : IsGrid (netScore z lam) :=
  fun d => (isGrid z lam d).add (.const _ _)

lemma net_plate :
    net σ z lam = plate (scene.core z.plus) (scene.core z.minus) (entries σ z) (netScore z lam) := by
  unfold net item plate beam
  rw [← mint_scale]
  refine mint_iso (fun _ => .refl _) (fun _ _ _ _ h => h) ?_
  intro d i a
  simp [netScore, glow_add, mul_assoc, mul_left_comm]

lemma path_net (b : Band) (f : α → 𝓞 K) (c s l c' s' l' r : ℝ) :
    Path r (net σ ⟨b,f,c,s⟩ l) (net σ ⟨b,f,c',s'⟩ l')
      (net σ ⟨b,f,blend r c c',blend r s s'⟩ (blend r l l')) := by
  simp only [net_plate, Sensor.plus, Sensor.minus, ← loc_xy_zero]
  refine path_plate ?_ ?_ dim dim _ (netScore_grid _ _) (netScore_grid _ _) (fun d i => ?_)
  · rw [← blend_add]; exact Scene.Mix.core ..
  · rw [show blend r c c' - blend r s s' = blend r (c-s) (c'-s') by unfold blend; ring]
    exact Scene.Mix.core ..
  · simp only [blend, netScore, score, plusScore, minusScore, cap, normalD, normal]
    ring

lemma cap_pull {β : Type} (g : β → α) (hg : Function.Surjective g) :
    cap (K := K) ⟨z.band,z.read ∘ g,z.center,z.size⟩ = cap z := by
  simp [cap, Set.range_comp, hg.range_eq]

lemma pre_net [Finite α] {β : Type} [Finite β] (g : β → α) (hg : Function.Surjective g) :
    pre g (net σ z lam) = net σ ⟨z.band,z.read ∘ g,z.center,z.size⟩ lam := by
  rw [net_plate, net_plate]
  have e : netScore (K := K) ⟨z.band,z.read ∘ g,z.center,z.size⟩ lam = netScore z lam := by
    funext d i
    simp only [netScore, score, plusScore, cap_pull z g hg]
    rfl
  unfold plate beam
  rw [pre_mint, e]; rfl

end Echo
end OAI.NumberTheory.BSD.C02.Mill.Sun
