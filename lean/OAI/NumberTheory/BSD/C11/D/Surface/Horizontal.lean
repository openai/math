module

public import OAI.NumberTheory.BSD.C11.D.Surface.Sweep
public import OAI.NumberTheory.BSD.C11.D.Random.Atlas
public import OAI.NumberTheory.BSD.C11.D.Surface.Spread
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-!
# From horizontal interpolation to the surface estimates

We use the interpolation estimate with a common twist for all samples,
conditional on the horizontal slice but independent of the intercepts.
The samples are all shifted on a slice; this is a permutation.
Only the comparison to the wall has to handle hits of previously-divided
poles. Their failure probability is uniformly small per slice.

We finish combining both estimates. Main result: `estimate`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

open Filter MeasureTheory Pack
open scoped Topology BigOperators

variable {ι T X : Type} [Fintype ι] [AddCommGroup T] [Sites T] [AddCommGroup X]
variable {C : Stage} [C.Full] {V : C.Obj}

/-- Imposed samples. -/
def tests {p : Pack ι V.Cut} {m : ℕ+} (s : p.Samples T m) (u : T) : V.Cut :=
  ⨅ j, ⨅ (_ : raw s j = u), p.U j.1

/-- Interpolation input. -/
def Sampling [DecidableEq ι] (A : Atlas T X V) (x : X)
    (p : Pack ι V.Cut) (P : F V.Cut) : Prop :=
  ∀ᵐ t : ℝ, ∀ d : ℕ+ → ℤ,
    Tendsto (fun m => (d m : ℝ) / N m) deep (𝓝 (p.mass - t)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m in deep, ∀ H : ℤ × T, H.1 = d m → ∀ b : grid T m,
      (𝔼 s : p.Samples T m,
        dist (((scaled A m x).row H).image (tests s) b) (cut P t)) ≤ ε

/-- Residual after imposing vanishing on J. -/
lemma residual (W : Wing T V) (K : ℤ × T) (J : Finset T) (Y : V.Cut) :
    len ((W.row K).thru Y ⊓ (W.row K).test J ⊥) = W.tau (K - twistOf J) Y := by
  rw [inf_comm, ← W.len_thru_after_poles, sub_add_cancel]

lemma residual_top (W : Wing T V) (K : ℤ × T) (J : Finset T) :
    len ((W.row K).test J ⊥) = W.tau (K - twistOf J) ⊤ := by
  rw [← residual, Row.thru_top, top_inf_eq]

namespace Run

variable {A : Atlas T X V} {x y : X} {p : Pack ι V.Cut} {B : ℕ}
variable (R : Run A x y p B) {m : ℕ+}

/-- Eval image to be controlled. -/
def sight (k : ℕ) (s : p.Samples T m) (z : T) : V.Cut :=
  ((R.face m k).row.eval z).map (R.block k s)

private def slide (p : Pack ι V.Cut) (z : grid T m) :
    Equiv.Perm (p.Samples T m) :=
  Equiv.addRight fun j => p.slope m j • z

private lemma sight_le (k : ℕ) (hk : k < N m ^ 4) (s : p.Samples T m) (z : grid T m)
    (hs : Avoid (p.slope m) (raw s) (first T m k) z)
    (D : Row T V) (f : D.W ⟶ₒ ((R.frame m).hor z).row.W)
    (he : D.IsEmbedding _ id (first T m k : Set T)ᶜ f)
    (hr : f.range = ((R.frame m).hor z).row.test (first T m k) ⊥) :
    R.sight k s z ≤ D.image (tests (slide p z s)) (rail T m k) := by
  let M := R.frame m
  let K := M.stop (raw s) (p.cutAt m) (first T m k)
  let U := (M.hor z).restr.map K
  have hrange : U ≤ f.range := by rw [hr]; exact M.stop_hor_le ..
  let U' := f.comap U
  have hmap : f.map U' = U := by
    rw [show U' = f.comap U from rfl, Stage.Obj.Hom.map_comap]
    exact inf_eq_right.mpr hrange
  have eval (u : T) (hu : u ∉ first T m k) :
      (D.eval u).map U' = (M.sheet.eval (u,z)).map K := by
    calc
      _ = ((M.hor z).row.eval u).map (f.map U') := (he.map_eval_map u hu U').symm
      _ = _ := by rw [hmap]; exact (M.hor z).eval ..
  have hv : R.sight k s z = (D.eval (rail T m k)).map U' := by
    rw [eval _ (rail_notMem_first T hk)]
    exact M.wall_eval ..
  rw [hv]
  refine (D.eval _).map_mono (D.le_sec.mpr fun u => le_iInf₂ fun j e => ?_)
  have : raw (slide p z s) j = raw s j + p.slope m j • (z : T) := rfl
  rw [← e, this, eval _ (hs j)]
  exact ((M.sheet.eval _).map_mono (M.stop_le_zone ..)).trans (M.map_zone_le ..)

variable [DecidableEq ι]

private lemma sight_mean (k : ℕ) (hk : k < N m ^ 4) (z : grid T m) (Y : V.Cut)
    (D : Row T V) (f : D.W ⟶ₒ ((R.frame m).hor z).row.W)
    (he : D.IsEmbedding _ id (first T m k : Set T)ᶜ f)
    (hr : f.range = ((R.frame m).hor z).row.test (first T m k) ⊥) :
    (𝔼 s : p.Samples T m, gap (R.sight k s z) Y) ≤
      (𝔼 s : p.Samples T m, dist (D.image (tests s) (rail T m k)) Y) +
      (𝔼 s : p.Samples T m, ind (¬Avoid (p.slope m) (raw s) (first T m k) z))
        * HeckeWeil.AR.total V.Cut := by
  let cost (s : p.Samples T m) := dist (D.image (tests s) (rail T m k)) Y
  rw [← Fintype.expect_equiv (slide p z) (fun s => cost (slide p z s)) cost (fun _ => rfl),
    Finset.expect_mul, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ => ?_
  by_cases h : Avoid (p.slope m) (raw s) (first T m k) z
  · rw [ind_false (not_not.mpr h), zero_mul, add_zero]
    refine (gap_mono_left (R.sight_le k hk s z h D f he hr) Y).trans ?_
    dsimp only [cost]
    rw [dist_eq_d1, d1_eq]
    exact le_add_of_nonneg_right (gap_nonneg ..)
  · rw [ind_true h, one_mul, gap_eq]
    exact (sub_le_self _ (len_nonneg _)).trans
      ((len_le_total _).trans (le_add_of_nonneg_left dist_nonneg))

private lemma shortfall_le (k : ℕ) (Y : V.Cut) (J : Finset T) (δ : ℝ)
    (h : ∀ z ∈ J, (𝔼 s : p.Samples T m, gap (R.sight k s z) Y) ≤ δ) :
    R.shortfall m k Y ≤ J.card * δ +
      (len ((R.face m k).row.test J Y) - len ((R.face m k).row.thru Y)) := by
  let D := (R.face m k).row
  calc
    _ ≤ 𝔼 s : p.Samples T m, ((∑ z ∈ J, gap (R.sight k s z) Y)
        + gap (D.test J Y) (D.thru Y)) :=
      Finset.expect_le_expect fun _ _ => (gap_triangle _ (D.test J Y) _).trans
        (add_le_add (D.gap_test_le_sum ..) le_rfl)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Fintype.expect_const,
        gap_eq (D.test J Y), inf_eq_right.mpr (D.thru_le_test _ _), ← nsmul_eq_mul]
      exact add_le_add (Finset.sum_le_card_nsmul _ _ _ h) le_rfl

omit [DecidableEq ι] [C.Full] in
private def dd (p : Pack ι V.Cut) (B : ℕ) (t : ℝ) (m : ℕ+) : ℤ :=
  horDeg (span m B) (p.Tags m) - idx B (N m) t

omit [DecidableEq ι] [C.Full] in
private lemma dd_lim (p : Pack ι V.Cut) (B : ℕ) (t : ℝ) (ht : t ∈ slice B) :
    Tendsto (fun m => (dd p B t m : ℝ) / N m) deep (𝓝 (p.mass - t)) := by
  rw [show p.mass - t = B + p.mass - (t + B) by ring]
  refine ((tendsto_const_nhds.add p.tendsto_card_tags).sub
    ((tendsto_idx B t ht.1).comp tendsto_N)).congr fun m => ?_
  dsimp only [dd, horDeg, span, Function.comp]
  push_cast
  have := N_positive m
  field_simp

private lemma sight_lim (P : F V.Cut) (hs : Sampling A x p P) :
    ∀ᵐ t : ℝ, t ∈ slice B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in deep, ∀ z ∈ grid T m,
        (𝔼 s : p.Samples T m, gap (R.sight (idx B (N m) t) s z) (cut P t)) ≤ ε := by
  filter_upwards [hs] with t hs' ht ε hε
  let v := HeckeWeil.AR.total V.Cut
  have hv : 0 ≤ v := total_nonneg _
  let δ := ε / (1 + v)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hs' _ (dd_lim p B t ht) δ hd,
    p.eventually_avoid T B δ hd, eventually_stops B] with m hsample havoid hm z hz
  let k := idx B (N m) t
  have hk : k < stops B m := idx_lt (N_pos m) ht
  let h := (R.frame m).hor z
  let H := h.twist - twistOf (first T m k)
  have hdH : H.1 = dd p B t m := by
    dsimp only [H]
    rw [Prod.fst_sub, h.fst, twistOf_fst, first_card _ (hk.le.trans hm)]
    rfl
  have he := (scaled A m x).poles H (first T m k)
  rw [show H + twistOf (first T m k) = h.twist from sub_add_cancel ..] at he
  obtain ⟨f, hf, hr⟩ := he
  refine (R.sight_mean k (hk.trans_le hm) ⟨z,hz⟩ (cut P t) _ f hf hr).trans ?_
  refine (add_le_add (hsample H hdH (pole T m k))
    (mul_le_mul_of_nonneg_right (havoid k hk.le z) hv)).trans ?_
  rw [← mul_one_add, show δ * (1 + v) = ε from div_mul_cancel₀ _ (by positivity)]

omit [DecidableEq ι] in
private lemma rate (m : ℕ+) (k : ℕ) :
    ((R.face m k).twist.1 : ℝ) ≤ (m : ℕ)^2 * (B + p.spin) := by
  rw [(R.face m k).fst, verDeg, span]
  have h := p.slope_sq_le m
  simp only [N, Nat.cast_pow] at h
  rw [N, mul_add]
  push_cast
  exact add_le_add le_rfl h

private lemma shortfall_lim (P : F V.Cut) (hs : Sampling A x p P) :
    ∀ᵐ t : ℝ, t ∈ slice B → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in deep, R.shortfall m (idx B (N m) t) (cut P t) / N m ≤ ε := by
  filter_upwards [R.sight_lim P hs] with t ht h ε hε
  obtain ⟨J,hJ⟩ := A.approx_test_excess y (cut P t) (B + p.spin) (half_pos hε)
  let δ := (ε / 2) / (J.card + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [ht h δ hd, eventually_pullSites_grid J] with m hm hg
  let k := idx B (N m) t
  rw [div_le_iff₀ (N_positive m)]
  refine (R.shortfall_le k _ (pullSites m J) δ (fun z hz => hm z (hg z hz))).trans ?_
  refine (add_le_add le_rfl (hJ m _ (R.rate ..))).trans ?_
  rw [card_pullSites, N]
  push_cast
  have hδ : J.card * δ ≤ ε / 2 := by
    rw [← show (J.card + 1 : ℝ) * δ = ε / 2 from mul_div_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le
  calc
    _ = (J.card * δ + ε / 2) * (m : ℕ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _)

/-! ## Full step bound with a residual test -/

variable (H : ℤ × T) (I : Finset T)

lemma step_le (hB : H.1 + 1 ≤ B) (m : ℕ+) (k : ℕ) (hk : k < stops B m)
    (Y : V.Cut) :
    R.step m k ≤ (R.shortfall m k Y) / N m +
      p.profile ((A.wing y).score H I) B Y := by
  apply R.step_bound k hk
  · rw [Wing.score, sub_add, sub_nonneg]
    have : (H.1 : ℝ) ≤ B := by exact_mod_cast (show H.1 ≤ B by omega)
    exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right this (len_nonneg _)))
      (len_nonneg _)
  intro J hJ
  let K := (R.face m k).twist - twistOf J
  have hk : K.1 = span m B := by
    rw [Prod.fst_sub, (R.face m k).fst, verDeg, twistOf_fst, hJ, add_sub_cancel_right]
  have hk' : (m : ℕ)^2 * (H.1 + 1) ≤ K.1 := by
    rw [hk, span, N, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  rw [residual]
  calc
    _ ≤ ((m : ℕ)^2 * ((A.wing y).tau H Y - H.1 * len Y)) + K.1 * len Y :=
      sub_le_iff_le_add.mp (A.tau_sub_cover_le y m hk' Y)
    _ ≤ _ := by
      rw [hk, span, N, mul_add]
      push_cast
      rw [mul_assoc _ (B : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sub_le_sub (len_mono (Row.thru_le_test ..)) le_rfl) (sq_nonneg _)) le_rfl

/-- Step estimates, given the lower bound and detection conditions. -/
lemma plate (hB : H.1 + 1 ≤ B) (P : F V.Cut) (hs : Sampling A x p P)
    (e : X → X → ℝ)
    (hd : ∀ᶠ m in deep, R.Detect m)
    (h : ∀ m (s : p.Samples T m), Good B s →
      p.floorVal A.degree e x y B m ≤ len (R.zone s)) :
    PlateBound R.step B (p.lower A.degree e x y B) P
      (p.profile ((A.wing y).score H I) B) where
  uniform := by
    refine ⟨p.profile ((A.wing y).score H I) B ⊤, Eventually.of_forall fun m k hk => ?_⟩
    simpa only [shortfall_top, zero_div, zero_add] using R.step_le H I hB m k hk ⊤
  total := R.total _ _ hd h
  pointwise := by
    filter_upwards [R.shortfall_lim P hs] with t ht ht' a ha
    filter_upwards [ht ht' _ (sub_pos.mpr ha)] with m hm
    exact (R.step_le H I hB m _ (idx_lt (N_pos m) ht') (cut P t)).trans
      (le_sub_iff_add_le.mp hm)

end Run

/-! ## Thresholds and lower estimates -/

namespace Threshold

variable (A : Atlas T X V) (x y : X) (p : Pack ι V.Cut)

/-- After all steps the remaining horizontal twist degree is too low. -/
private lemma detect :
    ∀ᶠ B in atTop, ∀ R : Run A x y p B, ∀ᶠ m in deep, R.Detect m := by
  obtain ⟨lo,hi,d,hband⟩ := A.total x
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (p.mass + hi))] with B hB R
  filter_upwards [eventually_stops B] with m hm z
  let K := ((R.frame m).hor z).twist - twistOf (first T m (stops B m))
  have low : (K.1 : ℝ) < -((m : ℕ)^2 * hi) := by
    rw [Prod.fst_sub, ((R.frame m).hor z).fst,
      horDeg, span, twistOf_fst, first_card _ hm, stops]
    have hp := mul_lt_mul_of_pos_left hB (N_positive m)
    rw [← Nat.cast_pow, ← N]
    push_cast
    linarith only [hp, p.card_tags_le m]
  rw [← len_eq_zero, residual_top]
  exact (hband m).vanish K low

private lemma high (r : ℤ) :
    ∀ᶠ B in atTop, ∀ (m : ℕ+) (K : ℤ × T), K.1 = graphBase (span m B) r →
      (scaled A m (y + r • x)).tau K ⊤ = N m * single A.degree x y B r ⊤ := by
  obtain ⟨lo,hi,d,hband⟩ := A.total (y + r • x)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (-lo))] with B hB m K hK
  have high : -((m : ℕ)^2 * lo) < (K.1 : ℝ) := by
    rw [hK, graphBase, span, ← Nat.cast_pow, ← N]
    push_cast
    rw [← mul_neg]
    exact (mul_lt_mul_of_pos_left hB (N_positive m)).trans_le
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  rw [scaled, (hband m).high K high, hK, single, A.d_band hband, graphBase, span, N]
  push_cast
  ring

/-- Lower bound with regular cut on a graph. -/
private lemma graph_tau (B : ℕ) (m : ℕ+) (r : ℤ) (c : ℤ) (H : ℤ × T)
    (hH : H.1 = graphBase (span m B) r + c)
    (Y : V.Cut) (hy : (A.degree (y + r • x)).reg Y) :
    N m * single A.degree x y B r Y + c * len Y ≤
      (scaled A m (y + r • x)).tau H Y := by
  refine le_trans (le_of_eq ?_) (A.lower_tau_nsmul hy m H)
  rw [hH, graphBase, span, single, N]
  push_cast
  ring

variable (e : X → X → ℝ)

private lemma lower (hreg : ∀ i, (A.degree (y + p.r i • x)).reg (p.U i))
    (hrr : RR A A.degree e) :
    ∀ᶠ B in atTop, ∃ R : Run A x y p B,
      ∀ m (s : p.Samples T m), Good B s →
        p.floorVal A.degree e x y B m ≤ len (R.zone s) := by
  filter_upwards [hrr x y, eventually_all.mpr (fun i => high A x y (p.r i))]
    with B hmesh hhigh
  choose fr hfr using (fun m => hmesh m _ (p.slope m))
  refine ⟨⟨fr⟩, fun m s hs => ?_⟩
  refine Mesh.lower (fr m) (raw s) (pay A.degree x y m B (p.slope m))
    (p.cutAt m) _ hs.1 ?_ ?_ (hfr m).ge
  · intro j
    exact graph_tau A x y B m (p.slope m j) (crosses (p.slope m) j) _
      ((fr m).graph j (raw s j)).fst _ (hreg j.1)
  · intro j J hJ
    rw [residual_top]
    apply le_of_eq
    refine hhigh j.1 m _ ?_
    rw [Prod.fst_sub, ((fr m).graph j (raw s j)).fst, twistOf_fst, hJ,
      graphDeg, add_sub_cancel_right]
    rfl

end Threshold

/-- Abstract surface estimate, assuming limiting interpolation. -/
theorem estimate [DecidableEq ι] (A : Atlas T X V)
    (e : X → X → ℝ) (hrr : RR A A.degree e)
    (x y : X) (p : Pack ι V.Cut)
    (hreg : ∀ i, (A.degree (y + p.r i • x)).reg (p.U i))
    (P : F V.Cut) (hs : Sampling A x p P)
    (hlen : len P = (A.degree x).d ⊤ + ∑ i, p.w i * len (p.U i))
    (ht : ∀ᶠ B in atTop, Taper P B) :
    (A.degree y).Regular P ∧ p.target A.degree e x y P ≤ (A.degree y).spread P := by
  obtain ⟨H,I,_,_,hb,htop,ha,hl⟩ := A.exists_seq_score y (fun _ _ => True)
    (fun n => ⟨(n,0), le_rfl, (Eventually.of_forall fun _ => trivial).frequently⟩)
  have hb' n : (A.wing y).score (H n) (I n) ⊥ = 0 := by simp [Wing.score,hb]
  refine (A.degree y).le_spread_of_scores _ hb' htop
    (fun _ => ⟨_, Wing.lipschitz_score _ _ _⟩) ha hl P _ (fun n => ?_)
  obtain ⟨B, ⟨R,h⟩, hd, ht', hB⟩ := ((Threshold.lower A x y p e hreg hrr).and
    ((Threshold.detect A x y p).and (ht.and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((H n).1+1)))))).exists
  exact p.target_le _ _ _ _ _ hlen _ (hb' n) (htop n)
    (Wing.lipschitz_score _ _ _) B ht' _ (R.plate _ _ hB _ hs _ (hd R) h)

end OAI.NumberTheory.BSD.C11.D.Surface
