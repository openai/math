module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastNullAPISlotsDemod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysKernel

/-!
# Sessions and extension

For Xray. We use a token budgeting norms on arbitrary samples of
the fields near the session center at the crossing scale.
It's computed from unrestricted packet coefficients and physical
column restrictions on elliptic inputs.

First we prove budgeting and pricing for the token. Then we
analyze the extension from the samples by harvesting the packet
labels we charged for, estimating also the nonlocal error.
Finally we give the exact extension, including elliptic terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Watch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Ultra.Auction

section

open Micro Ultra RM Front MeasureTheory Set
open scoped Matrix Real
open Action Years
open scoped Years.TimePrice

section Token
variable [Request] [Design] [Moment] (s : LocalScale) (δ : ℝ)

def width := s.R * N ^ (-δ)

open Classical in
def shade (G : Set ESU) (z : S3) : ℝ :=
  if G.Nonempty then
    Real.smoothTransition (2 - 64 * Metric.infDist z (Prod.snd '' G) / width s δ)
  else 0

lemma shade_cont (G) : Continuous (shade s δ G) := by
  unfold shade
  split
  · exact Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul (Metric.continuous_infDist_pt _)).div_const _))
  · exact continuous_const

lemma shade_unit (G z) : shade s δ G z ∈ Icc 0 1 := by
  unfold shade; split
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma shade_meets {G z} (w : 0 < width s δ) (h : shade s δ G z ≠ 0) :
    s.meets δ G (fun _ => z) := by
  unfold shade at h
  split at h
  · rename_i g
    have t : Metric.infDist z (Prod.snd '' G) < width s δ / 8 := by
      by_contra! h'
      apply h; apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, le_div_iff₀ w]
      linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, h'⟩ := (Metric.infDist_lt_iff (g.image _)).mp t
    exact ⟨y, hy, (dist_comm ..).trans_le h'.le⟩
  · contradiction

lemma shade_one {G z} {y : ESU} (w : 0 < width s δ) (h : y ∈ G)
    (hy : dist z y.2 ≤ width s δ / 64) : shade s δ G z = 1 := by
  rw [shade, ite_eq_left ⟨_, h⟩]
  apply Real.smoothTransition.one_of_one_le
  have d := Metric.infDist_le_dist_of_mem (x := z) (mem_image_of_mem Prod.snd h)
  rw [le_sub_comm, div_le_iff₀ w]; linarith

variable (g : RawField)
def loan (G) (y : ESU) := shade s δ G y.2 • toFn g y

lemma loan_norm (G y) : ‖loan s δ g G y‖ ≤ ‖toFn g y‖ := by
  have u := shade_unit s δ G y.2
  rw [loan, norm_smul, Real.norm_of_nonneg u.1]
  exact mul_le_of_le_one_left (norm_nonneg _) u.2

lemma loan_cont (h : Lit g) (G) : Continuous (loan s δ g G) :=
  ((shade_cont s δ G).comp continuous_snd).smul h.cont

variable [BaseAPI]

lemma loan_per (h : Lit g) (G) : Per (loan s δ g G) := by
  intro y; unfold loan; rw [h.rep.per]; rfl

lemma loan_rep (h : Lit g) (G) : CRep (coeff (loan s δ g G)) (loan s δ g G) :=
  .of_continuous (loan_per _ _ _ h G) (loan_cont _ _ _ h G)

lemma loan_le (h : Lit g) (G) : lpNorm (loan s δ g G) 2 cylVol ≤ wnorm 1 g := by
  have a := lpNorm_le_wnorm_coeff h.rep.memLp
  rw [h.rep.coeff_eq] at a
  exact (Tcook.lp_mono h.rep.memLp (loan_norm s δ g G)).trans a

lemma loan_sum (h : Lit g) (w₀ : 0 < width s δ) {J : Type} (u : Finset J) (G) (w) (E)
    (hw : ∀ j ∈ u, 0 ≤ w j) (he : 0 ≤ E)
    (hb : ∀ z, s.toll δ u G w (fun _ => z) ≤ E) :
    ∑ j ∈ u, w j * lpNorm (loan s δ g (G j)) 2 cylVol ^ 2 ≤ E * wnorm 1 g ^ 2 := by
  classical
  have m (j) := (loan_rep s δ g h (G j)).memLp
  have sq {f : ESU → Arr RawIx} (k : MemLp f 2 cylVol) :
      lpNorm f 2 cylVol ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂cylVol := by
    rw [Tcook.lp_two k.aestronglyMeasurable, Real.sq_sqrt (by positivity)]
  have i (j) := ((m j).integrable_norm_pow (by simp)).const_mul (w j)
  have a := lpNorm_le_wnorm_coeff h.rep.memLp
  rw [h.rep.coeff_eq] at a
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ lpNorm_nonneg a 2) he)
  simp_rw [sq (m _)]
  rw [sq h.rep.memLp]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => i j)]
  apply integral_mono (integrable_finsetSum _ (fun j _ => i j))
    ((h.rep.memLp.integrable_norm_pow (by simp)).const_mul _)
  intro y

  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb y.2) (sq_nonneg _))
  rw [LocalScale.toll, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (loan_norm ..) _) (hw j hj)
  · rename_i hj
    have : shade s δ (G j) y.2 = 0 := not_ne_iff.mp fun h => hj (shade_meets s δ w₀ h)
    simp [loan, this]

end Token

section
variable [Period] (s : LocalScale) (r : Rake) (x : Wave)

lemma packet_mono {L M : Set r.Label} (h : L ⊆ M) (t : Tpath (s.packet r x M)) :
    T s.R (s.packet r x L) ≤ T s.R (s.packet r x M) := by
  have e : s.packet r x L = fun a => keep L (s.packet r x M a) := by
    funext a; simp only [LocalScale.packet_eq, keep_eq]
    rw [WithLp.ofLp_toLp, indicator_indicator, inter_eq_self_of_subset_left h]
  rw [e]; exact T_map_one _ t _ (keep_norm _)

open Classical in
lemma packet_sum {J : Type} (u : Finset J) (w : J → ℝ) (L : J → Set r.Label) (E : ℝ)
    (hw : ∀ j ∈ u, 0 ≤ w j) (he : 0 ≤ E)
    (h : ∀ k, ∑ j ∈ u, (if k ∈ L j then w j else 0) ≤ E)
    (t : Tpath (s.packet r x univ)) :
    ∑ j ∈ u, w j * T s.R (s.packet r x (L j)) ^ 2 ≤ E * T s.R (s.packet r x univ) ^ 2 := by
  let c (j : u) (k) := if k ∈ L j then (√(w j) : ℂ) else 0
  have a := T_labels_bessel s.R t (c := c) he fun k => by
    refine le_trans ?_ (h k)
    rw [← Finset.sum_attach u]; refine Finset.sum_le_sum ?_
    intro j _
    dsimp [c]
    split
    · simp [Real.sq_sqrt (hw j j.property)]
    · simp
  have e (j : u) : (fun t => c j • s.packet r x univ t) =
      (√(w j) : ℂ) • s.packet r x (L j) := by
    ext t k
    rw [label_smul_apply]
    simp only [LocalScale.packet_eq, Pi.smul_apply, keep_eq, indicator_univ]
    by_cases hk : k ∈ L j <;> simp [hk, c]
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt he] at a
  simp_rw [e, T_smul, mul_pow] at a
  rw [← Finset.sum_attach u]
  refine le_trans (Finset.sum_le_sum ?_) a.2
  intro j _
  simp [Real.sq_sqrt (hw j j.property)]
end

section
variable [Request] [Design] [Moment] [RakePt] (s : LocalScale) (p δ : ℝ) (x : Wave) (g : RawField)

/-- Rake labels we charge. -/
def marked (G : Set ESU) : Set (s.frame p).Label :=
  s.relevant (s.frame p) ∩ {l | s.meets δ G (fun t => (s.frame p).pos t l.2.1 l.1)}

lemma marked_crossings (G) (h : G ⊆ s.patch) (q) (hq : s.inTube δ G q)
    (w : 0 ≤ width s δ) :
    marked s p δ G ⊆ s.crossings (s.frame p) q δ := by
  rintro l ⟨hl, z, hz, d⟩
  have m := h hz
  change dist z s.c ≤ _ at m
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at m
  refine ⟨hl, z.1, m.1.trans ?_, (dist_triangle _ z.2 _).trans ?_⟩
  · linarith [abs_nonneg (z.1 - s.c.1)]
  · unfold width at w
    rw [dist_comm _ z.2]; linarith [hq z hz]

def token (G) :=
  p⁻¹ +
    T s.R (s.packet (s.frame p) x (marked s p δ G)) +
    lpNorm (loan s δ g G) 2 cylVol

lemma token_amounts (G) (hp : 0 < p) :
    p⁻¹ ≤ token s p δ x g G ∧
    T s.R (s.packet (s.frame p) x (marked s p δ G)) ≤ token s p δ x g G ∧
    lpNorm (loan s δ g G) 2 cylVol ≤ token s p δ x g G := by
  have := T_nonneg s.R (s.packet (s.frame p) x (marked s p δ G))
  have a : 0 ≤ lpNorm (loan s δ g G) 2 cylVol := lpNorm_nonneg
  unfold token; refine ⟨?_, ?_, ?_⟩ <;> linarith [inv_pos.mpr hp]

omit [Request] [Design] [Moment] [RakePt] in
private lemma squares {J : Type} (u : Finset J) (w a b : J → ℝ) (E A B p : ℝ)
    (hw : ∀ j ∈ u, 0 ≤ w j) (he : 0 ≤ E)
    (ha : ∑ j ∈ u, w j * a j ^ 2 ≤ E * A ^ 2)
    (hb : ∑ j ∈ u, w j * b j ^ 2 ≤ E * B ^ 2) :
    ∑ j ∈ u, w j * (p⁻¹ + a j + b j) ^ 2 ≤
      (3 * (1 + A ^ 2 + B ^ 2)) * (E + (∑ j ∈ u, w j) / p ^ 2) := by
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ ∑ j ∈ u, 3 * (w j * p⁻¹ ^ 2 + w j * a j ^ 2 + w j * b j ^ 2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← mul_add, ← mul_add, mul_left_comm 3]
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      linarith [sq_nonneg (p⁻¹ - a j), sq_nonneg (p⁻¹ - b j), sq_nonneg (a j - b j)]
    _ ≤ 3 * ((∑ j ∈ u, w j) * p⁻¹ ^ 2 + E * A ^ 2 + E * B ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      gcongr
    _ ≤ _ := by
      have h := Finset.sum_nonneg hw
      have : 0 ≤ (A ^ 2 + B ^ 2) * (∑ j ∈ u, w j) * p⁻¹ ^ 2 := by positivity
      linarith

lemma charges [BaseAPI] (w₀ : 0 < width s δ)
    (t : Tpath (s.packet (s.frame p) x univ)) (hg : Lit g) :
    s.charges p δ (token s p δ x g)
      (3 * (1 + T s.R (s.packet (s.frame p) x univ) ^ 2 + wnorm 1 g ^ 2)) := by
  classical
  intro J u G w E _ hw hb
  have hb' (z) := hb (fun _ => z) (.inl ⟨_, rfl⟩)
  have he : 0 ≤ E := (Finset.sum_nonneg (fun j hj => hw j (Finset.mem_filter.mp hj).1)).trans
    (hb' 1)
  refine squares u w _ _ _ _ _ _ hw he
    (packet_sum s _ x u w _ _ hw he ?_ t) (loan_sum s δ g hg w₀ _ G _ _ hw he hb')
  intro k
  by_cases hk : k ∈ s.relevant (s.frame p)
  · refine le_trans ?_ (hb _ (.inr ⟨k, hk, rfl⟩))
    simp [marked, hk, LocalScale.toll, Finset.sum_filter]
  · simpa [marked, hk]
end

variable [Request] [Design] [Scene]

/-- Aimed at a crossing width. -/
def Radius (δ : ℝ) := δ = cross₁ ∨ δ = cross₂

/-- Geometry available to the watch. -/
structure Gear (s : Hy LocalScale) (p : Hy ℝ) (δ : ℝ) : Prop extends RakeScale p s.R where
  radius : Radius δ
  p_low : Ev (N ^ (zed / 2000) ≤ p * s.R)

open scoped Front.Epoch.Rates
attribute [local price_def] width cross₁ cross₂

lemma gear [Pace] [Timing] [Span] [GoodSpan] {i : HPane} {s : Hy LocalScale} {p : Hy ℝ}
    (h : Session i s p) {δ : ℝ} (d : Radius δ) : Gear s p δ := by
  have r := h.radius.mono (fun h => h.1)
  have he : Ev (0 < N ^ (zed / 2000)) := by price []
  have hp : Ev (0 < p) := by
    filter_upwards [r, h.p_low, he] with _ a b c
    exact pos_of_mul_pos_left (c.trans_le b) a.le
  exact ⟨⟨hp, r, h.radius.mono (fun h => h.2),
    by price [r, hp, h.p_low], by price [h.p_high, hp, Timing.P_upper (mark i)]⟩, d, h.p_low⟩

namespace Gear
variable {s : Hy LocalScale} {p : Hy ℝ} {δ : ℝ} (h : Gear s p δ)
include h

lemma p_one : Ev (1 ≤ p) := by aprice [h.high, h.R_pos, h.R_le, h.p_pos]
lemma pos : Ev (0 < width s δ) := by
  rcases h.radius with rfl|rfl <;> price [h.R_pos]
lemma le : Ev (width s δ ≤ s.R / 1000) := by
  rcases h.radius with rfl|rfl <;> price [h.R_pos]
lemma high' : 1 ≺[faint] p * width s δ := by
  rcases h.radius with rfl|rfl <;> price [h.p_low, h.p_pos, h.R_pos]
lemma wide : rakeWidth p s.R ≺[faint] width s δ := by
  unfold rakeWidth
  rcases h.radius with rfl|rfl <;> price [h.p_low, h.p_pos, h.R_pos]
lemma gain : p ^ (-0.5 : ℝ) ≲[faint] N ^ (-δ / 10 ^ 8) := by
  rcases h.radius with rfl|rfl <;> price [h.p_low, h.p_pos, h.R_pos, h.R_le]
end Gear

variable [BaseAPI] [Stage] [KitSym] [Kit] [RakeData] [AlphaAPI]
    {s : Hy LocalScale} {p : Hy ℝ} {δ : ℝ} (h : Gear s p δ)
    {x : Hy RunField} (hx : Modest x) {g : Hy RawField} (f : Forecast p x g)
include h hx f

lemma upper (G : Hy (Set ESU)) :
    token s p δ (wavePart x) g G ≲[faint] 1 := by
  refine .add (.add ?_ (hx.packet s h.toRakeScale _).2)
    (.trans (.of_le (.of_forall lpNorm_nonneg)
      (f.price.lit.mono fun k => loan_le _ _ _ k _)) f.price.l2)
  aprice [h.p_one]

lemma bank :
    ∃ C : Hy ℝ, Ev (0 < C) ∧ (C ≲[faint] 1) ∧
      Ev (s.charges p δ (token s p δ (wavePart x) g) C) := by
  obtain ⟨t, a⟩ := hx.packet s h.toRakeScale univ
  have k := ((t.and f.price.lit).and h.pos).mono fun v =>
    charges s p δ _ g v.2 v.1.1 v.1.2
  refine ⟨_, .of_forall (by intros; positivity), ?_, k⟩
  aprice [a, f.price.l2]

lemma dispersed [Pace] [Span] {i : HPane} (hs : Session i s p)
    (hd : Dispersed i (wavePart x)) (hℓ : Moot (ellPart x))
    (G : Hy (Set ESU)) (hG : Ev (G ⊆ s.patch))
    (q : Hy (ℝ → S3)) (ht : Ev (s.inTube δ G q)) (hq : Ev (s.Speed q δ)) :
    token s p δ (wavePart x) g G ≲[faint] N ^ (-δ / 10 ^ 8) := by
  have a := hd.cross s p hs q δ h.radius hq
  have t := (hx.packet s h.toRakeScale (s.crossings (s.frame p) q δ)).1
  refine .add (.add (.trans ?_ h.gain)
    (.trans (.of_le (.of_forall (T_nonneg ..)) ?_) a))
    (.trans (.of_le (.of_forall lpNorm_nonneg)
      (f.price.lit.mono fun k => loan_le _ _ _ k _))
      ((f.discounted (.inl hℓ)).trans h.gain))
  · aprice [h.p_one]
  · filter_upwards [t, hG, ht, h.pos] with _ k m y w
    exact packet_mono _ _ _ (marked_crossings _ _ _ _ m _ y w.le) k

end

/-! ## Harvesting -/

section

open Micro Ultra RM Front MeasureTheory Set
open scoped Matrix Real
open Action Years
open scoped Years.TimePrice
open WGeo
open scoped Front.Epoch.Rates

section
variable [Period]

lemma packet_supp (s : LocalScale) (h : s.R ∈ Ioc 0 1) (r : Rake) (x L) :
    PathSupp s.c.1 1 (s.packet r x L) := by
  intro t ht
  have h₀ : s.cutoff t ≠ 0 := fun e => ht (by rw [LocalScale.packet, e, zero_smul])
  exact (s.cutoff_supp h.1 _ h₀).trans (by linarith [h.2])

variable [TimeAPI]

lemma rebuilt_below [KitPt] {p : ℝ} {r : Rake} (h : r.Tight p) (g : r.Rules)
    {tc : ℝ} {a : ℝ → r.Fiber} (t : Tpath a) (hs : PathSupp tc 1 a) :
    Below (2 ^ 22 * p) (r.rebuild tc a) := by
  have f := (g.rebuild_fits t hs).wmono (full.one_le zero_le_one)
  rw [← byTime_atTime (sliceable_of_one f)]
  rintro ⟨⟨k, j⟩, i⟩ he
  change fiber k (byTime (atTime (r.rebuild tc a))) (j, i) ≠ 0 at he
  rw [fiber_byTime] at he
  by_contra! h'
  have e : (fun t => atTime (r.rebuild tc a) t (j, i)) = 0 := by
    funext z
    rw [g.rebuild_slice t hs]
    exact not_ne_iff.mp fun n => h'.not_ge (h.synth_support _ _ _ n).2
  apply he
  rw [e, map_zero]; rfl

lemma wave_lit [BaseAPI] {x : Wave} (h : Fits 1 x)
    (ht : ∀ t, Fits 1 (atTime x t))
    (c : Continuous (fun y : ESU => stoFn (atTime x y.1) y.2)) :
    Lit x := by
  have p : Per (fun y : ESU => stoFn (atTime x y.1) y.2) := by
    intro y; simp [ESU.shift, atTime_per x y.1]

  have e := CRep.of_slice h p (CRep.of_continuous p c).memLp
    (.of_forall fun t => SRep.to_fn (ht t))
  exact ⟨h, by rw [e.toFn_eq c]; exact c⟩
end

variable [Request] [Design]

/-- Synthesize the charged packets. -/
def harvest [Moment] [RakePt] (s : LocalScale) (p δ : ℝ) (x : Wave) (G) :=
  (s.frame p).rebuild s.c.1 (s.packet (s.frame p) x (marked s p δ G))

section
variable [Scene]

structure Yield (p B : Hy ℝ) (x : Hy Wave) : Prop where
  lit : Ev (Lit x)
  l2 : wnorm 1 x ≲[faint] B
  slice (t : Hy ℝ) : wnorm 1 (atTime x t) ≲[faint] B
  edge : edgeNorm x ≲[faint] p * B

variable [Kit] [FrameEndpoint] [EnergyAPI] [BaseAPI] [TimeAPI] {p : Hy ℝ}

lemma yield_below (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1)
    {x : Hy Wave} (hx : Ev (Fits (full 1) x)) (b : Ev (Below (2 ^ 22 * p) x))
    {B : Hy ℝ} (a : X opPath x ≲[faint] B) :
    Yield p B x := by
  have l : Ev (Lit x) := by
    filter_upwards [hx, b, FrameEndpoint.physical, EnergyAPI.energy] with _ h b k e
    exact wave_lit (h.wmono (full.one_le zero_le_one)) (fun t => (e _ h t).fits) (k _ _ h b).1
  exact {
    lit := l
    l2 := .trans (.of_le (.of_forall (wnorm_nonneg ..)) (hx.mono (wnorm_le_Xr _ _))) a
    slice := fun t => .trans (.of_le (.of_forall (wnorm_nonneg ..))
      ((hx.and EnergyAPI.energy).mono fun v => (v.2 _ v.1 t).wnorm_le)) (by aprice [a])
    edge := by
      have k := FrameEndpoint.bound (by aprice [hp]) (by aprice [hp']) hx b
      refine .trans (.of_ev_eq (l.mono ?_)) (k.trans (by aprice [a]))
      intro _ v
      have e : slicePeak x = brink x := funext fun t => by simp only [slicePeak, v.slice_eq, brink]
      rw [e]; rfl
  }

lemma harvest_yield [RakeData] [RakeBasic] [RakeTransfer] [AlphaAPI]
    {s : Hy LocalScale} {δ : ℝ} (h : Gear s p δ)
    {x : Hy RunField} (hx : Modest x) (g : Hy RawField) (G : Hy (Set ESU)) :
    Yield p (token s p δ (wavePart x) g G) (harvest s p δ (wavePart x) G) := by
  have t := (hx.packet s h.toRakeScale (marked s p δ G)).1
  have hs := (h.R_pos.and h.R_le).mono fun b =>
    packet_supp s b (s.frame p) (wavePart x) (marked s p δ G)
  have r := RakeTransfer.rules h.toRakeScale s.c.1
  have f := (r.and (t.and hs)).mono fun v => v.1.rebuild_fits v.2.1 v.2.2
  refine yield_below h.p_one h.p_poly f ?_ ?_
  · filter_upwards [r, t, hs, RakeBasic.structured h.toRakeScale s.c.1] with _ a b c d
    exact rebuilt_below d.toTight a b c
  · exact .trans (.of_le (.of_forall (Xr_nonneg ..)) (f.mono (X_le_Xr _ _)))
      ((RakeTransfer.synthesis h.toRakeScale t hs).trans
        (.of_le (.of_forall (T_nonneg ..))
          (h.p_pos.mono fun k => (token_amounts _ _ _ _ g G k).2.1)))
end

/-! ## Harvest tails -/

section
variable [Moment] {s : LocalScale} {δ : ℝ}

def near (s : LocalScale) (δ : ℝ) (G : Set ESU) (y : ESU) :=
  ∃ z ∈ G, dist y z ≤ width s δ / 10000

lemma near_time {G y} (h : near s δ G y) (k : G ⊆ s.patch)
    (w : width s δ ≤ s.R / 1000) :
    |y.1 - s.c.1| ≤ 0.0005 * s.R := by
  obtain ⟨z, m, d⟩ := h
  have b := k m
  change dist z s.c ≤ _ at b
  rw [← Real.dist_eq]
  exact (le_max_left ..).trans ((dist_triangle y z _).trans
    (by linarith [dist_nonneg (x := z) (y := s.c)]))

variable [RakePt] {p : ℝ}

lemma distant [StagePt] {G y} (h : near s δ G y) (k : G ⊆ s.patch)
    (w : width s δ ≤ s.R / 1000)
    (a : GoodLabels p s.R s.c.1 (s.frame p))
    {j} (u : j ∉ marked s p δ G) :
    width s δ / 100 ≤ dist y.2 ((s.frame p).pos y.1 j.2.1 j.1) := by
  obtain ⟨z, m, d⟩ := h
  have b := k m
  change dist z s.c ≤ _ at b
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at d b
  by_contra! g
  have v : dist z.2 ((s.frame p).pos z.1 j.2.1 j.1) ≤ width s δ / 8 := by
    refine (dist_triangle4 z.2 y.2 ((s.frame p).pos y.1 j.2.1 j.1) _).trans ?_
    rw [dist_comm z.2 y.2]; linarith [a.pos_lip y.1 z.1 j.2.1 j.1, abs_nonneg (y.1 - z.1)]
  have r : 0 ≤ s.R := by linarith [abs_nonneg (z.1 - s.c.1)]
  refine u ⟨⟨z.1, b.1.trans (by linarith), (dist_triangle _ z.2 _).trans ?_⟩, z, m, v⟩
  rw [dist_comm _ z.2]; linarith

lemma harvest_tail [KitPt] [BaseAPI] [TimeAPI]
    (R : s.R ∈ Ioc 0 1)
    (a : (s.frame p).Tight p) (r : (s.frame p).Rules)
    (G x) (ls : Lit (rakeSquare p x)) (l : Lit (harvest s p δ x G))
    (t : Tpath (s.packet (s.frame p) x (marked s p δ G)))
    (y : ESU) (hy : |y.1 - s.c.1| ≤ 0.0005 * s.R)
    {C : ℝ} (hc : 0 ≤ C)
    (e : ∀ j, j ∉ marked s p δ G →
      ‖stoFn (((s.frame p).matrix y.1)†.col j) y.2‖ ≤ C) :
    ‖toFn (rakeSquare p x - harvest s p δ x G) y‖ ≤
      (Fintype.card (s.frame p).Label : ℝ) * (‖(s.frame p).coeff x y.1‖ * C) := by
  have hh := congrFun ((ls.sub l).slice_eq y.1) y.2
  change _ = toFn _ y at hh
  rw [← hh, map_sub, Pi.sub_apply, rakeSquare_resolve a,
    harvest, r.rebuild_slice t (packet_supp _ R _ _ _), fold_self]
  swap
  · unfold Period.len; nlinarith [Period.valid, Real.two_le_pi, R.2]
  dsimp only
  rw [add_sub_cancel, LocalScale.packet, s.cutoff_one R.1 hy, one_smul, ← map_sub]

  have sum (x : Arr (s.frame p).Label) : x=∑ j, x j • unit j := by
    classical
    funext j; simp [Finset.sum_apply, unit_apply]
  rw [Rake.synth_apply, sum (WithLp.ofLp _), map_sum, map_sum, Finset.sum_apply, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [map_smul, MatOp.ap_unit, map_smul, Pi.smul_apply, norm_smul,
    PiLp.sub_apply]
  simp only
  by_cases hj : j ∈ marked s p δ G
  · rw [indicator_of_mem hj, sub_self, norm_zero, zero_mul]; positivity
  rw [indicator_of_notMem hj, sub_zero]
  exact mul_le_mul (PiLp.norm_apply_le ..) (e _ hj) (norm_nonneg _) (norm_nonneg _)
end

variable [Scene] [RakeData] [RakeBasic] [Stage] [LabelAPI] [Yard]
    [Kit] [RakeDynamics] [BaseAPI] [TimeAPI] [RakeTransfer] [AlphaAPI] [EnergyAPI]

lemma harvest_fleck {s : Hy LocalScale} {p : Hy ℝ} {δ : ℝ} (h : Gear s p δ)
    {x : Hy RunField} (hx : Modest x) {G : Hy (Set ESU)} (k : Ev (G ⊆ s.patch))
    (ls : Ev (Lit (rakeSquare p (wavePart x))))
    (l : Ev (Lit (harvest s p δ (wavePart x) G)))
    (y : Hy ESU) (hy : Ev (near s δ G y)) :
    ‖toFn (rakeSquare p (wavePart x) - harvest s p δ (wavePart x) G) y‖ ≺[coarse] 1 := by
  have a := LabelAPI.labels h.toRakeScale s.c.1
  have g := RakeTransfer.rules h.toRakeScale s.c.1
  have t := (hx.packet _ h.toRakeScale (marked s p δ G)).1
  have d := ((hy.and k).and h.le).mono fun v => near_time v.1.1 v.1.2 v.2
  have al : ‖(s.frame p).coeff (wavePart x) y.1‖ ≲[faint] 1 := by
    have f := hx.wave_slice y.1
    exact .trans (.of_le (.of_forall (norm_nonneg _)) ((a.and f.fits).mono fun v =>
      v.1.toTight.coeff_bound v.2.self)) f.norm

  have n : ↑(Fintype.card (s.frame p).Label) ≲[coarse] 1 := by
    simpa [Rake.Label] using
      (RakeBasic.count h.toRakeScale s.c.1).mul_right (.const (Fintype.card WaveIx : ℝ))
  let w : Hy ℝ := rakeWidth p s.R
  have wp : Ev (0 < w) := (h.p_pos.and h.R_pos).mono fun v => rakeWidth_pos v.1 v.2
  have H : faint ≤ coarse := Budget.subpow_le_poly ..
  have wc : 1 ≲[coarse] w := by
    unfold w rakeWidth
    aprice [h.p_pos, h.R_pos, h.p_poly, h.high.bound.mono H]
  refine Epoch.tiny_of_steps (p := w / (width s δ / 100)) (by aprice [wp, h.pos])
    (by aprice [wp, h.pos, h.wide])
    (A := (Fintype.card (s.frame p).Label : ℝ) / √(w ^ 3)) (by aprice [wp, wc, n]) ?_
  intro m
  have hd : Ev (|y.1 - s.c.1| ≤ 0.003 * s.R) :=
    (d.and h.R_pos).mono fun v => v.1.trans (by linarith [v.2])
  obtain ⟨C, hc, hp, hm⟩ := (RakeDynamics.profile h.toRakeScale hd
    (I := WaveIx) Prod.fst).packet [] m
  have cost : (Fintype.card (s.frame p).Label : ℝ) *
      (‖(s.frame p).coeff (wavePart x) y.1‖*
      ((w / (width s δ / 100)) ^ m * (C / √(w ^ 3)))) ≲[faint]
      (w / (width s δ / 100)) ^ m * ((Fintype.card (s.frame p).Label : ℝ) / √(w ^ 3)) := by
    aprice [hc, al]

  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) cost
  filter_upwards [ls, l, a, g, t, d, h.R_pos, h.R_le, h.pos, h.le, wp, hp, hm, k, hy]
    with _ b c a g t d r e wp v w' hp m' k u
  apply harvest_tail ⟨r, e⟩ a.toTight g G _ b c t y d (by positivity)
  rintro ⟨j, i⟩ hj
  have f := distant u k v a hj
  have s' := m' j i y.2
  rw [packetTest_nil, MatOp.one_ap] at s'
  rw [← inv_div (width s δ / 100), inv_pow,
    le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ s'
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_right f w'.le).trans (le_add_of_nonneg_left zero_le_one)

end

open Micro Ultra RM Front MeasureTheory Set WGeo Action Years
open scoped Matrix Real Years.TimePrice Front.Epoch.Rates

/-! ## Kernel tails -/

variable {I J : Type} [Fintype I] [Fintype J]

open scoped Matrix.Norms.Elementwise

section
variable [Period]

lemma mass_time : timeVol.real univ = Period.len := by
  simp [timeVol, Measure.real, Period.len_pos.le]

lemma mass_cyl : cylVol.real univ = Period.len * area3.real univ := by
  rw [← mass_time]
  simp [Measure.real, cylVol, Measure.prod_prod, ← univ_prod_univ]

variable [KernelAPI] [BaseAPI]

lemma cost {X : COp I J} (h : RegularKernel .cyl X) {x : CField I}
    (hx : Fits 1 x) (y : ESU) {F : ℝ} (hf : 0 ≤ F)
    (b : ∀ z, Fintype.card I * ‖kernel .cyl X y z‖ * ‖toFn x z‖ ≤
      F * (1 + ‖toFn x z‖ ^ 2)) :
    ‖toFn (X x) y‖ ≤ F * (cylVol.real univ + wnorm 1 x ^ 2) := by
  have a := CRep.to_fn hx
  have i := a.memLp.integrable_norm_pow (by simp)
  have e : toFn (X x) y = ∫ z, kernel .cyl X y z *ᵥ toFn x z ∂cylVol :=
    h.eval hx y
  rw [e]
  refine (norm_integral_le_of_norm_le (((integrable_const 1).add i).const_mul F)
    (.of_forall ?_)).trans ?_

  · intro z; refine le_trans ?_ (b z)
    rw [pi_norm_le_iff_of_nonneg (by positivity), mul_assoc]
    intro j
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _)
      (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _)
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (integrable_const _) i, integral_const,
      smul_eq_mul, mul_one]
    have p := lpNorm_le_wnorm_coeff a.memLp
    rw [a.coeff_eq, Tcook.lp_two a.memLp.aestronglyMeasurable, Real.sqrt_le_iff] at p
    gcongr; exact p.2
end

variable [Request] [Design] [Scene]

lemma len_pos : Ev (1 ≤ Period.len) :=
  .of_forall (by intro; unfold Period.len; nlinarith [Period.valid, Real.two_le_pi])

lemma len_poly : Period.len ≲[coarse] 1 := by
  change Yperiod ≲[coarse] 1
  price [Yperiod_bounds]

lemma volume_poly : cylVol.real univ ≲[coarse] 1 := by
  exact .trans (.of_ev_eq (.of_forall mass_cyl)) (len_poly.mul_right (.const _))

section
variable {s : Hy LocalScale} {p A : Hy ℝ} {δ : ℝ} (h : Gear s p δ)
    (ap : A ≲[coarse] 1)
    {X : Hy (COp I J)} (sw : ∀ m, Swift .cyl .base A p m X)
    (y z : Hy ESU)

include h ap sw

lemma ker_poly : ‖kernel .cyl X y z‖ ≲[coarse] 1 := by
  have k := ((sw 0).bound y z).mono (Budget.base_le coarse)
  simp only [pow_zero, div_one, Page.dim] at k
  exact k.trans (by aprice [ap, h.p_poly])

lemma ker_thin (d : Ev (width s δ / 10000 ≤ cdist y z)) :
    ‖kernel .cyl X y z‖ ≺[coarse] 1 := by
  let r : Hy ℝ := (1 + p * cdist y z)⁻¹
  refine Epoch.tiny_of_steps (p := r)
    (by unfold r; aprice [h.pos, h.p_pos, d])
    (by unfold r; aprice [h.pos, h.p_pos, d, h.high'])
    (A := A * p ^ 4) (by aprice [ap, h.p_poly]) ?_
  intro m
  refine (((sw m).bound y z).mono (Budget.base_le faint)).trans (.of_ev_eq (.of_forall ?_))
  intro
  unfold r; rw [inv_pow, div_eq_mul_inv]; exact mul_comm ..
end

/-- Small near the samples and polynomial globally. -/
structure Fleck (s : Hy LocalScale) (δ : ℝ) (G : Hy (Set ESU)) (x : Hy (CField I)) : Prop where
  fits : Ev (Fits 1 x)
  poly : wnorm 1 x ≲[coarse] 1
  thin (z : Hy ESU) (hz : Ev (near s δ G z)) : ‖toFn x z‖ ≺[coarse] 1

namespace Fleck
variable [BaseAPI]
    {s : Hy LocalScale} {δ : ℝ} {G : Hy (Set ESU)} {x : Hy (CField I)}

lemma nearby (f : Fleck s δ G x) (y z : Hy ESU) (hy : Ev (y ∈ G))
    (d : Ev (cdist y z ≤ width s δ / 10000)) :
    ‖toFn x z‖ ≺[coarse] 1 := by
  let z' : Hy ESU := (fold (z.1 - y.1) + y.1, z.2)
  have n := f.thin z' ((hy.and d).mono fun v => ⟨y, v.1, by
    rw [Prod.dist_eq, Real.dist_eq]
    unfold z'; dsimp only; rw [add_sub_cancel_right, ← arc, arc_comm, dist_comm]; exact v.2⟩)
  have e : Ev (‖toFn x z'‖ = ‖toFn x z‖) := by
    filter_upwards [f.fits] with _ h
    let b (t) := toFn x (t + y.1, z.2)
    have hp : Function.Periodic b Period.len := by
      intro t; unfold b
      rw [add_right_comm]; exact (CRep.to_fn h).per (t + y.1, z.2)
    change ‖b _‖ = _
    rw [periodic_fold hp]; simp [b]
  aprice [n, e]

variable {p A : Hy ℝ} (h : Gear s p δ)
    (ap : A ≲[coarse] 1)
    {X : Hy (COp I J)} (sw : ∀ m, Swift .cyl .base A p m X)
include h ap sw

lemma spend (f : Fleck s δ G x) (y : Hy ESU) (hy : Ev (y ∈ G))
    {F : Hy ℝ} (hf : Ev (0 < F)) (r : 1 ≲[coarse] F) :
    Ev (∀ z, Fintype.card I * ‖kernel .cyl X y z‖ * ‖toFn x z‖ ≤
      F * (1 + ‖toFn x z‖ ^ 2)) := by
  refine ev_forall.mpr fun z => ?_
  by_cases d : Ev (cdist y z ≤ width s δ / 10000)
  · aprice [ker_poly h ap sw y z, f.nearby y z hy d, r, hf]
  · have d' : Ev (width s δ / 10000 ≤ cdist y z) := by aprice [d]
    have a : Ev (Fintype.card I * ‖kernel .cyl X y z‖ ≤ F) := by
      aprice [ker_thin h ap sw y z d', r, hf]
    exact (a.and hf).mono fun v => mul_le_mul v.1
      (by nlinarith [sq_nonneg (1 - ‖toFn x z‖)]) (norm_nonneg _) v.2.le

lemma sample [KernelAPI] (f : Fleck s δ G x)
    {B : Hy ℝ} (hb : Ev (0 < B)) (r : 1 ≲[coarse] B) :
    Ev (∀ y ∈ G, ‖toFn (X x) y‖ ≤ B) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  let T : Hy ℝ := cylVol.real univ + wnorm 1 x ^ 2
  have ht : Ev (0 ≤ T) := .of_forall (by intro; unfold T; positivity)
  have k : T ≲[coarse] 1 := .add volume_poly (by aprice [f.poly])
  have F : Ev (0 < B / (1 + T)) := by aprice [hb, ht]
  filter_upwards [F, (sw 0).reg, f.fits,
    spend h ap sw f y hy F (by aprice [hb, r, ht, k]), ht] with _ a b c d e
  refine (cost b c y a.le d).trans ?_
  change _ * T ≤ B
  calc
    _ ≤ B / (1 + T) * (1 + T) := mul_le_mul_of_nonneg_left (by linarith) a.le
    _ = B := div_mul_cancel₀ _ (by positivity)
end Fleck

/-! ## Exact extension

We will add an exact correction for a Lit field small on the samples,
using pointwise clipping of the residual. Helpers first.
-/

section Clip

def trim (D : ℝ) (v : Arr I) := (D / max D ‖v‖) • v

omit [Request] [Design] [Scene]

lemma trimmed [Period] [BaseAPI] {D : ℝ} (hd : 0 < D) {x : CField I} (h : Lit x) :
    let y := coeff (trim D ∘ toFn x)
    Lit y ∧ (∀ z, ‖toFn y z‖ ≤ D) ∧
    ∀ z, ‖toFn x z‖ ≤ D → toFn y z = toFn x z := by
  have c : Continuous (trim (I := I) D) :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun _ => (hd.trans_le (le_max_left ..)).ne')).smul continuous_id
  have a := CRep.of_continuous (fun z => congrArg (trim D) (h.rep.per z)) (c.comp h.cont)
  dsimp only
  have e := a.toFn_eq (c.comp h.cont)
  refine ⟨⟨a.fits, by rw [e]; exact c.comp h.cont⟩, ?_, ?_⟩
  · rw [e]; intro z
    rw [Function.comp_apply, trim, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right D _) (by positivity)
      _ = D := div_mul_cancel₀ _ (by positivity)
  · rw [e]; intro z hz
    rw [Function.comp_apply, trim, max_eq_left hz, div_self hd.ne', one_smul]

lemma lp_const {Z E : Type} [MeasurableSpace Z] [NormedAddCommGroup E]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → E} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ z, ‖f z‖ ≤ D) :
    lpNorm f 2 μ ≤ D * √(μ.real univ) := by
  refine (lpNorm_mono_real (memLp_const _) h).trans ?_
  rw [Tcook.lp_two aestronglyMeasurable_const, Real.norm_of_nonneg hd, integral_const,
    smul_eq_mul, mul_comm (μ.real _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
end Clip

/-- Slot prices scaled by B. -/
abbrev Portion (p B : Hy ℝ) (x : Hy (CField I)) :=
  Mixed faint (p ^ (0.5 : ℝ) * B) (p ^ (0.5 : ℝ) * B)
    (p ^ (1.5 : ℝ) * B) (p ^ 2 * B) x

def crumb [Period] (p : ℝ) := p⁻¹ / Period.len

lemma paid [BaseAPI] [TimeAPI]
    {p B : Hy ℝ} (hp : Ev (1 ≤ p)) (r : p⁻¹ ≲[faint] B)
    {x : Hy (CField I)} (h : Ev (Lit x)) (a : Ev (∀ z, ‖toFn x z‖ ≤ crumb p)) :
    Portion p B x := by
  unfold crumb at a
  have hd : Ev (0 ≤ p⁻¹ / Period.len) := by aprice [hp, len_pos]
  refine ⟨h, ?_, ?_, ?_, ?_⟩

  · have e : Ev (wnorm 1 x ≤
          √(Fintype.card I) * (p⁻¹ / Period.len * √(Period.len * area3.real univ))) := by
      filter_upwards [h, a, hd] with _ l k b
      have m := wnorm_coeff_le l.rep.memLp
      rw [l.rep.coeff_eq] at m
      rw [← mass_cyl]
      exact m.trans (mul_le_mul_of_nonneg_left (lp_const _ b k) (Real.sqrt_nonneg _))
    aprice [e, hp, len_pos, r, (.of_forall (wnorm_nonneg ..) : Ev (0 ≤ wnorm 1 x))]
  · intro t
    have e : Ev (wnorm 1 (atTime x t) ≤
          √(Fintype.card I) * (p⁻¹ / Period.len * √(area3.real univ))) := by
      filter_upwards [h, a, hd] with _ l k b
      have m := wnorm_scoeff_le (l.slice t).memLp
      rw [(l.slice t).coeff_eq] at m
      exact m.trans (mul_le_mul_of_nonneg_left (lp_const _ b (fun _ => k _)) (Real.sqrt_nonneg _))
    exact .trans (.of_le (.of_forall (wnorm_nonneg ..)) e) (by aprice [hp, len_pos, r])
  · have e : Ev (edgeNorm x ≤ p⁻¹ / Period.len * √Period.len) := by
      filter_upwards [h, a, hd] with _ l k b
      nth_rw 2 [← mass_time]
      refine lp_const _ b (fun t => ?_)
      rw [Real.norm_of_nonneg (l.brink_nonneg _)]
      exact ciSup_le fun _ => k _
    exact .trans (.of_le (.of_forall (edgeNorm_nonneg _)) e) (by aprice [hp, len_pos, r])
  · exact fun y => .trans (.of_le (.of_forall (norm_nonneg _)) (a.mono fun k => k y))
      (by aprice [hp, len_pos, r])

lemma settle [BaseAPI] [TimeAPI]
    {p B : Hy ℝ} (hp : Ev (1 ≤ p)) (r : p⁻¹ ≲[faint] B)
    {x y : Hy (CField I)} (hx : Ev (Lit x)) (hy : Portion p B y)
    {G : Hy (Set ESU)} (k : Ev (∀ z ∈ G, ‖toFn (x - y) z‖ ≤ crumb p)) :
    ∃ v : Hy (CField I), Ev (EqOn (toFn x) (toFn v) G) ∧ Portion p B v := by
  have d : Ev (0 < crumb p) := by unfold crumb; aprice [hp, len_pos]
  have a := ((hx.and hy.lit).and d).mono fun h => trimmed h.2 (h.1.1.sub h.1.2)
  refine ⟨_, ?_, (paid hp r (a.mono fun h => h.1) (a.mono fun h => h.2.1)).add hy⟩
  filter_upwards [k, a] with _ k a z hz
  rw [map_add, Pi.add_apply, a.2.2 z (k z hz), map_sub, Pi.sub_apply, sub_add_cancel]

/-! ## Paying for the terms -/

variable {p : Hy ℝ} {G : Hy (Set ESU)}

lemma portion_wave {B : Hy ℝ} (hp : Ev (1 ≤ p))
    {x : Hy Wave} (hy : Yield p B x)
    {X : Hy (COp WaveIx I)} (l : Lamp faint (p ^ (0.5 : ℝ)) p X) :
    Portion p B (X x) :=
  let a := l.of_l2 (hy.lit.mono Lit.fits) hy.l2
  ⟨a.lit, a.l2, l.slice hy.lit hy.slice,
    (l.edge hy.lit hy.edge).trans (by aprice [hp]),
    fun y => (l.point_of_slice hy.lit hy.slice y).trans (by aprice [hp])⟩

lemma portion_error {B : Hy ℝ} (hp : Ev (1 ≤ p)) (r : p⁻¹ ≲[faint] B)
    {x : Hy (CField I)} (h : EllPrice p p⁻¹ x) :
    Portion p B x := by
  apply h.mono <;> aprice [hp, r]

variable [BaseAPI] [TimeAPI] [KernelAPI] [LampAPI] {s : Hy LocalScale} {δ : ℝ}

lemma fill (h : Gear s p δ) {A B : Hy ℝ}
    (r : p⁻¹ ≲[faint] B) (r' : B ≲[faint] 1)
    (ap : A ≲[coarse] 1)
    {X : Hy (COp I J)} (sw : ∀ m, Swift .cyl .base A p m X)
    {x y : Hy (CField I)}
    (fx : Ev (Fits 1 x)) (lx : wnorm 1 x ≲[faint] 1)
    (fy : Ev (Fits 1 y)) (ly : wnorm 1 y ≲[faint] B)
    (e : Lamp faint A p X → Portion p B (X y))
    (thin : ∀ z : Hy ESU, Ev (near s δ G z) → ‖toFn (x - y) z‖ ≺[coarse] 1) :
    ∃ v : Hy (CField J), Ev (EqOn (toFn (X x)) (toFn v) G) ∧ Portion p B v := by
  have f : Fleck s δ G (x - y) := by
    refine ⟨(fx.and fy).mono fun b => b.1.sub b.2, ?_, thin⟩
    refine Budget.Bound.mono (.trans (.of_le (.of_forall (wnorm_nonneg ..))
      ((fx.and fy).mono fun b => (b.1.self.sub b.2.self).wnorm_le)) (lx.add (ly.trans r')))
      (Budget.subpow_le_poly ..)

  have l := lamp_faint (sw 8) h.p_one
  refine settle h.p_one r (l.lit fx) (e l) ?_
  simp only [← map_sub]
  exact f.sample h ap sw
    (by unfold crumb; aprice [len_pos, h.p_pos])
    (by unfold crumb; aprice [len_pos, h.p_pos, len_poly, h.p_poly])

variable [RakeData] [RakeBasic] [Stage] [LabelAPI] [Yard]
    [Kit] [RakeDynamics] [RakeTransfer] [AlphaAPI] [EnergyAPI]
    [FrameEndpoint] [KitSym] [SlotAPI]

public theorem provideVigil [Pace] [Timing] : VigilAPI where
  vigil hx _ _ _ hs δ d := by
    rename_i x i s p
    have h := gear hs (δ := δ) d
    obtain ⟨g, f⟩ := hx.forecast h.p_one h.p_poly
    refine ⟨token s p δ (wavePart x) g, ?_, fun G _ => upper h hx f G,
      bank h hx f, dispersed h hx f hs, ?_⟩
    · exact h.p_pos.mono fun hp G => (token_amounts _ _ _ _ _ _ hp).1
    intro I _ O a sel w G k

    obtain ⟨X, Y, P⟩ := f.predict sel w
    let B : Hy ℝ := token s p δ (wavePart x) g G
    have m := h.p_pos.mono fun hp => token_amounts s p δ (wavePart x) g G hp
    have r : p⁻¹ ≲[faint] B := .of_le (by aprice [h.p_pos]) (m.mono fun v => v.1)
    have b : B ≲[faint] 1 := upper h hx f G

    have y := harvest_yield h hx g G
    have ls := hx.square_lit p
    obtain ⟨v, ev, jv⟩ := fill h r b (by aprice [h.p_pos, h.p_poly])
      (fun n => (P.wave n).swift) (ls.mono Lit.fits) (hx.resolution_l2 p).norm
      (y.lit.mono Lit.fits) y.l2 (portion_wave h.p_one y)
      (harvest_fleck h hx k ls y.lit)

    have a := f.price.lit.mono fun l => loan_rep s δ g l G
    have z := a.mono fun l => l.fits
    have c : wnorm 1 (coeff (loan s δ g G)) ≲[faint] B :=
      .trans (.of_le (.of_forall (wnorm_nonneg ..))
        (a.mono fun l => wnorm_coeff_le l.memLp))
        (.mul_left (.const _) (.of_le (.of_forall lpNorm_nonneg) (m.mono fun v => v.2.2)))
    have e (l : Lamp faint 1 p Y) : Portion p B (Y (coeff (loan s δ g G))) := by
      apply (l.of_l2 z c).mono <;> aprice [h.p_one]

    have thin (y : Hy ESU) (hy : Ev (near s δ G y)) :
        ‖toFn (g - coeff (loan s δ g G)) y‖ ≺[coarse] 1 := by
      have n : Ev (‖toFn (g - coeff (loan s δ g G)) y‖ = 0) := by
        filter_upwards [hy, f.price.lit, a, h.pos] with _ hy l k w
        obtain ⟨z, hz, d⟩ := hy
        rw [Prod.dist_eq, max_le_iff] at d
        rw [map_sub, k.toFn_eq (loan_cont _ _ _ l _), Pi.sub_apply,
          loan, shade_one s δ w hz (d.2.trans (by linarith)),
          one_smul, sub_self, norm_zero]
      aprice [n]
    obtain ⟨u, eu, ju⟩ := fill h r b (.const _) (fun n => (P.ell n).swift)
      (f.price.lit.mono Lit.fits) f.price.l2 z c e thin

    refine ⟨_, ?_, (portion_error h.p_one r P.error).add (jv.add ju)⟩
    filter_upwards [ev, eu, P.square] with _ ev eu sq y hy
    rw [sq] at ev
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    rw [ev hy, eu hy, sub_add_cancel]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Watch.provideVigil

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Watch
