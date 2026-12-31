module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Solo
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tapestry

/-!
# Score measurements and weighing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ} {Ω : Type} {p : Run Ω}
    {R J : Type} {N : R → ℕ} [∀ a, NeZero (N a)]
    {s : Score g D (Tag.shape (J := J) N)}
    {m n : Type} [Fintype m] [Fintype n]

namespace Score

structure Played (s : Score g D (Tag.shape (J := J) N)) (r : ℝ) : Prop
    extends s.Tuned r where
  ensemble : s.Ensemble

namespace Played

open Probability.Langlands

variable (H : s.Played r)

include H in
lemma far : s.cloth.FarTests :=
  H.toTuned.far H.ensemble

abbrev tape : Tapestry (Marker.shape (J := J) N) D.W g.G :=
  H.toTuned.law.shuttle

variable (S : Stack (Marker.shape (J := J) N) m)

lemma trim (Q : ℕ → Point m) : Trimly g (fun k => H.tape k S (Q k)) :=
  H.toTuned.law.trim S Q

lemma size (Q : Point m) :
    ∀ᶠ k in home.f, dist (H.tape k S Q) 0 ≤ (k + 1 : ℝ)^2 :=
  (H.trim S _).size.linear_square

lemma slope (Q : Point m) (a : ℕ) :
    ∀ᶠ k in home.f, (g.D k _).SlopeLe (H.tape k S Q) (((k+1:ℝ)^a)⁻¹) :=
  (H.toTuned.law.made S.fringe (fun _ => Q)).lit.wash_slope a

variable [Finite R] [Finite J] [DecidableEq m]

/-- Pitch of a plain measurement. -/
private abbrev front (s : Score g D (Tag.shape (J := J) N)) : m → ℕ :=
  s.pitch (Layout.outer _ (fun _ => false))

lemma metric (Q P : Point m) :
    Tendsto (fun k => dist (H.tape k S Q) (H.tape k S P))
      home.f (𝓝 (√r * dist Q P)) := by
  have e : Tendsto (fun k => dist (jazz g D (front s) k Q) (jazz g D (front s) k P)
        - dist (H.tape k S Q) (H.tape k S P)) home.f (𝓝 0) :=
    (H.toTuned.law.reflected H.tune.costs H.far false S (.const Q) (.const P)).limit
  simpa using (H.tune.metric (front s) Q P).sub e

private lemma error {x y : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : home.N 0.39 (fun k => x k ^ 2 - y k ^ 2)) :
    Tendsto (fun k => x k - y k) home.f (𝓝 0) :=
  (Run.N.of_sq (h.abs.lower (.of_forall fun k => ⟨sq_nonneg _, by
    rcases le_total (x k) (y k) with l|l
    · exact le_abs.mpr (.inr (by nlinarith [hx k]))
    · exact le_abs.mpr (.inl (by nlinarith [hy k]))⟩))).limit

private lemma heat (Q : Point m) {t} (ht : home.M 0.39 t)
    (e : Hue fun k => Cov.scale (-t k) Q)
    (b : ∀ᶠ k in home.f, |t k| ≤ (k:ℝ) ^ (0.87:ℝ))
    (v : Grant home) (hv : vanishing home ≤ v)
    (d : v.Pays fun k => Noise.loss k * |t k|) :
    v.Pays fun k => dist (warm (H.tape k S Q) (t k)) (H.tape k S (Cov.scale (-t k) Q)) := by
  let x k := dist (warm (jazz g D (front s) k Q) (t k))
    (jazz g D (front s) k (Cov.scale (-t k) Q))
  let y k := dist (warm (H.tape k S Q) (t k)) (H.tape k S (Cov.scale (-t k) Q))
  have h : Tendsto (fun k => -(x k - y k)) home.f (𝓝 (-0)) :=
    (error (fun _ => dist_nonneg) (fun _ => dist_nonneg)
      (H.toTuned.law.heated H.tune.costs H.far S (.const Q) e ht)).neg
  simp only [neg_zero, neg_sub] at h
  have a : v.Pays x := by
    apply (d.times √r).pay
    filter_upwards [H.tune.good (Fintype.card m), H.tune.speed, levels home (front (m := m) s), b,
      (show Timbre home _ from .const Q).fits] with k good speed l b fits
    have w := good.profile_warm (H.tune.physical k) le_rfl l fits
      (t := -t k) (by rwa [abs_neg]) (R := Cov.scale (-t k) Q) rfl
    rw [neg_neg, speed, abs_neg] at w
    exact w
  simpa only [sub_add_cancel] using! (hv (pays_vanishing h)).add a

lemma thermal (Q : Point m) (t : ℝ) :
    Tendsto (fun k => dist (warm (H.tape k S Q) t) (H.tape k S (Cov.scale (-t) Q))) home.f (𝓝 0) :=
  (H.heat S Q (.const t) (.const _)
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.87)).comp home.grow).eventually
      (eventually_ge_atTop |t|)) (vanishing home) (fun _ h => h)
    (pays_vanishing (by simpa using! (fades home).mul_const |t|))).limit
    (.of_forall fun _ => dist_nonneg)

lemma longHeat (Q : Point m) :
    Tendsto (fun k => dist (warm (H.tape k S Q) (long k))
      (H.tape k S (Cov.scale (-(long k)) Q)) / long k) home.f (𝓝 0) := by
  have pos (k) : 0 ≤ long k := by unfold long; positivity
  have hm : home.M 0.39 long := by
    apply (home.m_width (by norm_num)).lower
    filter_upwards [home.grow.eventually (eventually_ge_atTop 1)] with k hk
    refine ⟨pos k, ?_⟩
    simpa using! Real.rpow_le_rpow_of_exponent_le hk
      (by norm_num : (0.81:ℝ) ≤ 1)
  have e : Hue (fun k => Cov.scale (-(long k)) Q) := by
    refine (Tame.const Q).scaled ?_
    simp only [abs_neg,abs_of_nonneg (pos _)]
    exact .self
  have b : ∀ᶠ k in home.f, |long k| ≤ (k:ℝ) ^ (0.87:ℝ) := by
    filter_upwards [home.grow.eventually (eventually_ge_atTop 1)] with k hk
    rw [abs_of_nonneg (pos k)]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  refine Pays.limit ?_ (.of_forall fun k => div_nonneg dist_nonneg (pos k))
  exact H.heat S Q hm e b (toLong home) vanishing_long (by
    refine pays_vanishing ((fades home).congr' ?_)
    filter_upwards [home.grows_long.eventually (eventually_gt_atTop 0)] with k hk
    change Noise.loss k = Noise.loss k * |long k| / long k
    change 0 < long k at hk
    rw [abs_of_pos hk,mul_div_cancel_right₀ _ hk.ne'])

lemma longitude (P Q : Point m) :
    Tendsto (fun k => lon (H.tape k S Q) - lon (H.tape k S P))
      home.f (𝓝 (-r * (logVol Q - logVol P))) := by
  have d : Tendsto (fun k => dist (warm (H.tape k S Q) 1) (H.tape k S P))
      home.f (𝓝 (√r * dist (Cov.scale (-1) Q) P)) := by
    refine (H.metric S (Cov.scale (-1) Q) P).congr_dist ?_
    apply squeeze_zero (fun _ => dist_nonneg) _ (H.thermal S Q 1)
    intro k
    rw [dist_comm, Real.dist_eq]
    exact abs_dist_sub_le ..
  have u := ((((d.pow 2).sub ((H.metric S Q P).pow 2))).sub
    (tendsto_const_nhds (x := (Fintype.card m : ℝ)*r))).div_const 2
  rw [mul_pow, mul_pow, Real.sq_sqrt H.tune.pos.le,
    Point.dist_comm, Cov.dist_scale_sq, Point.dist_comm Q P] at u
  convert u.congr' (f₂ := fun k => lon (H.tape k S Q) - lon (H.tape k S P)) ?_ using 2
  · ring
  · filter_upwards [H.tune.rate_ribbon m] with k hk
    rw [Nat.card_eq_fintype_card] at hk
    rw [dist_warm_sq,hk]
    ring

lemma weighs : Weighs home.f r H.tape where
  pos := H.tune.pos
  rate := H.tune.rate
  metric S Q P := H.metric S Q P
  longitude S Q P := H.longitude S Q P
  thermal S Q t := by
    classical
    exact H.thermal S Q t

omit [Finite R] [Finite J] in
private lemma jazz_far [DecidableEq n]
    (l : m ⊕ n → ℕ) (A : Matrix n m ℂ)
    {Q P : ℕ → Point (m ⊕ n)} (q : Hue Q) (u : Hue P) (T : Tune g D r) :
    home.N 0.39 (fun k =>
      dist (jazz g D l k (lower A • Q k)) (jazz g D l k (lower A • P k)) ^ 2 -
      dist (jazz g D l k (Q k)) (jazz g D l k (P k)) ^ 2) := by
  let x (P : ℕ → Point (m ⊕ n)) := T.envelope l P
  have y (P : ℕ → Point (m ⊕ n)) (u : Hue P) :=
    sharp_tiny (T.chord (d := l) (u.timbre home) (lined D (.const A) _ _))
  have v := clear_scene.toFocus.meter (T.costs (m ⊕ n)) false
    (x Q).lit (x P).lit
    (x (fun k => lower A • Q k)).lit (x (fun k => lower A • P k)).lit
    (p := home) (fun k => Noise.lowerGate (liner D k A))
    (y Q q) (y P u)
  simp only [meter] at v
  simp only [sq_sub_sq]
  exact (((x _).toTrimly.dist (x _).toTrimly).add
    ((x _).toTrimly.dist (x _).toTrimly)).mn v

lemma far_square [DecidableEq n] (Y : Stack (Marker.shape (J := J) N) (m ⊕ n))
    (A : Matrix n m ℂ)
    {Q P : ℕ → Point (m ⊕ n)} (q : Hue Q) (u : Hue P) :
    Tendsto (fun k =>
      dist (H.tape k Y (lower A • Q k)) (H.tape k Y (lower A • P k)) ^ 2 -
      dist (H.tape k Y (Q k)) (H.tape k Y (P k)) ^ 2) home.f (𝓝 0) := by
  have a := H.toTuned.law.square H.tune.costs H.far Y q u
  have b := H.toTuned.law.square H.tune.costs H.far Y
    (q.act (.const (lower A))) (u.act (.const (lower A)))
  have c : home.N 0.39 (fun k =>
      dist (s.cloth.plain k (lower A • Q k)) (s.cloth.plain k (lower A • P k)) ^ 2 -
      dist (s.cloth.plain k (Q k)) (s.cloth.plain k (P k)) ^ 2) :=
    jazz_far (front s) A q u H.tune
  exact ((c.add a).sub b).limit.congr' (.of_forall fun k => by
    dsimp only [tape]
    ring)

end Played
end Score

end OAI.NumberTheory.Langlands.BlochKato.Cal
