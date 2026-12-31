module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Season
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Breakout
import OAI.NumberTheory.Langlands.PhaseUnfold

/-!
# Medium seating

At ordinary rel spots the release mean estimate suffices.
For a ray spot, read at a leg (also living on the ordinary
phase spaces); compare by forward lens.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier

open Langlands
open _root_.Filter Grant Topology _root_.MeasureTheory Langlands.TimeGroup Set Pump

section

variable {I : Type} {p : Run I} {a : ℕ → ℝ}

/-- From mean-square tabs to fees on long scale at a spot. -/
lemma tab_long {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    {ν : ∀ k, Measure (Ω k)} {v : ∀ i, Ω (p.k i)} (l : Lives p ν v)
    (nn : ∀ k, 0 ≤ a k) (t : longPay.Pays a)
    {f : ∀ k, Ω k → ℝ} (nonneg : ∀ k z, 0 ≤ f k z)
    (e : ∀ᶠ k in home.f, IsFiniteMeasure (ν k) ∧
      Tab (ν k) (a k ^ 2) (fun z => f k z ^ 2)) :
    (toLong p).Pays (fun i => f _ (v i)) := by
  have ht : Tendsto (fun k => a k / long k) home.f (𝓝 0) :=
    Pays.limit (p := home) t <|
      (home.grows_long.eventually (eventually_ge_atTop 0)).mono fun k h => div_nonneg (nn k) h
  apply pays_vanishing
  refine tendsto_order.2 ⟨fun x h =>
    (p.grows_long.eventually (eventually_ge_atTop 0)).mono fun i g =>
      h.trans_le (div_nonneg (nonneg _ _) g),?_⟩
  intro x hx
  refine l.via_tab (P := fun k z => f k z / long k < x) (fun k => a k ^ 2)
    (fun k => (long k * (x/2)) ^ 2) ?_ ?_
  · simpa only [← div_pow, div_div, zero_div, zero_pow (by decide : 2 ≠ 0)]
      using (ht.div_const (x/2)).pow 2
  · filter_upwards [e,home.grows_long.eventually (eventually_gt_atTop 0)] with k z p
    change 0 < long k at p
    refine ⟨by positivity,z.1,_,z.2, fun w d => ?_⟩
    exact (div_le_iff₀' p |>.mpr (le_of_sq_le_sq d (by positivity))).trans_lt (half_lt_self hx)

lemma pays_const (p : Run I) (c : ℝ) : (toLong p).Pays (fun _ => c) :=
  pays_vanishing (tendsto_const_nhds.div_atTop p.grows_long)

end

variable {μ : Mission} {I : Type} {p : Run I}
    (K : Keyboard μ) {A T : Line}
    (x : Carton K.toKit.drum A) (y : Carton K.toKit.drum T)

abbrev κ (μ : Mission) (k) := kappa (μ.C.G k)
abbrev Stream (μ : Mission) (p : Run I) := ∀ i, Step μ (p.k i)

lemma leg_lives {q} {w} (h : Deck.LegSpot μ.C p q w) (n) :
    Lives p (κ μ) (fun i => μ.C.leg (p.k i) n (w i)) := by
  intro s hs
  refine Lives.eventually h (P := fun k z => (⟨k,μ.C.leg k n z⟩ : Sigma (Step μ)) ∈ s) ?_
  have t : Tendsto (fun k => ENNReal.ofReal (logPrime q) *
      κ μ k {z | (⟨k,z⟩ : Sigma (Step μ)) ∉ s}) home.f (𝓝 0) := by
    simpa only [mul_zero] using! ENNReal.Tendsto.const_mul
      (UFrame.eventually_tail.mp hs) (Or.inr (ENNReal.ofReal_ne_top (r := logPrime q)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (.of_forall fun _ => bot_le) (.of_forall fun k => ?_)
  exact (Measure.le_map_apply (continuous_phaseLeg _ _).aemeasurable
    {z | (⟨k,z⟩ : Sigma (Step μ)) ∉ s}).trans (map_phaseLeg_le _ _ _ _)

variable (v : Tile)

abbrev atZone (μ : Mission) (v : Tile) (k) := (v.arc μ k).zone
abbrev Here (v : Tile) (z : Stream μ p) :=
  ∀ᶠ i in p.f, z i ∈ atZone μ v (p.k i)

lemma here {z : Stream μ p} {b : TimeGroup μ.C.base.G} {c}
    (e : b.1.toAdd ∈ interior μ c) (m : μ.C.paint b.2 = 1)
    (h : Tendsto (fun i => μ.C.blur (p.k i) (z i)) p.f (𝓝 b)) :
    Here (tile μ c) z := by
  have x := (continuous_fst.toAdd.tendsto b).comp h
  have y := ((μ.C.paint.continuous.comp continuous_snd).tendsto b).comp h
  exact ((x.eventually ((interior_open μ c).mem_nhds e)).and
    (y.eventually (show {μ.C.paint b.2} ∈ 𝓝 (μ.C.paint b.2) by simp [nhds_discrete]))).mono
    fun _ ⟨a,d⟩ => ⟨⟨a.1,a.2.le⟩, Eq.trans d m⟩

abbrev patchLaw (μ : Mission) (v : Tile) (k) :=
  frame ((κ μ k).restrict (atZone μ v k))

variable {z : Stream μ p}

lemma here_lives (l : Lives p (κ μ) z) (m : Here v z) :
    Lives p (patchLaw μ v) z := by
  refine (l.restrict (fun k => (v.arc μ k).zone_meas) m).frame (flat_pos μ v.r) (fun k => ?_)
  rw [Measure.restrict_apply_univ, ← (v.arc μ k).zone_mass]
  exact (ofReal_measureReal (by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _)).symm

lemma lens_tile {k} (h : (v.arc μ k).Framed) :
    (v.arc μ k).lens = patchLaw μ v k := by
  have w : (v.arc μ k).measure =
      ENNReal.ofReal (deep k) • ((κ μ k).restrict (atZone μ v k)) := by
    let b := v.arc μ k
    have d : (fun z => ENNReal.ofReal (stroke b.i b.whole z)) =
        b.zone.indicator (fun _ => ENNReal.ofReal (deep k)) := by
      funext z
      rw [h.tracks]
      by_cases e : z ∈ b.zone
      · rw [indicator_of_mem e, indicator_of_mem e]
        exact congrArg _ (b.same _)
      · rw [indicator_of_notMem e,indicator_of_notMem e, ENNReal.ofReal_zero]
    unfold Arc.measure Arc.window iris
    rw [d,withDensity_indicator b.zone_meas,withDensity_const]
  rw [Arc.lens,w,frame_smul (deep_pos _)]

lemma opens_tile {t} (pos : 0 < t) :
    ∀ᶠ k in home.f, (v.arc μ k).Opens t := by
  have a : home.M 0.4039
      (fun k => 8 * allowance k * t * Real.exp (v.x + v.r.w)) :=
    (((Run.M.const _).mul (.yardstick _)).mul (.const _)).mul (.const _)
  filter_upwards [v.framed μ,a.ev (by norm_num) (by norm_num : (0.4039:ℝ)<0.4049)]
    with k h e
  refine ⟨h,pos,fun z m => ?_⟩
  change _ ≤ deep k * Real.exp _
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr m.1.2)
    (mul_nonneg (mul_nonneg (by norm_num) ((visor k).nn _)) pos.le)).trans
      ((le_abs_self _).trans e)

abbrev cell (z : Stream μ p) : Keys p ((v.path μ).hoop K) := fun i => shoot μ (z i)

lemma placed (m : Here v z) :
    ∀ᶠ i in p.f, Masked μ (z i) ∧
      Rubbing (((v.path μ).hoop K).snap.point _ (cell K v z i)) (read μ 0 (z i)) :=
  (m.and (p.tendsto.eventually (v.visible μ))).mono fun _ ⟨h,e⟩ =>
    ⟨h.2,spot_rub (e _ h)⟩

variable {K x y}

lemma here_pays (l : Lives p (κ μ) z) (m : Here v z)
    {f : Cells ((v.path μ).hoop K).band A T}
    (hx : Prepared (K := K) x) (hy : Prepared (K := K) y)
    (e : Sounds longPay x y ((v.path μ).hoop K).band f) {t} (pos : 0 < t) :
    (toLong p).Pays (fun i => charge K x y t (f _) (z i)) := by
  refine tab_long (here_lives v l m)
    (f := fun k => charge K x y t (f k))
    (a := fun k => 2 * noise K x y (v.arc μ k) (f k))
    (fun _ => mul_nonneg (by norm_num) (hiss_nn ..))
    (Pays.times e 2) (fun _ _ => fare_nn ..) ?_
  filter_upwards [fit hx hy, opens_tile (μ := μ) v pos] with k u h
  rw [← lens_tile v h.frame]
  have := h.frame.prob
  exact ⟨inferInstance, frame_tab h.frame.total ((v.arc μ k).mass_pos _) (assessment u h (f k))⟩

lemma seat_rel (K : Keyboard μ) (l : Lives p (κ μ) z) (m : Here v z) :
    Seat p ((v.path μ).hoop K) z (noon p μ.deck.rel z) :=
  ⟨_,placed K v m, fun hx hy e => here_pays v l m hx hy e (by norm_num)⟩

variable {q : Nat.Primes} {r : ℝ} {w : ∀ i, PhasePair (μ.C.G (p.k i)) q}
    {n : ℤ}

def ReachesRay (r u : ℝ) :=
  ∀ k z, z ∈ atZone μ v k → 2 * 2 ≤ u * route r z

lemma reaches_ray (pos : 0 < r) :
    ∃ u, 0 < u ∧ ReachesRay (μ := μ) v r u := by
  let c := min 1 (r * Real.exp (v.x - v.r.w))
  have p : 0 < c := by unfold c; positivity
  refine ⟨(2*2)/c, by positivity, fun k z m => ?_⟩
  have e : c ≤ route r z :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr m.1.1.le) pos.le)
  exact (div_mul_cancel₀ _ p.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left e (by positivity))

lemma relay_ray (good : q ∈ μ.C.good) (pos : 0 < r)
    (l : Deck.LegSpot μ.C p q w)
    (m : Here v (p := p) (fun i => μ.C.leg (p.k i) n (w i)))
    (hx : Prepared (K := K) x) (hy : Prepared (K := K) y)
    {u} (hu : 0 < u) (a : ReachesRay (μ := μ) v r u) :
    ∀ᶠ i in p.f, ∀ g, fare K x y (noon p (μ.deck.ray q r) w i) g ≤
      2 * fare K x y (fog u (μ.C.leg _ n (w i))) g + 1 := by
  refine m.mp (Lives.via_tab l (P := fun k z => μ.C.leg k n z ∈ atZone μ v k →
      ∀ g, fare K x y (sunFog (μ.deck.ray q r k) 2 z) g ≤
        2 * fare K x y (fog u (μ.C.leg k n z)) g + 1)
    (fun k => visor k (-1)) (fun _ => 1) (by simpa using! (visor_error home).limit) ?_)
  filter_upwards [fit hx hy, μ.far_ray good pos (by norm_num : (0:ℝ)<2),
    μ.deck.ray_looks good pos] with k h d e
  obtain ⟨_,_,_,s⟩ := e
  obtain ⟨_,s'⟩ := μ.rel_sparkles k
  obtain ⟨_,b,c,d,f⟩ := (μ.power k).forward d h.tiny h.tiny hu n
  refine ⟨one_pos, inferInstance, _, ⟨b,c,d⟩, fun z i j g => ?_⟩
  apply sq_bound _ _ (fare_nn ..)
  rw [fare_sq _ _ _ s (by norm_num),fare_sq _ _ _ s' hu]
  exact (f z _ (a k _ j)).trans (add_le_add le_rfl i)
where
  sq_bound (a b : ℝ) (p : 0 ≤ b) (h : a^2 ≤ 2*b^2 + 1) :
      a ≤ 2*b + 1 :=
    le_of_sq_le_sq (by linarith [sq_nonneg b]) (by positivity)

lemma seat_ray (K : Keyboard μ) (good : q ∈ μ.C.good) (pos : 0 < r)
    (l : Deck.LegSpot μ.C p q w)
    (m : Here v (p := p) (fun i => μ.C.leg (p.k i) n (w i))) :
    Seat p ((v.path μ).hoop K) (fun i => μ.C.leg (p.k i) n (w i))
      (noon p (μ.deck.ray q r) w) := by
  obtain ⟨_,hu,a⟩ := reaches_ray (μ := μ) v pos
  refine ⟨_,placed K v m, fun hx hy e =>
    (((here_pays v (leg_lives l n) m hx hy e hu).times 2).add (pays_const p 1)).pay
      ((relay_ray v good pos l m hx hy hu a).mono fun _ h => h _)⟩

lemma Season.audience {n : ℕ} (s : Season μ n) :
    Audience s.bank n where
  rel _ _ e _ l m h :=
    let ⟨_,a,b⟩ := s.hall l
    ⟨_,b,seat_rel _ s.K e.1 (here a m h)⟩
  ray _ _ g _ d _ e _ _ l m h :=
    let ⟨_,a,b⟩ := s.hall l
    ⟨_,b,seat_ray _ s.K g d e (here a m h)⟩


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
