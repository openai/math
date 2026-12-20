module

public import OAI.NumberTheory.BSD.C04.RLim.Joint
import OAI.NumberTheory.BSD.C05.Flags.Dual
import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/-!
# Strong flag limits; existence of weak limits under second moment bounds
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RLim U k L K} {x y : ∀ i, F (L i)} {a b : F K}

lemma FLim2.bdd (hx : r.FLim2 x a) : FBdd2 U k x :=
  hx.tendsto_size_sq.isBoundedUnder_le

lemma FCapped.bdd (h : FCapped U x) (r : RLim U k L K) : FBdd2 U k x :=
  (r.FLim2_capped h).bdd

variable (r)

lemma FLim2_zero : r.FLim2 (fun _ => 0) 0 :=
  r.FLim_zero.strong (FCapped_zero U)

lemma FLim2_anchor (s) : r.FLim2 (fun _ => anchor s) (anchor s) :=
  (r.FLim_anchor s).strong (FCapped_anchor U s)

lemma FLim2_indic (z) : r.FLim2 (fun i => indic (z i)) (indic (r.lim z)) :=
  (r.FLim_indic z).strong (FCapped_indic U z)

include r in
lemma sqrt_tendsto_iff {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun i => √(k i) * f i) U (𝓝 z) ↔
      Tendsto (fun i => k i * f i ^ 2) U (𝓝 (z ^ 2)) := by
  constructor
  · intro h
    refine (h.pow 2).congr' (r.nonneg.mono fun i hi => ?_)
    rw [mul_pow, Real.sq_sqrt hi]
  · intro h
    rw [← Real.sqrt_sq hz]
    refine h.sqrt.congr' (r.nonneg.mono fun i hi => ?_)
    rw [Real.sqrt_mul hi, Real.sqrt_sq (hf i)]

variable {r}

lemma FLim.clip2 (hx : r.FLim x a) (l u) :
    r.FLim2 (fun i => HeckeWeil.AR.clip (x i) l u) (HeckeWeil.AR.clip a l u) :=
  (hx.clip l u).strong (FCapped_clip ..)

lemma FLim.tendsto_pair_right (hx : r.FLim x a) (hy : r.FLim2 y b) (bx : FBdd2 U k x) :
    Tendsto (fun i => k i * pair (x i) (y i)) U (𝓝 (pair a b)) := by
  simp_rw [pair_comm a, fun i => pair_comm (x i) (y i)]
  exact hy.tendsto_pair_left hx bx

lemma FLim.tendsto_len (hx : r.FLim x a) (bx : FBdd2 U k x) :
    Tendsto (fun i => k i * len (x i)) U (𝓝 (len a)) := by
  simpa only [pair_anchor, one_mul] using hx.tendsto_pair_right (r.FLim2_anchor 1) bx

namespace FLim2

lemma tendsto_len (hx : r.FLim2 x a) :
    Tendsto (fun i => k i * len (x i)) U (𝓝 (len a)) :=
  hx.toFLim.tendsto_len hx.bdd

lemma tendsto_gap (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    Tendsto (fun i => k i * gap (x i) (y i)) U (𝓝 (gap a b)) :=
  hx.toFLim.tendsto_gap hy.toFLim hx.bdd hy.bdd

lemma tendsto_d1 (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    Tendsto (fun i => k i * d1 (x i) (y i)) U (𝓝 (d1 a b)) :=
  hx.toFLim.tendsto_d1 hy.toFLim hx.bdd hy.bdd

lemma tendsto_call (hx : r.FLim2 x a) (hy : r.FLim2 y b) (s) :
    Tendsto (fun i => k i * call (x i) (y i) s) U (𝓝 (call a b s)) :=
  hx.toFLim.tendsto_call hy.toFLim hx.bdd hy.bdd s

lemma tendsto_pair (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    Tendsto (fun i => k i * pair (x i) (y i)) U (𝓝 (pair a b)) :=
  hx.tendsto_pair_left hy.toFLim hy.bdd

lemma tendsto_dist_sq (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    Tendsto (fun i => k i * dist (x i) (y i) ^ 2) U (𝓝 (dist a b ^ 2)) := by
  simp only [dist_sq_eq, mul_sub, mul_add, mul_left_comm _ (2 : ℝ)]
  exact (hx.tendsto_size_sq.add hy.tendsto_size_sq).sub ((hx.tendsto_pair hy).const_mul 2)

lemma tendsto_size (hx : r.FLim2 x a) :
    Tendsto (fun i => √(k i) * size (x i)) U (𝓝 (size a)) :=
  (r.sqrt_tendsto_iff (fun _ => size_nonneg _) (size_nonneg _)).mpr hx.tendsto_size_sq

lemma tendsto_dist (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    Tendsto (fun i => √(k i) * dist (x i) (y i)) U (𝓝 (dist a b)) :=
  (r.sqrt_tendsto_iff (fun _ => dist_nonneg) dist_nonneg).mpr (hx.tendsto_dist_sq hy)

lemma unique (hx : r.FLim2 x a) (hy : r.FLim2 x b) : a = b := hx.toFLim.unique hy.toFLim

lemma congr (hx : r.FLim2 x a) (h : ∀ᶠ i in (U : Filter ι), x i = y i) : r.FLim2 y a :=
  ⟨hx.toFLim.congr h, hx.tendsto_size_sq.congr' (h.mono fun _ hi => by rw [hi])⟩

lemma le (hx : r.FLim2 x a) (hy : r.FLim2 y b) (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) :
    a ≤ b :=
  hx.toFLim.le hy.toFLim h

lemma inf (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    r.FLim2 (fun i => x i ⊓ y i) (a ⊓ b) := by
  have f := hx.toFLim.inf hy.toFLim
  refine ⟨f, f.lower_size_sq.tendsto_of_add (hx.toFLim.sup hy.toFLim).lower_size_sq ?_⟩
  simp only [← mul_add, size_sq_sort]
  simp only [mul_add]
  exact hx.tendsto_size_sq.add hy.tendsto_size_sq

open scoped HeckeWeil.AR.DualLen

lemma dual (hx : r.FLim2 x a) :
    r.dual.FLim2 (fun i => dualF (x i)) (dualF a) where
  toFLim := hx.toFLim.dual
  tendsto_size_sq := by simpa only [size_dualF] using hx.tendsto_size_sq

lemma undual {x : ∀ i, F (L i)ᵒᵈ} {a : F Kᵒᵈ} (hx : r.dual.FLim2 x a) :
    r.FLim2 (fun i => undualF (x i)) (undualF a) where
  toFLim := hx.toFLim.undual
  tendsto_size_sq := by simpa only [size_undualF] using hx.tendsto_size_sq

lemma sup (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    r.FLim2 (fun i => x i ⊔ y i) (a ⊔ b) := by
  simpa only [← dualF_sup, undualF_dualF] using (hx.dual.inf hy.dual).undual

lemma clip (hx : r.FLim2 x a) (l u) :
    r.FLim2 (fun i => clip (x i) l u) (clip a l u) :=
  hx.toFLim.clip2 l u

private lemma size_dil_max (x : F K) (s : ℝ) :
    size (dil s x) = max s 0 * size x := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, dil_nonpos h, size_zero, zero_mul]
  · rw [max_eq_left h, size_dil h]

lemma dil_tendsto (hx : r.FLim2 x a) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s U (𝓝 t)) :
    r.FLim2 (fun i => dil (s i) (x i)) (dil t a) where
  toFLim := hx.toFLim.dil_tendsto hs
  tendsto_size_sq := by
    simp only [size_dil_max, mul_pow]
    exact ((((hs.max tendsto_const_nhds).pow 2).mul hx.tendsto_size_sq)).congr'
      (.of_forall fun _ => mul_left_comm ..)

lemma dil (hx : r.FLim2 x a) (s) : r.FLim2 (fun i => dil s (x i)) (dil s a) :=
  hx.dil_tendsto tendsto_const_nhds

lemma cadd (hx : r.FLim2 x a) (hy : r.FLim2 y b) :
    r.FLim2 (fun i => cadd (x i) (y i)) (cadd a b) where
  toFLim := hx.toFLim.cadd hy.toFLim
  tendsto_size_sq := by
    simp only [size_sq_cadd, mul_add, mul_left_comm _ (2 : ℝ)]
    exact (hx.tendsto_size_sq.add hy.tendsto_size_sq).add ((hx.tendsto_pair hy).const_mul 2)


lemma chord_tendsto (hx : r.FLim2 x a) (hy : r.FLim2 y b)
    {s : ι → unitInterval} {t} (hs : Tendsto s U (𝓝 t)) :
    r.FLim2 (fun i => chord (x i) (y i) (s i)) (chord a b t) := by
  have h : Tendsto (fun i => (s i : ℝ)) U (𝓝 (t : ℝ)) := continuous_subtype_val.continuousAt.tendsto.comp hs
  simp only [chord_eq_cadd]
  exact (hx.dil_tendsto (tendsto_const_nhds.sub h)).cadd (hy.dil_tendsto h)

lemma chord (hx : r.FLim2 x a) (hy : r.FLim2 y b) (t) :
    r.FLim2 (fun i => chord (x i) (y i) t) (chord a b t) :=
  hx.chord_tendsto hy tendsto_const_nhds

end FLim2

lemma FLim2_anchor_tendsto (r : RLim U k L K) {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    r.FLim2 (fun i => anchor (s i)) (anchor t) :=
  (r.FLim_zero.shift_tendsto hs).strong
    ⟨t-1, t+1, (hs.eventually (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))).mono fun _ hi =>
      ⟨anchor_mono hi.1, anchor_mono hi.2⟩⟩

lemma FLim2.shift_tendsto (hx : r.FLim2 x a) {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    r.FLim2 (fun i => shift (x i) (s i)) (shift a t) := by
  simpa only [cadd_anchor] using hx.cadd (r.FLim2_anchor_tendsto hs)

lemma FLim2.shift (hx : r.FLim2 x a) (t) :
    r.FLim2 (fun i => shift (x i) t) (shift a t) :=
  hx.shift_tendsto tendsto_const_nhds

/-! ## Existence via projectively compatible clips -/

lemma of_clips
    (h : ∃ᶠ t in atTop, r.FLim (fun i => clip (x i) (-t) t) (clip a (-t) t)) :
    r.FLim x a := by
  have aux (s) : scut a s ≤ r.lim (fun i => cut (x i) s) ∧
      r.lim (fun i => cut (x i) s) ≤ cut a s := by
    obtain ⟨t, h, h₁, h₂⟩ := (h.and_eventually
      ((eventually_gt_atTop s).and (eventually_gt_atTop (-s)))).exists
    have h₂ : -t < s := neg_lt.mp h₂
    have e : scut (clip a (-t) t) s = scut a s := by
      rw [clip, scut_sup, scut_inf, scut_anchor, scut_anchor, ite_eq_left h₁,
        ite_eq_right h₂.not_gt, inf_top_eq, sup_bot_eq]
    simpa only [e, cut_clip, ite_eq_right h₂.not_ge, ite_eq_left h₁.le] using
      And.intro (h.scut_le s) (h.le_cut s)
  exact ⟨fun s => (aux s).1, fun s => (aux s).2⟩

private lemma clip_bound (x : F K) {t} (ht : 0 ≤ t) :
    dist x (clip x (-t) t) ^ 2 + size (clip x (-t) t) ^ 2 ≤ size x ^ 2 :=
  (projects_clip x ((neg_nonpos.mpr ht).trans ht)).sq_le
    (show InCap (-t) t (0 : F K) from ⟨anchor_nonpos (neg_nonpos.mpr ht), anchor_nonneg ht⟩)

lemma exists_of_clip_compatible (z : ℝ → F K) {M : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → clip (z t) (-s) s = z s)
    (hb : ∀ t, 0 ≤ t → size (z t) ^ 2 ≤ M) :
    ∃ a, ∀ t, 0 ≤ t → clip a (-t) t = z t := by
  suffices hc : Cauchy (map z atTop) by
    obtain ⟨a, ha⟩ := cauchy_iff_exists_le_nhds.mp hc
    change Tendsto z atTop (𝓝 a) at ha
    exact ⟨a, fun t ht => tendsto_nhds_unique_of_eventuallyEq
      (ha.clip tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds
      ((eventually_ge_atTop t).mono fun _ hi => h _ _ ht hi)⟩
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
  let w (t) := size (z t) ^ 2
  have bd : BddAbove (w '' Set.Ici 0) := ⟨M, by rintro _ ⟨_, ht, rfl⟩; exact hb _ ht⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := exists_lt_of_lt_csSup ((show (Set.Ici (0 : ℝ)).Nonempty from Set.nonempty_Ici) |>.image w)
    (sub_lt_self _ (sq_pos_of_pos (half_pos he)))
  refine ⟨Metric.ball (z s) (ε / 2), ?_, fun x hx y hy => (dist_triangle x (z s) y).trans_lt ?_⟩
  · refine mem_map.mpr ((eventually_ge_atTop s).mono fun t ht => ?_)
    change dist (z t) (z s) < _
    refine lt_of_pow_lt_pow_left₀ 2 (half_pos he).le ?_
    have e := clip_bound (z t) hs
    rw [h s t hs ht] at e
    exact lt_of_add_lt_add_right (e.trans_lt
      ((le_csSup bd ⟨t, le_trans hs ht, rfl⟩).trans_lt (sub_lt_iff_lt_add'.mp hs')))
  · rw [dist_comm (z s)]
    exact (add_lt_add hx hy).trans_eq (add_halves ε)

lemma FLim_bdd (r : RLim U k L K) (hx : FBdd2 U k x) : r.FLim x (r.flim x) := by
  obtain ⟨M, h⟩ := hx
  change ∀ᶠ i in (U : Filter ι), k i * size (x i) ^ 2 ≤ M at h
  have f (t) := r.FLim2_capped (FCapped_clip U x (-t) t)
  let z t := r.flim (fun i => clip (x i) (-t) t)
  obtain ⟨a, ha⟩ := exists_of_clip_compatible z (M := M)
    (fun s t _ h => ((f t).clip (-s) s |>.congr (.of_forall fun _ =>
      clip_clip _ (neg_le_neg h) h)).unique (f s))
    (fun t ht => le_of_tendsto (f t).tendsto_size_sq ((r.nonneg.and h).mono fun i hi =>
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (sq_nonneg _)).trans (clip_bound (x i) ht)) hi.1).trans hi.2))
  have g : r.FLim x a :=
    of_clips ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => by rw [ha t ht]; exact (f t).toFLim)).frequently
  exact g.flim_eq.symm ▸ g

variable (r)

include r in
lemma bdd_iff :
    FBdd2 U k x ↔ IsBoundedUnder (· ≤ ·) U (fun i => √(k i) * size (x i)) := by
  simp only [FBdd2, IsBoundedUnder, IsBounded, eventually_map]
  constructor
  · rintro ⟨M, h⟩
    refine ⟨√M, ?_⟩
    filter_upwards [h,r.nonneg] with i hi hn
    simpa only [Real.sqrt_mul hn, Real.sqrt_sq (size_nonneg _)] using Real.sqrt_le_sqrt hi
  · rintro ⟨M, h⟩
    refine ⟨M^2, ?_⟩
    filter_upwards [h,r.nonneg] with i hi hn
    simpa only [mul_pow, Real.sq_sqrt hn] using
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _)) hi 2

include r in
lemma FBdd2.of_dist (hy : FBdd2 U k y)
    {M : ℝ} (hd : ∀ᶠ i in (U : Filter ι), √(k i) * dist (x i) (y i) ≤ M) : FBdd2 U k x := by
  rw [r.bdd_iff] at hy ⊢
  simp only [IsBoundedUnder, IsBounded, eventually_map] at hy ⊢
  obtain ⟨B,h⟩ := hy
  refine ⟨M+B, ?_⟩
  filter_upwards [h,hd] with i hi hd
  refine le_trans ?_ (add_le_add hd hi)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ 0) (Real.sqrt_nonneg _)

variable {r}

lemma FLim.dist_le (hx : r.FLim x a) (hy : r.FLim y b)
    {M : ℝ} (hd : ∀ᶠ i in (U : Filter ι), √(k i) * dist (x i) (y i) ≤ M) :
    dist a b ≤ M := by
  obtain ⟨_, hi⟩ := hd.exists
  have hm := (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg).trans hi
  refine (sq_le_sq₀ dist_nonneg hm).mp ((hx.lower_dist_sq hy).le_of_upper ?_)
  filter_upwards [hd,r.nonneg] with i hi hn
  simpa only [mul_pow, Real.sq_sqrt hn] using
    pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) hi 2

private lemma scaled_size_dist {a b : F K} {t : ℝ} (ht : 0 ≤ t) :
    dist (t * size a) (t * size b) ≤ t * dist a b := by
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le a b 0) ht

lemma FLim2_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ y b, r.FLim2 y b ∧
      ∀ᶠ i in (U : Filter ι), √(k i) * dist (x i) (y i) ≤ ε) :
    r.FLim2 x (r.flim x) := by
  have hx : r.FLim x (r.flim x) := by
    obtain ⟨_, _, hy, hd⟩ := h 1 zero_lt_one
    exact r.FLim_bdd (hy.bdd.of_dist r hd)
  refine ⟨hx, (r.sqrt_tendsto_iff (fun _ => size_nonneg _) (size_nonneg _)).mp
    (Metric.tendsto_nhds.mpr fun ε he => ?_)⟩
  obtain ⟨y, b, hy, hd⟩ := h (ε/3) (by positivity)
  have e : dist (size b) (size (r.flim x)) ≤ ε/3 := by
    rw [dist_comm, Real.dist_eq]
    exact (abs_dist_sub_le ..).trans (hx.dist_le hy.toFLim hd)
  filter_upwards [hd,Metric.tendsto_nhds.mp hy.tendsto_size (ε/3) (by positivity)] with i hi hi'
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
      ((scaled_size_dist (Real.sqrt_nonneg _)).trans hi) hi') e).trans_eq (by ring))

lemma FLim2.of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ y b, r.FLim2 y b ∧ dist b a ≤ ε ∧
      ∀ᶠ i in (U : Filter ι), √(k i) * dist (x i) (y i) ≤ ε) :
    r.FLim2 x a := by
  have hx : r.FLim2 x (r.flim x) := by
    refine FLim2_of_approx fun ε he => ?_
    obtain ⟨_, _, hy, -, hd⟩ := h ε he
    exact ⟨_, _, hy, hd⟩
  have e : r.flim x = a := by
    refine dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_)
    obtain ⟨_, _, hy, hb, hd⟩ := h _ (half_pos he)
    exact (dist_triangle ..).trans
      ((add_le_add (hx.toFLim.dist_le hy.toFLim hd) hb).trans_eq (add_halves ε))
  exact e ▸ hx

lemma FLim2.congr_dist (hx : r.FLim2 x a)
    (h : Tendsto (fun i => √(k i) * dist (x i) (y i)) U (𝓝 0)) : r.FLim2 y a :=
  .of_approx fun _ he => ⟨x, a, hx, by simpa using he.le,
    (h.eventually (ge_mem_nhds he)).mono fun _ hi => by rw [dist_comm]; exact hi⟩

lemma FLim2.approx_clip (hx : r.FLim2 x a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in (U : Filter ι),
      √(k i) * dist (x i) (HeckeWeil.AR.clip (x i) (-t) t) ≤ ε := by
  have h : Tendsto (fun t => dist a (HeckeWeil.AR.clip a (-t) t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).dist (bt_tight a).tendsto_clip
  exact (h.eventually (gt_mem_nhds he)).mono fun t ht =>
    (hx.tendsto_dist (hx.clip (-t) t)).eventually (ge_mem_nhds ht)

lemma FLim2.pushF {M : ι → Type*} {K' : Type*} [∀ i, RankLat (M i)] [RankLat K']
    {k' : ι → ℝ} {r' : RLim U k' M K'} (hx : r.FLim2 x a)
    {p : ∀ i, L i → M i} {p' : K → K'} {c : ι → ℝ} {c' : ℝ}
    (hp : ∀ᶠ i in (U : Filter ι), Push (c i) (p i)) (hp' : Push c' p')
    (h : ∀ z, r'.lim (fun i => p i (z i)) = p' (r.lim z))
    {D : ℝ} (hb : ∀ᶠ i in (U : Filter ι), k' i * c i ≤ D * k i) :
    r'.FLim2 (fun i => pushF (p i) (x i)) (pushF p' a) := by
  rw [← (hx.toFLim.pushF hp hp' h).flim_eq]
  refine FLim2_of_approx fun ε he => ?_
  let d := max 1 D
  have hd : 0 < √d := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  obtain ⟨t, ht⟩ := (hx.approx_clip (div_pos he hd)).exists
  refine ⟨_, _, r'.FLim2_capped ((FCapped_clip U x (-t) t).pushF hp), ?_⟩
  filter_upwards [hp, hb, ht, r.nonneg, r'.nonneg] with i hp hb ht hk hk'
  refine le_trans ?_ ((le_div_iff₀' hd).mp ht)
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hd' : 0 ≤ d := zero_le_one.trans (le_max_left ..)
  simp only [mul_pow, Real.sq_sqrt hd', Real.sq_sqrt hk, Real.sq_sqrt hk']
  refine (mul_le_mul_of_nonneg_left (hp.dist_pushF_sq_le ..) hk').trans ?_
  rw [← mul_assoc, ← mul_assoc d]
  exact mul_le_mul_of_nonneg_right
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hk)) (sq_nonneg _)

lemma FLim2.restr (hx : r.FLim2 x a) {z z'} (hz : r.lim z = z') :
    (r.Iic hz).FLim2 (fun i => restr (z i) (x i)) (restr z' a) := by
  refine hx.pushF (.of_forall fun _ => push_meetSub _) (push_meetSub _)
    (fun _ => Subtype.ext ?_) (D := 1) (by simp)
  simp only [coe_Iic_lim, val_meetSub, r.lim_inf, hz]

lemma FLim.congr_d1 (hx : r.FLim x a)
    (h : Tendsto (fun i => k i * d1 (x i) (y i)) U (𝓝 0)) : r.FLim y a := by
  refine of_clips (Eventually.frequently (.of_forall fun t => ?_))
  have f := hx.clip2 (-t) t
  have g := r.FLim2_capped (FCapped_clip U y (-t) t)
  have e := d1_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto (f.tendsto_d1 g) h (r.nonneg.mono fun _ hi =>
      mul_le_mul_of_nonneg_left ((d1_sup_right_le ..).trans (d1_inf_right_le ..)) hi))
    (d1_nonneg ..))
  exact e.symm ▸ g.toFLim

lemma FLim.congr_dist (hx : r.FLim x a)
    (h : Tendsto (fun i => √(k i) * dist (x i) (y i)) U (𝓝 0)) : r.FLim y a := by
  refine of_clips (Eventually.frequently (.of_forall fun t => ?_))
  exact ((hx.clip2 (-t) t).congr_dist (squeeze_zero (fun _ => by positivity)
    (fun _ => mul_le_mul_of_nonneg_left (dist_clip_le ..) (Real.sqrt_nonneg _)) h)).toFLim

end OAI.NumberTheory.BSD.RLim
