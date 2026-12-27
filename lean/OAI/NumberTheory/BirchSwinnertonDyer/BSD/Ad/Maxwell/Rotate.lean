module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Temperature
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Field

/-!
# Transport to rotated powers

Upper tests see the *label* routing of grid words.
Lower tests need genuine *addition*: use cofinal staggered bands
on which each individual generator acts exactly.

We have logarithmic-depth tail rates uniform in arity.
Extend by density. Length is preserved by the GL formula.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Maxwell

open World Orbit _root_.Filter Filter Topology
open scoped _root_.Matrix

variable {S : World}

/-! ## Cost to translate -/

section
open Labels
variable {α X : Type} [Fintype α] [Finite X] [AddCommGroup X]

def Cheap (x : S.Pad .unit α) (s : X → α → ℝ) (B : ℝ) :=
  ∀ b, (∀ a, s a ∈ dyPi (lo b)) →
    (S.beacon X 0).disp (fun a => encode b (s a)) (x.view b) ≤ B

variable {x : S.Pad .unit α} {s : X → α → ℝ} {B : ℝ}

lemma cheap_of_approx {b : ℕ → α → Band} {v : ∀ n, S.Sky (Labels (b n))}
    (h : x.Approx v)
    (k : ∀ᶠ n in atTop, (∀ a, s a ∈ dyPi (lo (b n))) →
      (S.beacon X 0).disp (fun a => encode (b n) (s a)) (v n) ≤ B) :
    Cheap x s B := by
  intro c hs
  apply (stable_disp_right _ _ B).closed.mem_of_tendsto (h.toConv.restrict_lim c)
  filter_upwards [k,h.bounded,h.wide.eventually (eventually_ge_atTop c)]
    with n kn hn en
  exact (Sky.disp_translate_restrict en ⟨_,_,hn⟩ 0 _ hs).trans
    (kn (fun a i => dyGrid_anti (en i).1 (hs a i)))

variable [DecidableEq α] {g : Matrix α α ℝ}

lemma cheap_act (hg : GridWord g) (h : Cheap x (fun a => g⁻¹ *ᵥ s a) B) :
    Cheap (x.act g) s B := by
  induction hg generalizing x s with
  | @of g r hg =>
    apply cheap_of_approx ((x.act g).approx_view (tendsto_stagger r))
    refine Eventually.of_forall fun n hs => ?_
    set b := stagger r n
    have p : FitsBands g b b := hg.stagger n
    have he : (fun a => encode b (s a)) =
        (fun a => p.map (encode b (g⁻¹ *ᵥ s a))) := by
      funext a
      rw [← run_encode p.high.bwd (hs a), ← p.symm_map_apply, AddEquiv.apply_symm_apply]
    rw [he, Pad.view_act p, Sky.disp_perm]
    exact h b (fun a => p.low.bwd.mulVec (hs a))
  | mul hg hk ih ik =>
    rw [Pad.act_mul hg.det hk.det]
    exact ih (ik (by simpa [Matrix.mul_inv_rev,Matrix.mulVec_mulVec] using h))

end

variable {α I : Type} [Fintype α] [DecidableEq α]
variable [Fintype I] [DecidableEq I]
variable {g : Matrix (I × α) (I × α) ℝ}
variable {R : ℕ} {v : S.Sky (Narrow α R)} {w : S.Pad .unit α}

lemma IsCore.cool [Nonempty α] (hw : IsCore v w) (hv : v ∈ S.readHull _)
    (hg : GridWord g) (ho : op g⁻¹ ≤ 2) :
    ((power I w).act g).Cool (rate α) (-2*R) := by
  intro b
  refine cool_of_low (Pad.indoor _ b) rate_ge fun j hj s hs hb => ?_
  refine cheap_act hg ?_ b hs
  have h : (power I w).Approx (batch I v) :=
    ⟨hw.many,(eventually_ge_atTop R).mono (fun _ => batch_caps hv)⟩
  refine cheap_of_approx h ((eventually_ge_atTop R).mono fun n hn hr =>
    batch_low hv hn hj _ hr fun a => ?_)
  rw [mul_assoc]
  exact (size_mulVec ..).trans (mul_le_mul ho (hb a) (size_nonneg _) (by norm_num))

lemma routes_bridge {g : Matrix α α ℝ} (hg : GridWord g)
    {p : ∀ n, Equiv.Perm (Wide α n)} (h : Ad.Routes g p) : Routes p g := by
  refine Routes.of_coord hg.grid fun k ε he => ?_
  filter_upwards [h (fun _ => k) ε he] with n hn
  intro x i
  obtain ⟨d,hd,e⟩ := hn x
  refine ⟨_, e i, ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]
  exact (norm_le_pi_norm d i).trans hd

lemma IsCore.routed (hw : IsCore v w) (hg : GridWord g) :
    ∃ p : ∀ n, Equiv.Perm (Wide (I × α) n), Routes p g ∧
      ((power I w).act g).val.Conv (fun n => (batch I v n).perm (p n)) := by
  obtain ⟨p,hp,h⟩ := Pad.route hg
  exact ⟨p,routes_bridge hg hp,h hw.many⟩

lemma IsCore.warm (hw : IsCore v w) (hv : v ∈ S.readHull _)
    (hg : GridWord g) (ho : op g ≤ 2) :
    ((power I w).act g).Warm (rate α) 0 := by
  obtain ⟨p,hp,h⟩ := hw.routed hg
  intro b
  refine warm_of_high (Pad.indoor _ b) rate_ge fun j hj m => ?_
  apply (stable_disp_left _ _ _).closed.mem_of_tendsto (h.restrict_lim b)
  filter_upwards [h.wide.eventually (eventually_ge_atTop b),
    hp.eventual (j+1) zero_lt_one, eventually_ge_atTop R]
    with n hn hr hR
  exact (Sky.warmCost_restrict hn _ 1 j m).trans (batch_high hv hR hj ho hr _)

theorem IsCore.ready [Nonempty α] (hw : IsCore v w) (hv : v ∈ S.readHull _)
    (q : (α → ℝ) →ₗ[ℝ] ℂ) :
    Ready q w (rate α) (-2*R) v.len := by
  rintro J _ ⟨u, hu, rfl⟩
  obtain ⟨g,hg,ht⟩ := GridWord.approx hu.abs_det
  have hc := Pad.tendsto_act ht hu.det (tendsto_const_nhds (x := power J w))
  constructor
  · apply (Pad.cool_stable ..).closed.mem_of_tendsto hc
    have h : Tendsto (fun n => op (g n)⁻¹) _ (𝓝 (op u⁻¹)) :=
      (continuous_op.tendsto _).comp ((inv_cont hu.det).tendsto.comp ht)
    filter_upwards [h.eventually (ge_mem_nhds ((op_ortho hu.inv.ortho).trans_lt one_lt_two))]
      with n hn using hw.cool hv (hg n) hn
  · apply (Pad.warm_stable ..).closed.mem_of_tendsto hc
    have h := (continuous_op.tendsto _).comp ht
    filter_upwards [h.eventually (ge_mem_nhds ((op_ortho hu.ortho).trans_lt one_lt_two))]
      with n hn using hw.warm hv (hg n) hn
  · have h : w.Local := Pad.Rated.loc hw
    rw [power, Pad.len_act (Pad.Local.multi fun _ => h), hu.abs_det, Real.log_one,
      mul_zero, sub_zero, Pad.len_multi (fun _ => h)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hw.len
      (show (0:ℝ) ≤ Fintype.card J by positivity)

/-! ## Transfer principle in a frame

Say there is a family of convex subsets of the wide-band skies,
containing appropriately routed batches (the label tolerance for this
condition can depend on the arity). Then for some arity the framed
power of the built state comes close to these subsets.

We will use this when the subsets encode a family of phase cost bounds.
-/

open Ambient CAT

variable {q : (α → ℝ) →ₗ[ℝ] ℂ} {s : Matrix α α ℝ} {B : ℝ}

def Accepts (q : (α → ℝ) →ₗ[ℝ] ℂ) (s : Matrix α α ℝ)
    (v : S.Sky (Narrow α R))
    (U : ∀ N, Set (S.Sky (Wide (I × α) N))) :=
  ∃ ε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ u, Allowed q u →
    ∀ g, op (g - bulk I s * u) ≤ ε →
    ∀ p, Route p g N 0 ε → (batch I v N).perm p ∈ U N

lemma IsCore.pull (hw : IsCore v w) (hs : Frame B s)
    {U : ∀ N, Set (S.Sky (Wide (I × α) N))} (h : Accepts q s v U)
    {u} (hu : Allowed q u) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∃ x ∈ U N,
      dist (((power I w).act u).act (bulk I s)).val (insertBand .unit x) ≤ δ := by
  obtain ⟨ε,he,h⟩ := h
  rw [← Pad.act_mul (bulk_frame hs).det hu.det]
  let A := bulk I s * u
  have hA : |A.det| = 1 := bulk_rot_det hs hu
  obtain ⟨g,hg,ht⟩ := GridWord.approx hA
  have hc := Pad.tendsto_act ht (abs_ne_zero.mp (hA ▸ one_ne_zero))
    (tendsto_const_nhds (x := power I w))
  have ho : Tendsto (fun n => op (g n - A)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_op.tendsto _).comp (ht.sub_const A))
  obtain ⟨n,hn,hg'⟩ := ((ho.eventually (ge_mem_nhds he)).and
    (Metric.tendsto_nhds.mp hc δ hd)).exists
  obtain ⟨p,hp,k⟩ := hw.routed (hg n)
  have m : dist ((power I w).act A).val ((power I w).act (g n)).val < δ :=
    by rwa [Pad.dist_val,dist_comm]
  filter_upwards [h,hp.eventual 0 he,
    (tendsto_const_nhds.dist k.tends).eventually (ge_mem_nhds m)]
    with N hN hr hd'
  exact ⟨_,hN u hu _ hn _ hr,hd'⟩

lemma IsCore.pull_hull (hw : IsCore v w) (hs : Frame B s)
    {J : Arity} {U : ∀ N, Set (S.Sky (Wide (J × α) N))}
    (h : Accepts q s v U) (hc : ∀ N, MixClosed (U N))
    {z} (hz : Hull (orbit q w J) z) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∃ x ∈ U N,
      dist (z.act (bulk J s)).val (insertBand .unit x) ≤ δ := by
  induction hz with
  | of hz =>
    obtain ⟨_,hu,rfl⟩ := hz
    exact hw.pull hs h hu hd
  | blend t _ _ h₁ h₂ =>
    filter_upwards [h₁,h₂] with N h₁ h₂
    obtain ⟨x,hx,dx⟩ := h₁
    obtain ⟨y,hy,dy⟩ := h₂
    have ht := clip_mem t
    refine ⟨_,(hc N).mix_mem ht hx hy,?_⟩
    rw [← mix_clip t, Pad.act_mix, Pad.val_mix, (isometry_insertBand _).catMix]
    exact (dist_mix_mix_le ht ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left dx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left dy ht.1)).trans (by linarith))

def copies (I : Type) [Finite I] {N : ℕ} (x : S.Sky (Wide α N)) : S.Sky (Wide (I × α) N) :=
  (Sky.multi (fun _ => x)).perm (join I α N)

lemma lift_frame {y : S.Pad .unit α} (hy : Built q w y) (hw : IsCore v w)
    (hs : Frame B s) {ε : ℝ} (he : 0 < ε) :
    ∃ J : Arity, ∀ U : ∀ N, Set (S.Sky (Wide (J × α) N)),
      Accepts q s v U → (∀ N, MixClosed (U N)) →
      ∀ᶠ N in atTop, ∃ x ∈ U N,
        dist (copies J ((y.act s).view (window α N))) x ≤ ε * scale J := by
  obtain ⟨J,z,hz,hd⟩ := hy.approx (half_pos he)
  refine ⟨J,fun U h hc => ?_⟩
  filter_upwards [hw.pull_hull hs h hc hz (mul_pos (half_pos he) (scale_pos J))]
    with N hn
  obtain ⟨x,hx,dx⟩ := hn
  have key : dist ((power J y).act (bulk J s)).val (insertBand .unit x) ≤ ε * scale J := by
    apply (dist_triangle _ (z.act (bulk J s)).val _).trans
    rw [Pad.dist_val,Pad.dist_act]
    exact (add_le_add hd dx).trans_eq (by ring)
  have e : ((power J y).act (bulk J s)).view (window _ N) =
      copies J ((y.act s).view (window α N)) := by
    rw [power,bulk,Pad.act_multi (fun _ => hs.det),Pad.view_multi]
    rfl
  refine ⟨x,hx,?_⟩
  have k := (dist_view_le (window _ N) _ _).trans key
  rw [view_insertBand_self] at k
  rw [← e]
  exact k

lemma entry_le (h : op s ≤ B) (i j : α) : |s i j| ≤ B := by
  have hz : size (Pi.single j 1 : α → ℝ) = 1 := by simp [size]
  simpa [hz] using ((apply_le_size _ i).trans (size_mulVec s (Pi.single j 1))).trans
    (by rw [hz,mul_one]; exact h)

lemma dist_frame (α : Type) [Fintype α] [DecidableEq α] (B k : ℝ) :
    ∃ C, ∀ {s : Matrix α α ℝ}, Frame B s → ∀ {S : World} {y : S.Pad .unit α} {r : ℝ},
      y.Local → y.Warm k 0 → y.len ≤ r → ∀ N,
      dist ((y.act s).view (window _ N)) (S.stepBand .unit _ 0) ≤ √r + C := by
  obtain ⟨k',h⟩ := Pad.act_rate α B k
  refine ⟨overhead α k', ?_⟩
  intro s hs S y r hy hw hl N
  rw [← view_step .unit 0 zero_window]
  apply (dist_view_le _ (y.act s).val _).trans
  apply Orbit.dist_le ((h (entry_le hs.small) (entry_le hs.small_inv)).2 hw) (hy.act s)
  simpa [Pad.len_act hy,hs.abs_det] using hl

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
