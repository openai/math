import OAI.Geometry.Skein.CupCap.FlowHomotopy

/-!
A length coordinate along the fibers of a cup profile gives an invertible change of coordinates on
the open strip.
-/

/-! ## The strip in cup geometry -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology FramedFamily
open scoped ContDiff

abbrev square := Band ×ˢ Band

abbrev strip (b : ℝ × ℝ → ℝ) := square ∩ b ⁻¹' Band

abbrev longStrip := Band ×ˢ Ioo (-6 : ℝ) 6

structure CupCoordinates (b : ℝ × ℝ → ℝ) (c finish : ℝ) : Prop extends Flow b where
  center : c ∈ Band
  fin : finish ∈ Ioc (-1) 1
  low (x) : b (x, -1) = -1
  stationaryTail : ∃ d, d ∈ Ioo (-1) finish ∧ ∀ x, ∀ t ≥ d, b (x, t) = b (x, 1)
  peak : ∃ e, 0 < e ∧ ∀ x : ℝ, |x - c| ≤ e → b (x,1) = 1
  sides : b (-1, 1) = -1 ∧ b (1, 1) = -1
  west (t) : MonotoneOn (fun x => b (x, t)) (Iic c)
  east (t) : AntitoneOn (fun x => b (x, t)) (Ici c)

structure LengthCoordinate (b : ℝ × ℝ → ℝ) (c finish : ℝ) (L : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ L
  localDiffeoAt : ∀ z ∈ strip b, LocalDiffeoAt vecR2 vecR2 (fun p => (b p, L p)) z
  bij : BijOn (fun p => (b p, L p)) (strip b) longStrip
  bound : ∀ z ∈ square, |L z| ≤ 2 * (z.2 + 2)
  tail_eq : ∀ z ∈ strip b, finish ≤ z.2 →
    (z.1 ≤ c → L z = 2 * (z.2 + 2)) ∧ (c ≤ z.1 → L z = -(2 * (z.2 + 2)))

section Unique

theorem unique_planeMotion {f : ℝ × ℝ → ℝ × ℝ} (cf : Continuous f)
    {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    {T : Set (ℝ × ℝ)} (op : IsOpen T) (co : IsPreconnected T)
    (good : ∀ z ∈ K, f z ∈ T → K ∈ 𝓝 z ∧ LocalDiffeoAt vecR2 vecR2 f z)
    {y₀} (hy₀ : y₀ ∈ T) (one : ∃! z, z ∈ K ∧ f z = y₀) :
    ∀ y ∈ T, ∃! z, z ∈ K ∧ f z = y := by
  let oneAt := {y | ∃! z, z ∈ K ∧ f z = y}
  have pos : IsOpen (T ∩ oneAt) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨hy, x, ⟨hx, rfl⟩, hu⟩
    obtain ⟨inK, g⟩ := good x hx hy
    obtain ⟨U, hU, i⟩ := g.inj
    have closed : IsClosed (f '' (K \ interior U)) :=
      ((hk.diff isOpen_interior).image cf).isClosed
    have no : f x ∉ f '' (K \ interior U) := by
      rintro ⟨z, ⟨hz, h⟩, e⟩
      obtain rfl := hu z ⟨hz, e⟩
      exact h (mem_interior_iff_mem_nhds.mpr hU)
    filter_upwards [op.mem_nhds hy, closed.isOpen_compl.mem_nhds no,
      g.right, g.tendsto_inv inK, g.tendsto_inv hU] with y t n e k u
    refine ⟨t, _, ⟨k, e⟩, ?_⟩
    rintro z ⟨hz, ez⟩
    exact i (interior_subset <| by_contradiction fun h => n ⟨z,⟨hz,h⟩,ez⟩)
      u (ez.trans e.symm)
  have neg : IsOpen (T \ oneAt) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, no⟩
    by_cases h : y ∈ f '' K
    · obtain ⟨x, hx, rfl⟩ := h
      have : ∃ z, z ∈ K ∧ f z = f x ∧ x ≠ z := by
        by_contra! h
        exact no ⟨x, ⟨hx, rfl⟩, fun z hz => (h z hz.1 hz.2).symm⟩
      obtain ⟨z, hz, e, ne⟩ := this
      obtain ⟨U, V, oU, oV, hxU, hzV, dj⟩ := t2_separation ne
      obtain ⟨ix, gx⟩ := good x hx hy
      obtain ⟨iz, gz⟩ := good z hz (e.symm ▸ hy)
      have hu : f '' (K ∩ U) ∈ 𝓝 (f x) :=
        gx.map ▸ image_mem_map (inter_mem ix (oU.mem_nhds hxU))
      have hv : f '' (K ∩ V) ∈ 𝓝 (f z) :=
        gz.map ▸ image_mem_map (inter_mem iz (oV.mem_nhds hzV))
      rw [e] at hv
      filter_upwards [op.mem_nhds hy, hu, hv] with y t u v
      obtain ⟨x, ⟨hx, hxU⟩, ex⟩ := u
      obtain ⟨z, ⟨hz, hzV⟩, ez⟩ := v
      refine ⟨t, ?_⟩
      rintro ⟨q, -, uniq⟩
      cases uniq x ⟨hx, ex⟩
      cases uniq z ⟨hz, ez⟩
      exact disjoint_left.mp dj hxU hzV
    · filter_upwards [op.mem_nhds hy, (hk.image cf).isClosed.isOpen_compl.mem_nhds h]
        with y t n
      refine ⟨t, ?_⟩
      rintro ⟨x, hx, -⟩
      exact n ⟨x, hx⟩
  have s := co.subset_left_of_subset_union pos neg
    (disjoint_left.mpr fun _ h k => k.2 h.2)
    (fun _ h => (em _).imp (And.intro h) (And.intro h))
    ⟨y₀, hy₀, hy₀, one⟩
  exact fun _ hy => (s hy).2

end Unique

section Jet

private def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := deriv (fun x => f (x, z.2)) z.1

private def dt (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := deriv (fun t => f (z.1, t)) z.2

private lemma partials {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ ∞ f) (z : ℝ × ℝ)
    (x t : ℝ) : fderiv ℝ f z (x, t) = x * dx f z + t * dt f z := by
  have D := (cf.differentiable (by simp) z).hasFDerivAt
  have X : dx f z = fderiv ℝ f z (1, 0) :=
    (D.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2))).deriv
  have T : dt f z = fderiv ℝ f z (0, 1) :=
    (D.comp_hasDerivAt z.2 ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' z.2))).deriv
  conv_lhs =>
    rw [show (x,t) = x • ((1,0) : ℝ × ℝ) + t • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add, map_smul, map_smul]
  rw [X, T]; rfl

private lemma nz_partials {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ ∞ f) {z}
    (nz : fderiv ℝ f z ≠ 0) (e : dt f z = 0) : dx f z ≠ 0 := by
  intro h
  apply nz
  exact ContinuousLinearMap.ext fun (x,t) => by rw [partials cf,e,h]; simp

private lemma here_plane {f g : ℝ × ℝ → ℝ} (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    {z} (h : 0 < dx f z * dt g z - dt f z * dx g z) :
    LocalDiffeoAt vecR2 vecR2 (fun p => (f p, g p)) z := by
  refine (smooth_pair2 (cf.prodMk cg)).localDiffeoAt_inj
    ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨x, t⟩ e
  rw [show derivAt vecR2 vecR2 (fun p => (f p, g p)) z = _ from d_self _ _ (fun p => (f p, g p)) z,
    (((cf.differentiable (by simp) z).hasFDerivAt.prodMk
      (cg.differentiable (by simp) z).hasFDerivAt)).fderiv] at e
  have p : fderiv ℝ f z (x, t) = 0 := congrArg Prod.fst e
  have q : fderiv ℝ g z (x, t) = 0 := congrArg Prod.snd e
  rw [partials cf] at p
  rw [partials cg] at q
  change (x, t) = ((0, 0) : ℝ × ℝ)
  congr 1
  · apply mul_right_cancel₀ h.ne'
    linear_combination dt g z * p - dt f z * q
  · apply mul_right_cancel₀ h.ne'
    linear_combination dx f z * q - dx g z * p

end Jet

namespace CupCoordinates

variable {b : ℝ × ℝ → ℝ} {c r : ℝ}

lemma le_peak (h : CupCoordinates b c r) (x t) : b (x, t) ≤ b (c, t) := by
  rcases le_total x c with l|l
  · exact h.west t l (le_refl c) l
  · exact h.east t (le_refl c) l l

private lemma dx_peak (h : CupCoordinates b c r) (t) : dx b (c, t) = 0 := by
  have : IsLocalMax (fun x => b (x, t)) c :=
    .of_forall fun x => h.le_peak x t
  exact this.deriv_eq_zero

private lemma dx_west (h : CupCoordinates b c r) {x t} (w : x < c) : 0 ≤ dx b (x, t) := by
  rw [dx, ← derivWithin_of_mem_nhds (Iic_mem_nhds w)]
  exact (h.west t).derivWithin_nonneg

private lemma dx_east (h : CupCoordinates b c r) {x t} (w : c < x) : dx b (x, t) ≤ 0 := by
  rw [dx, ← derivWithin_of_mem_nhds (Ici_mem_nhds w)]
  exact (h.east t).derivWithin_nonpos

private lemma seed (h : CupCoordinates b c r) :
    ∃! t, t ∈ Icc (-1) 1 ∧ b (c, t) = 0 := by
  let f (t : ℝ) := b (c, t)
  have cont : Continuous f := h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have top : b (c, 1) = 1 := by
    obtain ⟨_, w, p⟩ := h.peak
    exact p c (by simpa using w.le)
  have mono := h.mono c
  have uniq {x y} (xy : x < y) (ex : f x = 0) (ey : f y = 0) : False := by
    obtain ⟨m, xm, my⟩ := exists_between xy
    have em : f =ᶠ[𝓝 m] fun _ => 0 :=
      (eventually_mem_set.mpr (Icc_mem_nhds xm my)).mono fun _ hz =>
        le_antisymm ((mono hz.2).trans_eq ey) (ex.symm.trans_le (mono hz.1))
    have nz := h.sub (c, m) (show f m ∈ Band from em.eq_of_nhds.symm ▸
      (show (0:ℝ) ∈ Band by constructor <;> norm_num))
    have dt0 : dt b (c, m) = 0 := em.deriv_eq.trans (deriv_const _ _)
    exact nz_partials h.smooth nz dt0 (h.dx_peak m)
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (f := f) (show (-1 : ℝ) ≤ 1 by norm_num)
    cont.continuousOn
    (show (0 : ℝ) ∈ Icc (b (c, -1)) (b (c, 1)) by rw [h.low, top]; constructor <;> norm_num)
  exact ⟨x, ⟨hx, ex⟩, fun y hy => le_antisymm
    (le_of_not_gt fun g => uniq g ex hy.2)
    (le_of_not_gt fun g => uniq g hy.2 ex)⟩

private abbrev K := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

private theorem finish
    (h : CupCoordinates b c r)
    {L : ℝ × ℝ → ℝ}
    (sm : ContDiff ℝ ∞ L)
    (det : ∀ z ∈ K, b z ∈ Band → 0 < dx b z * dt L z - dt b z * dx L z)
    (center : ∀ z ∈ K, b z ∈ Band → (L z = 0 ↔ z.1 = c))
    (bound : ∀ z ∈ K, |L z| ≤ 2 * (z.2 + 2))
    (late : ∀ z ∈ K, b z ∈ Band → r ≤ z.2 →
      (z.1 ≤ c → L z = 2 * (z.2 + 2)) ∧ (c ≤ z.1 → L z = -(2 * (z.2 + 2)))) :
    LengthCoordinate b c r L := by
  have yK : square ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have diffeo : ∀ z ∈ strip b, LocalDiffeoAt vecR2 vecR2 (fun p => (b p, L p)) z :=
    fun _ hz => here_plane h.smooth sm (det _ (yK hz.1) hz.2)
  refine ⟨sm, diffeo, ?_, fun z hz => bound _ (yK hz), fun z hz => late _ (yK hz.1) hz.2⟩
  let f (p : ℝ × ℝ) := (b p, L p)
  have maps : MapsTo f (strip b) longStrip := by
    intro z hz
    have t : z.2 < 1 := hz.1.2.2
    exact ⟨hz.2, abs_lt.mp ((bound _ (yK hz.1)).trans_lt (by linarith))⟩
  have inside (z) (hz : z ∈ K) (hy : f z ∈ longStrip) : z ∈ strip b := by
    rcases z with ⟨x, t⟩
    obtain ⟨b0, b1⟩ : b (x, t) ∈ Band := hy.1
    obtain ⟨l0, l1⟩ : L (x, t) ∈ Ioo (-6) 6 := hy.2
    have tip : -1 < b (x, 1) := b0.trans_le (h.mono x hz.2.2)
    refine ⟨⟨⟨lt_of_le_of_ne hz.1.1 ?_, lt_of_le_of_ne hz.1.2 ?_⟩,
      ⟨lt_of_le_of_ne hz.2.1 ?_, lt_of_le_of_ne hz.2.2 ?_⟩⟩, hy.1⟩
    · rintro rfl; exact tip.ne' h.sides.1
    · rintro rfl; exact tip.ne' h.sides.2
    · rintro rfl; exact b0.ne' (h.low x)
    · rintro rfl
      obtain ⟨w, e⟩ := late (x, 1) hz hy.1 h.fin.2
      rcases le_total x c with a|a
      · linarith [w a]
      · linarith [e a]
  have start : ∃! z, z ∈ K ∧ f z = (0, 0) := by
    obtain ⟨t, ⟨tm, te⟩, tu⟩ := h.seed
    have k : (c, t) ∈ K := ⟨Ioo_subset_Icc_self h.center, tm⟩
    have nz : (0:ℝ) ∈ Band := by constructor <;> norm_num
    refine ⟨(c, t), ⟨k, Prod.ext te ((center _ k (by rw [te]; exact nz)).mpr rfl)⟩, ?_⟩
    rintro ⟨x, u⟩ ⟨hu, e⟩
    have eq : b (x, u) = 0 := congrArg Prod.fst e
    obtain rfl : x = c := (center (x, u) hu (by rw [eq]; exact nz)).mp (congrArg Prod.snd e)
    cases tu u ⟨hu.2, eq⟩; rfl
  have unique := unique_planeMotion (f := f) (h.smooth.continuous.prodMk sm.continuous)
    (K := K) (T := longStrip)
    (isCompact_Icc.prod isCompact_Icc)
    (isOpen_Ioo.prod isOpen_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun z hz hy =>
      let p := inside z hz hy
      ⟨mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds p.1) yK, diffeo z p⟩)
    (show (0, 0) ∈ longStrip by constructor <;> constructor <;> norm_num)
    start
  refine ⟨maps, fun z hz z' hz' eq => ?_, fun y hy => ?_⟩
  · obtain ⟨_, -, u⟩ := unique _ (maps hz')
    exact (u _ ⟨yK hz.1, eq⟩).trans (u _ ⟨yK hz'.1, rfl⟩).symm
  · obtain ⟨z, ⟨hz, rfl⟩, -⟩ := unique y hy
    exact ⟨z, inside z hz hy, rfl⟩

private def initialCoordinate (c : ℝ) (z : ℝ × ℝ) := (c - z.1) * (z.2 + 2)

private theorem early_pos
    (h : CupCoordinates b c r) {L : ℝ × ℝ → ℝ} {x t}
    (hy : (x, t) ∈ K) (a : b (x, t) ∈ Band)
    (e : L =ᶠ[𝓝 (x, t)] initialCoordinate c) :
    0 < dx b (x, t) * dt L (x, t) - dt b (x, t) * dx L (x, t) := by
  have X : dx L (x, t) = -(t+2) := by
    refine (e.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt).deriv_eq.trans ?_
    have := (((hasDerivAt_const x c).sub (hasDerivAt_id' x)).mul_const (t+2)).deriv
    exact this.trans (by ring)
  have T : dt L (x, t) = c - x := by
    refine (e.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt).deriv_eq.trans ?_
    exact (((hasDerivAt_id' t).add_const 2).const_mul (c-x)).deriv.trans (mul_one _)
  rw [X, T]
  have dtp : 0 ≤ dt b (x, t) := (h.mono x).deriv_nonneg
  have tp : 0 < t+2 := by linarith [show -1 ≤ t from hy.2.1]
  by_cases ex : dx b (x, t) = 0
  · have dtne : dt b (x, t) ≠ 0 := fun k => nz_partials h.smooth (h.sub _ a) k ex
    rw [ex, zero_mul, zero_sub, mul_neg, neg_neg]
    exact mul_pos (lt_of_le_of_ne dtp (Ne.symm dtne)) tp
  · rw [mul_neg, sub_neg_eq_add]
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg dtp tp.le)
    rcases lt_trichotomy x c with w|rfl|w
    · exact mul_pos (lt_of_le_of_ne (h.dx_west w) (Ne.symm ex)) (sub_pos.mpr w)
    · exact False.elim (ex (h.dx_peak t))
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (h.dx_east w) ex) (sub_neg.mpr w)

private theorem late_pos
    (h : CupCoordinates b c r) {L : ℝ × ℝ → ℝ} {x t}
    (a : b (x, t) ∈ Band) (e : dt b (x, t) = 0)
    (w : x < c → 0 < dt L (x, t))
    (u : c < x → dt L (x, t) < 0) :
    0 < dx b (x, t) * dt L (x, t) - dt b (x, t) * dx L (x, t) := by
  rw [e, zero_mul, sub_zero]
  have ex := nz_partials h.smooth (h.sub _ a) e
  rcases lt_trichotomy x c with g|rfl|g
  · exact mul_pos (lt_of_le_of_ne (h.dx_west g) (Ne.symm ex)) (w g)
  · exact False.elim (ex (h.dx_peak t))
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (h.dx_east g) ex) (u g)

theorem lengthCoordinate (h : CupCoordinates b c r) :
    ∃ L, LengthCoordinate b c r L := by
  obtain ⟨u, hu, high⟩ := h.stationaryTail
  obtain ⟨v, uv, vr⟩ := exists_between hu.2
  let k (t : ℝ) := Real.smoothTransition ((t - v)/(r - v))
  have ck : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have mk : Monotone k := fun _ _ e => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right e _) (sub_nonneg.mpr vr.le))
  have k0 (t) : 0 ≤ k t := Real.smoothTransition.nonneg _
  have k1 (t) : k t ≤ 1 := Real.smoothTransition.le_one _
  have kl (t) (ht : t ≤ v) : k t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      ((div_le_iff₀ (sub_pos.mpr vr)).mpr (by linarith))
  have kr (t) (ht : r ≤ t) : k t = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr vr)).mpr (by linarith))

  obtain ⟨e, ep, plateau⟩ := h.peak
  obtain ⟨s, -⟩ := SmoothCutoff.available zero_lt_one
  let P (x : ℝ) := 2 * s ((c-x)/e)
  have cp : ContDiff ℝ ∞ P :=
    contDiff_const.mul (s.smooth.comp ((contDiff_const.sub contDiff_id).div_const _))
  have pb (x) : P x ∈ Icc (-2) 2 := by
    obtain ⟨_, _⟩ := s.mem ((c-x)/e)
    unfold P; constructor <;> linarith
  let L (z : ℝ × ℝ) :=
    ((c-z.1) + k z.2 * (P z.1 - (c-z.1))) * (z.2 + 2)
  have sm : ContDiff ℝ ∞ L :=
    ((contDiff_const.sub contDiff_fst).add ((ck.comp contDiff_snd).mul
      (((cp.sub (contDiff_const.sub contDiff_id))).comp contDiff_fst))).mul
        (contDiff_snd.add contDiff_const)
  have le (x t) (ht : t ≤ v) : L (x, t) = initialCoordinate c (x, t) := by
    simp [L, initialCoordinate, kl t ht]
  have bound (z) (hz : z ∈ K) : c-z.1 ∈ Icc (-2) 2 := by
    obtain ⟨⟨x, y⟩, _⟩ := hz
    obtain ⟨_, _⟩ := h.center
    constructor <;> linarith
  have tp (z) (hz : z ∈ K) : 0 < z.2 + 2 := by linarith [hz.2.1]

  have late (x t) (hz : (x, t) ∈ K) (a : b (x, t) ∈ Band) (ht : u ≤ t) :
      (x ≤ c → x < c ∧ P x = 2 ∧ 0 < L (x, t) ∧ 0 < dt L (x, t)) ∧
      (c ≤ x → c < x ∧ P x = -2 ∧ L (x, t) < 0 ∧ dt L (x, t) < 0) := by
    have f : e < |c-x| := by
      by_contra! he
      exact a.2.ne ((high x t ht).trans (plateau x ((abs_sub_comm c x) ▸ he)))
    have t2 : 0 < t+2 := tp _ hz
    have dk : 0 ≤ deriv k t := mk.deriv_nonneg
    have DL : dt L (x, t) =
        (deriv k t * (P x - (c-x))) * (t+2) +
          ((c-x) + k t * (P x - (c-x))) := by
      have :=
        ((((ck.differentiable (by simp) t).hasDerivAt.mul_const (P x - (c-x))).const_add (c-x)).mul
        ((hasDerivAt_id' t).add_const 2)).deriv
      exact this.trans (by simp)
    rw [DL]
    obtain ⟨c0, c1⟩ : -2 ≤ c-x ∧ c-x ≤ 2 := bound _ hz
    constructor
    · intro hw
      rw [abs_of_nonneg (sub_nonneg.mpr hw)] at f
      have pe : P x = 2 := by
        unfold P
        rw [s.east ((le_div_iff₀ ep).mpr (by linarith)), mul_one]
      have de : 0 ≤ P x - (c-x) := by linarith
      have lt := add_pos_of_pos_of_nonneg (ep.trans f) (mul_nonneg (k0 t) de)
      exact ⟨by linarith, pe, mul_pos lt t2,
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg dk de) t2.le) lt⟩
    · intro hw
      rw [abs_of_nonpos (sub_nonpos.mpr hw)] at f
      have pe : P x = -2 := by
        unfold P
        rw [s.west ((div_le_iff₀ ep).mpr (by linarith))]
        ring
      have de : P x - (c-x) ≤ 0 := by linarith
      have lt : (c-x) + k t * (P x - (c-x)) < 0 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (k0 t) de]
      exact ⟨by linarith, pe, mul_neg_of_neg_of_pos lt t2,
        add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos dk de) t2.le) lt⟩

  refine ⟨L, h.finish sm ?_ ?_ ?_ ?_⟩
  · rintro ⟨x, t⟩ hz a
    rcases le_or_gt t u with l|l
    · apply h.early_pos hz a
      filter_upwards [continuous_snd.continuousAt (Iic_mem_nhds (l.trans_lt uv))]
        with z hz using le z.1 z.2 hz
    · obtain ⟨w, q⟩ := late x t hz a l.le
      refine h.late_pos a ?_ (fun hx => (w hx.le).2.2.2) (fun hx => (q hx.le).2.2.2)
      have e : (fun t => b (x, t)) =ᶠ[𝓝 t] (fun _ => b (x, 1)) :=
        (eventually_ge_nhds l).mono fun _ => high x _
      exact e.deriv_eq.trans (deriv_const _ _)
  · rintro ⟨x, t⟩ hz a
    rcases le_or_gt t u with l|l
    · rw [le x t (l.trans uv.le)]
      change (c-x) * (t+2) = 0 ↔ x = c
      have t2 : 0 < t+2 := tp _ hz
      rw [mul_eq_zero, or_iff_left t2.ne', sub_eq_zero]
      exact eq_comm
    · obtain ⟨w, q⟩ := late x t hz a l.le
      rcases le_total x c with hx|hx
      · exact iff_of_false (w hx).2.2.1.ne' (w hx).1.ne
      · exact iff_of_false (q hx).2.2.1.ne (q hx).1.ne'
  · intro z hz
    rw [show |L z| = _ from abs_mul _ _, abs_of_pos (tp _ hz)]
    apply mul_le_mul_of_nonneg_right _ (tp _ hz).le
    exact abs_le.mpr ((convex_Icc ..).add_smul_sub_mem
      (bound z hz) (pb z.1) (show k z.2 ∈ Icc _ _ from ⟨k0 _, k1 _⟩))
  · rintro ⟨x, t⟩ hz a l
    obtain ⟨w, q⟩ := late x t hz a (hu.2.le.trans l)
    dsimp only [L]; rw [kr t l]
    constructor
    · intro g; rw [(w g).2.1]; ring
    · intro g; rw [(q g).2.1]; ring

end CupCoordinates

open LittleDisks

namespace SmoothCutoff

lemma interval_west (s : SmoothCutoff) {g : Homothety ℝ} {x} (hx : x ≤ g.lo) :
    ∀ᶠ y in 𝓝 x, s.interval g y = -1 := by
  obtain ⟨d, hd, t⟩ := s.tail
  have u : d < -(g⁻¹.f x) := by linarith [(g.low x).mpr hx]
  filter_upwards [ (scale_deriv g⁻¹ x).continuousAt.neg.eventually
    (eventually_ge_nhds u)] with y hy
  have k := t (-(g⁻¹.f y)) hy
  rw [s.neg] at k
  change s (g⁻¹.f y) = -1
  linarith

lemma interval_east (s : SmoothCutoff) {g : Homothety ℝ} {x} (hx : g.hi ≤ x) :
    ∀ᶠ y in 𝓝 x, s.interval g y = 1 := by
  obtain ⟨d, hd, t⟩ := s.tail
  exact ((scale_deriv g⁻¹ x).continuousAt.eventually
    (eventually_ge_nhds (hd.trans_le ((g.high x).mpr hx)))).mono fun _ => t _

theorem cup_coords (s : SmoothCutoff) {g h : Homothety ℝ}
    (w : -1 ≤ g.lo) (e : h.hi ≤ 1) (le : g.hi ≤ h.lo) :
    CupCoordinates (s.cup g h) g.hi 1 where
  toFlow := s.cup_flow le
  center := ⟨w.trans_lt g.lo_lt_hi, le.trans_lt (h.lo_lt_hi.trans_le e)⟩
  fin := ⟨by norm_num, le_rfl⟩
  low _ := s.sweep_bot ..
  stationaryTail := by
    obtain ⟨d, hd, m⟩ := (s.cup_flow le).collar
    exact ⟨max 0 d, ⟨by linarith [le_max_left 0 d], max_lt zero_lt_one hd⟩,
      fun x t ht => (m x t).2 ((le_max_right ..).trans ht)⟩
  peak := by
    have p : ∀ᶠ x in 𝓝 g.hi, s.cup g h (x, 1) = 1 := by
      filter_upwards [s.interval_east (g := g) le_rfl, s.interval_west le] with x hx hy
      rw [cup, s.sweep_top, doubleProfile, hx, hy]; ring
    obtain ⟨e, he, q⟩ := Metric.eventually_nhds_iff.mp p
    exact ⟨e/2, half_pos he, fun _ hy => q (by rw [Real.dist_eq]; exact hy.trans_lt (half_lt_self he))⟩
  sides := by
    rw [cup, s.sweep_top, s.sweep_top, s.doubleProfile_left ((w.trans g.lo_lt_hi.le).trans le),
      s.doubleProfile_right ((le.trans h.lo_lt_hi.le).trans e), s.interval_low w, s.interval_high e]
    exact ⟨rfl, rfl⟩
  west t := by
    intro x hx y hy xy
    dsimp only [cup, sweep]
    rw [s.doubleProfile_left ((show x ≤ g.hi from hx).trans le),
      s.doubleProfile_left ((show y ≤ g.hi from hy).trans le)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub (s.interval_mono _ xy) le_rfl) (s.step_mem t).1)
  east t := by
    intro x hx y hy xy
    dsimp only [cup, sweep]
    rw [s.doubleProfile_right (show g.hi ≤ x from hx),
      s.doubleProfile_right (show g.hi ≤ y from hy)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub (neg_le_neg (s.interval_mono _ xy)) le_rfl) (s.step_mem t).1)

end SmoothCutoff

/-- Width with time compressed to bottom half. -/
def accelerate (b : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := b (z.1, 2*z.2 + 1)

lemma Flow.accelerate_flow {b : ℝ × ℝ → ℝ} {A : Set ℝ}
    (h : Flow b A) : Flow (accelerate b) A where
  smooth := h.smooth.comp (contDiff_fst.prodMk
    ((contDiff_const.mul contDiff_snd).add contDiff_const))
  mem _ := h.mem _
  sub := by
    rintro ⟨x, t⟩ nz e
    have cf : ContDiff ℝ ∞ (accelerate b) := h.smooth.comp (contDiff_fst.prodMk
      ((contDiff_const.mul contDiff_snd).add contDiff_const))
    let q (z : ℝ × ℝ) := (z.1, (z.2-1)/2)
    have cq : ContDiff ℝ ∞ q := contDiff_fst.prodMk
      ((contDiff_snd.sub contDiff_const).div_const _)
    apply h.sub (x, 2*t+1) nz
    rw [← show accelerate b ∘ q = b from funext fun ⟨x, t⟩ => by
      dsimp [q, accelerate]; congr 2; ring]
    rw [fderiv_comp _ (cf.differentiable (by simp) _)
      (cq.differentiable (by simp) _),
      show q (x,2*t+1) = (x,t) from Prod.ext rfl (by dsimp [q]; ring), e]
    ext <;> simp
  mono x := by
    intro t u tu
    exact h.mono x (show 2*t+1 ≤ 2*u+1 by linarith)
  collar := by
    obtain ⟨d, hd, k⟩ := h.collar
    refine ⟨(1+d)/2, by linarith, fun x t => ⟨?_, ?_⟩⟩
    · intro l
      dsimp only [accelerate]
      rw [(k x _).1 (by linarith), (k x (2*(-1)+1)).1 (by linarith)]
    · intro l
      dsimp only [accelerate]
      exact ((k x _).2 (by linarith)).trans ((k x _).2 (by linarith)).symm

theorem CupCoordinates.accelerate_cupCoordinates {b : ℝ × ℝ → ℝ} {c} (h : CupCoordinates b c 1) :
    CupCoordinates (accelerate b) c 0 := by
  obtain ⟨d, ⟨dl, dr⟩, k⟩ := h.stationaryTail
  have tip x : accelerate b (x, 1) = b (x, 1) := k _ _ (by linarith)
  refine ⟨h.toFlow.accelerate_flow, h.center, ⟨by norm_num, zero_le_one⟩, ?_,
    ⟨(d-1)/2, ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_,
    fun t => h.west (2*t+1), fun t => h.east (2*t+1)⟩
  · intro x; unfold accelerate; norm_num; exact h.low x
  · intro x t l; rw [tip]; exact k _ _ (by linarith)
  · simpa only [tip] using h.peak
  · simpa only [tip] using h.sides

end

end OAI.Geometry.Skein.CupCap

/-! The two strip coordinates, and inverses. -/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology FramedFamily

variable {b : ℝ × ℝ → ℝ} {c finish : ℝ} {z : ℝ × ℝ}

lemma open_square : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

namespace CupCoordinates

variable (h : CupCoordinates b c finish)

lemma open_strip (h : CupCoordinates b c finish) : IsOpen (strip b) :=
  open_square.inter (isOpen_Ioo.preimage h.smooth.continuous)

def len := h.lengthCoordinate.choose

lemma isLengthCoordinate : LengthCoordinate b c finish h.len := h.lengthCoordinate.choose_spec

def coords (z : ℝ × ℝ) : ℝ × ℝ := (b z, h.len z)

lemma coords_bij : BijOn h.coords (strip b) longStrip := h.isLengthCoordinate.bij

lemma coords_maps : MapsTo h.coords (strip b) longStrip := h.coords_bij.mapsTo

lemma coords_here (hz : z ∈ strip b) : LocalDiffeoAt vecR2 vecR2 h.coords z :=
  h.isLengthCoordinate.localDiffeoAt z hz

def invCoords : ℝ × ℝ → ℝ × ℝ := invFunOn h.coords (strip b)

lemma invCoords_coords (hz : z ∈ strip b) : h.invCoords (h.coords z) = z :=
  h.coords_bij.injOn.leftInvOn_invFunOn hz

lemma invCoords_maps : MapsTo h.invCoords longStrip (strip b) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := h.coords_bij.surjOn hz
  rwa [h.invCoords_coords hx]

lemma coords_invCoords (hz : z ∈ longStrip) : h.coords (h.invCoords z) = z := by
  obtain ⟨x, hx, rfl⟩ := h.coords_bij.surjOn hz
  rw [h.invCoords_coords hx]

lemma width_invCoords (hz : z ∈ longStrip) : b (h.invCoords z) = z.1 :=
  congrArg Prod.fst (h.coords_invCoords hz)

lemma len_invCoords (hz : z ∈ longStrip) : h.len (h.invCoords z) = z.2 :=
  congrArg Prod.snd (h.coords_invCoords hz)

lemma invCoords_here (hz : z ∈ longStrip) : LocalDiffeoAt vecR2 vecR2 h.invCoords z := by
  obtain ⟨x, hx, rfl⟩ := h.coords_bij.surjOn hz
  exact (h.coords_here hx).of_left
    (by filter_upwards [h.open_strip.mem_nhds hx] with x hx using h.invCoords_coords hx)

end CupCoordinates

end

end OAI.Geometry.Skein.CupCap
