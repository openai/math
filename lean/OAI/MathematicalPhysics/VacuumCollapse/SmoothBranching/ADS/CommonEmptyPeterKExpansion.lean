module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2.CommonEmptyPeterKLegendre

/-!
# Complete decomposition of the zoom sphere

Spectral completeness first for smooth fields: in the ordinary pointwise expansion
of a smooth representative, at least one of the modes is large (with summable loss);
two integrations by parts bound the index of such a mode, so it is visible in the quotient.
We then work entirely symbolically: exact spectral bandlimit versus regularity,
reconstruction, Parseval, and finally completeness for general liftable fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra Set

/-! ## Ordinary witness estimate -/

namespace S2

open MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E]

private theorem witness_sum {u : ℕ → E} {a} (h : HasSum u a) :
    ∃ n : ℕ, ‖a‖ ≤ 4 * (n+1 : ℝ)^2 * ‖u n‖ := by
  by_contra! hh
  have b (m : ℕ) :
      ‖∑ i ∈ Finset.range m, u i‖ ≤ ‖a‖ / 2 - ‖a‖ / (2*(m+1:ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      apply (norm_add_le ..).trans
      have z : ‖u m‖ ≤ ‖a‖ / (2*(m+1:ℝ)) - ‖a‖ / (2*(m+1+1:ℝ)) := by
        rw [show _ - _ = ‖a‖ / (2*(m+1:ℝ)*(m+1+1:ℝ)) by field_simp; ring]
        rw [le_div_iff₀' (by positivity)]
        apply le_trans _ (hh m).le
        gcongr 1
        nlinarith only [Nat.cast_nonneg (α := ℝ) m]
      linarith only [ih, z]
  have hh' := le_of_tendsto' h.tendsto_sum_nat.norm
    fun m => (b m).trans (sub_le_self _ (by positivity))
  have h0 := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ _) (hh 0)
  linarith only [h0, hh']

variable [NormedSpace ℝ E] {f : S2 → E}

private theorem smooth_lap (hf : Cm S2 ∞ f) : Cm S2 ∞ (lap f) := by
  change Cm S2 ∞ (fun x => lap f x)
  simp only [lap, Finset.sum_apply]
  exact Cm.sum fun i _ => (hf.Rderiv i).Rderiv i

private theorem witness [CompleteSpace E] (hf : Cm S2 ∞ f) (x) :
    ∃ (n : ℕ) (y : S2), ‖f x‖ ≤ 4 * (n+1 : ℝ)^2 * ‖project n f x‖ ∧
      (n:ℝ) * ‖f x‖ ≤ 12 * ‖lap (lap f) y‖ := by
  obtain ⟨n,h⟩ := witness_sum (hasSum hf x)
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (smooth_lap (smooth_lap hf)).continuous.norm.continuousOn
  refine ⟨n,y,h,?_⟩
  rcases n.eq_zero_or_pos with hn|hn
  · rw [hn, Nat.cast_zero, zero_mul]
    positivity
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  calc
    _ ≤ (n:ℝ) * (n * (4 * (n+1 : ℝ)^2 * ‖project n f x‖)) := by gcongr
    _ = 4 * ‖project n (lap (lap f)) x‖ := by
      rw [project_eigen ((smooth_lap hf).order 2), project_eigen (hf.order 2), smul_smul,
        ← sq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      ring
    _ ≤ 4 * ((3*n * ‖lap (lap f) y‖) * prob2.real univ) := by
      gcongr 1
      apply norm_integral_le_of_norm_le_const
      exact .of_forall fun z => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((kernel_bound ..).trans (by linarith only [h1]))
          (hy (mem_univ z)) (norm_nonneg _) (by positivity)
    _ = _ := by rw [probReal_univ]; ring

private theorem lap_lap (hf : Cm S2 ∞ f) (y) :
    lap (lap f) y = ∑ i, ∑ j, Rderivs [i,i,j,j] f y := by
  have h : lap f = fun x => ∑ j, Rderiv j (Rderiv j f) x := by
    funext; rw [lap, Finset.sum_apply]
  rw [h, lap, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    isDFrame.frDs_sum [i,i] (fun j _ => ((hf.Rderiv j).Rderiv j).order _ y)

end S2

namespace KS2

variable [Zoom] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {S : Type} [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

variable {f g : KS2 → B}
section
variable [TransferTheory] [KBridgeTheory]

theorem complete_smooth (hf : SmoothZ f univ)
    (h : ∀ n ∈ labels, project n f = 0) : f = 0 := by
  funext z
  change f z = 0
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A := B)
  obtain ⟨F,hm,ht,hc⟩ := KS3.smooth_model rBridge hf
  rw [← (hm trivial (.rep z)).flat_norm_iff]
  by_contra hz
  choose l y hyp using fun [UIdx] => S2.witness hc (rep z)
  have hv : Moderate ‖S2.lap (S2.lap F) y‖ := by
    have hh [UIdx] := S2.lap_lap hc y
    simp only [@hh]
    exact Reads.moderate_norm (A := B) (Reads.sum
      (g := fun i => ∑ j, Rderivs [i,i,j,j] F y) (fun i _ =>
        .sum (g := fun j => Rderivs [i,i,j,j] F y) (fun j _ =>
          ht.reads (r := 0) hm (subset_univ _) (KSph.reads_of y) [i,i,j,j])))
  have hl : Moderate (↑l) := by
    have hb : Moderate (l * ‖F (rep z)‖) :=
      ((Moderate.const 12).mul hv).of_bound
        (.of_le (.of_forall fun [_] => by positivity) (.of_forall fun [_] => hyp.2))
    apply hb.of_bound
    simpa only [mul_one] using (Budget.Bound.rfl (x := fun [_] => ↑l)).mul (of_not_flat hz)
  obtain ⟨n,hr⟩ := hl.exists_value
  have hh := (models_project hm (.of_forall fun [_] => hc.continuous) hr trivial
    (.rep z)).flat_norm_iff.mpr (congrFun (h n (labels_iff.mpr ⟨l,hr⟩)) z)
  apply hz
  apply (hh.mul_left ((Moderate.const 4).mul ((hr.add .one).pow 2).moderate)).of_bound
  exact .of_le (.of_forall (norm_nonneg _)) (.of_forall fun [_] => hyp.1)

theorem eq_smooth (hf : SmoothZ f univ) (hg : SmoothZ g univ)
    (h : ∀ n ∈ labels, project n f = project n g) : f = g :=
  sub_eq_zero.mp (complete_smooth (f := f-g) (hf.sub hg) (fun n hn => by
    rw [project_sub,h n hn,sub_self]))

variable {m n : K} {r : ℝ}

omit [TransferTheory] [KBridgeTheory] in
theorem eigen_ne (hm : m ∈ labels) (hn : n ∈ labels) (h : m ≠ n) :
    -m*(m+1) ≠ -n*(n+1) := by
  rw [Ne, ← sub_eq_zero, show -m*(m+1) - -n*(n+1) = (n-m)*(n+m+1) by ring]
  have := hm.1
  have := hn.1
  exact mul_ne_zero (sub_ne_zero.mpr h.symm) (by positivity)

section
variable [KmanTheory]

theorem deg_iff [IntegrationTheory] (hn : n ∈ labels) :
    HasDegree n f ↔ SmoothZ f univ ∧ lap f = (-n*(n+1)) • f := by
  refine ⟨degree_lap, ?_⟩
  rintro ⟨hf,h⟩
  have d := project_deg hf.liftsOn n
  refine ⟨hf.liftsOn, eq_smooth (degree_lap d).1 hf fun m hm => ?_⟩
  rw [project_of_deg d]
  split_ifs with he
  · rw [he]
  · have e := project_eigen hf m
    rw [h,project_smul] at e
    exact ((smul_eq_zero.mp (by rw [sub_smul,e,sub_self])).resolve_left
      (sub_ne_zero.mpr (eigen_ne hm hn he))).symm

theorem regular_cut [GenericTheory] (hr : 0 ≤ r) (hf : RegularZ r f univ)
    (hn : ¬ Price (-r) n) : project n f = 0 := by
  obtain ⟨q,hq⟩ := exists_exact (Low.of_not hn).ne_zero
  have h : q < -r := lt_of_not_ge fun g => hn (hq.price.mono g)
  have hv : Low (q+q) (-n*(n+1)) := hq.low.neg.mul
    (hq.low.add (Price.one.high (by linarith only [h,hr])))
  have shift {p} (hp : Price p f) (k : ℕ) : Price (p+q+k * (-2*r-2*q)) (project n f) := by
    induction k generalizing f p with
    | zero =>
      have := price_project (r := -q) (by linarith only [h,hr])
        (by simpa using hq.price) hf.liftsOn hp
      simpa using this
    | succ k ih =>
      have h' : Price (p-2*r) (lap f) := fun x => by
        simpa using (WidthOp.get lap).price hr (hf.hol x trivial) (fun y _ => hp y) x mem_kBall
      have h'' := hv.inv.smul (ih (regular_lap hr hf) h')
      rw [project_eigen hf.smoothZ, inv_smul_smul₀ hv.ne_zero] at h''
      exact h''.mono (le_of_eq (by push_cast; ring))
  obtain ⟨p,hp⟩ := (compactZ_ksph _).exists_price_image hf.liftsOn
  refine zero_of_price fun t => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt ((t-p-q)/(-2*r-2*q))
  rw [div_lt_iff₀ (by linarith only [h])] at hk
  exact (shift (fun x => hp x trivial) k).mono (by linarith only [hk])

end

end

/-! ## Multipliers -/

variable {a : K → K} {r : ℝ} {n : K} {α β : Type} {s : Set α}

theorem Window.cut (hw : Window r a f) (x)
    (h : a n • project n f x ≠ 0) : n ∈ labels ∧ Price (-r) n := by
  have hn : n ∈ labels := by
    by_contra hn
    apply h; simp [project_none hn]
  refine ⟨hn,?_⟩
  by_contra hp
  apply h
  rcases hw n hn hp with h|h <;> simp [h]

private theorem grid_support [IntegrationTheory] {C : Type} [Zero C] {w : α → K → C}
    (r : ℝ) (h : ∀ t ∈ s, ∀ m, w t m ≠ 0 → Price (-r) m) :
    SupportFamilyZ w s gridZ.set := by
  let b := mon (-r-1)
  refine ⟨_, (gridBoxZ (-b) b).compact_set,
    fun _ hn => cartInt_k.mpr (mem_gridBoxZ_set_k.mp hn).1, ?_⟩
  intro t ht m hm hw
  exact mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp hm,
    abs_le.mp (((h t ht m hw).high (sub_one_lt _)).abs_lt_mon.le)⟩

variable [Reps α β] [TransferTheory] [KBridgeTheory] [GenericTheory]

theorem liftsOn_mode_param {f : α → KS2 → B} {a : α → K → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ univ))
    (ha : LiftsOn (Function.uncurry a) (s ×ˢ labels)) :
    LiftsOn (fun z : (α × KS2) × K => a z.1.1 z.2 • project z.2 (f z.1.1) z.1.2)
      ((s ×ˢ univ) ×ˢ gridZ.set) := by
  have ha' : LiftsOn (fun z : (α × KS2) × K => a z.1.1 (max z.2 0))
      ((s ×ˢ univ) ×ˢ gridZ.set) :=
    ha.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.max (.const 0)))
      (fun z hz => ⟨hz.1.1, le_max_right .., by
        dsimp only
        rcases le_total z.2 0 with h|h
        · rw [max_eq_right h]; exact .zero
        · rw [max_eq_left h]; exact cartInt_k.mp hz.2⟩)
  refine (ha'.smul ((liftsOn_project_param hf).comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd))
    (fun _ hz => ⟨hz.1.1, cartInt_k.mp hz.2, trivial⟩))).congr fun z _ => ?_
  dsimp only
  by_cases h : z.2 ∈ labels
  · rw [max_eq_left h.1]
  · simp only [project_none h, Pi.zero_apply, smul_zero]

theorem liftsOn_modes (ha : LiftsOn a labels) (hf : Lifts f) :
    LiftsOn (fun z : KS2 × K => a z.2 • project z.2 f z.1) (univ ×ˢ gridZ.set) :=
  (liftsOn_mode_param (s := (univ : Set KS2)) (f := fun _ => f) (a := fun _ => a)
    (hf.comp LiftsOn.id.snd (mapsTo_univ ..))
    (ha.comp LiftsOn.id.snd (fun _ h => h.2))).comp
    ((LiftsOn.id.fst.pair LiftsOn.id.fst).pair LiftsOn.id.snd)
    (fun _ h => ⟨⟨h.1,h.1⟩,h.2⟩)

variable [IntegrationTheory]

theorem modes_integrable (ha : LiftsOn a labels) (hf : Lifts f) (hw : Window r a f) (x) :
    IntegrableZ (fun n => a n • project n f x) gridZ :=
  ((liftsOn_modes ha hf).comp ((LiftsOn.const x).pair .id)
    (fun _ h => ⟨trivial,h⟩)).integrable_gridZ
      ⟨_,fun _ _ h => (hw.cut x h).2⟩

theorem lifts_multiplier (ha : LiftsOn a labels) (hf : Lifts f) (hw : Window r a f) :
    Lifts (multiplier a f) :=
  LiftsOn.integralZ (liftsOn_modes ha hf)
    (grid_support r fun _ _ _ h => (hw.cut _ h).2)

theorem liftsOn_multiplier {f : α → KS2 → B} {a : α → K → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ univ))
    (ha : LiftsOn (Function.uncurry a) (s ×ˢ labels))
    (hw : ∀ t ∈ s, Window r (a t) (f t)) :
    LiftsOn (fun z : α × KS2 => multiplier (a z.1) (f z.1) z.2) (s ×ˢ univ) :=
  LiftsOn.integralZ (liftsOn_mode_param hf ha)
    (grid_support r fun _ ht _ h => ((hw _ ht.1).cut _ h).2)

theorem price_multiplier (hr : 0 ≤ r) (ha : LiftsOn a labels) (hf : Lifts f)
    (hw : Window r a f) {q} (hb : ∀ n ∈ labels, Price (-r) n → Price q (a n))
    {p} (hp : Price p f) :
    Price (p+q-2*r) (multiplier a f) := by
  intro x
  have h : ∀ n, Price (q+(p-r)) (a n • project n f x) := by
    intro n
    by_cases hz : a n • project n f x = 0
    · rw [hz]; exact .zero
    obtain ⟨hn,hl⟩ := hw.cut x hz
    exact (hb n hn hl).smul (price_project hr hl hf hp x)
  apply (price_gridZ (modes_integrable ha hf hw x).lifts (fun n _ => h n)
    (fun _ _ hz => (hw.cut x hz).2)).mono
  rw [min_eq_left (neg_nonpos.mpr hr)]
  rw [show Nat.card (Cart.Index K) = 1 from (Nat.card_unique : Nat.card Unit = 1)]
  push_cast
  exact le_of_eq (by ring)

private theorem arc_mode_sum {f : K → KS2 → B} {a : K → K → K}
    (ha : ∀ n ∈ labels, Arc (fun t => a t n))
    (hl : ∀ t ∈ delta, LiftsOn (a t) labels) (hf : ∀ t ∈ delta, Lifts (f t))
    (hw : ∀ t ∈ delta, Window r (a t) (f t))
    (x : K → KS2) (hp : ∀ n, Price (-r) n → Arc (fun t => project n (f t) (x t))) :
    Arc (fun t => multiplier (a t) (f t) (x t)) := by
  refine arc_integralZ (fun n _ => ?_)
    (fun t ht => modes_integrable (hl t ht) (hf t ht) (hw t ht) (x t))
  by_cases h : n ∈ labels ∧ Price (-r) n
  · exact (ha n h.1).smul (hp n h.2)
  exact (Arc.const 0).congr fun t ht => (not_ne_iff.mp (mt ((hw t ht).cut _) h)).symm

theorem arc_multiplier {f : K → KS2 → B} {a : K → K → K}
    (hc : Arc f) (ha : ∀ n ∈ labels, Arc (fun t => a t n))
    (hl : ∀ t ∈ delta, LiftsOn (a t) labels) (hf : ∀ t ∈ delta, Lifts (f t))
    (hw : ∀ t ∈ delta, Window r (a t) (f t)) :
    Arc (fun t => multiplier (a t) (f t)) :=
  fun x => arc_mode_sum ha hl hf hw (fun _ => x) (fun n _ => arc_project hc hf n x)

theorem regular_multiplier (hr : 0 ≤ r) (ha : LiftsOn a labels)
    (hf : Lifts f) (hw : Window r a f) :
    RegularZ r (multiplier a f) univ :=
  ⟨(lifts_multiplier ha hf hw).mono (subset_univ _), fun _ _ x hx hm =>
    arc_mode_sum (a := fun _ => a) (fun _ _ => .const _) (fun _ _ => ha)
      (fun _ _ => hf) (fun _ _ => hw) x
      (fun _ hp => arc_project_eval (.const f) (fun _ _ => hf) hr hp hx hm)⟩

omit [IntegrationTheory] in
theorem window_regular [KmanTheory] (hr : 0 ≤ r) (hf : RegularZ r f univ) :
    Window r a f :=
  fun _ _ hp => .inr (regular_cut hr hf hp)

theorem regular_multiplier_param [KmanTheory] [Arcs α] [KClose α]
    {f : α → KS2 → B} (hr : 0 ≤ r) (ha : LiftsOn a labels)
    (hf : RegularZ r (Function.uncurry f) (s ×ˢ univ)) :
    RegularZ r (fun z : α × KS2 => multiplier a (f z.1) z.2) (s ×ˢ univ) :=
  regular_op (multiplier a) (fun hl h =>
    liftsOn_multiplier hl (a := fun _ => a) (ha.comp LiftsOn.id.snd (fun _ h => h.2))
      (fun t ht => window_regular hr (h t ht))) (fun hc h hx hm =>
    arc_mode_sum (a := fun _ => a) (fun _ _ => .const _) (fun _ _ => ha)
      (fun t ht => (h t ht).liftsOn) (fun t ht => window_regular hr (h t ht)) _
      (fun _ hp => arc_project_eval hc (fun t ht => (h t ht).liftsOn) hr hp hx hm)) hf

omit [TransferTheory] in
theorem swap_grid {w : KS2 → K → B} (r : ℝ)
    (hl : LiftsOn (Function.uncurry w) (univ ×ˢ gridZ.set))
    (hp : ∀ x m, w x m ≠ 0 → Price (-r) m) :
    ∫ᶻ x, (∫ᶻ m, w x m ∂gridZ) ∂kProb2 = ∫ᶻ m, (∫ᶻ x, w x m ∂kProb2) ∂gridZ :=
  integralZ_swap hl ((grid_support r (fun x _ => hp x)).uncurry
    (.of_compact (compactZ_ksph _) ..))

theorem project_multiplier (ha : LiftsOn a labels)
    (hf : Lifts f) (hw : Window r a f) (n) :
    project n (multiplier a f) = a n • project n f := by
  by_cases hn : n ∈ labels
  · funext x
    rw [project]
    unfold multiplier
    simp only [← integralZ_smul]
    rw [swap_grid r]
    · change ∫ᶻ m, project n (a m • project m f) x ∂gridZ = _
      rw [gridZ_eq_single (cartInt_k.mpr hn.2)]
      · rw [project_smul, (project_deg hf n).2]
      · intro m _ h
        rw [project_smul, project_of_deg (project_deg hf m), ite_eq_right (Ne.symm h), smul_zero]
        rfl
    · exact ((lifts_kernel' n x).comp LiftsOn.id.fst (mapsTo_univ ..)).smul (liftsOn_modes ha hf)
    · exact fun y _ h => (hw.cut y (fun e => h (by rw [e,smul_zero]))).2
  · rw [project_none hn, project_none hn, smul_zero]

/-! ## Resolution of the identity -/

variable [KmanTheory]

omit [IntegrationTheory] in
theorem window_smooth (hf : SmoothZ f univ) (a : K → K) :
    ∃ r : ℝ, 0 ≤ r ∧ Window r a f :=
  let ⟨p,hp⟩ := hf
  ⟨_,le_max_left 0 p,window_regular (le_max_left ..) (hp.weaken (le_max_right ..))⟩

theorem reconstruct (hf : SmoothZ f univ) (x) :
    ∫ᶻ n, project n f x ∂gridZ = f x := by
  obtain ⟨r,hr,hw⟩ := window_smooth hf (fun _ => 1)
  have h := eq_smooth (regular_multiplier hr (.const 1) hf.liftsOn hw).smoothZ hf
    (fun n _ => by rw [project_multiplier (.const 1) hf.liftsOn hw, one_smul])
  simpa only [multiplier, one_smul] using congrFun h x

theorem parseval {f : KS2 → K} (hf : SmoothZ f univ) (hg : Lifts g) :
    ∫ᶻ x, f x • g x ∂kProb2 =
      ∫ᶻ n, (∫ᶻ x, project n f x • project n g x ∂kProb2) ∂gridZ := by
  obtain ⟨r,_,hw⟩ := window_smooth hf (fun _ => 1)
  calc
    _ = ∫ᶻ x, (∫ᶻ n, project n f x • g x ∂gridZ) ∂kProb2 :=
      integralZ_congr fun _ _ => by rw [integralZ_smul_const, reconstruct hf]
    _ = ∫ᶻ n, (∫ᶻ x, project n f x • g x ∂kProb2) ∂gridZ := by
      have hl := liftsOn_modes (.const 1) hf.liftsOn
      simp only [one_smul] at hl
      refine swap_grid r (hl.smul (hg.comp LiftsOn.id.fst (mapsTo_univ ..))) fun x n h => ?_
      exact (hw.cut x (by rw [one_smul]; intro e; apply h; rw [e,zero_smul])).2
    _ = _ := integralZ_congr fun n _ => by
      have d := project_deg hf.liftsOn n
      rw [← adjoint d.1 hg n, d.2]

theorem complete (hf : Lifts f) (h : ∀ n ∈ labels, project n f = 0) : f = 0 := by
  classical
  refine kArea_detect hf fun g hg => ?_
  have hh (n) : project n f = 0 :=
    if hn : n ∈ labels then h n hn else project_none hn
  have hv := parseval hg hf
  simp only [hh, Pi.zero_apply, smul_zero, integralZ_zero] at hv
  rw [kProb_integral (hg.liftsOn.smul hf)] at hv
  exact (smul_eq_zero.mp hv).resolve_left (inv_ne_zero (mass_kArea_pos _).ne')

theorem eq_lifts (hf : Lifts f) (hg : Lifts g)
    (h : ∀ n ∈ labels, project n f = project n g) : f = g :=
  sub_eq_zero.mp (complete (f := f-g) (hf.sub hg) (fun n hn => by
    rw [project_sub,h n hn,sub_self]))

theorem regular_iff (hr : 0 ≤ r) :
    RegularZ r f univ ↔ Lifts f ∧ ∀ n ∈ labels, ¬ Price (-r) n → project n f = 0 := by
  refine ⟨fun hf => ⟨hf.liftsOn, fun _ _ => regular_cut hr hf⟩, ?_⟩
  rintro ⟨hf,h⟩
  have hw : Window r (fun _ => 1) f := fun n hn hp => .inr (h n hn hp)
  have hm := regular_multiplier hr (.const 1) hf hw
  exact eq_lifts hm.liftsOn hf (fun n _ => by
    rw [project_multiplier (.const 1) hf hw, one_smul]) ▸ hm

/-! ## Assembly -/

variable [FilterTheory] [RenderIntegrationTheory]

theorem providesPeterOn : PeterOn B where
  project_deg := project_deg
  project_of_deg := project_of_deg
  project_none := project_none
  complete := complete
  parity := parity
  deg_zero := deg_zero
  deg_one := deg_one
  project_add _ _ := project_add
  project_sub _ _ := project_sub
  project_smul _ := project_smul
  project_rotate := project_rotate
  project_orthogonal := project_orthogonal
  funk := funk
  regular := regular
  deg_iff := deg_iff
  project_eigen := project_eigen
  kRderiv_project := kRderiv_project
  regular_iff := regular_iff
  reconstruct := reconstruct
  price_project hr hp _ := price_project hr hp
  liftsOn_project := liftsOn_project
  liftsOn_project_param := liftsOn_project_param
  arc_project := arc_project
  regular_project_param := regular_project_param
  project_multiplier := project_multiplier
  regular_multiplier := regular_multiplier
  price_multiplier := price_multiplier
  liftsOn_multiplier := liftsOn_multiplier
  arc_multiplier := arc_multiplier
  regular_multiplier_param := regular_multiplier_param

omit [Zoom] in
theorem providesPeter [ElemTheory] : Peter where
  forTarget A _ _ _ _ _ R _ _ _ _ := by
    let := Fintype.ofFinite (Cart.Index A)
    let e := RepsCart.coord (A := A) (R := R)
    let : NormedAddCommGroup R := .induced R _ e e.injective
    let : NormedSpace ℝ R := .induced ℝ R _ e
    exact providesPeterOn
  models hm hc _ _ h := models_project hm hc h
  adjoint := adjoint
  parseval := parseval
  kernel_deg := kernel_deg
  kernel_symm := kernel_symm
  kernel_bound := kernel_bound
  liftsOn_kernel := liftsOn_kernel
  regular_zonal := regular_zonal
  regular_cos := regular_cos
  zonal := zonal
  legendre_none := legendre_none
  reads_legendre := reads_legendre
  reads_legendreD := reads_legendreD
  liftsOn_legendre := liftsOn_legendre
  liftsOn_legendreD := liftsOn_legendreD
  regular_legendre := regular_legendre
  legendre_bound := legendre_bound
  legendre_lip := legendre_lip
  legendreD_bound := legendreD_bound
  legendre_neg := legendre_neg
  legendre_one := legendre_one
  legendre_zero := legendre_zero
  legendre_linear := legendre_linear
  legendre_lower := legendre_lower
  legendre_circle := legendre_circle
  legendre_rec := legendre_rec
  legendre_deriv := legendre_deriv
  legendre_ode := legendre_ode
  legendre_int m _ := legendre_int m

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KS2.providesPeter

end KS2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
