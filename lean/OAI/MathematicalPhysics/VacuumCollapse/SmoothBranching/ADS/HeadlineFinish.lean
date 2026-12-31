module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndShadeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryChargeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Joint realization

See ADj and ADl. Final diagonal extracting, at the same scales and charges,
all regular and singular experiments. Dense schedules handle the regular
ones; here we add *all* the singular ones by countability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions

open ADS.Tangent _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology

/-! ## Countably many singular experiments -/

private lemma wanted_countable (fw : ℕ → Firmware → Prop) : Countable {Q // Wanted fw Q} := by
  have : Countable Firmware := by
    let make (p : ℕ × ℕ × ℚ × ℚ × ℚ) : Firmware :=
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
    exact Function.Surjective.countable (f := make) fun f => ⟨⟨f.P, f.bY, f.κ, f.lo, f.hi⟩, rfl⟩
  let mk (p : (ℕ × Firmware) × FastSeq.Source × FastSeq.Source) : Quest :=
    ⟨p.1.1, p.1.2, p.2.1.output, p.2.2.output, limUnder atTop (fun i => (p.2.1.output i : ℝ))⟩
  suffices {Q | Wanted fw Q} ⊆ range mk from ((countable_range mk).mono this).to_subtype
  intro Q h
  change Wanted fw Q at h
  obtain ⟨a, ha⟩ := h.fastA
  obtain ⟨b, hb⟩ := h.fastB
  exact ⟨((Q.K, Q.fw), a, b), by dsimp only [mk]; rw [ha, hb, h.allows.lim_a.limUnder_eq]⟩

/-! ## Coarse clock estimate

The moving deadline convergence, plus timing, determine the deadline also in the
unscaled calibration.
-/

private lemma hemisphere_bound {f : sph 2 → ℝ} {j : ℕ}
    (hc : Cd (sph 2) line j f) (b : Bool) :
    ∃ C, ∀ θ : sph 2, sph.side θ = b →
      ‖iteratedFDeriv ℝ j (f ∘ ((sph 2).chart θ).symm) ((sph 2).chart θ θ)‖ ≤ C := by
  let e := sph.stereo (n := 2) b
  have hf : ContDiff ℝ j (f ∘ e.symm) :=
    (cd_iff_contDiff (flat 2) line).mp (hc.comp (fun y => (sph.isChart b j).symm_cdAt trivial))
  let K : Set (sph 2) := {θ | 1 ≤ sph.denom b θ.val}
  have hK : IsCompact K :=
    (isClosed_le continuous_const ((sph.contDiff_denom b j).continuous.comp
      continuous_subtype_val)).isCompact
  have hke : K ⊆ e.source := fun _ h => (one_pos.trans_le h).ne'
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    ((hf.continuous_iteratedFDeriv le_rfl).norm.comp_continuousOn
      (e.continuousOn.mono hke))).bddAbove
  refine ⟨C, fun θ hb => ?_⟩
  rw [sph.chart, hb]
  exact hC ⟨θ, by subst b; exact sph.denom_side θ, rfl⟩

private lemma tle (n : ℕ) : tol n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left n.cast_nonneg)

private lemma negligible {f : sph 2 → ℝ} {k : ℕ} (hc : Cd (sph 2) line k f) :
    ∀ᶠ n in atTop, ∀ (j : Iic k) (b : Bool) (R : Scale), R.Good (n + 1) →
      ∀ θ : sph 2, sph.side θ = b →
      R.m * (tol (n + 1) + ‖iteratedFDeriv ℝ j.val (f ∘ ((sph 2).chart θ).symm)
        ((sph 2).chart θ θ)‖) ≤ tol (n + 1) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun b => ?_
  have hj : (j.val : ℕ∞ω) ≤ k := by exact_mod_cast (show j.val ≤ k from j.property)
  obtain ⟨C, hC⟩ := hemisphere_bound (hc.of_le hj) b
  obtain ⟨N, hN⟩ := exists_nat_gt C
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn₁ R h θ hb
  have he : R.E ≤ tol (n + 1) := h.smallEnergy.trans
    (inv_anti₀ (by positivity) (add_le_add le_rfl (by norm_num)))
  have hm : R.m ≤ tol (n + 1) ^ 2 := h.tiny.trans
    ((pow_le_pow_left₀ h.positive.le he (n + 1)).trans
      (pow_le_pow_of_le_one (he.trans' h.positive.le) (tle _) (by omega)))
  calc
    _ ≤ R.m * (((n + 1 : ℕ) : ℝ) + 1) := by
      have hd := (hC θ hb).trans (hN.le.trans (Nat.cast_le.mpr hn))
      refine mul_le_mul_of_nonneg_left ?_ h.m_pos.le
      rw [add_comm]; exact add_le_add (hd.trans (by exact_mod_cast Nat.le_succ _)) (tle _)
    _ ≤ tol (n + 1) ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by
      simp only [tol, pow_two]
      exact inv_mul_cancel_right₀ (by positivity) _

private lemma norm_deadline {j : ℕ} {m : ℝ} (hm : 0 < m) {last t : sph 2 → ℝ}
    (hd : Cd (sph 2) line j last) (ht : Cd (sph 2) line j t) (θ : sph 2) :
    let e := (sph 2).chart θ
    ‖iteratedFDeriv ℝ j (last ∘ e.symm) (e θ) - iteratedFDeriv ℝ j (t ∘ e.symm) (e θ)‖ =
      m * ‖iteratedFDeriv ℝ j (moving m t last ∘ e.symm) (e θ)‖ := by
  intro e
  have hdc : ContDiffAt ℝ j (last ∘ e.symm) (e θ) :=
    (cdAt_iff_contDiffAt_chart line).mp (hd θ) θ ((sph 2).mem _)
  have htc : ContDiffAt ℝ j (t ∘ e.symm) (e θ) :=
    (cdAt_iff_contDiffAt_chart line).mp (ht θ) θ ((sph 2).mem _)
  have h : moving m t last ∘ e.symm = m⁻¹ • ((last ∘ e.symm) - (t ∘ e.symm)) :=
    funext fun _ => div_eq_inv_mul ..
  rw [h, ← iteratedFDeriv_sub_apply hdc htc, iteratedFDeriv_const_smul_apply,
    norm_smul, norm_inv, Real.norm_of_nonneg hm.le, mul_inv_cancel_left₀ hm.ne']
  exact hdc.sub htc

private lemma coarse {s : Seat} {Q : Quest} (hc : Cd (sph 2) line Q.K s.cut)
    (w : Obs.Dials) :
    ∀ᶠ n in atTop, ∀ (R : Scale), R.Good (n + 1) →
      ∀ (X : Universe) (O o : Offset), Fits R O o (n + 1) →
      ∀ r, R.Witness (n + 1) X o Q s w r →
        (∀ θ, 20 ≤ r.d θ) ∧
          ClockClose Q.K (2 * tol (n + 1)) r.d (fun _ => R.T + Real.pi / 2) := by
  filter_upwards [negligible hc, eventually_ge_atTop Q.K] with n hne hn R hg X O o hf r hw
  suffices h : ClockClose Q.K (2 * tol (n + 1)) r.d (fun _ => R.T + Real.pi / 2) by
    refine ⟨fun θ => ?_, h⟩
    have h0 := h θ 0 (Nat.zero_le _)
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ((sph 2).chart θ).left_inv ((sph 2).mem θ),
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h0
    have h1 := (abs_lt.mp h0).1
    simp only [Function.comp_apply] at h1
    linarith [hg.later, hg.room, tle (n + 1), Real.pi_pos]
  intro θ j hj
  have ht := hf.timing .future θ j (hj.trans (hn.trans n.le_succ))
  rw [show Pol.future.sign = 1 from rfl, one_mul] at ht
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt (add_lt_add_of_le_of_lt ?_ ht)
  obtain ⟨l, hl, fd⟩ := hw.1
  have jl : (j : ℕ∞ω) ≤ l := by exact_mod_cast (show j ≤ l by omega)
  rw [norm_deadline hg.m_pos (fd.deadline_cd.of_le jl)
    ((hf.smooth _).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hg.m_pos.le) (hne ⟨j, hj⟩ _ R hg θ rfl)
  exact (norm_le_norm_sub_add ..).trans (add_le_add (hw.2.2.2.deadline θ j hj).le le_rfl)

private lemma schedule_one [DenseAPI] (Q : Quest) (s : Seat) (w : Obs.Dials)
    (hc : Cd (sph 2) line Q.K s.cut) (hv : s.exp.Valid) :
    ∃ ts : ℕ → List s.exp.Test, ∀ (R : ℕ → Scale) (O : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Good (n + 1) ∧ (R n).SLevel (n + 1) (O n) Q s w (ts n)) →
      Singular R O Q s w := by
  obtain ⟨ts, ht⟩ := DenseAPI.exhaust hv
  refine ⟨ts, fun R O h => ⟨fun n X o => s.exp.Hit (R n) (O n) X o (n + 1) (ts n), ?_, ?_⟩⟩
  · filter_upwards [h, coarse hc w] with n hn hc
    obtain ⟨o, fits, A, hA, ha, hw⟩ := hn.2
    refine ⟨o, fits, A, hA, ha, fun d hd => ?_⟩
    obtain ⟨X, hd, hcomp, hh, r, hr⟩ := hw d hd
    exact ⟨X, hd, hcomp, hh, r, hr, hc _ hn.1 _ _ _ hh.fits _ hr⟩
  · exact fun X o hX => ht R O X o ((h.and hX).mono fun _ hn => ⟨hn.1.1, hn.2⟩)

/-! ## Scheduling -/

section

variable [StarMenu]

open StarMenu

private abbrev WantedTest := Σ q : {Q // Wanted fw Q}, List (seat q.val).exp.Test

private def WantWin (k : ℕ) (R : Scale) (O : Offset) (p : WantedTest) : Prop :=
  R.SLevel k O p.1.val (seat p.1.val) (dials p.1.val) p.2

private lemma schedule [DenseAPI] (hne : ∃ Q, Wanted fw Q)
    (hv : ∀ Q, Wanted fw Q →
      Cd (sph 2) line Q.K (seat Q).cut ∧ (seat Q).exp.Valid) :
    ∃ ts : ℕ → List WantedTest, ∀ (R : ℕ → Scale) (O : ℕ → Offset),
      (∀ n, (R n).Good (n + 1) ∧ ∀ p ∈ ts n, WantWin (n + 1) (R n) (O n) p) →
      ∀ Q, Wanted fw Q → Singular R O Q (seat Q) (dials Q) := by
  have : Nonempty {Q // Wanted fw Q} := nonempty_subtype.mpr hne
  have := wanted_countable fw
  obtain ⟨q, hq⟩ := exists_surjective_nat {Q // Wanted fw Q}
  choose ts hts using fun i =>
    schedule_one _ _ (dials (q i)) (hv _ (q i).property).1 (hv _ (q i).property).2
  let p (n i : ℕ) : WantedTest := ⟨q i, ts i n⟩
  refine ⟨fun n => (List.range n).map (p n), fun R O h Q hw => ?_⟩
  obtain ⟨i, hi⟩ := hq ⟨Q, hw⟩
  rw [← show (q i).val = Q by rw [hi]]
  apply hts
  exact (eventually_gt_atTop i).mono fun n hn =>
    ⟨(h n).1, (h n).2 (p n i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hn, rfl⟩)⟩

end

/-! ## Marking laws -/

open scoped _root_.Matrix Matrix.Norms.Elementwise

private lemma sandwich {H : V 3 → Mat 3 3} (hc : ContinuousOn H disk)
    (hp : ∀ x ∈ disk, (H x).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ disk, ∀ v, bil (H x) v v ∈ Icc (c * (v ⬝ᵥ v)) (C * (v ⬝ᵥ v)) := by
  let K := disk ×ˢ {v : V 3 | rad v = 1}
  have hk : IsCompact K := isCompact_disk.prod (isCompact_rad_eq 1)
  have hb : ContinuousOn (fun p => bil (H p.1) p.2 p.2) K :=
    (hc.comp continuousOn_fst (fun _ hp => hp.1)).bil continuousOn_snd continuousOn_snd
  obtain ⟨c, hc, hlow⟩ := hk.exists_forall_le' hb (fun p h =>
    (hp p.1 h.1).bil_pos (rad_pos_iff.mp (lt_of_lt_of_eq one_pos (Eq.symm h.2))))
  obtain ⟨C, hhigh⟩ := (hk.image_of_continuousOn hb).bddAbove
  refine ⟨c, C, hc, fun x hx v => ?_⟩
  by_cases he : v = 0
  · simp [he, bil]
  have h : bil (H x) v v = bil (H x) (dir v) (dir v) * rad v ^ 2 := by
    rw [mul_comm, sq, mul_assoc, ← bil_smul_left, ← bil_smul_right, rad_smul_dir]
  rw [h, ← rad_sq]
  have hmem : (x, dir v) ∈ K := ⟨hx, rad_dir he⟩
  exact ⟨mul_le_mul_of_nonneg_right (hlow _ hmem) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hhigh (mem_image_of_mem _ hmem)) (sq_nonneg _)⟩

private lemma comparable {d : IData} (hd : d.Admissible) : d.Comparable := by
  obtain ⟨a, ha, rfl⟩ := hd
  obtain ⟨U, hU, hu⟩ := ha.regular
  obtain ⟨_, hV, hv⟩ := hu.regularNear
  let H := a.wall.h.first (flat 3) (tx 0)
  have hc : ContinuousOn H disk := by
    rw [show H = _ from funext (first_tx _ _)]
    exact (hv.contDiffOn.continuousOn.comp (continuous_const.tx continuous_id').continuousOn
      (fun _ hx => hV (hU (mem_image_of_mem _ hx)))).matrix_submatrix Fin.succ Fin.succ
  obtain ⟨c, C, hc, hb⟩ := sandwich hc ha.spacelike
  refine ⟨c, C, hc, fun x hx v => ?_⟩
  have hz := defZ_pos.mpr (show sp (tx 0 x) ∈ interior disk by rwa [sp_tx])
  have hd : a.data.h x = (defZ (tx 0 x) ^ 2)⁻¹ • H x := by
    simp only [Rep.data, Wall.data, indicator_of_mem hx, first_tx, Lor.mat, Wall.g, Cone.scale_g]
    rw [ite_eq_left (show 0 < a.wall.Ω _ from hz)]
    unfold H
    rw [first_tx]
    rfl
  rw [hd, smul_bil, mul_inv_cancel_left₀ (pow_ne_zero _ hz.ne')]
  exact hb x (interior_subset hx) v

private lemma sheet_early {L : ℝ} (h : 0 ≤ L) : sheet ⊆ earlySlab L := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx, by rw [tx_zero]; exact left_mem_Icc.mpr h⟩

private lemma shrink (he : Rep.Germ bg)
    (hg : ∀ {X : Universe} {a : Rep} {L : ℝ},
      X.Dev → X.Match L a → 0 ≤ L → a.Germ ∧ a.data = X.data)
    (O : Set IData) (ho : IData.Open O) (h : Rep.data bg ∈ O) :
    ∀ᶠ k in atTop, ∀ R : Scale, R.Good k →
      R.ref.data ∈ O ∧ ∀ X, R.Comp k X → X.data ∈ O := by
  obtain ⟨j, ε, hε, test⟩ := ho.jet bg he h
  have lt : ∀ᶠ k in atTop, Scale.tol k < ε :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop j, lt] with k hk ht R hr
  have tp : 0 ≤ Scale.tol k := by unfold Scale.tol; positivity
  have hp : 0 ≤ R.T₀ := le_trans (by norm_num) hr.room
  have aux {X a} (hf : R.Fits k X a) : X.data ∈ O := by
    obtain ⟨g, e⟩ := hg hf.mg.toDev hf.chart hp
    rw [← e]
    refine test a g (lt_of_le_of_lt (ciSup_le fun p => Real.iSup_le (fun ha => ?_) tp) ht)
    exact (jnorm_mono hk).trans (hf.small p (sheet_early hp ha))
  exact ⟨aux hr.toFits, fun _ ⟨_, hc⟩ => aux hc.toFits⟩

private lemma span {a : Rep} {D : Set (V 4)} {t : ℝ} (ht : a.Thread D)
    (hg : a.wall.Good ∞ D) (hs : tx t '' disk ⊆ D) :
    a.wall.Span (tx t) where
  compact := isCompact_disk
  around := ⟨D, hg.toLocal, hs⟩
  cd := cdNear_iff.mpr (fun _ _ => Eventually.of_forall (cd_tx t))
  spacelike := fun x hx => ht.spacelike _ _ (hs (mem_image_of_mem _ hx))
  injOn := (Function.LeftInverse.injective (sp_tx t)).injOn
  toFace p := defZ_zero.mpr (by rw [sp_tx, rad_eq_one]; exact p.property)

private lemma germ [SurfaceAPI] {X : Universe} {a : Rep} {L : ℝ}
    (h : X.Dev) (hm : X.Match L a) (hp : 0 ≤ L) : a.Germ ∧ a.data = X.data := by
  obtain ⟨D, e, ht, hg, f, hi, hf⟩ := hm.slab
  have hs := (sheet_early hp).trans e
  have maps : MapsTo (tx 0) disk D := mapsTo_iff_image_subset.mpr hs
  have sect := span ht hg hs
  exact ⟨⟨⟨sect.spacelike, fun _ hm => ht.time _ (hs hm)⟩, D, hs, hg⟩,
    (sect.imm_data hg.toDirichlet h.toBasic hi.toImm maps).symm.trans (Wall.data_congr hf)⟩

section
variable [Wall.CausalAPI] {X : Universe}

private lemma wallFuture (h : X.Dev) : X.WallFuture := by
  have side {x} (hx : x ∈ X.face) : x ∈ X.future ↔ 0 ≤ (X.mark x).1 := by
    have e := (h.whole.stamp hx).future
    rw [Wall.cut, h.slice.rim] at e
    exact e
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ X.face :=
      ⟨(let ⟨_, _, h⟩ := hx.1; h.right_mem), hx.2⟩
    exact ⟨⟨_, hx', rfl⟩, (side hx').mp hx.1⟩
  · rintro ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨x, ⟨(side hx).mpr ht, hx.2⟩, rfl⟩

private lemma later (h : X.Dev) {y} (hy : y ∈ X.face) :
    ∃ z ∈ X.face, X.h.Chron X.U y z := by
  let q := X.mark y
  have o : IsOpen {t | (t, q.2) ∈ X.dom} :=
    h.dom_open.preimage (continuous_id.prodMk continuous_const)
  have ev := mem_nhdsWithin_of_mem_nhds (t := Ioi q.1)
    (o.mem_nhds (x := q.1) ⟨y, hy, rfl⟩)
  obtain ⟨t, ⟨z, hz, e⟩, ht⟩ := Filter.nonempty_of_mem (inter_mem ev self_mem_nhdsWithin)
  refine ⟨z, hz, h.whole.chron_of_cylLT hy hz ?_⟩
  rw [e]
  change Real.arccos (q.2.1 ⬝ᵥ q.2.1) < t - q.1
  rw [q.2.property, Real.arccos_one]
  exact sub_pos.mpr ht

private lemma horizon [Lor.PathCalc] (h : X.Dev)
    (vis : X.initial ⊆ X.visible) (black : ((X.phys ∩ X.future) \ X.visible).Nonempty) :
    X.HorizonEvent := by
  let B := {x : X.future | x.val ∈ X.visible}
  have sub : X.future ⊆ X.U := by rintro _ ⟨_, _, hc⟩; exact hc.right_mem
  have op : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := later h hy
    have hn : (30 : ℕ∞ω) ≤ ∞ := by decide
    have c := h.eventually_chron_left hn ((h.pushUp hn).right hxy hyz)
    have t : Tendsto Subtype.val (𝓝 x) (𝓝[X.U] x.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto _, Eventually.of_forall
        (fun y => sub y.property)⟩
    exact (t.eventually c).mono fun _ htz => ⟨z, hz, htz.causal h.goodOn⟩
  have edge : ¬ closure B ⊆ B := by
    intro e
    have : PreconnectedSpace X.future :=
      isPreconnected_iff_preconnectedSpace.mp h.whole.connected_future.isPreconnected
    obtain ⟨x, ⟨_, hx⟩, hne⟩ := black
    obtain ⟨y, hy, hc⟩ := hx
    have ne : B.Nonempty := ⟨⟨y, y, hy, .refl hc.left_mem⟩, vis hy⟩
    have all := IsClopen.eq_univ ⟨isClosed_of_closure_subset e, op⟩ ne
    exact hne (show (⟨x, y, hy, hc⟩ : X.future) ∈ B by rw [all]; trivial)
  obtain ⟨x, hx, hb⟩ := not_subset.mp edge
  have hp : x.val ∈ X.phys := by
    by_contra hn
    have f : x.val ∈ X.W.face X.U := h.face_eq.symm ▸ ⟨sub x.property, hn⟩
    exact hb ⟨_, f, .refl f.1⟩
  refine ⟨_, ⟨hp, x.property⟩, hb, mem_closure_iff.mpr (fun U hU hu => ?_)⟩
  obtain ⟨y, ⟨hy, hp⟩, hv⟩ := mem_closure_iff.mp hx _
    ((hU.inter isOpen_interior).preimage continuous_subtype_val) ⟨hu, hp⟩
  exact ⟨_, hy, ⟨hp, y.property⟩, hv⟩

end

private lemma ckv_time : ckv (.time 1) = fun _ => Pi.single 0 1 := by
  funext q
  simp [ckv, ChargeVec.time, ChargeVec.coeff', ChargeVec.coeff]
  funext i
  cases i using Fin.cases <;> simp

private theorem laws [SurfaceAPI] [Wall.CausalAPI] [Lor.PathCalc] [Wall.FGAPI]
    [Record.AtlasAPI] [KV.API] [InitialAPI] [ShadeAPI] [Charge.API] [Contrast]
    [Wall.FlowAPI] : MarkingLaws where
  dev h s c := ⟨Wall.CausalAPI.toGood ⟨h, s.span h, c⟩, s, c⟩
  ward h hk _ hr := h.isStress hk hr
  retains {M W U D k k'} h g sub := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, f, hf, q, hq, rfl⟩ := h.param_exists x hx
    have hd : W.IsParam k D B f :=
      { hf with maps := fun _ e => ⟨sub (hf.maps e).1, (hf.maps e).2⟩ }
    rw [hf.mark q hq, ← h.stressIn_eq hf hq, ← g.stressIn_eq hd hq]
  collar h _ hq _ hr hk := by
    obtain ⟨_, hx, rfl⟩ := hq
    obtain ⟨c, hc, i, hq, _⟩ := Wall.FGAPI.exists_collar h.toLocal hr hk hx
    exact ⟨c, hc, i, hq⟩
  expansion h hk _ _ hc _ hq :=
    ⟨Wall.FGAPI.expansion hc h.toLocal hk hq, h.stressIn_eq hc.param hq⟩
  fields := CKV.classification
  generators x := ⟨_, KV.API.isCK_ckv x⟩
  charge_eq {X} h t ht := by
    have hs (r : ℕ∞ω) (hr : r + 3 ≤ ∞) : IsStress r X.dom X.stress :=
      h.isStress (by decide) hr
    have cut : Charge.OnCut X.stress t :=
      fun _ => (hs 0 (by decide)).tensorAt _ (ht _)
    have eq : X.data.charges = charges X.stress t := by
      refine (h.slice.charges h.toGood).trans (Charge.API.conserve (hs 1 (by decide)) le_rfl ?_)
      rintro ⟨u, n⟩ hu
      have zero : (0, n) ∈ X.dom := ⟨_, h.slice.boundary n, h.slice.mark n⟩
      have vert {u v : ℝ} (h : u ≤ v) : cylLE (u, n) (v, n) := by
        change Real.arccos (n.1 ⬝ᵥ n.1) ≤ _
        rw [n.property, Real.arccos_one]
        exact sub_nonneg.mpr h
      rcases mem_uIcc.mp hu with ⟨hu, hut⟩ | ⟨hu, hut⟩
      · exact h.whole.dom_between zero (ht n) (vert hu) (vert hut)
      · exact h.whole.dom_between (ht n) zero (vert hu) (vert hut)
    rw [eq, ← ckv_time]
    exact ⟨Charge.API.ckv cut, rfl⟩
  future := wallFuture
  horizon := horizon
  trap := ShadeAPI.hidden
  comparable := comparable
  empty := bg_germ
  germ := germ
  slabs h ht hg i hs :=
    h.whole.recentre ((span ht hg hs).copy (i.asCopy hg.toLocal h.toLocal hs))
      ((i.maps hg.toBasic).comp (mapsTo_iff_image_subset.mpr hs))
  contrast := inferInstance
  shrink := shrink bg_germ germ

/-! ## Prescriptions -/

open Computation.Randomness in
private lemma program [Prescription] [RandomTheory] (fw : ℕ → Firmware → Prop) (K : ℕ)
    (hk : 100 ≤ K) (f : Firmware) (hg : fw K f) (hf : f.Valid) : Programs fw K f where
  valid := hf
  prescribe t := by
    obtain ⟨s, ha, hb, hc, ht⟩ := Prescription.prescribe hf t
    exact ⟨s, ⟨hk, hg, ha, hb, hc⟩, ht⟩
  available := ΩSetting.nonempty
  random := by
    obtain ⟨c₁, C₁, c₂, C₂, h₁, h₂, hs⟩ := Prescription.random hf
    refine ⟨c₁, C₁, c₂, C₂, h₁, h₂, fun x y => ?_⟩
    obtain ⟨s, ha, hb, hc, hr⟩ := hs x y
    exact ⟨s, ⟨hk, hg, ha, hb, hc⟩, hr⟩

/-! ## Assembly interface -/

open StarMenu

private abbrev AFTest := Σ e : Eligible, List e.val.Test

private def AFWin (k : ℕ) (R : Scale) (O : Offset) (p : AFTest) : Prop :=
  Shared R O k (fun X o => p.fst.val.Hit R O X o k p.snd)

public def AllWins [StarMenu] [Request] : Prop :=
  ∀ (ts : List AFTest) (qs : List WantedTest) (ε : ℝ), 0 < ε → ∃ R O, R.E < ε ∧
    R.Good Request.k ∧ Formed R.ref ∧ R.Beacon Request.k ∧
    (∀ p ∈ ts, AFWin Request.k R O p) ∧
    (∀ p ∈ qs, WantWin Request.k R O p)

public class Success [StarMenu] [Request] : Prop where
  all : AllWins

private lemma orbit {α : Type} (f : ℕ → α → α) (x : α) :
    ∃ g : ℕ → α, ∀ n, g (n+1) = f n (g n) :=
  ⟨Nat.rec x f, fun _ => rfl⟩

private lemma sparse (P : ℕ → Scale → Offset → Prop)
    (h : ∀ n (ε : ℝ), 0 < ε → ∃ R O, R.E < ε ∧ R.Good (n+1) ∧ P n R O) :
    ∃ (R : ℕ → Scale) (O : ℕ → Offset), (∀ n, (R (n+1)).E < (R n).E/2) ∧
      ∀ n, (R n).Good (n+1) ∧ P n (R n) (O n) := by
  choose R O low high using h
  let next (n : ℕ) (ε : Set.Ioi (0:ℝ)) : Set.Ioi (0:ℝ) :=
    ⟨(R n ε ε.property).E/2, half_pos (high n ε ε.property).1.positive⟩
  obtain ⟨t, ht⟩ := orbit next ⟨1, (one_pos : (0:ℝ) < 1)⟩
  refine ⟨fun n => R n (t n) (t n).property, fun n => O n (t n) (t n).property,
    fun n => lt_of_lt_of_eq (low (n+1) (t _) (t (n+1)).property) ?_, fun n => high n _ _⟩
  exact congrArg Subtype.val (ht n)

public theorem finish [StarMenu] [MenuOK] [AFValidAPI] [DenseAPI] [Box.NewsAPI]
    [ReadingsAPI] [Record.Theorem] [Computation.Randomness.Prescription] [Computation.Randomness.RandomTheory]
    [SurfaceAPI] [Wall.CausalAPI] [Lor.PathCalc] [Wall.FGAPI]
    [Record.AtlasAPI] [KV.API] [InitialAPI] [ShadeAPI] [Charge.API] [Contrast]
    [Wall.FlowAPI]
    (h : ∀ [Request], Success) :
    Results where
  marking := laws
  calibration := inferInstance
  reflecting := by
    have hp (K) (hk : 100 ≤ K) : DialBand (fw K) ∧ ∀ f, fw K f → Programs fw K f := by
      obtain ⟨hb, hv⟩ := MenuOK.firmware K hk
      exact ⟨hb, fun f hf => program fw K hk f hf (hv f hf)⟩
    obtain ⟨hb, hv⟩ := MenuOK.firmware 100 le_rfl
    obtain ⟨f, hf⟩ := hb.exists_of
    obtain ⟨Q, _, hw⟩ := wanted_nonempty _ _ le_rfl f hf (hv f hf)
    have ne : Eligible.Nonempty := ⟨_, (MenuOK.valid Q hw).eligible⟩
    obtain ⟨ts, hd⟩ := DenseAPI.dense Eligible AFValidAPI.valid
    obtain ⟨qs, hs⟩ := schedule ⟨Q, hw⟩ fun Q hQ =>
      ⟨(MenuOK.valid Q hQ).cut_cd, AFValidAPI.valid _ (MenuOK.valid Q hQ).eligible⟩
    let more (n : ℕ) (R : Scale) (O : Offset) :=
      Formed R.ref ∧ R.Beacon (n + 1) ∧
      (∀ p ∈ ts n, AFWin (n + 1) R O p) ∧
      (∀ p ∈ qs n, WantWin (n + 1) R O p)
    obtain ⟨R, O, sep, hv⟩ := sparse more fun n => by
      let : Request := ⟨n + 1, by omega⟩
      have : Success := h
      exact Success.all (ts n) (qs n)
    obtain ⟨core, hall⟩ := hd R O (Eventually.of_forall fun n => ⟨(hv n).1, (hv n).2.2.2.1⟩)
    exact ⟨fw, R, O, hp, fun n => ⟨(hv n).1, (hv n).2.1, (hv n).2.2.1⟩, sep,
      fun E he => ⟨AFValidAPI.valid E he, core E he⟩, hall ne, skyRank,
      fun Q hq => ⟨_, _, MenuOK.valid Q hq, hs R O (fun n => ⟨(hv n).1, (hv n).2.2.2.2⟩) Q hq⟩⟩
  readings := ReadingsAPI.get
  records {X r k} hx hc hd := by
    apply Record.Theorem.records hx hc
    obtain ⟨_, _, feat⟩ := hc
    intro q hq
    have f := laws.future hx.toDev
    unfold Universe.WallFuture at f
    rw [feat.future_eq] at f
    have hmem : q ∈ {q : cyl | 0 ≤ q.1 ∧ q.1 < r.d q.2} := ⟨hq.1, lt_of_le_of_lt hq.2
      ((Real.pi_le_four.trans_lt (by norm_num : (4 : ℝ) < 20)).trans_le (hd _))⟩
    rw [f] at hmem
    exact hmem.1

open ScaleClock SweepTime Ultra in
public theorem success [StarMenu] [Request] [ScaleClock] [SweepTime]
    [Sky.SkyAPI] [Sky.BeaconAPI] [RegularTrial] [StarStageAPI]
    [Design] [Scene] [Sky.CoreScaleAPI] : Success := by
  constructor
  intro ts qs ε hε
  have ha : Ev (∀ p ∈ ts, AFWin Request.k R O p) :=
    (eventually_all_finite (List.finite_toSet ts)).mpr fun p _ =>
      RegularTrial.meets _ p.fst.property p.snd
  have hb : Ev (∀ p ∈ qs, WantWin Request.k R O p) :=
    (eventually_all_finite (List.finite_toSet qs)).mpr fun p _ =>
      StarStageAPI.win _ p.fst.property p.snd
  have hc : Ev (R.E < ε) := by
    filter_upwards [Sky.SkyAPI.reference, Sky.CoreScaleAPI.timing, log_infinite (2/ε)]
      with _ hg he hl
    have h : 2/ε ≤ -Real.log R.m := by
      rw [he.1]
      exact hl.trans (neg_le_neg (Real.log_le_log m_pos
        (m_lt_M.trans (M_lt_h.trans h_lt_d)).le))
    have e := le_trans (mul_le_mul_of_nonneg_left h hg.1.positive.le) hg.1.reverse
    rw [← mul_div_assoc, div_le_iff₀ hε] at e
    linarith
  obtain ⟨_, ⟨hgood, hformed⟩, htime, hc, ha, hb⟩ :=
    (Sky.SkyAPI.reference.and (Sky.BeaconAPI.timing.and (hc.and (ha.and hb)))).exists_point
  exact ⟨_, _, hc, hgood, hformed, htime, ha, hb⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.success

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
