module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Theorem
import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk.Passage
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.Three.ND.Desk.Loss

/-!
# Digital realization theorem (§CJ)

Extract the single-scale hypotheses in `Cells` from the asymptotic ones in
`Theorem`, by compactness and the analytic estimates near good limits.
This includes the angular rank estimate needed for transversality on each
joint. Then apply `Passage` and `Loss`, giving `digitalTheorem`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Metric Topology CJ
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCore
set_option maxSynthPendingDepth 3

/-!
## Obtaining analytic bounds near compact centers
-/

section

variable {ι E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι}

namespace ND

lemma unscale_bound {f : E × F → G} {x : E} {y : F} {r v A B : ℝ}
    (hr : 0 < r) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (h : ABound r (fun z : E × F => f (A • z.1, B • z.2)) (A⁻¹ • x, B⁻¹ • y) v) :
    ABound r f (x, y) v := by
  let g := fun z : E × F => (A⁻¹ • z.1, B⁻¹ • z.2)
  have s := ABound.sub_center (x := (x, y)) (r := r)
  have t := ((ABound.const A⁻¹).smul s.fst).prodMk ((ABound.const B⁻¹).smul s.snd)
  have le {a : ℝ} (ha : 1 ≤ a) : ‖a⁻¹‖ * r ≤ r := by
    rw [norm_inv, Real.norm_of_nonneg (zero_le_one.trans ha)]
    exact mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ ha)
  have tg : ABound r (fun z => g z - g (x, y)) (x, y) r := by
    simpa only [Prod.fst_sub, Prod.snd_sub, smul_sub] using! t.mono (max_le (le ha) (le hb))
  simpa only [g, smul_inv_smul₀ (one_pos.trans_le ha).ne', smul_inv_smul₀
    (one_pos.trans_le hb).ne'] using (ABound.comp (f := g) h tg hr)

lemma unscale_left {f : E × F → G} {x : E} {y : F} {v A : ℝ} (ha : 1 ≤ A)
    (h : ABound A⁻¹ (fun z : E × F => f (A • z.1, z.2)) (A⁻¹ • x, y) v) :
    ABound A⁻¹ f (x, y) v := by
  apply unscale_bound (inv_pos.mpr (one_pos.trans_le ha)) ha le_rfl
  simpa only [one_smul, inv_one]

lemma unscale_right {f : E × F → G} {x : E} {y : F} {v B : ℝ} (hb : 1 ≤ B)
    (h : ABound B⁻¹ (fun z : E × F => f (z.1, B • z.2)) (x, B⁻¹ • y) v) :
    ABound B⁻¹ f (x, y) v := by
  apply unscale_bound (inv_pos.mpr (one_pos.trans_le hb)) le_rfl hb
  simpa only [one_smul, inv_one]

lemma mem_unit {x : E} {A : ℝ} (ha : 1 ≤ A) (hx : ‖x‖ ≤ A) :
    A⁻¹ • x ∈ closedBall (0 : E) 1 := by
  have hp := one_pos.trans_le ha
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
    Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_one]
  exact hx

end ND
end

namespace ND

/-!
## Extracting single-scale hypotheses
-/

/-- A family of digital problems. -/
structure Batch (ι : Type) (D : Dim) where
  l : Filter ι
  S : Setup D
  k : Knobs
  j : ℝ
  μ : ℕ
  K : D.Env
  C : ℝ
  ch : ℕ → Setting D → D.Charts
  count : ℕ
  n : ι → ℕ
  s : ι → Setting D
  c : ι → Rev.Circuit
  w : ι → List (VGate D.d)
  cut : ι → ℕ → ℕ
  unit : ι → D.NB → ℝ
  m : ι → Model D.d D.NB
  T : ι → Train D
  wt : ι → D.Weights

namespace Batch

variable {ι : Type} {D : Dim} (F : Batch ι D)

abbrev d (i : ι) : Desk D where
  setup := F.S
  k := F.k
  n := F.n i
  j := F.j
  s := F.s i
  K := F.K
  C := F.C
  ch := F.ch (F.n i) (F.s i)
  c := F.c i
  count := F.count
  w := F.w i
  cut := F.cut i
  unit := F.unit i
  m := F.m i
  T := F.T i
  wt := F.wt i

abbrev nb (i) := (F.d i).nb
abbrev H (i) := (F.d i).H
abbrev L (i) := (F.d i).L

structure Valid : Prop where
  geometry : Geometry
  A : F.k.A ≤ 0.0001
  η : F.k.η ≤ 0.0001
  j : 0 < F.j
  K : D.Bounded F.S.idx F.K
  C : 1 ≤ F.C
  charts : ChartsSpec F.S F.k F.j F.μ F.ch
  tends : Tendsto F.n F.l atTop
  ready : ∀ᶠ i in F.l, (F.s i).Ready F.S F.k F.μ (F.n i)
  nominal : Nominal F.l F.nb F.unit F.m F.H F.count
  slope : ∀ a < F.count, ObsSlope F.l F.nb (fun i => (F.d i).coupling)
    (fun i => (F.m i).obs a)
  train : Train.Good F.l F.k F.n F.nb F.unit F.m (fun i => (F.d i).ch) F.w F.T
  cuts : ∀ᶠ i in F.l,
    Cuts D.NB (F.d i).B (bounds F.k (F.n i)) (F.c i) (F.w i) (F.cut i)

def seeds (i : ι) : Set D.NB :=
  {p | ∃ e b, b ∈ (F.d i).wide e ∧ (F.d i).P e b = p}

namespace Valid
variable {F} (h : F.Valid)
include h

lemma setting : ∀ᶠ i in F.l, (F.s i).Good F.S F.k (F.n i) :=
  h.ready.mono fun _ hi => hi.toGood

lemma nb_valid : NBScale.Valid F.nb F.l :=
  Setup.nb_valid h.j h.tends h.setting

lemma tends_L : Tendsto F.L F.l atTop :=
  scaleL.tendsto.comp h.tends

lemma tends_pow {a : ℝ} (ha : 0 < a) : Tendsto (fun i => (F.d i).R a) F.l atTop :=
  (scaleL.tendsto_rpow ha).comp h.tends

lemma tends_H : Tendsto F.H F.l atTop :=
  h.tends_pow (a := F.k.sch) (F.k.lo_pos _)

/-! ### Admissible ranges -/

lemma smallA : F.k.A < 0.1 := lt_of_le_of_lt h.A (by norm_num)

lemma narrow :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      ∃ b₀ ∈ (F.d i).region e, dist b b₀ ≤ scaleL (F.n i) ^ (-1 : ℝ) := by
  filter_upwards [h.tends.eventually (scaleL.eventually_mul_le
    (show (-2 : ℝ) < -1 by norm_num) 10)] with i hi' e b hb
  obtain ⟨b₀, hb₀, hd⟩ := Metric.mem_thickening_iff.mp hb
  refine ⟨_, hb₀, ?_⟩
  apply hd.le.trans
  rw [Real.rpow_neg (scaleL.pos _).le, Real.rpow_two, ← inv_pow] at hi'
  exact hi'

lemma wide_near :
    ∃ K, D.Bounded F.S.idx K ∧ ∀ᶠ i in F.l, ∀ {e b}, b ∈ (F.d i).wide e →
      F.S.Near F.j K (F.n i) (F.k.chartWidth (F.n i)) (F.wt i) e b := by
  obtain ⟨δ, hδ, g⟩ := h.K.cthickening
  have hp : 0 < F.k.A := F.k.lo_pos _
  have H := Setup.near_buffer h.K hδ Set.Subset.rfl
    (show -6.98 * F.k.A < -6.5 * F.k.A by linarith only [hp])
    (show -1 < _ by linarith only [h.A]) (by norm_num)
  refine ⟨_, g, ?_⟩
  filter_upwards [h.tends.eventually H, h.narrow] with i hi n e b hb
  obtain ⟨b₀, hb₀, hd⟩ := n e b hb
  apply hi hb₀.1
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hd

lemma geometry_wide :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e → ∃ o,
      (((F.d i).inp e).cf F.S.idx b).Geometry (2 * F.C) ((F.d i).R (-0.001)) o := by
  have hp : 0 < F.k.η := F.k.lo_pos _
  filter_upwards [h.tends.eventually (h.K.geometry_pow_buffer h.C
    (show -0.001 < -F.k.η by linarith only [h.η])
    (show -1 < -F.k.η by linarith only [h.η]) (by linarith only [hp])),
    h.narrow] with i hi n e b hb
  obtain ⟨b₀, hb₀, hd⟩ := n e b hb
  obtain ⟨o, g⟩ := hb₀.2
  refine ⟨o, hi _ hb₀.1.mem o g ((F.d i).inp e, b) ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact hd

lemma seeds : Approaches F.l D.nbDom F.seeds := by
  obtain ⟨K, hK, H⟩ := h.wide_near
  apply (Setup.approaches_pack (j := F.j) h.smallA h.tends h.setting hK).mono
  filter_upwards [H] with i hi
  rintro p ⟨e, b, hb, rfl⟩
  have hA : 0 < F.k.A := F.k.lo_pos _
  exact (hi hb).pack_mem
    (Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) (by linarith only [hA]))

lemma bases : Approaches F.l D.nbDom (fun i => (F.d i).bases) :=
  h.seeds.perturb (tendsto_inv_atTop_zero.comp h.tends_H)
    (.of_forall fun _ _ ⟨e, b, hb, hd⟩ => ⟨_, ⟨e, b, hb, rfl⟩, hd⟩)

lemma chart :
    ∀ᶠ i in F.l, (F.d i).ch.SpecOn (fun w => w.mass F.S.idx) (F.d i).lam (F.d i).chartRange := by
  obtain ⟨K, hK, H⟩ := h.wide_near
  filter_upwards [H, h.ready, h.tends.eventually
    (h.charts.specOn K hK (2 ^ padSide F.S.sidePow))] with i hi ri gi
  have g := gi _ ri
  have m {w e x} (hx : ((w, e), x) ∈ (F.d i).chartRange) :
      F.S.Near F.j K (F.n i) (F.k.chartWidth (F.n i)) w e x.1 ∧
      ‖x.2‖ ≤ (F.d i).cap := by rw [show w = _ from hx.1]; exact ⟨hi hx.2.1, hx.2.2⟩
  exact ⟨fun a _ _ _ hx => g.chartAt a (m hx),
    fun a _ _ _ _ hx hy => g.inj a (m hx) (m hy),
    fun a ha b _ _ _ hx hy => g.equivariant a ha b (m hx) (m hy)⟩

lemma scales : ∀ᶠ i in F.l, (F.d i).Scales := by
  have hp :=
    (h.tends_pow (show 0 < 0.01 * F.k.sch from mul_pos (by norm_num) (F.k.lo_pos _))).eventually_ge_atTop
  filter_upwards [hp 2, hp (2 ^ CJ.padSide F.S.sidePow), hp ‖pairsForm D.d‖,
    h.tends.eventually (F.k.eventually_valid_board F.S.sidePow),
    h.tends_L.eventually_ge_atTop F.count,
    h.tends_L.eventually (eventually_gt_atTop 1)] with i a b c d e f
  refine ⟨⟨f, a⟩, b, c, d, ?_, Knobs.mesh_le .., e⟩
  have p : 0 ≤ (2 : ℝ) ^ CJ.padSide F.S.sidePow := by positivity
  intro z hz
  exact Grid.norm_le_of_mem_box _ hz p fun i =>
    (div_le_div_of_nonneg_right (CJ.side_le d i) zero_le_two).trans (half_le_self p)

/-!
## Extracting estimates for the normalized-base conversion
-/

lemma base_good : ∀ᶠ i in F.l, ∀ p ∈ (F.d i).bases, (F.nb i).Good p :=
  h.bases.local h.nb_valid.good

lemma unpack :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i,
      ABound (2 * (F.H i)⁻¹) (F.d i).U p ((F.d i).R 0.01) := by
  refine h.seeds.abound (w := 1)
    (fun x hx => h.nb_valid.gest_base.aest h.nb_valid.base_rep hx) ?_ ?_
  · simpa using (tendsto_inv_atTop_zero.comp h.tends_H).const_mul 2
  · intro C
    simpa using ((h.tends_pow (show (0 : ℝ) < 0.01 by norm_num)).eventually_ge_atTop C)

/-- A compact environment containing the widened region also at zero coupling. -/
lemma zero_env :
    ∃ K, D.Bounded F.S.idx K ∧ ∀ᶠ i in F.l,
      ∀ {e b}, b ∈ (F.d i).wide e → (D.phys 0 (F.wt i) e, b) ∈ K := by
  obtain ⟨K, g, t⟩ := h.wide_near
  obtain ⟨δ, hδ, g'⟩ := g.cthickening
  have td : ∀ᶠ i in F.l, dist (D.phys 0 F.S.w 0).1 ((F.d i).inp 0).1 ≤ δ := by
    have s := tendsto_inv_atTop_zero.comp h.tends_L
    have u := s.prodMk_nhds ((s.smul_const (1 : V D.d →L[ℝ] V D.d)).prodMk_nhds s)
    exact (tendsto_const_nhds.dist u).eventually (ge_mem_nhds (by simpa [Dim.phys] using hδ))
  refine ⟨_, g', ?_⟩
  filter_upwards [t, td] with i hi hd e b hb
  refine mem_cthickening_of_dist_le _ _ _ _ (hi hb).mem ?_
  exact max_le (max_le hd ((dist_self _).le.trans hδ.le)) ((dist_self _).le.trans hδ.le)

lemma pack_args :
    Approaches F.l
      {x : D.NBPar × D.Base | (D.phys 0 x.1.2.1 x.1.2.2).Good F.S.idx x.2}
      (fun i => {x | ∃ e, x.1 = (F.d i).par e ∧ x.2 ∈ (F.d i).wide e}) := by
  obtain ⟨K, g, t⟩ := h.zero_env
  let K' := K ∩ {x | x.1.1 = (D.phys 0 F.S.w 0).1}
  have hc : IsCompact K' :=
    g.compact.inter_right (isClosed_eq continuous_fst.fst continuous_const)
  let f : ℝ × D.Inputs × D.Base → D.NBPar × D.Base :=
    fun x => ((x.1, x.2.1.2), x.2.2)
  have hf : Continuous f :=
    (continuous_fst.prodMk continuous_snd.fst.snd).prodMk continuous_snd.snd
  refine (Approaches.compact _ (((isCompact_closedBall (0 : ℝ) 1).prod hc).image hf) ?_).mono ?_
  · rintro _ ⟨⟨r, ⟨ξ, w, e⟩, b⟩, ⟨-, hx, hξ⟩, rfl⟩
    change ξ = _ at hξ
    subst ξ
    exact g.good _ hx
  · filter_upwards [t, ((Knobs.tendsto_qPhys h.smallA).comp h.tends).eventually
      (closedBall_mem_nhds _ zero_lt_one)] with i hi hq
    rintro ⟨p, b⟩ ⟨e, hp, hb⟩
    change p = _ at hp
    subst p
    exact ⟨((F.d i).coupling, D.phys 0 (F.wt i) e, b), ⟨hq, hi hb, rfl⟩, rfl⟩

lemma ell_gain (C : ℝ) :
    ∀ᶠ i in F.l, C * |(F.nb i).ell⁻¹ + (F.nb i).ellμ⁻¹| ≤ (F.d i).R 0.01 := by
  have h₁ := scaleL.eventually_mul_le
    (show F.k.A * 1.001 < 0.01 by linarith only [h.A]) (2 * C)
  have h₂ := scaleL.eventually_mul_le
    (show F.k.A * 1.00101 < 0.01 by linarith only [h.A]) (2 * C)
  filter_upwards [h.tends.eventually h₁, h.tends.eventually h₂] with i a b
  have p := F.S.nb_pos F.j F.k (F.n i) (F.s i)
  rw [abs_of_pos (add_pos (inv_pos.mpr p.ell) (inv_pos.mpr p.ellμ))]
  simp only [Setup.nb, Real.rpow_neg (F.k.X_pos _).le, inv_inv, Knobs.X,
    ← Real.rpow_mul (scaleL.pos _).le, Desk.R, Desk.L]
  linarith only [a, b]

lemma pack :
    ∀ᶠ i in F.l, ∀ {e b}, b ∈ (F.d i).wide e →
      ABound ((F.d i).R (-0.01)) ((F.d i).P e) b ((F.d i).R 0.01) := by
  have h' := h.pack_args.abound
    (fun x hx => h.nb_valid.aest_pack x.1 x.2 (.of_forall fun _ => hx))
    ((scaleL.tendsto_zero (show (-0.01 : ℝ) < 0 by norm_num)).comp h.tends) h.ell_gain
  filter_upwards [h'] with i hi e b hb
  have hr := Real.rpow_pos_of_pos (scaleL.pos (F.n i)) (-0.01)
  exact ABound.comp (f := Prod.mk ((F.d i).par e)) (x := b)
    (hi _ ⟨e, rfl, hb⟩) (by
      simpa [Prod.mk_sub_mk, max_eq_right hr.le] using
        (ABound.zero (F := D.NBPar)).prodMk
          (ABound.sub_center (x := b) (r := (F.d i).R (-0.01)))) hr

lemma ordinary :
    ∀ᶠ i in F.l, ∀ {e b}, b ∈ (F.d i).wide e → (F.d i).Ordinary e b := by
  obtain ⟨K, g, t⟩ := h.wide_near
  obtain ⟨M, hM⟩ := g.compact.exists_bound_of_continuousOn continuous_snd.continuousOn
  filter_upwards [t, (h.tends_pow (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop M,
    h.pack, h.ready, h.tends.eventually (h.charts.act K g)] with i hi hm hp hr ha e b hb
  have hd := hi hb
  refine ⟨g.good _ hd.mem, (hM _ hd.mem).trans hm, ?_, hp hb⟩
  have hv := (ha _ hr _ _ _ hd).1.norm_le (Real.rpow_pos_of_pos (scaleL.pos _) _)
  exact hv.trans (Real.rpow_le_self_of_one_le (scaleL.one_le _) (by linarith only [h.A]))

/-!
## Extracting runtime estimates
-/

lemma laws : ∀ᶠ i in F.l, ∀ p ∈ (F.d i).bases,
    Laws (F.nb i) (F.unit i) (F.m i) (F.H i) F.count p :=
  h.bases.local h.nominal.laws

lemma twin : ∀ᶠ i in F.l, ∀ p ∈ (F.d i).bases, ∀ p' ∈ (F.d i).bases,
    Twin (F.m i) (F.H i) F.count p p' :=
  ((h.bases.prod h.bases).local h.nominal.twin).mono fun _ hi p hp p' hp' =>
    hi (p, p') ⟨hp, hp'⟩

lemma gain (C : ℝ) :
    ∀ᶠ i in F.l, C * |((F.H i) ^ 11)⁻¹| ≤ ((F.H i) ^ 10)⁻¹ := by
  filter_upwards [h.tends_H.eventually_ge_atTop C, h.tends_H.eventually_ge_atTop 1]
    with i hi h₁
  have hp := one_pos.trans_le h₁
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp _)), mul_inv_le_iff₀ (pow_pos hp _),
    pow_succ (F.H i) 10, inv_mul_cancel_left₀ (pow_pos hp 10).ne']
  exact hi

lemma C_est :
    ∀ᶠ i in F.l, ∀ p ∈ (F.d i).bases, ∀ t : ℝ, |t| ≤ F.H i →
      ABound (F.H i)⁻¹ (fun y => (F.m i).C y.1 y.2 - y.2) (t, p) ((F.H i) ^ 10)⁻¹ := by
  have a := (Approaches.compact F.l
    (isCompact_closedBall (0 : ℝ) 1) Set.Subset.rfl).prod h.bases
  have h' := a.abound (fun x hx => h.nominal.C x.2 hx.2 x.1)
    (tendsto_inv_atTop_zero.comp h.tends_H) h.gain
  filter_upwards [h', h.tends_H.eventually_ge_atTop 1] with i hi h₁ p hp t ht
  exact unscale_left h₁ (hi _ ⟨mem_unit h₁ ht, hp⟩)

lemma sensor_est (a) (ha : a < F.count) :
    ∀ᶠ i in F.l, ∀ p ∈ (F.d i).bases, ∀ z : D.Z, ‖z‖ ≤ F.H i →
      ABound (F.H i)⁻¹ ((F.m i).M a true - id) (p, z) ((F.H i) ^ 10)⁻¹ := by
  have hA := h.bases.prod (Approaches.compact F.l
    (isCompact_closedBall (0 : D.Z) 1) Set.Subset.rfl)
  have h' := hA.abound (fun x hx => h.nominal.sensor a ha x.1 hx.1 x.2)
    (tendsto_inv_atTop_zero.comp h.tends_H) h.gain
  filter_upwards [h', h.tends_H.eventually_ge_atTop 1] with i hi h₁ p hp z hz
  exact unscale_right h₁ (hi _ ⟨hp, mem_unit h₁ hz⟩)

lemma size :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i, ‖p‖ ≤ F.H i := by
  obtain ⟨r, hr⟩ := Lands.bounded h.seeds
  filter_upwards [eventually_wide.mp hr, h.tends_H.eventually_ge_atTop r] with i hi hr p hp
  exact (hi p hp).trans hr

lemma obs_est (a) (ha : a < F.count) :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i, ABound (F.H i)⁻¹ ((F.m i).obs a) p 1 := by
  refine h.seeds.abound (h.nominal.obs a ha)
    (tendsto_inv_atTop_zero.comp h.tends_H) (v := fun _ => 1) ?_
  intro C
  filter_upwards [h.tends_H.eventually_ge_atTop C, h.tends_H.eventually_ge_atTop 1]
    with i hi h₁
  rw [abs_of_pos (inv_pos.mpr (one_pos.trans_le h₁)),
    mul_inv_le_iff₀ (one_pos.trans_le h₁), one_mul]
  exact hi

omit h in
lemma mem_bases {i p} (hp : p ∈ F.seeds i) {q} (hq : dist q p ≤ (F.H i)⁻¹) :
    q ∈ (F.d i).bases := by
  obtain ⟨e, b, hb, rfl⟩ := hp
  exact ⟨e, b, hb, hq⟩

lemma regular :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i, (F.m i).Regular (F.H i) F.count p := by
  filter_upwards [h.laws, h.C_est, h.size,
    eventually_all.mpr (fun a : Fin F.count => h.sensor_est a a.isLt),
    eventually_all.mpr (fun a : Fin F.count => h.obs_est a a.isLt)]
    with i hl hc hz hs ho p hp
  exact {
    size := hz _ hp
    C_zero := fun hd => (hl _ (mem_bases hp hd)).C_zero
    C_add := fun hd => (hl _ (mem_bases hp hd)).C_add
    sensor := fun hi hd => (hl _ (mem_bases hp hd)).sensor hi
    sensor_inverse := fun hi hx => (hl _ (mem_bases hp hx.1)).sensor_inverse hi _ hx.2
    C_est := fun hd => hc _ (mem_bases hp hd) _
    sensor_est := fun hi hx => hs ⟨_, hi⟩ _ (mem_bases hp hx.1) _ hx.2
    obs_est := fun hi => ho ⟨_, hi⟩ _ hp
  }

lemma slope_seed :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i, ∀ a < F.count, (F.nb i).ell ≤
      |fderiv ℝ ((F.m i).obs a) p (spinDirection D)| := by
  filter_upwards [eventually_all.mpr (fun a : Fin F.count =>
    h.seeds.local (h.slope a a.isLt))] with i hi p hp a ha
  apply hi ⟨a, ha⟩ p hp
  obtain ⟨_, _, _, rfl⟩ := hp
  rfl

/-! ### Realization hypotheses -/

lemma stageApproach :
    Approaches (stages F.l F.w) (centers D)
      (fun z => (F.d z.1).bases ×ˢ closedBall 0 1) :=
  (h.bases.reindex tendsto_widen_fst).prod
    (Approaches.compact _ (isCompact_closedBall _ _) (Set.subset_univ _))

lemma accurate :
    ∀ᶠ i in F.l, ∀ p ∈ F.seeds i,
      (F.m i).Accurate (F.H i) ((F.d i).R (-F.k.gate)) p (F.w i) (F.T i).act := by
  have h' := h.stageApproach.abound h.train.accurate
    (tendsto_inv_atTop_zero.comp (h.tends_H.comp tendsto_widen_fst))
    (v := fun z => (F.d z.1).R (-F.k.gate)) (by
      intro C
      filter_upwards [(h.tends.comp tendsto_widen_fst).eventually
        (scaleL.eventually_mul_le (show -F.k.gate - 1 < -F.k.gate from sub_one_lt _) C)]
        with z hz
      rw [abs_of_pos (Real.rpow_pos_of_pos (scaleL.pos _) _)]
      exact hz)
  filter_upwards [eventually_widen.mp h', h.tends_H.eventually_ge_atTop 1]
    with i hi h₁ p hp j hj x hx
  exact unscale_right h₁ (hi ⟨j, hj⟩ _ ⟨mem_bases hp hx.1, mem_unit h₁ hx.2⟩)

lemma trip :
    ∀ᶠ i in F.l, ∀ {a}, a < (F.w i).length →
      ∀ x y : D.NPhase,
        x.1 ∈ (F.d i).bases → y.1 ∈ (F.d i).bases →
        ‖x.2‖ ≤ F.H i → ‖y.2‖ ≤ F.H i →
        Mech.Trip ((F.nb i).bench (F.d i).coupling)
          true (F.T i).cost
          ((F.T i).port a) ((F.T i).port (a + 1))
          (x, y) ((F.T i).act a x, (F.T i).act a y) := by
  have h' := (h.stageApproach.prod h.stageApproach).local h.train.physical
  filter_upwards [eventually_widen.mp h', h.tends_H.eventually_ge_atTop 1]
    with i hi h₁ a ha x y hx hy hx' hy'
  have aux := hi ⟨a, ha⟩ ((x.1, (F.H i)⁻¹ • x.2), (y.1, (F.H i)⁻¹ • y.2))
    ⟨⟨hx, mem_unit h₁ hx'⟩, ⟨hy, mem_unit h₁ hy'⟩⟩
  dsimp only [scaled] at aux
  rw [show _ = x.2 from smul_inv_smul₀ (one_pos.trans_le h₁).ne' x.2,
    show _ = y.2 from smul_inv_smul₀ (one_pos.trans_le h₁).ne' y.2] at aux
  exact aux

end Valid
end Batch

/-!
## Rank and size estimates for angular momentum (§CJ)

Produce the hypotheses `Desk.Angular` in the asymptotic setup.
For rank we use opposite momentum kicks at the visiting triple and one other
site; two choices of this site suffice in space, one in the plane.
-/

variable {D : Dim}

section
open ContinuousLinearMap
open scoped RealInnerProductSpace

/-! ### Quantitative right inverse -/

lemma wedge_decomp (x y t : V 3) :
    let z := wedge x y
    wedge x (⟪z, t⟫ • y - ⟪y, t⟫ • z) + wedge y (⟪x, t⟫ • z) = ‖z‖ ^ 2 • t := by
  intro z
  have h := wedge_wedge' z z t
  rw [real_inner_self_eq_norm_sq] at h
  have e : wedge z t = _ := wedge_wedge x y t
  rw [e, map_sub, map_smul, map_smul, wedge_swap z y, wedge_swap z x] at h
  rw [map_sub, map_smul, map_smul, map_smul]
  change ⟪z, t⟫ • z - _ + _ = _
  rw [sub_eq_iff_eq_add.mp h.symm, smul_neg, smul_neg]
  abel

/-- Right inverse from impulse directions, given pair-area rank in space. -/
lemma wedge_inverse {d : ℕ} (hd : d = 2 ∨ d = 3)
    {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E →L[ℝ] Biv d) (p : ι → V d) (K : ι → V d →L[ℝ] E)
    (h : ∀ i v, F (K i v) = wedge (p i) v)
    {r : ℝ} (hr : 1 ≤ r) (hp : ∀ i, ‖p i‖ ≤ r) (hk : ∀ i, ‖K i‖ ≤ r)
    (plane : d = 2 → ∃ i, r⁻¹ ≤ ‖p i‖)
    (space : d = 3 → ∃ i j, r⁻¹ ≤ ‖wedge (p i) (p j)‖) :
    ∃ A : Biv d →L[ℝ] E, ‖A‖ ≤ 3 * r ^ 3 ∧ ∀ t, F (A t) = t := by
  have hr' : 0 < r := one_pos.trans_le hr
  suffices ∃ z, r⁻¹ ≤ z ∧ ∃ B : Biv d →L[ℝ] E, ‖B‖ ≤ (3 * r ^ 2) * z ∧
      ∀ t, F (B t) = z ^ 2 • t by
    obtain ⟨z, hz, B, b, e⟩ := this
    have hz' := (inv_pos.mpr hr').trans_le hz
    refine ⟨(z ^ 2)⁻¹ • B, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      apply b.trans
      est [hz, hr]
    · intro t
      rw [smul_apply, map_smul, e, inv_smul_smul₀ (by positivity)]
  rcases hd with rfl | rfl
  · obtain ⟨i, hi⟩ := plane rfl
    let m : Biv 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    refine ⟨_, hi, K i ∘L m.smulRight (perp (p i)), ?_, ?_⟩
    · have hm : ‖m‖ ≤ 1 := m.opNorm_le_bound zero_le_one fun t => by
        rw [one_mul, norm_biv_two t]; exact le_rfl
      apply (opNorm_comp_le ..).trans
      rw [norm_smulRight_apply, norm_perp, ← mul_assoc]
      est [hk i, hr, hm]
    · intro t
      rw [comp_apply, h, smulRight_apply, map_smul]
      ext a
      obtain rfl : a = 0 := @Subsingleton.elim (Fin 1) _ a _
      change t 0 * (wedge (p i) (perp (p i))) 0 = _ * t 0
      rw [← inner_perp_left, real_inner_self_eq_norm_sq, norm_perp, mul_comm]
  · obtain ⟨i, j, hij⟩ := space rfl
    let z := wedge (p i) (p j)
    let a := (innerSL ℝ z).smulRight (p j)
    let b := (innerSL ℝ (p j)).smulRight z
    let c := (innerSL ℝ (p i)).smulRight z
    refine ⟨_, hij, K i ∘L (a - b) + K j ∘L c, ?_, ?_⟩
    · apply (norm_add_le ..).trans
      apply (add_le_add (opNorm_comp_le ..) (opNorm_comp_le ..)).trans
      apply (add_le_add (mul_le_mul (hk i) (norm_sub_le a b) (norm_nonneg _) hr'.le)
        (mul_le_mul_of_nonneg_right (hk j) (norm_nonneg _))).trans
      simp only [a, b, c, norm_smulRight_apply, innerSL_apply_norm]
      unfold z
      est [hr, hp i, hp j]
    · intro t
      rw [add_apply, map_add, comp_apply, comp_apply, h, h]
      exact wedge_decomp _ _ _

def impulse (i : Option D.Ext) : V D.d →L[ℝ] D.Stick :=
  Y.rows (fun _ => 0) (fun j => if some j = i then 1 else 0)

lemma impulse_d (x : D.Stick) (i : Option D.Ext) (v : V D.d) :
    fderiv ℝ Y.angular x (impulse i v) = wedge (Y.gap i x) v := by
  simp only [Y.fderiv_angular, Y.form_apply, impulse, Y.mom_rows, Y.gap_rows,
    zero_apply, map_zero, Finset.sum_const_zero, add_zero]
  cases i with
  | none => simp
  | some i => simp [apply_ite, ite_apply]

/-- Momentum variation: opposite impulses at the visiting triple and site i. -/
def vary (I : D.Idx) (i : D.Ext) : V D.d →L[ℝ] D.Base :=
  (impulse (Y.other I.visit i) - impulse I.visit).prod 0

lemma vary_d {lam : ℝ} (hl : 0 < lam) (I : D.Idx) (b : D.Base) (i) (v) :
    (lam • fderiv ℝ (D.J lam) b) (vary I i v) = wedge (Y.relPos I.visit b.1 i) v := by
  simp [vary, Dim.fderiv_J_apply, impulse_d, hl.ne', Y.relPos_apply]

end

namespace Batch.Valid
variable {ι : Type} {F : Batch ι D} (h : F.Valid)
include h

lemma wide_good :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      ((F.d i).inp e).Good F.S.idx b := by
  obtain ⟨K, g, H⟩ := h.wide_near
  filter_upwards [H] with i hi e b hb using g.good _ (hi hb).mem

lemma upper (f : D.Inputs × D.Base → ℝ)
    (hf : ∀ x, x.1.Good F.S.idx x.2 → ContinuousAt f x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      f ((F.d i).inp e, b) ≤ (F.d i).R a := by
  obtain ⟨K, g, H⟩ := h.wide_near
  obtain ⟨M, hm⟩ := g.compact.exists_bound_of_continuousOn
    (fun x hx => (hf x (g.good _ hx)).continuousWithinAt)
  filter_upwards [H, (h.tends_pow ha).eventually_ge_atTop M] with i hi mi e b hb
  exact (le_abs_self _).trans ((hm _ (hi hb).mem).trans mi)

lemma lower (f : D.Inputs × D.Base → ℝ)
    (hf : ∀ x, x.1.Good F.S.idx x.2 → ContinuousAt f x)
    (hp : ∀ x, x.1.Good F.S.idx x.2 → 0 < f x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      (F.d i).R (-a) ≤ f ((F.d i).inp e, b) := by
  filter_upwards [h.wide_good,
    h.upper (fun x => (f x)⁻¹) (fun x g => (hf x g).inv₀ (hp x g).ne') ha]
    with i gi hi e b hb
  rw [Desk.R, Real.rpow_neg (scaleL.pos _).le]
  exact (inv_le_comm₀ (Real.rpow_pos_of_pos (scaleL.pos _) _) (hp _ (gi _ _ hb))).mpr (hi _ _ hb)

lemma j_lower :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      (F.d i).R (-0.01) ≤ (F.d i).spin e b :=
  h.lower (fun x => x.1.j F.S.idx x.2) (fun _ g => g.ncAt_j.1.continuousAt)
    (fun _ g => g.j_pos) (by norm_num)

lemma radial_bound :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      ‖fderiv ℝ (F.d i).J b ((F.d i).radial b)‖ ≤ (F.d i).R 0.01 := by
  simp only [Desk.radial, Desk.J, Dim.fderiv_J_apply, map_zero, smul_zero, zero_add]
  apply h.upper (fun x => ‖fderiv ℝ Spinor.J x.2.2 x.2.2‖) _ (by norm_num)
  intro x _
  exact (((Spinor.analyticAt_J D.hd _).fderiv.continuousAt.comp continuousAt_snd.snd).clm_apply
    continuousAt_snd.snd).norm

lemma momentum_bound :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      ABound ((F.d i).R (-0.01)) (F.d i).J b ((F.d i).R 2) := by
  obtain ⟨K, g, H⟩ := h.wide_near
  obtain ⟨u, hu, M, _, m⟩ := exists_aBound_compact
    (f := fun b : D.Base => Y.angular b.1)
    (fun _ _ => (Y.contDiff_angular.contDiffAt.analyticAt).comp analyticAt_fst)
    (g.compact.image continuous_snd)
  obtain ⟨v, hv, N, hN, n⟩ := exists_aBound_compact
    (f := fun b : D.Base => b.2.J)
    (fun _ _ => (Spinor.analyticAt_J D.hd _).comp analyticAt_snd) (g.compact.image continuous_snd)
  have t := (scaleL.tendsto_zero (show (-0.01 : ℝ) < 0 by norm_num)).comp h.tends
  filter_upwards [H, t.eventually (ge_mem_nhds hu), t.eventually (ge_mem_nhds hv),
    h.tends_L.eventually_ge_atTop (M + N)] with i hi ui vi ti e b hb
  have hb' : b ∈ Prod.snd '' K := ⟨_, (hi hb).mem, rfl⟩
  apply (((ABound.const (F.d i).lam⁻¹).smul ((m _ hb').shrink ui)).add
    ((n _ hb').shrink vi)).mono
  have l : 1 ≤ (F.d i).L := scaleL.one_le _
  rw [Desk.R, Real.rpow_two, Desk.lam, inv_inv, Real.norm_of_nonneg (scaleL.pos _).le]
  calc
    _ ≤ (F.d i).L * (M + N) := by rw [mul_add]; gcongr; exact le_mul_of_one_le_left hN.le l
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left ti (scaleL.pos _).le

lemma space_rank :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e → D.d = 3 →
      let p := Y.relPos F.S.idx.visit b.1
      ∃ a c, ((F.d i).R 0.01)⁻¹ ≤ ‖wedge (p a) (p c)‖ := by
  filter_upwards [h.wide_good, h.geometry_wide,
    h.lower (fun x => x.1.len F.S.idx x.2.1)
      (fun x g => ContinuousAt.comp (f := fun x : D.Inputs × D.Base => (x.1, x.2.1))
        (x := x) g.ncAt_len.1.continuousAt
        (continuousAt_fst.prodMk continuousAt_snd.fst)) (fun _ g => g.len_pos)
      (by norm_num : (0 : ℝ) < 0.001)]
    with i gi geom low e b hb hd
  have g := gi e b hb
  obtain ⟨o, hx⟩ := geom e b hb
  obtain ⟨a, c, w⟩ := hx.rank hd
  refine ⟨a, c, ?_⟩
  rw [g.relPos_eq, g.relPos_eq, map_smul, map_smul, smul_apply, norm_smul, norm_smul,
    ← wedgeMap_wedge, (Spinor.isRot_frame D.hd g.spin).isOrth.norm_wedgeMap,
    Real.norm_of_nonneg g.len_pos.le]
  have l := low e b hb
  have r := Real.rpow_nonneg (scaleL.pos (F.n i)).le (-0.001)
  apply le_trans _ (mul_le_mul l (mul_le_mul l w r g.len_pos.le)
    (mul_nonneg r r) g.len_pos.le)
  unfold Desk.R
  rw [← Real.rpow_neg (scaleL.pos _).le, ← Real.rpow_add (scaleL.pos _),
    ← Real.rpow_add (scaleL.pos _)]
  exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) (by norm_num)

lemma right :
    ∀ᶠ i in F.l, ∀ e b, b ∈ (F.d i).wide e →
      ∃ A : Biv D.d →L[ℝ] D.Base, ‖A‖ ≤ (F.d i).R (-0.9) ∧
        ∀ t, fderiv ℝ (F.d i).J b (A t) = t := by
  have ha : (0 : ℝ) < 0.01 := by norm_num
  let f (c : D.Ext) (x : D.Inputs × D.Base) := ‖Y.relPos F.S.idx.visit x.2.1 c‖
  have fc (c) (x) (_ : x.1.Good F.S.idx x.2) : ContinuousAt (f c) x :=
    ((continuous_apply c).comp
      ((Y.relPos _).continuous.comp continuous_snd.fst)).norm.continuousAt
  filter_upwards [h.space_rank, h.lower _ (fc 0) (fun _ g =>
      norm_pos_iff.mpr (((Y.mem_dom_iff_relPos _).mp g.dom).2 0)) ha,
    Filter.eventually_all.mpr (fun c => h.upper _ (fc c) ha),
    Filter.eventually_all.mpr
      (fun c => (h.tends_pow ha).eventually_ge_atTop ‖vary F.S.idx c‖),
    h.tends.eventually (scaleL.eventually_mul_le
      (show (-1 : ℝ) + 0.01 * 3 < -0.9 by norm_num) 3)]
    with i space low high kicks pay e b hb
  have hl : 0 < (F.d i).lam := inv_pos.mpr (scaleL.pos _)
  have lo := low e b hb
  rw [Desk.R, Real.rpow_neg (scaleL.pos _).le] at lo
  obtain ⟨A, hA, hR⟩ := wedge_inverse D.hd _ _ _ (vary_d hl F.S.idx b)
    (Real.one_le_rpow (scaleL.one_le _) ha.le) (fun c => high c e b hb) kicks
    (fun _ => ⟨0, lo⟩) (space e b hb)
  refine ⟨(F.d i).lam • A, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hl.le]
    apply (mul_le_mul_of_nonneg_left hA hl.le).trans
    rw [mul_left_comm]
    rw [Real.rpow_add (scaleL.pos _), Real.rpow_neg_one, Real.rpow_mul (scaleL.pos _).le,
      Real.rpow_ofNat] at pay
    exact pay
  · intro t
    rw [smul_apply, map_smul]
    exact hR t

lemma angular : ∀ᶠ i in F.l, ∀ {e b}, b ∈ (F.d i).wide e → (F.d i).Angular e b := by
  filter_upwards [h.j_lower, h.momentum_bound, h.radial_bound, h.right]
    with i j m r s e b hb using ⟨j e b hb, m e b hb, r e b hb, s e b hb⟩

/-! ## Collecting hypotheses and conclusion -/

lemma good :
    ∀ᶠ i in F.l, (F.d i).Good := by
  filter_upwards [h.scales, h.cuts, h.chart, h.ordinary, h.angular,
    h.base_good, h.laws,
    h.twin, h.regular, h.slope_seed, h.unpack, h.accurate, h.trip, h.train.route]
    with i s impl ch ord ang bg law twin reg slope unpack acc trip route
  refine ⟨s, h.geometry, impl, ch, ord, ang, ?_, fun hp => ⟨bg _ hp, law _ hp⟩,
    fun hp hq => twin _ hp _ hq, route, trip⟩
  intro e b hb
  have hp : (F.d i).P e b ∈ F.seeds i := ⟨e, b, hb, rfl⟩
  exact ⟨reg _ hp, acc _ hp, unpack _ hp, slope _ hp⟩

end Batch.Valid

/-- Digital realization on the chart region, given chart, model and schedule
specifications. -/
public theorem digitalTheorem (geometry : Geometry) : DigitalTheorem := by
  intro D
  filter_upwards [Knobs.eventually_strong, Desk.eventually_lossOK D] with k hk hv
  intro S j μ virtual ch bus hj hch ι l n s hn hr U m count w z σ hm hs ride impl hb
  obtain ⟨T, hT⟩ := ride
  let pack K C wt : Batch ι D := ⟨l, S, k, j, μ, K, C, ch, count, n, s,
    fun i => virtual (n i) (s i), w, z, U, m, T, wt⟩
  refine ⟨fun wt K C i => ((pack K C (fun _ => wt)).d i).proc, fun i => (T i).mark ∘ z i, ?_⟩
  intro K hK C hC
  apply NC.Late.eventually_all_of_choice (X := fun _ => D.Weights)
  intro wt
  let F := pack K C wt
  have hA : k.A ≤ 0.0001 := by cost
  have hη : k.η ≤ 0.0001 := by cost
  have h : F.Valid := ⟨geometry, hA, hη, hj, hK, hC, hch, hn, hr, hm, hs, hT, impl⟩
  filter_upwards [hb, h.good] with i b hi
  rw [Setup.goal, b]
  have : (F.d i).k.Strong := hk
  exact hi.executes (hv (F.d i) rfl hi)

end ND
end OAI.MathematicalPhysics.NewtonianGravity.Three
