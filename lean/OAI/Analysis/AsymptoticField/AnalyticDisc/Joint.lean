module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic
public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Chain

/-!
# Joint regularity for disc families

In addition to basic near-internality lemmas on bounded discs:
if the dependence on one variable is analytic on the unit disc
and the dependence on the remaining variables is regular on an
`OpenRep` region, the joint dependence is regular.

No uniform bounds are required: we use the compact-envelope exhaustion
of an `OpenRep` and apply disc uniform boundedness on each such piece.
On a piece scaled to have uniform bounds over the unit disc, we work
with an invariant class of families in which every derivative in horizontal
directions is uniformly bounded analytic in the disc variable.

Also gives sharp mixed jet estimates (`Disc.joint_cjet`).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace AnalyticDisc
open Filter Set
open scoped Topology FastNormed FastCol

attribute [local instance low] ModelVectorSpace.complete ModelVectorSpace.ultraDist

abbrev Radius := {q : ℚ // (q : ℝ) ∈ Ioo 0 1}

lemma smaller [Scale] {z : 𝓡} (hz : ‖z‖ < 1) :
    ∃ q : Radius, z ∈ Metric.ball 0 (q.val : ℝ) := by
  obtain ⟨q, h, hq⟩ := exists_rat_btwn hz
  exact ⟨⟨q, (norm_nonneg _).trans_lt h, hq⟩, mem_ball_zero_iff.mpr h⟩

/-!
## Joint near-internality via Taylor coefficients

The coefficients of any uniformly bounded family of analytic discs
are nearly internal if values at each fixed argument are.
-/

public section

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {S : Set X}
  {f : 𝓡 → X → Y} {A : ℝ}

namespace BDisc

lemma ni_dslope (hf : ∀ x ∈ S, BDisc (fun u => f u x) A)
    (hni : ∀ u, ‖u‖ < 1 → NearlyInternalOn (f u) S) (u) (hu : ‖u‖ < 1) :
    NearlyInternalOn (fun x => dslope (fun t => f t x) 0 u) S := by
  rcases eq_or_ne u 0 with rfl | ne
  · simp only [dslope_same]
    exact ni_deriv_zero hf hni
  · refine ((NearlyInternalOn.const u⁻¹).smul ((hni u hu).sub (hni 0 (by simp)))).congr fun x _ => ?_
    exact (eq_inv_smul_iff₀ ne).mpr (smul_dslope_zero _ _)

/-- Slice-wise near-internality passes to all Taylor coefficients. -/
lemma ni_dcoeff (hf : ∀ x ∈ S, BDisc (fun u => f u x) A)
    (hni : ∀ u, ‖u‖ < 1 → NearlyInternalOn (f u) S) (n : ℕ) :
    NearlyInternalOn (fun x => dcoeff (fun u => f u x) n) S := by
  induction n generalizing f with
  | zero => exact hni 0 (by simp)
  | succ n ih =>
    simp only [dcoeff_succ]
    exact ih (f := fun u x => dslope (fun t => f t x) 0 u)
      (fun x hx => (hf x hx).dslope_zero) (ni_dslope hf hni)

/-- A uniformly bounded disc family which is nearly internal at each
fixed parameter is jointly nearly internal, on the full open disc. -/
theorem ni_joint (hf : ∀ x ∈ S, BDisc (fun z => f z x) A)
    (hni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) S) :
    NearlyInternalOn (fun p : 𝓡 × X => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S) := by
  -- Represent the disc by its Taylor series on each smaller disc.
  refine niOn_of_pull_cover NearlyInternalOn.id.fst (fun q : Radius => OpenRep.ball 0 (q.val : ℝ))
    (fun _ hp => smaller hp.1) (fun q => ?_)
  refine niOn_of_tendstoUniformlyOn
    (F := fun n p => ∑ i ∈ Finset.range n, p.1 ^ i • dcoeff (fun z => f z p.2) i) ?_ ?_
  · exact fun n => NearlyInternalOn.sum fun i _ => (NearlyInternalOn.id.fst.pow i).smul
      ((ni_dcoeff hf hni i).comp NearlyInternalOn.id.snd (fun _ hp => hp.1.2))
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one q.property.1.le q.property.2).mul_const A
    rw [zero_mul] at ht
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p hp
    rw [dist_eq_norm]
    exact ((hf _ hp.1.2).remainder_le n hp.1.1).trans_lt
      ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hp.2).le _)
        (hf _ hp.1.2).nonneg).trans_lt hn)

end BDisc

end

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-! ## Joint regularity -/

section Regular
variable [FiniteDimensional 𝓡 X]
  {S : Set X} {f : 𝓡 → X → Y}

namespace DiscJointAux

/-- Invariant class: stable under iterated joint differentiation in any directions.
Here the sharp bound on horizontal derivatives can depend on the word. -/
structure Family (f : 𝓡 → X → Y) (S : Set X) : Prop where
  reg z : ‖z‖ < 1 → RegularOn (f z) S
  discs vs : ∃ A, ∀ x ∈ S, BDisc (fun z => cds univ vs (f z) x) A

namespace Family

def vertical (f : 𝓡 → X → Y) (z : 𝓡) (x : X) := deriv (fun w => f w x) z

/-- The vertical (disc) derivative is regular in horizontal variables,
commuting with horizontal derivatives. -/
lemma vertical_reg (hf : Family f S) (hs : IsOpen S) {z : 𝓡} (hz : ‖z‖ < 1) :
    RegularOn (vertical f z) S ∧ ∀ vs, ∀ x ∈ S,
      cds univ vs (vertical f z) x = deriv (fun w => cds univ vs (f w) x) z := by
  -- Take difference quotients. After any string of horizontal derivatives
  -- they still converge uniformly (to the corresponding vertical derivative).
  have pick : ∀ᶠ w : 𝓡 in 𝓝[≠] z, ‖w‖ < 1 ∧ w ≠ z :=
    Eventually.and (nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hz))
      eventually_mem_nhdsWithin
  obtain ⟨w, lim, hw⟩ := exists_seq_forall_of_frequently pick.frequently
  let g (n : ℕ) (x : X) := (w n - z)⁻¹ • (f (w n) x - f z x)
  have hg n : RegularOn (g n) S :=
    (RegularOn.const _).smul ((hf.reg _ (hw n).1).sub (hf.reg _ hz))
  have ht vs : TendstoUniformlyOn (fun n => cds univ vs (g n))
      (fun x => deriv (fun w => cds univ vs (f w) x) z) atTop S := by
    obtain ⟨A, hA⟩ := hf.discs vs
    have lim' : Tendsto (fun n => ‖w n - z‖ * A) atTop (𝓝 0) := by
      simpa using ((lim.mono_right nhdsWithin_le_nhds).sub_const z).norm.mul_const A
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [lim'.eventually (gt_mem_nhds he)] with n h x hx
    have hw' := (hf.reg _ (hw n).1).regAt (hs.mem_nhds hx)
    have hz' := (hf.reg _ hz).regAt (hs.mem_nhds hx)
    have d := ((hA x hx).dslope_disc hz).norm_sub_le (hw n).1 hz
    rw [dslope_same, dslope_of_ne _ (hw n).2, slope_def_module] at d
    unfold g
    rw [dist_comm, dist_eq_norm, (hw'.sub hz').cdr.cds_const_smul, hw'.cdr.cds_sub hz'.cdr]
    exact d.trans_lt h
  obtain ⟨hr, hh⟩ := regularOn_of_uniformCauchy_open (f := vertical f z) hs hg
    (fun vs => (ht vs).uniformCauchySeqOn) (fun _ hx => (ht []).tendsto_at hx)
  exact ⟨hr, fun vs x hx =>
    tendsto_nhds_unique ((hh vs).tendsto_at hx) ((ht vs).tendsto_at hx)⟩

def derivative (f : 𝓡 → X → Y) (p : 𝓡 × X) : 𝓡 × X →L[𝓡] Y :=
  (ContinuousLinearMap.toSpanSingleton 𝓡 (vertical f p.1 p.2)).coprod
    (fderivWithin 𝓡 (f p.1) univ p.2)

lemma step (hf : Family f S) (hs : IsOpen S) (v : 𝓡 × X) :
    Family (fun z x => derivative f (z, x) v) S := by
  change Family (fun z x => v.1 • vertical f z x + cds univ [v.2] (f z) x) S
  constructor
  · intro z hz
    exact ((RegularOn.const _).smul (hf.vertical_reg hs hz).1).add ((hf.reg z hz).cds_univ hs _)
  · intro vs
    obtain ⟨A, hA⟩ := hf.discs vs
    obtain ⟨B, hB⟩ := hf.discs (vs ++ [v.2])
    exact ⟨_, fun x hx =>
      (((hA x hx).deriv_disc.const_smul v.1).add (hB x hx)).congr fun z hz => by
        obtain ⟨h, eqn⟩ := hf.vertical_reg hs hz
        have h₁ := h.regAt (hs.mem_nhds hx)
        have h₂ := ((hf.reg z hz).cds_univ hs [v.2]).regAt (hs.mem_nhds hx)
        rw [((RegularAt.const _).smul h₁).cdr.cds_add h₂.cdr,
          h₁.cdr.cds_const_smul, eqn vs x hx, cds_append]⟩

lemma diff (hf : Family f S) (hs : IsOpen S) {z : 𝓡} (hz : ‖z‖ < 1) {x} (hx : x ∈ S) :
    HasFDerivAt (fun p => f p.1 p.2) (derivative f (z, x)) (z, x) := by
  obtain ⟨A, hA⟩ := hf.discs []
  have hhor := ((hf.reg z hz).regAt (hs.mem_nhds hx)).diff.hasFDerivAt
  have hv := ((hf.vertical_reg hs hz).1.regAt (hs.mem_nhds hx)).diff.hasFDerivAt
  -- Vertical first-order expansion about z has a quadratic remainder.
  let e (p : 𝓡 × X) := f p.1 p.2 - f z p.2 - (p.1 - z) • vertical f z p.2
  have eO : e =O[𝓝 (z, x)] (fun p => ‖p - (z, x)‖ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨A, ?_⟩
    filter_upwards [((isOpen_lt continuous_norm continuous_const).prod hs).mem_nhds
      (x := (z, x)) ⟨hz, hx⟩] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact ((hA _ hp.2).norm_sub_sub_deriv_le hp.1 hz).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) 2) (hA _ hp.2).nonneg)
  have he : HasFDerivAt e (0 : 𝓡 × X →L[𝓡] Y) (z, x) := eO.hasFDerivAt (by decide)
  have d := (he.fun_add ((hasFDerivAt_fst.sub_const z).fun_smul
    (hv.comp (z, x) hasFDerivAt_snd))).fun_add (hhor.comp (z, x) hasFDerivAt_snd)
  unfold derivative
  rw [fderivWithin_univ]
  simpa only [e, Function.comp_apply, sub_add_cancel, sub_self, zero_smul, zero_add] using! d

lemma regular (hf : Family f S) (hs : IsOpen S) :
    RegularOn (fun p => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S) := by
  let U : Set (𝓡 × X) := {z | ‖z‖ < 1} ×ˢ S
  have hu : IsOpen U := (isOpen_lt continuous_norm continuous_const).prod hs
  -- Each word of joint derivatives comes again from the invariant class.
  have iter vs : ∃ g, Family g S ∧
      EqOn (cds U vs (fun p => f p.1 p.2)) (fun p => g p.1 p.2) U := by
    induction vs with
    | nil => exact ⟨f, hf, fun _ _ => rfl⟩
    | cons v vs ih =>
      obtain ⟨g, hg, hq⟩ := ih
      refine ⟨_, hg.step hs v, fun p hp => ?_⟩
      rw [cds, dirDerivWithin, fderivWithin_of_isOpen hu hp,
        ((hg.diff hs hp.1 hp.2).congr_of_eventuallyEq
        (hq.eventuallyEq_of_mem (hu.mem_nhds hp))).fderiv]
  refine (regularOn_iff_cds hu.uniqueDiffOn).mpr fun vs => ?_
  obtain ⟨g, hg, hq⟩ := iter vs
  obtain ⟨A, hA⟩ := hg.discs []
  change ∀ x ∈ S, BDisc (fun z => g z x) A at hA
  exact ⟨(BDisc.ni_joint hA fun z hz => (hg.reg z hz).ni).congr hq, DifferentiableOn.congr
    (fun p hp => (hg.diff hs hp.1 hp.2).differentiableAt.differentiableWithinAt) hq⟩

end Family

end DiscJointAux

open DiscJointAux

/-- Joint regularity using uniform bounds (order by order). -/
public theorem Disc.joint_bound (hs : IsOpen S)
    (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    (hd : ∀ x ∈ S, Disc (fun z => f z x))
    (hb : ∀ z, ‖z‖ < 1 → ∀ vs, ∃ A, ∀ x ∈ S, ‖cds univ vs (f z) x‖ ≤ A) :
    RegularOn (fun p => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S) := by
  -- Work on a smaller disc and rescale into the Family class.
  refine regularOn_of_pull_cover ((isOpen_lt continuous_norm continuous_const).prod hs).uniqueDiffOn
    NearlyInternalOn.id.fst continuous_fst.continuousOn (fun r : Radius => OpenRep.ball 0 (r.val : ℝ))
    (fun _ hp => smaller hp.1) ?_
  rintro ⟨r, hr, hlt⟩
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) hr
  rw [← ha] at hr hlt
  have hh : Family (fun z => f (a * z)) S := by
    refine ⟨fun z hz => hf _ (BDisc.norm_rescale hlt hz.le), fun vs => ?_⟩
    obtain ⟨A, _, h⟩ := Disc.uniform_bound (fun x : S => Disc.cds_univ hs hf hd vs x.property)
      (fun z hz => (hb z hz vs).imp fun _ h x => h x x.property) hlt
    exact ⟨A, fun x hx => h ⟨x, hx⟩⟩
  refine ((hh.regular hs).comp
    (((RegularOn.const a⁻¹).mul RegularOn.id.fst).prod RegularOn.id.snd) ?_).congr
    (fun p _ => by simp only [mul_inv_cancel_left₀ (norm_pos_iff.mp hr)])
  intro p hp
  refine ⟨show ‖a⁻¹ * p.1‖ < _ from ?_, hp.1.2⟩
  rw [norm_mul, norm_inv, inv_mul_eq_div, div_lt_one hr, ha]
  exact mem_ball_zero_iff.mp hp.2

/-- Joint regularity on an `OpenRep` without any uniformity hypotheses. -/
public theorem Disc.joint (ho : OpenRep S)
    (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) S)
    (hd : ∀ x ∈ S, Disc (fun z => f z x)) :
    RegularOn (fun p => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S) := by
  have h : OpenRep {z : 𝓡 | ‖z‖ < 1} := by
    simpa [Metric.ball] using OpenRep.ball (0 : 𝓡) 1
  obtain ⟨U, K, e, hu⟩ := OpenRep.cover ho
  rw [e, prod_iUnion]
  refine regularOn_iUnion (fun i => h.prod (hu i).1) (fun i => ?_)
  obtain ⟨hi, hk, hu', hs⟩ := hu i
  refine Disc.joint_bound hi.isOpen (fun z hz => (hf z hz).mono (hu'.trans hs))
    (fun x hx => hd x (hs (hu' hx))) (fun z hz vs => ?_)
  by_cases hn : (K i).Nonempty
  · obtain ⟨x, _, hb⟩ := hk.exists_max_norm hn (((hf z hz).cds_univ ho.isOpen vs).ni.mono hs)
    exact ⟨_, fun y hy => hb y (hu' hy)⟩
  · exact ⟨0, fun y hy => (hn ⟨y, hu' hy⟩).elim⟩

end Regular

/-! ## Mixed jet estimates -/

variable {S : Set X} {f : 𝓡 → X → Y}

/-- Joint jets from horizontal (`X`) slice jets and discs in vertical directions.
In particular, the horizontal bound is only needed at one horizontal point! -/
public theorem DiscRegion.joint_cjet {V : Type} {V₀ : ℕ → Type} [Model V V₀]
    [NormedAddCommGroup V] [NormedSpace 𝓡 V] [ModelVectorSpace V V₀]
    {P : Set X} {T Q : Set V} {x : X} {y : V} {A : ℝ}
    (f : X × V → Y) (hs : IsOpen S) (ht : DiscRegion 𝓡 T Q)
    (hf : RegularOn f (S ×ˢ T))
    (hd : ∀ u ∈ S, ∀ w ∈ T, ∀ v ∈ Q, Disc (fun z => f (u, w + z • v)))
    (hx : x ∈ S) (hy : y ∈ T)
    (hj : ∀ w ∈ T, JetBound P (fun u => f (u, w)) x A) :
    JetBound (P ×ˢ Q) f (x, y) A := by
  have hr w (hw : w ∈ T) : RegularAt f (x, w) :=
    hf.regAt ((hs.prod ht.isOpen).mem_nhds ⟨hx, hw⟩)
  have hreg w (hw : w ∈ T) : RegularOn (fun u => f (u, w)) S :=
    hf.comp (RegularOn.id.prod (.const w)) (fun _ hu => ⟨hu, hw⟩)
  have iter (vs : List (X × V)) (hv : ∀ v ∈ vs, v ∈ P ×ˢ Q)
      (us : List X) (hu : ∀ u ∈ us, u ∈ P) :
      DiscMap 𝓡 T Q (fun w => cds univ (vs ++ us.map (·, 0)) f (x, w)) A := by
    induction vs generalizing us with
    | nil =>
      -- Pure horizontal derivatives have vertical discs by differentiating
      -- a family of discs. Norm bounds come straight from the slice jets.
      intro w hw v hv
      have m z (hz : ‖z‖ < 1) : w + z • v ∈ T := ht.add_smul hw hv hz
      exact ((Disc.cds_univ hs (fun z hz => hreg _ (m z hz))
        (fun u h => hd u h w hw v hv) us hx).bdisc (fun z hz =>
          (hj _ (m z hz)).bound us hu)).congr fun z hz => (hr _ (m z hz)).cds_left us
    | cons v vs ih =>
      -- A new direction splits as horizontal (commute inside)
      -- plus vertical (differentiate disc map without loss).
      rcases v with ⟨a, b⟩
      obtain ⟨⟨ha, hb⟩, hv⟩ := List.forall_mem_cons.mp hv
      have L := ih hv (a :: us) (List.forall_mem_cons.mpr ⟨ha, hu⟩)
      have R := (ih hv us hu).fderiv_apply ht hb
      intro w hw v hv
      refine (((L hw hv).add (R hw hv)).weaken (max_le le_rfl le_rfl)).congr fun z hz => ?_
      have h := hr _ (ht.add_smul hw hv hz)
      dsimp only
      rw [List.map_cons, h.cds_perm List.perm_middle, List.cons_append, cds,
        ← dirDerivWithin_univ, (h.cds _).dirDerivWithin_right b, ← dirDerivWithin_prod_dir]
      rfl
  exact ⟨hr y hy, fun vs hv => by simpa using (iter vs hv [] (by simp)).norm_le ht hy⟩

/-- Joint mixed jet estimates from joint regularity and slice estimates. -/
public theorem Disc.joint_cjet (hs : IsOpen S)
    (hf : RegularOn (fun p => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S))
    (hd : ∀ x ∈ S, Disc (fun z => f z x)) {P : Set X} {A} {x} (hx : x ∈ S)
    (hj : ∀ z, ‖z‖ < 1 → JetBound P (f z) x A) {z} (hz : ‖z‖ < 1) :
    JetBound ({z | ‖z‖ ≤ 1} ×ˢ P) (fun p => f p.1 p.2) (z, x) A := by
  have ht : DiscRegion 𝓡 {z : 𝓡 | ‖z‖ < 1} {v | ‖v‖ ≤ 1} :=
    { nhds := (DiscRegion.univ_norm (K := 𝓡) one_pos).nhds
      add_smul := fun _ _ hw hv _ dt =>
        (IsUltrametricDist.norm_add_le_max ..).trans_lt
          (max_lt hw (BDisc.norm_rescale dt hv)) }
  have j := ht.joint_cjet (fun p => f p.2 p.1) hs
    (hf.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ h => ⟨h.2, h.1⟩))
    (fun u hu w hw v hv => (hd u hu).compose_open (Disc.line w v)
      (fun _ dt => ht.add_smul hw hv dt))
    hx hz hj
  let L := ContinuousLinearEquiv.prodComm 𝓡 𝓡 X
  exact j.comp_const_fderiv (f := Prod.swap) (x := (z, x)) L (RegularAt.id.snd.prod RegularAt.id.fst)
    (fun _ => L.hasFDerivAt) (fun _ h => ⟨h.2, h.1⟩)

/-- Disc dependence on an affine parameter plus jet estimates on slices. -/
public theorem Disc.joint_jetNorm {f : 𝓡 × X → Y} {T : Set 𝓡} {t d : 𝓡}
    (hT : IsOpen T) (hS : IsOpen S) (r : RegularOn f (T ×ˢ S))
    (fit : ∀ z, ‖z‖ < 1 → t + z * d ∈ T)
    (hd : ∀ x ∈ S, Disc (fun z => f (t + z * d, x)))
    {P : Set X} {A : ℝ} {x} (hx : x ∈ S)
    (hj : ∀ z, ‖z‖ < 1 → JetBound P (fun y => f (t + z * d, y)) x A) :
    JetBound ({v | ‖v‖ ≤ ‖d‖} ×ˢ P) f (t, x) A := by
  have u : ‖(0 : 𝓡)‖ < 1 := by simp
  have j := Disc.joint_cjet (f := fun z y => f (t + z * d, y)) hS
    (r.comp (((RegularOn.const _).add (RegularOn.id.fst.mul (.const _))).prod RegularOn.id.snd)
      (fun p h => ⟨fit _ h.1, h.2⟩)) hd hx hj u
  have ht : t ∈ T := by simpa using fit 0 u
  let L : (𝓡 × X) →L[𝓡] (𝓡 × X) :=
    (d • ContinuousLinearMap.fst ..).prod (ContinuousLinearMap.snd ..)
  have e (p : 𝓡 × X) : (t, 0) + L p = (t + p.1 * d, p.2) :=
    Prod.ext (congrArg (t + ·) (mul_comm d p.1)) (zero_add _)
  rw [show (fun p : 𝓡 × X => f (t + p.1 * d, p.2)) = fun p => f ((t, 0) + L p) from
    funext fun p => congrArg f (e p).symm] at j
  refine j.of_affine (t, 0) L (by simp [e])
    (r.regAt ((hT.prod hS).mem_nhds ⟨ht, hx⟩)) ?_
  rintro ⟨v, w⟩ ⟨hv : ‖v‖ ≤ ‖d‖, hw⟩
  refine ⟨(v / d, w), ⟨?_, hw⟩, Prod.ext (show d * (v / d) = v from ?_) rfl⟩
  · simpa [norm_div] using div_le_one_of_le₀ hv (norm_nonneg _)
  · by_cases ne : d = 0
    · have : v = 0 := by simpa [ne] using hv
      simp [this]
    exact mul_div_cancel₀ _ ne

/-- Jet bound on vertical derivative, from the disc/jet criterion. -/
public theorem Disc.cjet_deriv (hs : IsOpen S)
    (hf : RegularOn (fun p => f p.1 p.2) ({z | ‖z‖ < 1} ×ˢ S))
    (hd : ∀ x ∈ S, Disc (fun z => f z x)) {P : Set X} {A : ℝ} {x} (hx : x ∈ S)
    (hj : ∀ z, ‖z‖ < 1 → JetBound P (f z) x A) {z} (hz : ‖z‖ < 1) (hp : 0 ∈ P) :
    JetBound P (fun y => AsymptoticField.dirDerivWithin univ 1 (fun w => f w y) z) x A := by
  have j := (Disc.joint_cjet hs hf hd hx hj hz).cd (v := (1, 0)) ⟨norm_one.le, hp⟩
  refine (j.right (fun _ h => ⟨show ‖(0 : 𝓡)‖ ≤ 1 by simp, h⟩)).congr ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact (hf.regAt (((isOpen_lt continuous_norm continuous_const).prod hs).mem_nhds
    (x := (z, y)) ⟨hz, hy⟩)).dirDerivWithin_left 1

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
