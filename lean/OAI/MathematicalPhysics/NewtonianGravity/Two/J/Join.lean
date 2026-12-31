module

public import OAI.MathematicalPhysics.NewtonianGravity.Junctions
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

namespace Join

variable {S : Station} {L : PFrame} {t j : ℝ}

lemma one_le_infty : 1 ≤ ∞ := WithTop.one_le_coe.mpr le_top

/-! ### Cost along a family -/

section
variable {P Q : Type} [FastBox P] [FastBox Q]

/-- At most exponential cost in estimating second by first. -/
def Cost (p : P) (A B : ℕ → P → W) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in patch p, ∀ᶠ q in 𝓝 t.2,
    dist (B t.1 q) (B t.1 t.2) ≤ b ^ t.1 * dist (A t.1 q) (A t.1 t.2)

namespace Cost
variable {p : P} {q : Q} {A B C : ℕ → P → W}

lemma trans (h : Cost p A B) (k : Cost p B C) : Cost p A C := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨b * a, mul_pos hb ha, ?_⟩
  filter_upwards [h, k] with z h k
  filter_upwards [h, k] with u h k
  apply k.trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hb.le _)

lemma comp {D : ℕ → Q → P} {d : Q → P}
    (hd : CConv ∞ atTop q D d) (h : Cost (d q) A B) :
    Cost q (fun n u => A n (D n u)) (fun n u => B n (D n u)) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  filter_upwards [hd.tendsto_nhds.eventually h, hd.eventually_contDiffAt] with z hz hc
  exact hc.continuousAt.eventually hz

lemma reorient (h : Cost p A B) (s : Side) :
    Cost p (fun n z => orient s (A n z)) (fun n z => orient s (B n z)) := by
  simpa only [Cost, dist_eq_norm, ← map_sub, orient_norm]

lemma smooth {K : ℝ × W → W} {w : W} {a : ℕ → ℝ}
    (hk : CAt ∞ K (0, w))
    (ht : Tendsto (fun z => (a z.1, A z.1 z.2)) (patch p) (𝓝 (0, w)))
    (he : ∀ᶠ z in patch p, K (a z.1, A z.1 z.2) = B z.1 z.2) :
    Cost p A B := by
  obtain ⟨c, U, hU, hl⟩ := (hk.contDiffAt.of_le one_le_infty).exists_lipschitzOnWith
  have h : ∀ᶠ z in patch p, (a z.1, A z.1 z.2) ∈ U := ht.eventually hU
  let b := max 1 (c : ℝ)
  have hb : 1 ≤ b := le_max_left ..
  refine ⟨b, zero_lt_one.trans_le hb, ?_⟩
  filter_upwards [at_patch (he.and h), tendsto_fst.eventually (eventually_ge_atTop 1)] with z g hn
  obtain ⟨hz, hzu⟩ := g.self_of_nhds
  have hc : c ≤ b ^ z.1 := le_trans (le_max_right ..)
    ((pow_one b).symm.le.trans (pow_le_pow_right₀ hb hn))
  filter_upwards [g] with u ⟨hu, huu⟩
  rw [← hu, ← hz]
  apply (hl.dist_le_mul _ huu _ hzu).trans
  rw [Prod.dist_eq]
  dsimp only
  rw [dist_self, max_eq_right dist_nonneg]
  exact mul_le_mul_of_nonneg_right hc dist_nonneg

lemma diff_le {f g : P → W} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    {c : ℝ} (h : ∀ᶠ z in 𝓝 p, dist (g z) (g p) ≤ c * dist (f z) (f p)) (v : P) :
    ‖fderiv ℝ g p v‖ ≤ c * ‖fderiv ℝ f p v‖ := by
  have ht : Tendsto (fun x : ℝ => ‖x‖) atTop atTop := tendsto_abs_atTop_atTop
  have hp : Tendsto (fun x : ℝ => p + x⁻¹ • v) atTop (𝓝 p) := by
    have ht' : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [zero_smul, add_zero] using (ht'.smul_const v).const_add p
  refine le_of_tendsto_of_tendsto (hg.hasFDerivAt.lim v ht).norm
    ((hf.hasFDerivAt.lim v ht).norm.const_mul c) ?_
  filter_upwards [hp.eventually h] with x hx
  rw [norm_smul, norm_smul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

lemma spin {f g} (ht : 0 < t) (hj : 0 < j) (h : Cost p A B)
    (ha : CConv ∞ atTop p A f) (hb : CConv ∞ atTop p B g) :
    ∃ d : ℕ, ∀ᶠ z in patch p, ∀ v,
      geo t j z.1 ^ d * ‖fderiv ℝ (B z.1) z.2 v‖ ≤ ‖fderiv ℝ (A z.1) z.2 v‖ := by
  obtain ⟨b, hb0, h⟩ := h
  obtain ⟨d, hd⟩ := geo_wins ht j hb0
  refine ⟨d, ?_⟩
  filter_upwards [ha.eventually_contDiffAt, hb.eventually_contDiffAt, h, tendsto_fst.eventually hd]
    with z ha hb h hd v
  have h := diff_le (ha.differentiableAt (by decide)) (hb.differentiableAt (by decide)) h v
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg (geo_pos t hj _).le d)).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hd

end Cost
end

/-! ### Limiting plane at inner end -/

open Hom ContinuousLinearMap

variable {ε : ℝ}

/-- Immersed surface at zero with tangent in the decaying cone. -/
structure Disk (L : PFrame) (s : Side) (ε : ℝ) (D : Pair → W) : Prop where
  zero : D 0 = 0
  diff : DifferentiableAt ℝ D 0
  sharp (v) : fderiv ℝ D 0 v = 0 → v = 0
  cone (v) : Cone L s ε (fderiv ℝ D 0 v)

lemma groups_orient (hl : L.Lagrange) (s : Side) (z : W) :
    groups L s (orient s z) = (lchart L z).swap := by
  rw [lchart_apply, Prod.swap_swap]
  cases s
  · rfl
  · have step {k} (hk : 0 < k) (p : Pair) :
        saddle .past L.b k (orientPair .past p) = saddle .future L.b k p := by
      have hb := hl.good.b_pos
      have hk : -1 / 8 < k := lt_trans (by norm_num) hk
      change saddle _ _ _ (p.1, -p.2) = _
      simp only [saddle_apply _ hb hk, Side.time_past, Side.time_future, neg_div, div_neg, neg_neg]
    change groups L _ (orientPair .past z.1, orientPair .past z.2) = _
    simp only [groups_apply, step hl.k₁_pos, step hl.k₂_pos]

lemma slope_small (d : LDwell L t) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 0, ∀ v,
      (lchart L (fderiv ℝ d.stable z v)).1 = v.2 ∧
      ‖(lchart L (fderiv ℝ d.stable z v)).2‖ ≤ ε * ‖v‖ := by
  let G := fun s => (lchart L (d.stable s)).2
  have hs {z} (hz : ‖z‖ < d.r) := (lchart L).hasFDerivAt.comp z
    (d.analytic_stable hz).differentiableAt.hasFDerivAt
  have dg {z} (hz : ‖z‖ < d.r) (v) :
      fderiv ℝ G z v = (lchart L (fderiv ℝ d.stable z v)).2 :=
    DFunLike.congr_fun (hs hz).snd.fderiv v
  have ha : AnalyticAt ℝ G 0 :=
    ((snd ℝ Pair Pair).analyticAt _).comp
      (((lchart L).analyticAt _).comp (d.analytic_stable d.zero_lt))
  have h0 : fderiv ℝ G 0 = 0 := ContinuousLinearMap.ext fun v => by
    rw [dg d.zero_lt, d.stable_tangent, (lchart L).apply_symm_apply]
    rfl
  have h := ha.fderiv.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖fderiv ℝ G 0‖ < ε by rwa [h0, norm_zero]))
  filter_upwards [near_lt d.zero_lt, h] with z hz he v
  constructor
  · have heq : (fun z => (lchart L (d.stable z)).1) =ᶠ[𝓝 z] Prod.snd :=
      (near_lt hz).mono fun _ hu => d.code_stable hu
    exact DFunLike.congr_fun ((heq.hasFDerivAt_iff.mp (hs hz).fst).unique
      (snd ℝ ℝ Pair).hasFDerivAt) v
  · rw [← dg hz]
    exact ((fderiv ℝ G z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_of_lt he) (norm_nonneg v))

lemma inner_disk (d : LDwell L t) (hl : L.Lagrange) (s : Side) (hε : 0 < ε) :
    ∀ᶠ J in 𝓝 0, Disk L s ε (fun x => orient s (d.stable (J, x))) := by
  have ht : Tendsto (fun J : ℝ => (J, (0 : Pair))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [near_lt d.zero_lt, ht.eventually (slope_small d hε)] with J hj h
  let D := fun x => orient s (d.stable (J, x))
  have hd := (d.analytic_stable (pair_lt hj d.zero_lt)).differentiableAt.hasFDerivAt
  have hD := (orient s).hasFDerivAt.comp (0 : Pair)
    (hd.comp (f := fun x => (J, x)) 0 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
  have hr (v) : groups L s (fderiv ℝ D 0 v) =
      (lchart L (fderiv ℝ d.stable (J, 0) (0, v))).swap :=
    (congrArg _ (DFunLike.congr_fun hD.fderiv v)).trans (groups_orient hl s _)
  have he (v) : (groups L s (fderiv ℝ D 0 v)).2 = v := by rw [hr]; exact (h _).1
  change Disk L s ε D
  refine ⟨?_, hD.differentiableAt, ?_, ?_⟩
  · unfold D
    rw [d.stable_hom hj, map_zero]
  · intro v hv
    exact (he v).symm.trans (by rw [hv, map_zero]; rfl)
  · intro v
    rw [Cone, he, hr]
    apply (h (0, v)).2.trans
    rw [Prod.norm_def]
    dsimp only
    rw [norm_zero, max_eq_right (norm_nonneg _)]

/-! ### One half -/

/-- Joint family on `(jet parameter, inner modes)`, at inner cut and seam.
Already oriented as past (inlet) or future (outlet). -/
structure Half (S : Station) (L : PFrame) (σ : ℕ → ℝ) (s : Side)
    (x : Pair) (f : Pair → W) (ε M : ℝ) where
  D : Pair → W
  disk : Disk L s ε D
  A : ℕ → W → W
  X : ℕ → W → W
  inner : CConv ∞ atTop (x, 0) A (fun z => D z.2)
  outer : CConv ∞ atTop (x, 0) X (fun z => f z.1)
  to_seam : Cost (x, 0) A X
  to_cut : Cost (x, 0) X A
  safe : ∀ᶠ p in patch (x, (0 : Pair)), Safe S (σ p.1, X p.1 p.2)
  path : Outward S s (patch (x, (0 : Pair)))
    (fun p => L.slice s (σ p.1 * M) S.h (σ p.1, A p.1 p.2))
    (fun p => quay S s (σ p.1, X p.1 p.2))

variable {x : Pair} {f : Pair → W}

/-- Package the half-family by orienting an outgoing trip. -/
lemma pack {σ : ℕ → ℝ} {M : ℝ} (s : Side) (hl : L.Good) (hm : S.m.Pos)
    {D : Pair → W} (hd : Disk L s ε (fun p => orient s (D p))) {A X : ℕ → W → W}
    (ha : CConv ∞ atTop (x, 0) A (fun z => D z.2))
    (hx : CConv ∞ atTop (x, 0) X (fun z => f z.1))
    (ca : Cost (x, 0) A X) (cx : Cost (x, 0) X A)
    (hp : Trip S L (patch (x, (0 : Pair))) (fun p => σ p.1 * M) (fun p => s.time (σ p.1))
      (fun p => A p.1 p.2) (fun p => X p.1 p.2)) :
    Nonempty (Half S L σ s x (fun p => orient s (f p)) ε M) := by
  refine ⟨_, hd, _, _, ha.clm (orient s), hx.clm (orient s), ca.reorient _, cx.reorient _, ?_, ?_⟩
  · exact hp.safe.mono fun _ h => orient_safe s h
  · exact hp.orient_flows s hl hm

lemma dwell_cost (d : LDwell L t) (k : ℕ) {a : W → Seed Pair Pair} {z : W}
    (ha : ∀ᶠ u in 𝓝 z, ‖a u‖ < d.r)
    (hspin : ∀ u v, (a u).1.1 = (a v).1.1)
    (henergy : ∀ u v, (a u).2.1 = (a v).2.1) :
    let A := fun n u => d.left (n - k) (a u)
    let B := fun n u => d.right (n - k) (a u)
    Cost z A B ∧ Cost z B A := by
  intro A B
  obtain ⟨c, hc, h⟩ := d.endpoint_cost
  have hc' := zero_lt_one.trans_le hc
  have up {n : ℕ} {p q : W} :
      c ^ (n - k) * dist p q ≤ c ^ n * dist p q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (Nat.sub_le ..)) dist_nonneg
  constructor
  all_goals
    refine ⟨c, hc', ?_⟩
    filter_upwards [tendsto_snd.eventually ha.eventually_nhds] with t ht
    filter_upwards [ht] with u hu
    have h := h hu ht.self_of_nhds (hspin ..) (henergy ..) (t.1 - k)
  · exact h.1.trans up
  · exact h.2.trans up

lemma outer_cost {R w δ K} (k : Outer S L R w δ K)
    {z : W} {B : ℕ → W → W} {a : ℕ → ℝ}
    (ht : Tendsto (fun p => (a p.1, B p.1 p.2)) (patch z) (𝓝 (0, w))) :
    let X := fun n u => K (a n, B n u)
    Cost z B X ∧ Cost z X B := by
  obtain ⟨F, hf, he⟩ := k.inverse
  exact ⟨Cost.smooth k.smooth ht (.of_forall fun _ => rfl), Cost.smooth hf
    (ht.fst_nhds.prodMk_nhds (k.smooth.continuousAt.tendsto.comp ht)) (ht.eventually he)⟩

lemma sign_tend {I : Type} {l : Filter I} {a : I → ℝ} (s : Side) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => s.time (a i)) l (𝓝 0) := by
  cases s
  · exact ha
  · simpa only [Side.time_past, neg_zero] using ha.neg

/-- Dwell lengths are offset from the spin index so that the inner cuts are
fixed in spin-one units, as large as needed. -/
lemma offset (ht : 0 < t) (hj : 0 < j) (s : Side) {R : ℝ} (hR : 0 < R) (M₀ : ℝ)
    {P : ℝ → Prop} (hp : ∀ᶠ J in 𝓝 0, P J) :
    ∃ M ≥ M₀, ∃ J, P J ∧ ∃ k, ∀ᶠ n in atTop,
      geo t R (n - k) = geo t j n * M ∧ J * geo t R (n - k) = s.time (geo t j n) := by
  have hm := geo_large ht hj hR
  obtain ⟨k, hk, hp⟩ := ((hm.eventually (eventually_ge_atTop M₀)).and
    (((innerSpin_tendsto s).comp hm).eventually hp)).exists
  let M := R / geo t j k
  have hm0 : 0 < M := div_pos hR (geo_pos t hj _)
  refine ⟨M, hk, innerSpin s M, hp, k, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : geo t R (n - k) = geo t j n * M := geo_shift hj R hn
  refine ⟨h, ?_⟩
  rw [h]
  exact innerSpin_mul s hm0 _

/-- Extend the jet's outer leg, prescribe inner spin and length (`offset`), take
the dwell and add that leg. This yields the half-family with all its properties. -/
lemma make_half (d : LDwell L t) (hl : L.Lagrange) (hm : L.m = S.m)
    (hj : 0 < j) (hf : Jet S d x f) (s : Side) (hε : 0 < ε) (M₀ : ℝ) :
    ∃ M ≥ M₀, Nonempty (Half S L (geo t j) s x (fun p => orient s (f p)) ε M) := by
  obtain ⟨hf, R, hR, p, hp, _, hr, tr⟩ := hf
  let u := fun z => (S.h * R ^ 2, p z)
  let w := fun z => d.unstable (u z)
  have hu : CAt ∞ u x := .prodMk .const hp
  have hw : CAt ∞ w x := hu.jThen (AnalyticAt.cAt (d.analytic_unstable hr))
  obtain ⟨K, δ, hk, he⟩ := Outer.extend d.good hm hw.continuousAt hf.continuousAt
    tr.on_cut.self_of_nhds tr.safe.self_of_nhds tr.flows
  obtain ⟨M, hM, J, ⟨hJ, hd⟩, k, hk'⟩ := offset d.t_pos hj s hR M₀
    ((near_lt d.zero_lt).and (inner_disk d hl s hε))
  let z : W := (x, 0)
  let a := fun q : W => ((J, q.2), u q.1)
  let A := fun n q => d.left (n - k) (a q)
  let B := fun n q => d.right (n - k) (a q)
  let D := fun v => d.stable (J, v)
  let τ := fun n => s.time (geo t j n)
  let X := fun n q => K (τ n, B n q)
  have ha : CAt ∞ a z := .prodMk (.prodMk .const cAt_snd) (cAt_fst.jThen hu)
  have har : ‖a z‖ < d.r := pair_lt (pair_lt hJ d.zero_lt) hr
  have har' := ha.continuousAt.eventually (near_lt har)
  have hn := tendsto_sub_atTop_nat k
  have hτ : Tendsto τ atTop (𝓝 0) := sign_tend s (geo_tendsto d.t_pos j)
  have hA : CConv ∞ atTop z A (fun q => D q.2) :=
    (cConv_fixed ha).post ((d.conv_left har).reindex hn)
  have hB : CConv ∞ atTop z B (fun q => w q.1) :=
    (cConv_fixed ha).post ((d.conv_right har).reindex hn)
  have hK := (cConv_const hτ).prodMk hB
  have hX : CConv ∞ atTop z X (fun q => f q.1) :=
    (hK.comp_left hk.smooth).congr (.of_forall fun _ => rfl)
      (.symm ((continuous_fst.tendsto z).eventually he))
  obtain ⟨c, c'⟩ := dwell_cost d k har' (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨b, b'⟩ := outer_cost hk hK.tendsto
  refine ⟨M, hM, pack s d.good (hm ▸ d.good.central.pos) (D := D) hd hA hX
    (c.trans b) (b'.trans c') ?_⟩
  have htrip : Trip S L (patch z) (fun p => geo t R (p.1 - k)) (fun p => τ p.1)
      (fun p => A p.1 p.2) (fun p => X p.1 p.2) := by
    refine d.launch hk (σ := fun p => τ p.1) (z := fun p => a p.2)
      (CTend.index hn) ?_ hK.ctJ
    filter_upwards [tendsto_fst.eventually hk', tendsto_snd.eventually har',
      tendsto_snd.eventually ha.ctJ.cont] with q hn hr hc
    exact ⟨hc.comp continuousAt_snd, hr, rfl, hn.2⟩
  exact htrip.congr ((tendsto_fst.eventually hk').mono fun _ h => ⟨h.1, rfl, rfl, rfl⟩)

/-! ### Transverse turn -/

/-- A fixed inner-unit turning passage with transversality property. -/
structure Turn (L : PFrame) (M N ε : ℝ) where
  K : ℝ × W → W
  zero : K (0, 0) = 0
  bridge : Bridge L L .past M N 1 0 K
  diff : DifferentiableAt ℝ (fun z => K (0, z)) 0
  separates {v} : Cone L .past ε v →
    Cone L .future ε (fderiv ℝ (fun z => K (0, z)) 0 v) → v = 0

lemma turns (g : HGSpec) (hl : L.Lagrange) :
    ∃ ε > 0, ∃ R, ∀ M ≥ R, ∀ N ≥ R, Nonempty (Turn L M N ε) := by
  obtain ⟨ε, hε, R, hR, h⟩ :=
    g.separation hl.good hl.k₁_pos hl.k₂_pos hl.trace zero_lt_one
  refine ⟨ε, hε, R, ?_⟩
  intro M hm N hn
  have hm' := hR.trans_le hm
  have hn' := hR.trans_le hn
  have hb := hl.good.b_pos
  obtain ⟨K, hk, h0, δ, hδ, hd, hop⟩ := Bridge.make hl.good hl.good rfl
    ((turnRadial hb zero_lt_one hm').on hl.good)
    ((turnRadial hb zero_lt_one hn').on hl.good)
    (g.turn hl.good zero_lt_one hm' hn')
    (turnFee_pos hb zero_lt_one hm' hn')
  have hdiff : DifferentiableAt ℝ (fun z => K (0, z)) 0 :=
    hk.analytic.differentiableAt.comp (f := fun z => (0, z)) 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ⟨K, h0, hk, hdiff, h hm hn ⟨h0, hδ, hdiff, hd, hop⟩⟩

lemma iso_of_ker {T : Type} [FastBox T] {A : T →L[ℝ] T} (h : ∀ v, A v = 0 → v = 0) :
    A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap
    ((injective_iff_map_eq_zero A).mpr h)).toContinuousLinearEquiv, rfl⟩

variable {M N : ℝ}

/-- The two pairs of prescribed modes solve nondegenerately at the limit. -/
lemma transverse (c : Turn L M N ε) {P Q}
    (hp : Disk L .past ε P) (hq : Disk L .future ε Q) :
    (fderiv ℝ (fun z : W => c.K (0, P z.1) - Q z.2) 0).IsInvertible := by
  let K := fun z => c.K (0, z)
  have hk : HasFDerivAt K (fderiv ℝ K 0) (P 0) := hp.zero.symm ▸ c.diff.hasFDerivAt
  have hd := ((hk.comp 0 hp.diff.hasFDerivAt).comp (f := Prod.fst) (0 : W) hasFDerivAt_fst).sub
    (hq.diff.hasFDerivAt.comp (f := Prod.snd) (0 : W) hasFDerivAt_snd)
  apply iso_of_ker
  intro v h
  have he := (DFunLike.congr_fun hd.fderiv v).symm.trans h
  have he : fderiv ℝ K 0 (fderiv ℝ P 0 v.1) = fderiv ℝ Q 0 v.2 := sub_eq_zero.mp he
  have hp0 := c.separates (hp.cone v.1) (he ▸ hq.cone v.2)
  exact Prod.ext (hp.sharp _ hp0) (hq.sharp _ (by rw [← he, hp0, map_zero]))

/-! ### Matching -/

lemma root {z : W} {F : ℕ → W × W → W} {G : W → W}
    (hf : CConv ∞ atTop (z, 0) F (fun u => G u.2))
    (h0 : G 0 = 0) (hi : (fderiv ℝ G 0).IsInvertible) :
    ∃ r, CConv ∞ atTop z r (fun _ => (0 : W)) ∧
      ∀ᶠ t in patch z, F t.1 (t.2, r t.1 t.2) = 0 := by
  have h := hf.implicit_graph (q := fun _ => 0) one_le_infty continuousAt_const
    (.of_forall fun _ => h0) hi
  exact ⟨_, h.conv, h.solves⟩

variable {σ : ℕ → ℝ} {y : Pair} {g : Pair → W}

/-- Match across the inner legs as both jet parameters vary. -/
lemma solve (a : Half S L σ .past x f ε M) (b : Half S L σ .future y g ε N)
    (c : Turn L M N ε) {H : ℕ → ℝ} (ht : Tendsto H atTop (𝓝 0)) :
    ∃ p q : ℕ → W → W,
      CConv ∞ atTop (x, y) p (fun z => (z.1, 0)) ∧
      CConv ∞ atTop (x, y) q (fun z => (z.2, 0)) ∧
      ∀ᶠ t in patch (x, y), c.K (H t.1, a.A t.1 (p t.1 t.2)) = b.A t.1 (q t.1 t.2) := by
  let F := fun n (z : W × W) =>
    c.K (H n, a.A n (z.1.1, z.2.1)) - b.A n (z.1.2, z.2.2)
  let G := fun z : W => c.K (0, a.D z.1) - b.D z.2
  have hf : CConv ∞ atTop ((x, y), 0) F (fun z => G z.2) :=
    let hi := cConv_id (k := ∞) (l := (atTop : Filter ℕ)) (x := ((x, y), (0 : W)))
    have ha := (cConv_const ht).prodMk ((hi.fst.fst.prodMk hi.snd.fst).post a.inner)
    have hb := (hi.fst.snd.prodMk hi.snd.snd).post b.inner
    have hk : CAt ∞ c.K (0, a.D 0) := a.disk.zero.symm ▸ (AnalyticAt.cAt c.bridge.analytic)
    (ha.comp_left hk).sub hb
  have h0 : G 0 = 0 := by
    change c.K (0, a.D 0) - b.D 0 = 0
    rw [a.disk.zero, b.disk.zero, c.zero, sub_zero]
  obtain ⟨r, hr, he⟩ := root hf h0 (transverse c a.disk b.disk)
  exact ⟨_, _, cConv_id.fst.prodMk hr.fst, cConv_id.snd.prodMk hr.snd,
    he.mono fun _ h => sub_eq_zero.mp h⟩

lemma cross (c : Turn L M N ε) (hm : L.m = S.m) {z : W}
    {A B : ℕ → W → W} (hσ : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0))
    (hh : Tendsto (fun n => S.h * σ n ^ 2) atTop (𝓝 0))
    (ha : CTend (fun t => A t.1 t.2) (patch z) (𝓝 0))
    (hb : ∀ᶠ t in patch z, c.K (S.h * σ t.1 ^ 2, A t.1 t.2) = B t.1 t.2) :
    Cost z A B ∧
    FlowsAlong (patch z) (fun _ => S.m) (fun _ => S.h)
      (fun t => L.slice .past (σ t.1 * M) S.h (σ t.1, A t.1 t.2))
      (fun t => L.slice .future (σ t.1 * N) S.h (σ t.1, B t.1 t.2)) := by
  let H n := S.h * σ n ^ 2
  have hp := (CTend.index hh).prod ha
  refine ⟨Cost.smooth (a := H) (AnalyticAt.cAt c.bridge.analytic) hp.tends hb, ?_⟩
  rw [← hm]
  have h := c.bridge.scale S.h (a := fun t : ℕ × W => σ t.1) hp.tends
    (ha.cont.and ((CTend.index ht).cont.and (.of_forall fun _ => hσ _)))
  simp only [mul_one] at h
  exact h.congr .rfl (hb.mono fun _ e => by dsimp only; rw [e])

/-- Put the halves and turning passage together on the matching locus;
this is the required join. -/
lemma glue (ht : 0 < t) (hj : 0 < j) (hm : L.m = S.m)
    (a : Half S L (geo t j) .past x f ε M)
    (b : Half S L (geo t j) .future y g ε N)
    (c : Turn L M N ε) : ∃ X Y, Join S (geo t j) x f y g X Y := by
  have hs := geo_tendsto ht j
  have hh : Tendsto (fun n => S.h * geo t j n ^ 2) atTop (𝓝 0) := by
    simpa only [sq, zero_mul, mul_zero] using (hs.pow 2).const_mul S.h
  obtain ⟨p, q, hp, hq, he⟩ := solve a b c hh
  let A n z := a.A n (p n z)
  let B n z := b.A n (q n z)
  have hx := hp.post a.outer
  have hy := hq.post b.outer
  have ha : CTend (fun z => A z.1 z.2) (patch (x, y)) (𝓝 0) := by
    rw [← a.disk.zero]
    exact (hp.post a.inner).ctJ
  obtain ⟨cost, path⟩ := cross c hm (A := A) (B := B) (geo_pos t hj) hs hh ha he
  have cost := (Cost.comp hp a.to_cut).trans (cost.trans (Cost.comp hq b.to_seam))
  have hc := Cost.spin ht hj cost hx hy
  refine ⟨_, _, hx, hy, ⟨?_, ?_, ?_⟩, hc⟩
  · exact .and (.of_forall fun _ => continuousAt_const)
      (.and (.of_forall fun _ => continuousAt_const)
        ((CTend.index hs).cont.and (hx.ctJ.cont.and hy.ctJ.cont)))
  · exact (hp.tendsto_nhds.eventually a.safe).and (hq.tendsto_nhds.eventually b.safe)
  · have hpos : ∀ᶠ _ in patch (x, y), S.m.Pos := .of_forall fun _ => hm ▸ c.bridge.pos
    have cp := CTend.num.pair hp.ctJ
    have cq := CTend.num.pair hq.ctJ
    have ha := FlowsAlong.comp a.path cp.tends cp.cont
    have hb := FlowsAlong.comp b.path cq.tends cq.cont
    exact (ha.trans path hpos (.inl rfl)).trans hb hpos (.inl rfl)

end Join

/-- Join any collapsing and ejecting jets through the equilateral turn. -/
public theorem joinJets {L : PFrame} {S : Station} {t j : ℝ}
    (g : Hom.HGSpec) (hl : L.Lagrange) (hm : L.m = S.m)
    (d : LDwell L t) (hj : 0 < j) :
    JoinJets S d (geo t j) := by
  intro x f y h hf hh
  obtain ⟨ε, hε, R, ht⟩ := Join.turns g hl
  obtain ⟨M, hM, ⟨a⟩⟩ := Join.make_half d hl hm hj hf .past hε R
  obtain ⟨N, hN, ⟨b⟩⟩ := Join.make_half d hl hm hj hh .future hε R
  obtain ⟨c⟩ := ht M hM N hN
  exact Join.glue d.t_pos hj hm a b c

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
