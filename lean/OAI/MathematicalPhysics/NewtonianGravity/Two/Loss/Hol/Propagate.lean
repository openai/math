module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Flat
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Generate
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Curvature tests on a gate atlas

On an analytic patch parametrizing hyperbolic passages, we can
analytically continue the *nondegeneracy* condition detected by a
particular curvature test. We do not need the whole patch to be
foliated by speed-rectangle families: it is enough that the endpoint
Jacobian not vanish identically there. The tests, after clearing
denominators, are analytic functions in original patch coordinates,
well-defined even on speed-caustics.

In particular a full rank point anywhere in the variable-energy
component gives a test propagating to any patch at the base energy
(negative) in that component, by dilation. Then propagate nonflatness of this test
through a chain of patches joined by tangency bridges. See `prize`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set Function
open scoped ContDiff Matrix.Norms.Operator

variable {A : Atlas} {h : ℝ} {p q : Plane} {m : Plane → Mat}
    {v : Plane → Plane} {c : ℝ} {z : Plane} {τ : Test}

/-- A regular edge with an affine normalization. -/
private structure Edge (A : Atlas) (h : ℝ) (v : Plane → Plane)
    (c : ℝ) (m : Plane → Mat) (z : Plane) : Prop where
  dom : (h, v z) ∈ A.dom
  nz : c ≠ 0
  diff : DifferentiableAt ℝ v z
  vert : ∃ b, ∀ᶠ u in 𝓝 z, A.vert h (v u) = c • u + b
  tran : ∀ᶠ u in 𝓝 z, m u = A.tran h (v u)

private lemma rep_edge :
    Represents A h p m z ↔ ∃ v c, Edge A h v c m z ∧ v z = p := by
  constructor
  · rintro ⟨hp, v, c, b, hc, rfl, d, he⟩
    exact ⟨v, c, ⟨hp, hc, d, ⟨b, he.mono fun _ h => h.1⟩, he.mono fun _ h => h.2⟩, rfl⟩
  · rintro ⟨v, c, e, rfl⟩
    obtain ⟨b, hb⟩ := e.vert
    exact ⟨e.dom, v, c, b, e.nz, rfl, e.diff, hb.and e.tran⟩

private def V (A : Atlas) (x : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (A.vert x.1) x.2

private def J (A : Atlas) (x : ℝ × Plane) : ℝ := (V A x).det

variable (a : IsAtlas A)

include a

private lemma av (hp : (h, p) ∈ A.dom) :
    AnalyticAt ℝ (A.vert h) p :=
  (a.vert _ hp).comp (analyticAt_const.prod analyticAt_id)

private lemma Edge.deriv (e : Edge A h v c m z) (d : Plane) :
    V A (h, v z) (fderiv ℝ v z d) = c • d := by
  have dl := (Dx.fderiv (av a e.dom).differentiableAt _).comp (Dx.fderiv e.diff d)
  obtain ⟨b, hb⟩ := e.vert
  exact dl.eq.symm.trans ((((Dx.id z d).const_smul c).add_const b).congr_of_eventuallyEq hb).eq

private lemma Edge.dets (e : Edge A h v c m z) :
    J A (h, v z) ≠ 0 ∧ (fderiv ℝ v z).det ≠ 0 := by
  have he : (V A (h, v z) ∘L (fderiv ℝ v z)).det = J A (h, v z) * (fderiv ℝ v z).det :=
    LinearMap.det_comp _ _
  rw [← mul_ne_zero_iff, ← he, det_plane]
  simp only [ContinuousLinearMap.comp_apply, e.deriv a]
  simpa using mul_ne_zero e.nz e.nz

omit a in
private lemma inv {L : Plane →L[ℝ] Plane} (h : L.det ≠ 0) : L.IsInvertible :=
  ⟨(L.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv, rfl⟩

private lemma Edge.an (e : Edge A h v c m z) : AnalyticAt ℝ v z := by
  obtain ⟨L, _, an, _, he⟩ := (AnalyticAt.cAt (n := ⊤) (av a e.dom)).exists_inverse (by decide)
    (inv (e.dets a).1)
  obtain ⟨b, hb⟩ := e.vert
  rw [hb.self_of_nhds] at an
  have ha : AnalyticAt ℝ (fun u => L (c • u + b)) z :=
    by cd [an.contDiffAt]
  refine ha.congr ?_
  filter_upwards [hb, e.diff.continuousAt.eventually he] with u hh hh'
  rwa [← hh]

private lemma Edge.map_nhds (e : Edge A h v c m z) :
    map v (𝓝 z) = 𝓝 (v z) := by
  obtain ⟨L, hL⟩ := inv (e.dets a).2
  have hd := (e.an a).hasStrictFDerivAt
  rw [← hL] at hd
  exact hd.map_nhds_eq_of_equiv

private lemma Edge.near (e : Edge A h v c m z) :
    ∀ᶠ u in 𝓝 z, Edge A h v c m u := by
  obtain ⟨b, hb⟩ := e.vert
  have hd : ∀ᶠ u in 𝓝 z, (h, v u) ∈ A.dom :=
    (continuousAt_const.prodMk e.diff.continuousAt) (a.isOpen.mem_nhds e.dom)
  filter_upwards [hd, (e.an a).eventually_analyticAt, hb.eventually_nhds,
    e.tran.eventually_nhds] with u hu ha hb ht
  exact ⟨hu, e.nz, ha.differentiableAt, ⟨b, hb⟩, ht⟩

omit a in
private lemma Edge.rep (e : Edge A h v c m z) :
    Represents A h (v z) m z :=
  rep_edge.mpr ⟨_, _, e, rfl⟩

private lemma Represents.special (r : Represents A h p m z) :
    ∀ᶠ u in 𝓝 z, Special (m u) := by
  obtain ⟨v, c, e, rfl⟩ := rep_edge.mp r
  filter_upwards [e.near a, e.tran] with u e h
  exact h.symm ▸ a.special e.dom

private lemma Represents.analytic (r : Represents A h p m z) :
    AnalyticAt ℝ m z := by
  obtain ⟨v, c, e, rfl⟩ := rep_edge.mp r
  have : AnalyticAt ℝ (fun u => A.tran h (v u)) z := by cd [a.tran _ e.dom, e.an a]
  exact this.congr (e.tran.mono fun _ h => h.symm)

private lemma represents (hp : (h, p) ∈ A.dom) (hj : J A (h, p) ≠ 0) :
    ∃ m z, Represents A h p m z := by
  obtain ⟨v, hv, an, he, _⟩ :=
    (AnalyticAt.cAt (n := ⊤) (av a hp)).exists_inverse (by decide) (inv hj)
  exact ⟨A.tran h ∘ v, A.vert h p, hp, v, 1, 0, one_ne_zero, hv,
    an.contDiffAt.analyticAt.differentiableAt,
    he.mono fun u h => ⟨by rw [h, one_smul, add_zero], rfl⟩⟩

/-! ### Clearing denominators -/

private def B (A : Atlas) (d : Plane) (x : ℝ × Plane) : Plane :=
  let u := V A x (1, 0)
  let v := V A x (0, 1)
  (v.2 * d.1 - v.1 * d.2, u.1 * d.2 - u.2 * d.1)

private lemma Edge.adj (e : Edge A h v c m z) (d : Plane) :
    J A (h, v z) • (fderiv ℝ v z) d = c • B A d (h, v z) := by
  unfold J B
  dsimp only
  rw [det_plane]
  vector [e.deriv a d]

private lemma an_V : AnalyticOnNhd ℝ (V A) A.dom := by
  intro x hx
  unfold V
  cd [a.vert _ hx]

private lemma an_B (d : Plane) : AnalyticOnNhd ℝ (B A d) A.dom := by
  intro x hx
  unfold B
  cd [an_V a x hx]

private lemma an_J : AnalyticOnNhd ℝ (J A) A.dom := by
  intro x hx
  unfold J
  simp only [det_plane]
  cd [an_V a x hx]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def delta (A : Atlas) (d : Plane) (f : ℝ × Plane → E) (x : ℝ × Plane) : E :=
  (fderiv ℝ f x) (0, B A d x)

private lemma an_delta [CompleteSpace E] (d : Plane)
    {f : ℝ × Plane → E} (hf : AnalyticOnNhd ℝ f A.dom) :
    AnalyticOnNhd ℝ (delta A d f) A.dom := by
  intro x hx
  unfold delta
  cd [hf x hx, an_B a d x hx]

private lemma Edge.cleared (e : Edge A h v c m z) (d : Plane)
    {f : ℝ × Plane → E} (hf : AnalyticOnNhd ℝ f A.dom) :
    Dx z (J A (h, v z) • d) (fun u => f (h, v u)) (c • delta A d f (h, v z)) := by
  unfold delta
  rw [← map_smul]
  refine Dx.comp (f := fun u => (h, v u)) (Dx.fderiv (hf _ e.dom).differentiableAt _) ?_
  exact ((Dx.const z _ h).prodMk (Dx.fderiv e.diff _)).congr
    (Prod.ext (smul_zero c).symm (show (fderiv ℝ v z) _ = _ from
      (map_smul ..).trans (e.adj a d)))

end

private abbrev Quantity := (Plane → Mat) → Plane → Mat

/-- A quantity on regular edges which lifts analytically after clearing
a denominator and accounting for the affine normalization. -/
private def Lifts (A : Atlas) (w : Quantity) : Prop :=
  ∃ (k : ℕ) (D : ℝ × Plane → ℝ) (f : ℝ × Plane → Mat),
    AnalyticOnNhd ℝ D A.dom ∧ AnalyticOnNhd ℝ f A.dom ∧
    ∀ ⦃h v c m z⦄, Edge A h v c m z →
      D (h, v z) ≠ 0 ∧
      D (h, v z) • w m z = c ^ k • f (h, v z)

private lemma lifts_vel : Lifts A vel := by
  let g := uncurry A.tran
  refine ⟨1, J A, fun x => (g x)⁻¹ * delta A (1, 0) g x, an_J a, ?_, ?_⟩
  · intro x hx
    exact ((a.special hx).unit.analytic_inv (f := g) (x := x) (a.tran _ hx)).mul
      (an_delta a _ a.tran x hx)
  · intro h v c m z e
    refine ⟨(e.dets a).1, ?_⟩
    have hd := ((e.cleared a (1, 0) a.tran).congr_of_eventuallyEq e.tran).eq
    unfold vel dx
    rw [← mul_smul_comm, ← map_smul, hd, pow_one, mul_smul_comm, e.tran.self_of_nhds]
    rfl

private lemma lifts_dy {w : Quantity} (hw : Lifts A w)
    (hd : ∀ ⦃h p m z⦄, Represents A h p m z → DifferentiableAt ℝ (w m) z) :
    Lifts A (fun m => dy (w m)) := by
  obtain ⟨k, D, f, ad, af, he⟩ := hw
  have dd := an_delta a (0, 1) ad
  have df := an_delta a (0, 1) af
  refine ⟨k + 1, fun x => D x * D x * J A x,
    fun x => D x • delta A (0, 1) f x - delta A (0, 1) D x • f x,
    fun x hx => ((ad x hx).mul (ad x hx)).mul (an_J a x hx),
    fun x hx => ((ad x hx).smul (df x hx)).sub ((dd x hx).smul (af x hx)), ?_⟩
  intro h v c m z e
  refine ⟨mul_ne_zero (mul_ne_zero (he e).1 (he e).1) (e.dets a).1, ?_⟩
  -- Differentiate D*w=c^k*f along J • (0,1).
  have l := (e.cleared a (0, 1) ad).smul (Dx.fderiv (hd e.rep) _)
  have r := (e.cleared a (0, 1) af).const_smul (c ^ k)
  have dh := l.eq.symm.trans (r.congr_of_eventuallyEq
    ((e.near a).mono fun _ hu => (he hu).2)).eq
  simp only [dy, pow_succ]
  vector [dh, (he e).2]

private lemma lifts_jet (n : ℕ) : Lifts A (fun m => jet m n) := by
  induction n with
  | zero =>
    simp only [jet]
    exact lifts_dy a (lifts_vel a) fun _ _ _ _ r =>
      (analytic_vel (r.analytic a) (r.special a).self_of_nhds.unit).differentiableAt
  | succ n ih =>
    simp only [jet]
    exact lifts_dy a ih fun _ _ _ _ r =>
      (analytic_jet (r.analytic a) (r.special a).self_of_nhds.unit n).differentiableAt

private structure Detector (A : Atlas) (τ : Test) (f : ℝ × Plane → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f A.dom
  regular : ∀ {x}, f x ≠ 0 → J A x ≠ 0
  detects : ∀ {h p m z}, Represents A h p m z → (f (h, p) ≠ 0 ↔ assay τ m z ≠ 0)

private lemma detector (τ : Test) : ∃ f, Detector A τ f := by
  choose k D g ad ag he using fun n => lifts_jet a n
  refine ⟨fun x => J A x * score τ (fun n => g n x), ?_, ?_, ?_⟩
  · intro x hx
    exact (an_J a x hx).mul
      (contDiff_score (v := fun x n => g n x) (fun n => (ag n x hx).contDiffAt) τ).analyticAt
  · exact fun h => left_ne_zero_of_mul h
  · intro h p m z r
    obtain ⟨v, c, e, rfl⟩ := rep_edge.mp r
    unfold assay
    rw [mul_ne_zero_iff, and_iff_right (e.dets a).1]
    constructor
    · refine score_ne_of_smul τ fun n => ⟨(c ^ k n)⁻¹ * D n (h, v z), ?_⟩
      rw [mul_smul, (he n e).2, inv_smul_smul₀ (pow_ne_zero _ e.nz)]
    · refine score_ne_of_smul τ fun n => ⟨(D n (h, v z))⁻¹ * c ^ k n, ?_⟩
      rw [mul_smul, ← (he n e).2, inv_smul_smul₀ (he n e).1]

/-! ### Propagation -/

omit a in
private lemma frequent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x y : E} (hf : AnalyticOnNhd ℝ f s)
    (hy : y ∈ connectedComponentIn s x) (hn : f y ≠ 0) :
    ∃ᶠ u in 𝓝 x, f u ≠ 0 := by
  by_contra! h
  have hx := connectedComponentIn_nonempty_iff.mp ⟨_, hy⟩
  have an := hf.mono (connectedComponentIn_subset s x)
  exact hn (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) h hy)

omit a in
/-- A specific curvature test is somewhere nonzero in the patch. -/
private def Lit (A : Atlas) (τ : Test) (h : ℝ) (p : Plane) : Prop :=
  ∃ q ∈ A.patch h p, ∃ m z, Represents A h q m z ∧ assay τ m z ≠ 0

omit a in
private lemma Lit.patch (l : Lit A τ h p) (hq : q ∈ A.patch h p) :
    Lit A τ h q := by
  unfold Lit Atlas.patch
  rw [← connectedComponentIn_eq hq]
  exact l

/-- At a regular edge in a lit patch, the test cannot vanish identically
as a germ. -/
private lemma Lit.freq (l : Lit A τ h p) (r : Represents A h p m z) :
    ∃ᶠ u in 𝓝 z, assay τ m u ≠ 0 := by
  obtain ⟨f, d⟩ := detector a τ
  obtain ⟨q, hq, _, _, rq, ne⟩ := l
  obtain ⟨v, c, e, rfl⟩ := rep_edge.mp r
  have an : AnalyticOnNhd ℝ (fun x => f (h, x)) {x | (h, x) ∈ A.dom} :=
    fun x hx => (d.analytic _ hx).comp (analyticAt_const.prod analyticAt_id)
  have hf := frequent an hq ((d.detects rq).mpr ne)
  rw [← e.map_nhds a, frequently_map] at hf
  exact (hf.and_eventually (e.near a)).mono fun _ hh => (d.detects hh.2.rep).mp hh.1

private def dil (ρ : ℝ) (p : Plane) : Plane := (Real.sqrt ρ * p.1, p.2)

private lemma scaled_assay (r : Represents A h p m z) (hn : assay τ m z ≠ 0)
    {ρ : ℝ} (hp : 0 < ρ) :
    ∃ n, Represents A (h / ρ) (dil ρ p) n z ∧ assay τ n z ≠ 0 := by
  let n (u : Plane) := stretch ρ * m u * (stretch ρ)⁻¹
  refine ⟨n, ?_, ?_⟩
  · obtain ⟨v, c, e, rfl⟩ := rep_edge.mp r
    obtain ⟨b, hb⟩ := e.vert
    refine ⟨(a.scale e.dom _ hp).1, fun u => dil ρ (v u), Real.sqrt ρ * c, Real.sqrt ρ • b,
      mul_ne_zero (Real.sqrt_pos.mpr hp).ne' e.nz, rfl,
      (e.diff.fst.const_mul _).prodMk e.diff.snd, ?_⟩
    filter_upwards [e.near a, hb, e.tran] with u e hb ht
    obtain ⟨_, hv, hm⟩ := a.scale e.dom _ hp
    unfold n dil
    rw [hv, hm, hb, ht, smul_add, smul_smul]
    exact ⟨rfl, rfl⟩
  · have s := stretch_unit hp
    have change : Change m n (fun _ => (stretch ρ)⁻¹) (fun _ => stretch ρ) z :=
      ⟨contDiffAt_const, contDiffAt_const, s.inv, s, .of_forall (fun _ => rfl)⟩
    rw [change.assay_eq (r.analytic a).contDiffAt (r.special a), s.inv_inv]
    exact mul_ne_zero (adjDet_ne s (stretch_spin _)) hn

/-- The variable-energy witness is detectable already in a fixed
negative-energy slice. -/
private theorem lit_of_witness (w : Witness A h p) (hh : h < 0) :
    ∃ τ, Lit A τ h p := by
  obtain ⟨_, _, m, z, hc, r, hs⟩ := w
  obtain ⟨τ, he⟩ := hs.exists_score (jet_mem (r.special a))
  obtain ⟨f, d⟩ := detector a τ
  have hf := frequent d.analytic hc ((d.detects r).mpr he)
  have hp := connectedComponentIn_nonempty_iff.mp ⟨_, hc⟩
  have hpatch : A.patch h p ∈ 𝓝 p := by
    have hs : IsOpen {x | (h, x) ∈ A.dom} :=
      a.isOpen.preimage (continuous_const.prodMk continuous_id)
    exact hs.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)
  have hs : Tendsto (fun x => dil (x.1 / h) x.2) (𝓝 (h, p)) (𝓝 p) := by
    have c : ContinuousAt (fun x => dil (x.1 / h) x.2) (h, p) :=
      (((continuousAt_fst.div_const h).sqrt).mul continuousAt_snd.fst).prodMk continuousAt_snd.snd
    simpa only [dil, div_self hh.ne, Real.sqrt_one, one_mul] using c.tendsto
  obtain ⟨⟨k, q⟩, hne, hq, hk, patch⟩ :=
    (hf.and_eventually (Filter.Eventually.and (a.isOpen.mem_nhds hp)
      ((continuousAt_fst.eventually (gt_mem_nhds hh)).and (hs.eventually hpatch)))).exists
  obtain ⟨m, z, r⟩ := represents a hq (d.regular hne)
  change k < 0 at hk
  obtain ⟨n, rn, hn⟩ := scaled_assay a r ((d.detects r).mp hne) (div_pos_of_neg_of_neg hk hh)
  rw [show k / (k / h) = h by vector [hk]] at rn
  exact ⟨τ, _, patch, n, z, rn, hn⟩

/-! ### Bridges -/

variable {M : ℝ → Plane → Mat}

private lemma gauge {n : Plane → Mat} (r : Represents A h p m z)
    (g : GaugeAt n m z) :
    Special (n z) ∧ assay τ n z = assay τ m z := by
  obtain ⟨b, c, hb, hc, he⟩ := g
  obtain ⟨sb, sc, e⟩ := he.self_of_nhds
  have s := r.special a
  have change : Change m n b c z :=
    ⟨hb, hc, sb.unit, sc.unit, he.mono fun _ h => h.2.2⟩
  exact ⟨e.symm ▸ (sc.mul s.self_of_nhds).mul sb,
    change.gauge sb (r.analytic a).contDiffAt s τ⟩

variable [QALaws]

/-- Rigidity rules out flatness of the test on a lit bridge side. -/
private lemma not_flat (bs : BridgeSide A h p M z) (l : Lit A τ h p) :
    ¬ Flat (testCurve τ M) z := by
  intro flat
  obtain ⟨Q, ⟨_, qa⟩, hb⟩ := bs
  have sub : plus z ≤ qaNhds z := by
    rw [qa_prod]
    exact prod_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) le_rfl
  have sp : Special (Q 0 z) := by
    apply isClosed_special.mem_of_tendsto
      (qa.continuousWithinAt.tendsto.mono_left sub)
    filter_upwards [hb]
    rintro _ ⟨_, _, _, r⟩
    exact (r.special a).self_of_nhds
  have eq : ∀ᶠ x in plus z, testCurve τ M x = testCurve τ Q x := by
    filter_upwards [hb]
    rintro x ⟨g, _, _, r⟩
    exact (gauge a r g).2
  have zero : ∀ᶠ x in plus z, testCurve τ Q x = 0 := by
    refine ((assay_qa qa sp.unit τ).unique ?_).filter_mono sub
    filter_upwards [plus_near eq, flat.near] with y he f n
    exact (f.bigO n).congr' (plus_line.eventually he) .rfl
  obtain ⟨_, hs, _, hy, he⟩ := eventually_prod_iff.mp (hb.and zero)
  obtain ⟨s, hs⟩ := hs.exists
  obtain ⟨_, _, patch, r⟩ := (he hs hy.self_of_nhds).1
  exact ((l.patch patch).freq a r) (hy.mono fun _ hy hn => hn (he hs hy).2)

/-- Coming out the other side: the nonflat test must persist. -/
private lemma crosses (hs : SmoothGerm M z)
    (bs : BridgeSide A h p (fun s => M (-(s ^ 2))) z)
    (l : Lit A τ h p) :
    CAt ∞ (testCurve τ (fun s => M (s ^ 2))) (0, z) ∧
      ¬ Flat (testCurve τ (fun s => M (s ^ 2))) z := by
  have hu : Special (M 0 z) := by
    obtain ⟨_, _, hb⟩ := bs
    have ts : Tendsto (fun s : ℝ => (-(s ^ 2), z)) (𝓝[>] 0) (𝓝 (0, z)) := by
      have ht := tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      simpa using (ht.pow 2).neg.prodMk_nhds (tendsto_const_nhds (x := z))
    apply isClosed_special.mem_of_tendsto
      ((show CAt ∞ (uncurry M) (0, z) from hs).continuousAt.tendsto.comp ts)
    filter_upwards [plus_line.eventually hb]
    rintro _ ⟨g, _, _, r⟩
    exact (gauge (τ := τ) a r g).1
  have fm : Family M z := ⟨hs, hu.unit⟩
  have c := fm.smooth_test τ
  constructor
  · let Φ (x : ℝ × Plane) := (x.1 ^ 2, x.2)
    have e : Φ (0, z) = (0, z) := by simp [Φ]
    rw [← e] at c
    exact c.comp (f := Φ) _ ((cAt_fst.pow 2).prodMk cAt_snd)
  · exact fun bad => not_flat a bs l (Flat.of_sq c bad).neg_sq

private lemma through (t : Travel A h p q) (l : Lit A τ h p) : Lit A τ h q := by
  induction t with
  | patch h => exact l.patch h
  | across hs before after =>
    obtain ⟨c, n⟩ := crosses a hs before l
    obtain ⟨_, _, hb⟩ := after
    by_contra hq
    refine n (Flat.of_zero c ?_)
    filter_upwards [hb]
    rintro _ ⟨g, p, patch, r⟩
    exact (gauge a r g).2.trans (by
      by_contra h
      exact hq ⟨p, patch, _, _, r, h⟩)
  | trans _ _ ih jh => exact jh (ih l)

omit a in
/-- What we bring back to the parabolic dock from the excursion to
positive energy. A nonflat score plus two capping edges. -/
@[expose] public def Prize (P : Dock) : Prop :=
  ∃ z l F L R τ, 0 < z.1 ∧ 0 < z.2 ∧ Odd l ∧
    Scaled P l F z ∧ Scaled P l L (0, 1) ∧ Scaled P l R (1, 0) ∧
    ¬ Flat (testCurve τ (fun s u => (F (s ^ 2) u).2)) z

public theorem prize {P : Dock} (hh : h < 0) (w : Witness A h p)
    (path : PathToDock A h p P) : Prize P := by
  obtain ⟨τ, l⟩ := lit_of_witness a w hh
  obtain ⟨q, z, k, F, L, R, t, x, y, o, b, f, hl, hr⟩ := path
  exact ⟨z, k, F, L, R, τ, x, y, o, f, hl, hr, (crosses (M := fun t u => (F t u).2) a
    (f.1.mono fun _ h => h.snd) b (through a t l)).2⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
