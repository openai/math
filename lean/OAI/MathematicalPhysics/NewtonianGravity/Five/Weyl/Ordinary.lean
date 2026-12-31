module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Heis
public import OAI.MathematicalPhysics.NewtonianGravity.Five.System.Classical
import OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.CAt

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl

open MeasureTheory Filter Function Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate FastNormed FastWave

section

section Amplitudes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Amplitude with projected support in a tube and definite parity (σ = ±1). -/
structure Amplitude (C : Set (ST E)) (σ : ℂ) (a : More E → ℂ) : Prop where
  nice : Nice a
  vanish (q) : q.1 ∉ C → a q = 0
  parity (z d) : a (z, -d) = σ * a (z, d)

variable {C : Set (ST E)} {σ : ℂ} {a b : More E → ℂ}

lemma Amplitude.zero : Amplitude C σ (fun _ => 0) :=
  ⟨Nice.zero, fun _ _ => rfl, fun _ _ => (mul_zero _).symm⟩

lemma Amplitude.add (ha : Amplitude C σ a) (hb : Amplitude C σ b) :
    Amplitude C σ (fun q => a q + b q) :=
  ⟨ha.nice.add hb.nice, fun q h => by rw [ha.vanish q h, hb.vanish q h, add_zero],
    fun z d => by rw [ha.parity, hb.parity, mul_add]⟩

lemma Amplitude.mul (ha : Amplitude C σ a) (c : ℂ) :
    Amplitude C σ (fun q => c * a q) :=
  ⟨ha.nice.mul_left contDiff_const, fun q h => by rw [ha.vanish q h, mul_zero],
    fun z d => by rw [ha.parity, mul_left_comm]⟩

lemma Amplitude.sum {ι : Type} [Fintype ι] {a : ι → More E → ℂ}
    (ha : ∀ i, Amplitude C σ (a i)) : Amplitude C σ (fun q => ∑ i, a i q) :=
  ⟨Nice.sum (fun i => (ha i).nice) _, fun q h =>
    Finset.sum_eq_zero (fun i _ => (ha i).vanish q h), fun z d => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (ha i).parity z d)⟩

lemma Amplitude.D (ha : Amplitude C σ a) (hc : IsClosed C) (v : ST E) :
    Amplitude C σ (fun q => fderiv ℝ a q (v, 0)) := by
  have hs : tsupport a ⊆ Prod.fst ⁻¹' C := closure_minimal
    (fun q h => by by_contra hz; exact h (ha.vanish q hz)) (hc.preimage continuous_fst)
  refine ⟨ha.nice.D _, fun q h => ?_, fun z d => ?_⟩
  · by_contra hn
    exact h (hs (d_mem hn))
  · have eqn : fderiv ℝ (fun z => a (z, -d)) z v =
        fderiv ℝ (fun z => σ * a (z, d)) z v := by simp only [ha.parity]
    fd [ha.nice.smooth] at eqn
    exact eqn

lemma Amplitude.diag (ha : Amplitude C (-1) a) (z) : a (z, 0) = 0 := by
  have e := ha.parity z 0
  rw [neg_zero, neg_one_mul] at e
  linear_combination e / 2

/-- Scalar residual source on the tube. -/
def source (a : More E → ℂ) (z : ST E) := -a (z, 0)

lemma Amplitude.source (ha : Amplitude C σ a) (hc : IsClosed C) :
    Nice (source a) ∧ tsupport (source a) ⊆ C := by
  have n : Nice (fun z => a (z, 0)) :=
    ha.nice.comp (by cd) Prod.fst continuous_fst (fun _ => rfl)
  refine ⟨⟨n.smooth.neg, n.compact.neg⟩, closure_minimal (fun z hz => ?_) hc⟩
  by_contra hn
  exact hz (by rw [Weyl.source, ha.vanish (z, 0) hn, neg_zero])

lemma hdmd_vanish (ha : Amplitude C σ a) (hc : IsClosed C)
    {z} (hz : z ∉ C) (d : E) : hdmd a (z, d) = 0 := by
  have hi (w : More E) (he : w.1 = z) : fderiv ℝ a w = 0 := by
    have hn : a =ᶠ[𝓝 w] fun _ => 0 := by
      have ho : IsOpen (Prod.fst ⁻¹' Cᶜ : Set (More E)) :=
        hc.isOpen_compl.preimage continuous_fst
      exact mem_of_superset (ho.mem_nhds (show w.1 ∉ C from he.symm ▸ hz))
        (fun x h => ha.vanish x h)
    rw [hn.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have h (t : ℝ) : fderiv ℝ a ((AffineMap.lineMap (z, 0) (z, d)) t) = 0 :=
    hi _ (by simp [AffineMap.lineMap_apply])
  simp only [hdmd, secantL, h, intervalIntegral.integral_zero, ContinuousLinearMap.zero_comp]

variable [FiniteDimensional ℝ E]

lemma Amplitude.cutoff (ha : Amplitude C σ a) :
    ∃ k : E → ℂ, IsCutoff k ∧ ∀ q, k q.2 * a q = a q := by
  obtain ⟨r, hr⟩ := (ha.nice.compact.image continuous_snd).isBounded.subset_closedBall 0
  have hp : 0 < max 1 r := lt_max_of_lt_left one_pos
  obtain ⟨k, hk, -, h⟩ := exists_cutoff (E := E) hp (lt_add_one _)
  refine ⟨k, hk, fun q => ?_⟩
  by_cases hq : a q = 0
  · rw [hq, mul_zero]
  have h1 := hr ⟨q, subset_tsupport a hq, rfl⟩
  rw [h q.2 (Metric.closedBall_subset_closedBall (le_max_right _ _) h1), one_mul]

omit [FiniteDimensional ℝ E] in
def coeff (σ : ℂ) (a : More E → ℂ) (k : E → ℂ) (v : E) (q : More E) : ℂ :=
  k q.2 / 2 * (hdmd a q v - σ * hdmd a (q.1, -q.2) v)

variable {k : E → ℂ}

omit [FiniteDimensional ℝ E] in
lemma coeff_ok (ha : Amplitude C σ a) (hc : IsCompact C)
    (hσ : σ^2 = 1) (hk : IsCutoff k) (v : E) :
    Amplitude C (-σ) (coeff σ a k v) := by
  have hz (q : More E) (h : q.1 ∉ C) : coeff σ a k v q = 0 := by
    obtain ⟨z, d⟩ := q
    simp only [coeff, hdmd_vanish ha hc.isClosed (show z ∉ C from h), zero_apply,
      mul_zero, sub_zero]
  have hd : ContDiff ℝ ∞ (hdmd a) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_hdmd (fun _ _ => ha.nice.smooth.contDiffAt) (by simp)
  refine ⟨⟨?_, ?_⟩, hz, fun z d => ?_⟩
  · unfold coeff; cd [hk.nice.smooth, hd]
  · refine .of_support_subset_isCompact (hc.prod hk.nice.compact) (fun q h => ⟨?_, ?_⟩)
    · by_contra hn; exact h (hz q hn)
    · apply subset_tsupport k
      intro he; exact h (by rw [coeff, he, zero_div, zero_mul])
  · simp only [coeff, neg_neg, hk.even]
    linear_combination -(k d / 2) * hdmd a (z, -d) v * hσ

lemma project (L : E →L[ℝ] ℂ) (d : E) :
    ∑ i, (⟪d, basis E i⟫_ℝ : ℂ) * L (basis E i) = L d := by
  simp_rw [← Complex.real_smul, ← map_smul, ← map_sum, real_inner_comm _ d]
  rw [(basis E).sum_repr']

lemma decomp (ha : Amplitude C σ a) (hσ : σ^2 = 1)
    (hk : ∀ q, k q.2 * a q = a q) (z d) (hz : a (z, 0) = 0) :
    a (z, d) = ∑ i, (⟪d, basis E i⟫_ℝ : ℂ) * coeff σ a k (basis E i) (z, d) := by
  have e (v) : hdmd a (z, v) v = a (z, v) := by
    rw [hdmd_apply (fun _ _ => ha.nice.smooth.contDiffAt) (by simp), hz, sub_zero]
  have f := e (-d)
  rw [map_neg, ha.parity, neg_eq_iff_eq_neg] at f
  have distr (w : ℂ) (e : E) :
      w * coeff σ a k e (z, d) =
      k d / 2 * (w * hdmd a (z, d) e - σ * (w * hdmd a (z, -d) e)) := by
    simp only [coeff]; ring
  simp_rw [distr, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, project, f, e]
  have eqn : k d * a (z, d) = a (z, d) := hk (z, d)
  linear_combination -eqn - k d / 2 * a (z, d) * hσ

variable [MeasurableSpace E] [BorelSpace E]

lemma ampMid_add (ha : Nice a) (hb : Nice b) (h : ℝ) (w : ST E) :
    ampMid h (fun q => a q + b q) w = ampMid h a w + ampMid h b w :=
  osc_add ((nice_atMid ha).slice w) ((nice_atMid hb).slice w) _ _

lemma ampMid_mul (c : ℂ) (a : More E → ℂ) (h : ℝ) (w : ST E) :
    ampMid h (fun q => c * a q) w = c * ampMid h a w :=
  osc_mul c (atMid a w) _ _

lemma ampMid_ibp (ha : Nice a) {h : ℝ} (hh : 0 < h)
    (w : ST E) (v : E) :
    (⟪w.2.2, v⟫_ℝ : ℂ) * ampMid h a w =
      Complex.I * h * ampMid h (fun q => fderiv ℝ a q (vy v, 0)) w := by
  have eqn (p) :
      fderiv ℝ (atMid a w) p v = atMid (fun q => fderiv ℝ a q (vy v, 0)) w p := by
    unfold atMid vy
    fd lhs [ha.smooth]
  have t : Nice (atMid a w) := (nice_atMid ha).slice w
  rw [ampMid, osc_ibp t hh]
  simp_rw [eqn]; rfl

/-- Divide the kernel by h at the expense of changing amplitude. -/
lemma Amplitude.reduce (ha : Amplitude C σ a) (hc : IsCompact C) (hσ : σ^2 = 1)
    {J : Set ℝ} (hz : ∀ z : ST E, z.1 ∈ J → a (z, 0) = 0) :
    ∃ b, Amplitude C (-σ) b ∧ ∀ (h : ℝ), 0 < h → ∀ w : ST E, w.1 ∈ J →
      ampMid h a w = h * ampMid h b w := by
  obtain ⟨k, hk, e⟩ := ha.cutoff
  let f i := coeff σ a k (basis E i)
  have nf i : Amplitude C (-σ) (f i) := coeff_ok ha hc hσ hk _
  let g := fun i q => fderiv ℝ (f i) q (vy (basis E i), 0)
  have ng i : Amplitude C (-σ) (g i) := (nf i).D hc.isClosed _
  refine ⟨_, (Amplitude.sum ng).mul Complex.I, fun h hh w hw => ?_⟩
  let u i : ℂ := ⟪w.2.2, basis E i⟫_ℝ
  have eqn : atMid a w = fun p => ∑ i, u i * atMid (f i) w p :=
    funext fun p => decomp ha hσ e _ _ (hz _ hw)
  calc
    ampMid h a w = ∑ i, u i * ampMid h (f i) w := by
      simp_rw [ampMid, eqn]
      have n i : Nice (fun p => u i * atMid (f i) w p) :=
        ((nice_atMid (nf i).nice).slice w).mul_left contDiff_const
      rw [osc_sum n]
      simp_rw [osc_mul]
    _ = Complex.I * h * ∑ i, ampMid h (g i) w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => ampMid_ibp (nf i).nice hh w _)
    _ = _ := by
      have n i : Nice (atMid (g i) w) := (nice_atMid (ng i).nice).slice w
      have eqn' : ampMid h (fun q => ∑ i, g i q) w = ∑ i, ampMid h (g i) w :=
        osc_sum n _ _
      rw [ampMid_mul, eqn', mul_comm Complex.I, mul_assoc]

end Amplitudes

/-! ### Potential secant -/

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure IsSecant (W : E → ℝ) (s : E × E → E) : Prop where
  smooth : ContDiff ℝ ∞ s
  even (x d) : s (x, -d) = s (x, d)
  eqn (x d) : potDiff W x d = ⟪d, s (x, d)⟫_ℝ
  zero (x v) : ⟪s (x, 0), v⟫_ℝ = fderiv ℝ W x v

lemma exists_secant [CompleteSpace E] {W : E → ℝ} (hw : ContDiff ℝ ∞ W) :
    ∃ s, IsSecant W s := by
  let R : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hr (a) (v) : ⟪R a, v⟫_ℝ = a v := InnerProductSpace.toDual_symm_apply
  let f := fun p : E × E => R (secantL W p.1 p.2)
  have df : ContDiff ℝ ∞ f :=
    R.contDiff.comp (contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffAt_secantL (fun _ _ => hw.contDiffAt) (by simp))
  have he x y : ⟪f (x, y), y-x⟫_ℝ = W y - W x :=
    (hr _ _).trans (secantL_apply (fun _ _ => hw.contDiffAt) (by simp))
  let g := fun p : E × E => (2:ℝ)⁻¹ • (f p + f (p.2, p.1))
  have dg : ContDiff ℝ ∞ g :=
    contDiff_const.smul (df.add (df.comp (by cd)))
  have eqn x y : ⟪g (x, y), y-x⟫_ℝ = W y - W x := by
    simp only [g, real_inner_smul_left, inner_add_left, he]
    rw [← neg_sub x y, inner_neg_right, he]; ring
  let m := fun p : E × E => (p.1 - (2:ℝ)⁻¹ • p.2, p.1 + (2:ℝ)⁻¹ • p.2)
  refine ⟨g ∘ m, dg.comp (by unfold m; cd), fun x d => ?_, fun x d => ?_, fun x v => ?_⟩
  · simp only [Function.comp_apply, m, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, g]
    rw [add_comm]
  · simp only [Function.comp_apply, m, potDiff]
    rw [real_inner_comm, ← eqn,
      show x + (2:ℝ)⁻¹ • d - (x - (2:ℝ)⁻¹ • d) = d by module]
  · simp only [Function.comp_apply, m, smul_zero, sub_zero, add_zero, g]
    rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [f, hr, secantL_self]

/-! ### The residual step -/

/-- Compatibility of cutoff and smooth potential replacement with the tube C.
`F` is the true force. -/
structure Buffer (C : Set (ST E)) (V : E → ℝ) (F : E → E)
    (c : E → ℂ) (W : E → ℝ) : Prop where
  cutoff : IsCutoff c
  nice : Nice W
  gradient (z) : z ∈ C → ∀ v, ⟪F z.2.1, v⟫_ℝ = fderiv ℝ W z.2.1 v
  agree (t x y p) : (t, mid x y, p) ∈ C → x-y ∈ tsupport c →
    V x = W x ∧ V y = W y

variable {C : Set (ST E)} {V W : E → ℝ} {F : E → E} {c : E → ℂ}
  {b : ST E → ℂ} {s : E × E → E}

/-- Material derivative for Egorov. -/
def transport (F : E → E) (b : ST E → ℂ) (z : ST E) :=
  fderiv ℝ b z (1, -z.2.2, -F z.2.1)

lemma amp_principal (hb : Nice b) (hb' : tsupport b ⊆ C)
    (hc : IsCutoff c) (hs : IsSecant W s) :
    Amplitude C 1 (principal c b s) := by
  refine ⟨nice_principal hc.nice hb hs.smooth,
    fun q hq => by by_contra hn; exact hq (hb' (principal_mem hn)), ?_⟩
  intro z d
  simp only [principal, hc.even, hs.even, one_mul]

lemma principal_diag (buf : Buffer C V F c W) (hs : IsSecant W s)
    (hb' : tsupport b ⊆ C) (z : ST E) :
    principal c b s (z, 0) = transport F b z := by
  simp only [principal, buf.cutoff.one.self_of_nhds, one_mul, transport]
  by_cases hz : z ∈ C
  · rw [show s (z.2.1, 0) = F z.2.1 by
      exact ext_inner_right ℝ fun v => (hs.zero _ v).trans (buf.gradient z hz v).symm]
  · have e v : fderiv ℝ b z v = 0 := by
      by_contra hn; exact hz (hb' (d_mem hn))
    exact (e _).trans (e _).symm

variable [FiniteDimensional ℝ E]

lemma amp_fringe (hb : Nice b) (hb' : tsupport b ⊆ C) (hc : IsCutoff c) :
    Amplitude C (-1) (fringe c b) := by
  refine ⟨nice_fringe hc.nice hb,
    fun q hq => by by_contra hn; exact hq (hb' (fringe_mem hn)), ?_⟩
  intro z d
  have e (v) : fderiv ℝ c (-d) v = -fderiv ℝ c d v := by
    have h : fderiv ℝ (fun d => c (-d)) d v = fderiv ℝ c d v := by rw [funext hc.even]
    fd lhs [hc.nice.smooth] at h
    rw [map_neg, neg_eq_iff_eq_neg] at h
    exact h
  simp only [fringe, e, neg_mul, one_mul, Finset.sum_neg_distrib]

variable [MeasurableSpace E] [BorelSpace E] {r : More E → ℂ} {J : Set ℝ}

lemma stepP (hc : IsCompact C) (buf : Buffer C V F c W)
    (hb : Nice b) (hb' : tsupport b ⊆ C) (hr : Amplitude C 1 r)
    (ht : ∀ z : ST E, z.1 ∈ J → transport F b z = source r z) :
    ∃ r', Amplitude C 1 r' ∧ ∀ h, 0 < h → ∀ w : ST E, w.1 ∈ J →
      P h W (ampMid h (cut c b)) w =
        (h:ℂ)^2 * ampMid h r' w - ampMid h r w := by
  obtain ⟨s, hs⟩ := exists_secant buf.nice.smooth
  have ap := amp_principal hb hb' buf.cutoff hs
  have af := amp_fringe hb hb' buf.cutoff
  have hz (z : ST E) (h : z.1 ∈ J) : principal c b s (z, 0) + r (z, 0) = 0 := by
    rw [principal_diag buf hs hb', ht z h, source, neg_add_cancel]
  obtain ⟨u, hu, eu⟩ := (ap.add hr).reduce hc (one_pow _) hz
  have hd := hu.add (af.mul Complex.I)
  obtain ⟨r', hr', er⟩ := hd.reduce (J := J) hc (by norm_num) (fun z _ => hd.diag z)
  rw [neg_neg] at hr'
  refine ⟨r', hr', fun h hh w hw => ?_⟩
  rw [P_cut hh buf.cutoff hb hs.smooth hs.eqn]
  have e := eu h hh w hw
  rw [ampMid_add ap.nice hr.nice] at e
  rw [pow_two, mul_assoc (h:ℂ), ← er h hh w hw, ampMid_add hu.nice (af.mul _).nice, ampMid_mul]
  linear_combination e

lemma cut_agree (buf : Buffer C V F c W)
    (hb : tsupport b ⊆ C) (h : ℝ) {z : ST E} (hn : ampK h (cut c b) z ≠ 0) :
    V z.2.1 = W z.2.1 ∧ V z.2.2 = W z.2.2 := by
  obtain ⟨t, x, y⟩ := z
  obtain ⟨p, hp⟩ := osc_ne hn
  change c (x-y) * b (t, mid x y, p) ≠ 0 at hp
  exact buf.agree t x y p (hb (subset_tsupport b (right_ne_zero_of_mul hp)))
    (subset_tsupport c (left_ne_zero_of_mul hp))

def ampOp (h : ℝ) (A : More E → ℂ) (t : ℝ) : OpSpace E :=
  kernelOp (slice (ampK h A) t)

/-- One link in a telescoping sequence of Heisenberg derivatives. -/
def Link (V : E → ℝ) (c : E → ℂ) (J : Set ℝ) (b : ST E → ℂ)
    (r r' : More E → ℂ) : Prop :=
  ∀ (h : ℝ), 0 < h → Hamilton.WellPosed V h → ∀ t ∈ J,
    Heis (Hamilton.graph V h) (Hamilton.evolution V h) t (ampOp h (cut c b))
      ((h:ℂ)^2 • ampOp h r' t - ampOp h r t)

lemma Buffer.link (buf : Buffer C V F c W) (hc : IsCompact C)
    (hb : Nice b) (hb' : tsupport b ⊆ C) (hr : Amplitude C 1 r)
    (ht : ∀ z : ST E, z.1 ∈ J → transport F b z = source r z) :
    ∃ r', Amplitude C 1 r' ∧ Link V c J b r r' := by
  obtain ⟨r', hr', e⟩ := stepP hc buf hb hb' hr ht
  refine ⟨r', hr', fun h hh wp t hj => ?_⟩
  have n := buf.cutoff.cut hb
  have d := heis_kernel hh wp buf.nice (nice_ampK n h) (nice_ampMid n h) rfl
    (fun _ => cut_agree buf hb' h) t
  have eqn : (fun z => P h W (ampMid h (cut c b)) (center (t, z))) =
      (h:ℂ)^2 • slice (ampK h r') t - slice (ampK h r) t :=
    funext fun z => e h hh (center (t, z)) hj
  have k := (nice_ampK hr'.nice h).kernel t
  rw [eqn, kernelOp_sub (k.smul _) ((nice_ampK hr.nice h).kernel t), kernelOp_smul k] at d
  exact d

end

/-! ### Telescoping the expansion -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The truncated series of Weyl operators in the ordinary expansion. -/
@[expose] public def series (h : ℝ) (b : ℕ → ST E → ℂ) (m : ℕ) (t : ℝ) : OpSpace E :=
  ∑ j ∈ Finset.range m, (h:ℂ)^(2*j) • Op h (slice (b j) t)

def seriesCut (h : ℝ) (c : E → ℂ) (b : ℕ → ST E → ℂ)
    (m : ℕ) (t : ℝ) : OpSpace E :=
  ∑ j ∈ Finset.range m, (h:ℂ)^(2*j) • ampOp h (cut c (b j)) t

/-- All-orders Egorov estimate on ordinary paths. This uses `U(-t)` on the
left (= adjoint of `U(t)`), and is uniform for times t in J. -/
@[expose] public def OrdinaryError (V : E → ℝ) (a : E × E → ℂ)
    (J : Set ℝ) (b : ℕ → ST E → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, ∀ t ∈ J,
    ‖rot (Hamilton.evolution V h) (-t) (Op h a) - series h b m t‖ ≤ C * h^(2*m)

lemma kernel_zero : kernelOp (0 : E × E → ℂ) = 0 := by
  have k : IsKernel (0 : E × E → ℂ) := compact_kernel continuous_const HasCompactSupport.zero
  simpa only [sub_self] using kernelOp_sub k k

lemma ampOp_zero (h t : ℝ) : ampOp h (0 : More E → ℂ) t = 0 := by
  rw [ampOp, ← kernel_zero]
  congr 1
  funext z
  simp only [slice, ampK, ampMid, osc, atMid, Pi.zero_apply, mul_zero, integral_zero]

lemma Op_zero (h : ℝ) : Op h (0 : E × E → ℂ) = 0 := by
  rw [Op, ← kernel_zero]
  congr 1
  funext z
  simp only [kernel, osc, Pi.zero_apply, mul_zero, integral_zero]

variable {V : E → ℝ} {a : E × E → ℂ} {c : E → ℂ}
  {b : ℕ → ST E → ℂ} {r : ℕ → More E → ℂ} {J : Set ℝ}

/-- Initial values for the transport equations. -/
def seed (a : E × E → ℂ) : ℕ → E × E → ℂ
  | 0 => a
  | _+1 => 0

lemma series_zero (hb : ∀ j, slice (b j) 0 = seed a j)
    (h : ℝ) {m : ℕ} (hm : 0 < m) :
    series h b m 0 = Op h a := by
  obtain _|m := m
  · exact absurd hm (lt_irrefl _)
  rw [series, Finset.sum_range_succ']
  simp only [hb, seed, Op_zero, smul_zero, Finset.sum_const_zero, mul_zero,
    pow_zero, one_smul, zero_add]

lemma norm_series_sub (hc : IsCutoff c) (hb : ∀ j, Nice (b j)) (m N : ℕ) :
    ∃ C : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, ∀ t,
      ‖seriesCut h c b m t - series h b m t‖ ≤ C * h^N := by
  choose C _ hC using fun j => norm_cut (hb j) hc N
  refine ⟨∑ j ∈ Finset.range m, C j, fun h hh t => ?_⟩
  rw [seriesCut, series, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2))
    (hC j t h hh.1)

lemma heis_series (hr : r 0 = 0) (hl : ∀ j, Link V c J (b j) (r j) (r (j+1)))
    {h : ℝ} (hh : 0 < h) (wp : Hamilton.WellPosed V h) (m : ℕ) {t} (ht : t ∈ J) :
    Heis (Hamilton.graph V h) (Hamilton.evolution V h) t (seriesCut h c b m)
      ((h:ℂ)^(2*m) • ampOp h (r m) t) := by
  induction m with
  | zero =>
    rw [hr, ampOp_zero, smul_zero]
    unfold seriesCut; simp only [Finset.range_zero, Finset.sum_empty]
    exact Heis.zero
  | succ m ih =>
    have d := ih.add ((hl m h hh wp t ht).smul ((h:ℂ)^(2*m)))
    rw [← smul_add, add_sub_cancel, smul_smul, ← pow_add, ← Nat.mul_succ] at d
    unfold seriesCut
    simp only [Finset.sum_range_succ]
    exact d

lemma telescope (cv : Convex ℝ J) (h0 : 0 ∈ J) (hj : IsCompact J)
    (wp : ∀ h, 0 < h → Hamilton.WellPosed V h) (hc : IsCutoff c)
    (hb : ∀ j, Nice (b j)) (hb0 : ∀ j, slice (b j) 0 = seed a j)
    (hr : ∀ j, Nice (r j)) (hr0 : r 0 = 0)
    (hl : ∀ j, Link V c J (b j) (r j) (r (j+1))) :
    OrdinaryError V a J b := by
  obtain ⟨T, hT⟩ := hj.exists_bound_of_continuousOn continuous_id.continuousOn
  intro m hm
  obtain ⟨M, hM, hrm⟩ := (rapid_ampK (hr m)).norm_le
  obtain ⟨D, hD⟩ := norm_series_sub hc hb m (2*m)
  refine ⟨D + (T*M + D), fun h hh t ht => ?_⟩
  have g := wp h hh.1
  have bound (s) (_ : s ∈ J) :
      ‖(h:ℂ)^(2*m) • ampOp h (r m) s‖ ≤ h^(2*m)*M := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
    exact mul_le_mul_of_nonneg_left (hrm s h hh.1) (pow_nonneg hh.1.le _)
  have he := heis_bound g.isEvolution g.selfAdjoint cv h0
    (fun _ => heis_series hr0 hl hh.1 g m) bound ht
  rw [← series_zero hb0 h hm, add_mul, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (rot (Hamilton.evolution V h) (-t) (seriesCut h c b m 0)) _).trans (add_le_add ?_ ?_)
  · rw [← rot_sub]
    refine (rot_norm _ _).trans ?_
    rw [norm_sub_rev]
    exact hD h hh 0
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (seriesCut h c b m t) _).trans
      (add_le_add (he.trans ?_) (hD h hh t))
    rw [mul_comm T, mul_comm _ (h^(2*m)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT t ht) (mul_nonneg (pow_nonneg hh.1.le _) hM)

end

/-! ### Buffers -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : System E}

public lemma cutoff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {C O : Set W} (hc : IsCompact C) (ho : IsOpen O) (hi : C ⊆ O) :
    ∃ f : W → ℝ, Nice f ∧ tsupport f ⊆ O ∧ ∀ x ∈ C, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨f, hf, _, one, K, hK, hsub, hs⟩ := exists_bump hc ho hi
  exact ⟨f, ⟨hf, .of_support_subset_isCompact hK hs⟩,
    (closure_minimal hs hK.isClosed).trans hsub, one⟩

lemma nice_of_compact {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set X} (hc : IsCompact C) {f : X → Y} (hs : support f ⊆ C)
    (hd : ∀ x ∈ C, ContDiffAt ℝ ∞ f x) : Nice f := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, .of_support_subset_isCompact hc hs⟩
  by_cases hx : x ∈ C
  · exact hd x hx
  · refine contDiffAt_const (c := (0 : Y)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_contra hn
    exact hy (hs hn)

lemma buffer {C : Set (ST E)} (hc : IsCompact C) (hi : C ⊆ S.vf.domain) :
    ∃ c W, Buffer C S.pot S.force c W := by
  have hr : Prod.fst '' (Prod.snd '' C) ⊆ S.reg := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact S.vf.mem_dom (hi hz)
  have hc' := hc.image continuous_snd
  obtain ⟨f, hf, hs, one⟩ := cutoff (hc'.image continuous_fst) S.isOpen_reg hr
  let W x := f x * S.pot x
  have nw : Nice W :=
    nice_of_compact hf.compact
      (fun _ hn => subset_tsupport f (left_ne_zero_of_mul hn))
      (fun _ hx => hf.smooth.contDiffAt.mul (S.contDiffAt_pot (hs hx)))
  let G := {x | W x = S.pot x}
  have near (z : E × E) (hz : z ∈ Prod.snd '' C) : W =ᶠ[𝓝 z.1] S.pot := by
    filter_upwards [one _ ⟨z, hz, rfl⟩] with x hx
    unfold W; rw [hx, one_mul]
  obtain ⟨c, hc, m⟩ := exists_margin hc'
    (isOpen_interior (s := G) |>.preimage continuous_fst)
    (fun z hz => mem_interior_iff_mem_nhds.mpr (near z hz))
  refine ⟨c, W, hc, nw, fun z hz v => ?_, fun t x y p hm hd => ?_⟩
  · rw [(near _ ⟨z, hz, rfl⟩).fderiv_eq, S.fderiv_pot_apply (S.vf.mem_dom (hi hz))]
  · obtain ⟨hx, hy⟩ := m x y p ⟨_, hm, rfl⟩ hd
    exact ⟨Eq.symm (interior_subset hx : x ∈ G), Eq.symm (interior_subset hy : y ∈ G)⟩

/-! ### Change to terminal coordinates

Use the involution `(s, x) ↦ (-s, Φₛ x)`. On the other side time is negated
and characteristics are straight. Compact supports transport cleanly
within the domain.
-/

def flipTime (S : System E) (z : ST E) : ST E :=
  (-z.1, S.vf.flow z.1 z.2)

lemma flip_mem {z} (hz : z ∈ S.vf.domain) : flipTime S z ∈ S.vf.domain :=
  (S.vf.neg_pair hz).1

lemma flip_flip {z} (hz : z ∈ S.vf.domain) : flipTime S (flipTime S z) = z :=
  Prod.ext (neg_neg _) (S.vf.neg_pair hz).2

lemma flip_smooth {z} (hz : z ∈ S.vf.domain) :
    ContDiffAt ℝ ∞ (flipTime S) z :=
  contDiffAt_fst.neg.prodMk (S.vf.contDiffAt_flow
    (fun _ hx => (S.contDiffAt_field hx).contDiffWithinAt) hz)

variable {C : Set (ST E)} {f : ST E → ℂ}

open Classical in
def pull (S : System E) (f : ST E → ℂ) (z : ST E) : ℂ :=
  if z ∈ S.vf.domain then f (flipTime S z) else 0

lemma pull_eq {z} (hz : z ∈ S.vf.domain) :
    pull S f z = f (flipTime S z) := ite_eq_left hz

lemma pull_flip {z} (hz : z ∈ S.vf.domain) :
    pull S f (flipTime S z) = f z := by rw [pull_eq (flip_mem hz), flip_flip hz]

lemma nice_pull (hc : IsCompact C) (hi : C ⊆ S.vf.domain)
    (hd : ContDiff ℝ ∞ f)
    (hs : MapsTo (flipTime S) (support f) C) :
    Nice (pull S f) ∧ tsupport (pull S f) ⊆ C := by
  have h : support (pull S f) ⊆ C := by
    intro z hn
    by_cases hz : z ∈ S.vf.domain
    · have : f (flipTime S z) ≠ 0 := by rw [← pull_eq (f := f) hz]; exact hn
      exact flip_flip hz ▸ hs this
    · exact False.elim (hn (ite_eq_right hz))
  refine ⟨nice_of_compact hc h (fun z hz => ?_), closure_minimal h hc.isClosed⟩
  exact (hd.contDiffAt.comp z (flip_smooth (hi hz))).congr_of_eventuallyEq
    (mem_of_superset (S.vf.isOpen_domain.mem_nhds (hi hz)) fun _ => pull_eq)

/-- Transport along a flipped worldline uses minus the derivative in flipped coordinates. -/
lemma transport_path {b g : ST E → ℂ} (hb : Nice b) (he : b = pull S g)
    {s : ℝ} {x : E × E} (hz : (s, x) ∈ S.vf.domain) {w : ℂ}
    (hd : HasDerivAt (fun t => g (t, x)) (-w) s) :
    transport S.force b (flipTime S (s, x)) = w := by
  have e : (fun t => b (flipTime S (t, x))) =ᶠ[𝓝 s] fun t => g (t, x) := by
    rw [he]
    filter_upwards [(S.vf.isOpen_times x).mem_nhds hz] with t ht using pull_flip ht
  let z := flipTime S (s, x)
  have p : HasDerivAt (fun t => flipTime S (t, x))
      (-1, z.2.2, S.force z.2.1) s := by
    exact (hasDerivAt_id s).neg.prodMk (S.vf.hasDerivAt_flow hz)
  have d := (hb.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s p
  have eqn := d.unique (hd.congr_of_eventuallyEq e)
  rw [transport]
  apply neg_injective
  rw [← map_neg]
  simpa only [Prod.neg_mk, neg_neg] using eqn

/-! ### Transport in terminal coordinates -/

section Duhamel

omit [FiniteDimensional ℝ E]

variable {L : Set ℝ} {A : Set (E × E)} {θ : ℝ → ℝ} {g : E × E → ℂ}

def prim (θ : ℝ → ℝ) (g : E × E → ℂ) (f : ST E → ℂ) (z : ST E) : ℂ :=
  θ z.1 • (g z.2 - ∫ r in 0..z.1, f (r, z.2))

lemma prim_smooth (dθ : Nice θ) (dg : Nice g) (df : Nice f) :
    ContDiff ℝ ∞ (prim θ g f) := by
  apply (dθ.smooth.comp contDiff_fst).smul
  apply (dg.smooth.comp contDiff_snd).sub
  refine contDiff_iff_contDiffAt.mpr fun z =>
    contDiffAt_intervalIntegral_param contDiffAt_const contDiffAt_fst fun r _ => ?_
  exact df.smooth.contDiffAt.comp (z, r) (by cd)

omit [InnerProductSpace ℝ E] in
lemma prim_support (hθ : tsupport θ ⊆ L) (hg : support g ⊆ A)
    (hf : tsupport f ⊆ L ×ˢ A) :
    support (prim θ g f) ⊆ L ×ˢ A := by
  rintro ⟨s, x⟩ hn
  constructor
  · apply hθ
    apply subset_tsupport
    intro h
    exact hn (by simp only [prim, h, zero_smul])
  · by_contra hx
    have e : g x = 0 := not_ne_iff.mp fun h => hx (hg h)
    have d r : f (r, x) = 0 := not_ne_iff.mp fun h => hx (hf (subset_tsupport f h)).2
    exact hn (by simp only [prim, d, e, intervalIntegral.integral_zero, sub_zero, smul_zero])

lemma prim_deriv (df : Nice f) {s : ℝ}
    (one : ∀ᶠ t in 𝓝 s, θ t = 1) (x : E × E) :
    HasDerivAt (fun t => prim θ g f (t, x)) (-f (s, x)) s := by
  have c : Continuous (fun t => f (t, x)) :=
    df.cont.comp (continuous_id.prodMk continuous_const)
  refine ((c.integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub (g x)).congr_of_eventuallyEq ?_
  filter_upwards [one] with t ht
  simp only [prim, ht, one_smul]

end Duhamel

/-! ### Tube construction -/

variable {L J : Set ℝ} {a : E × E → ℂ} {θ : ℝ → ℝ}

structure Tube (S : System E) (a : E × E → ℂ) (J L : Set ℝ) (θ : ℝ → ℝ) : Prop where
  zero : 0 ∈ J
  nice : Nice a
  compact : IsCompact L
  reach : L ×ˢ tsupport a ⊆ S.vf.domain
  cutoff : Nice θ
  supp : tsupport θ ⊆ L
  one (t) : t ∈ J → ∀ᶠ s in 𝓝 (-t), θ s = 1

def tube (S : System E) (a : E × E → ℂ) (L : Set ℝ) :=
  flipTime S '' (L ×ˢ tsupport a)

namespace Tube

variable (T : Tube S a J L θ)
include T

lemma box : IsCompact (L ×ˢ tsupport a) :=
  T.compact.prod T.nice.compact

lemma compact_tube : IsCompact (tube S a L) :=
  T.box.image_of_continuousOn
    (fun _ hz => (flip_smooth (T.reach hz)).continuousAt.continuousWithinAt)

lemma tube_sub : tube S a L ⊆ S.vf.domain :=
  image_subset_iff.mpr fun _ hz => flip_mem (T.reach hz)

lemma flip_maps :
    MapsTo (flipTime S) (tube S a L) (L ×ˢ tsupport a) := by
  rintro _ ⟨z, hz, rfl⟩
  rwa [flip_flip (T.reach hz)]

lemma zero_mem : 0 ∈ L := by
  have h := (T.one 0 T.zero).self_of_nhds
  rw [neg_zero] at h
  exact T.supp (subset_tsupport θ (show θ 0 ≠ 0 by rw [h]; exact one_ne_zero))

lemma solve (j : ℕ) (f : ST E → ℂ) (df : Nice f) (hf : tsupport f ⊆ tube S a L) :
    ∃ b, Nice b ∧ tsupport b ⊆ tube S a L ∧ slice b 0 = seed a j ∧
      (∀ z : ST E, z.1 ∈ J → transport S.force b z = f z) ∧
      (j = 0 → f = 0 → ∀ s ∈ J, ∀ x ∈ S.vf.source s, b (s, x) = a (S.vf.flow s x)) := by
  have dg : Nice (seed a j) := by cases j; exact T.nice; exact Nice.zero
  have hg : support (seed a j) ⊆ tsupport a := by
    cases j
    · exact subset_tsupport a
    · exact fun _ hn => False.elim (hn rfl)
  obtain ⟨dp, hp⟩ := nice_pull T.box T.reach df.smooth
    (fun _ hn => T.flip_maps (hf (subset_tsupport f hn)))
  obtain ⟨db, hb⟩ := nice_pull T.compact_tube T.tube_sub
    (prim_smooth T.cutoff dg dp)
    (fun _ hn => ⟨_, prim_support T.supp hg hp hn, rfl⟩)
  let b := pull S (prim θ (seed a j) (pull S f))
  refine ⟨b, db, hb, ?_, ?_, ?_⟩
  · funext x
    unfold slice b
    by_cases hx : (0, x) ∈ S.vf.domain
    · rw [pull_eq hx]
      simp only [prim, flipTime, (T.one 0 T.zero).self_of_nhds, S.vf.flow_zero]
      rw [neg_zero, intervalIntegral.integral_same, sub_zero, one_smul]
    · rw [pull, ite_eq_right hx]
      exact (not_ne_iff.mp (fun h => hx (T.reach ⟨T.zero_mem, hg h⟩))).symm
  · intro z hj
    by_cases hz : z ∈ S.vf.domain
    · have e : transport S.force b (flipTime S (flipTime S z)) = pull S f (flipTime S z) :=
        transport_path db rfl (flip_mem hz) (prim_deriv dp (T.one _ hj) _)
      rwa [pull_flip hz, flip_flip hz] at e
    · have e : f z = 0 := not_ne_iff.mp fun h => hz (T.tube_sub (hf (subset_tsupport f h)))
      rw [e]
      exact not_ne_iff.mp fun h => hz (T.tube_sub (hb (d_mem h)))
  · rintro rfl rfl s hs x hx
    have e : pull S (0 : ST E → ℂ) = 0 := by
      funext z; unfold pull; split <;> rfl
    unfold b
    rw [pull_eq hx, e]
    simp only [prim, seed, Pi.zero_apply, intervalIntegral.integral_zero, sub_zero, flipTime,
      (T.one s hs).self_of_nhds, one_smul]

end Tube

variable {t : ℝ}

open scoped Pointwise in
lemma tube_exists (ha : Nice a) (reach : tsupport a ⊆ S.vf.source (-t)) :
    ∃ J ∈ 𝓝 t, IsCompact J ∧ Convex ℝ J ∧ ∃ L θ, Tube S a J L θ := by
  have hc : IsCompact (uIcc 0 (-t)) := isCompact_uIcc
  have hs : uIcc 0 (-t) ×ˢ tsupport a ⊆ S.vf.domain :=
    fun _ hz => S.vf.uIcc_subset_times (reach hz.2) hz.1
  obtain ⟨O, V, ho, _, hi, hv, h⟩ := generalized_tube_lemma hc ha.compact S.vf.isOpen_domain hs
  obtain ⟨I, hc', cv, h0, hn, hsub⟩ : ∃ I, IsCompact I ∧ Convex ℝ I ∧
      0 ∈ I ∧ I ∈ 𝓝 (-t) ∧ I ⊆ O := by
    obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open ho hi
    exact ⟨_, hc.cthickening, (convex_uIcc _ _).cthickening _,
      Metric.self_subset_cthickening _ left_mem_uIcc,
      nhds_le_nhdsSet right_mem_uIcc (Metric.cthickening_mem_nhdsSet _ hδ), hsub⟩
  obtain ⟨L, hl, hil, hlo⟩ := exists_compact_between hc' ho hsub
  obtain ⟨θ, dθ, sθ, one⟩ := cutoff hc' isOpen_interior hil
  exact ⟨-I, continuous_neg.continuousAt hn, hc'.neg, cv.neg,
    L, θ, mem_neg.mpr (by rwa [neg_zero]), ha, hl, (prod_mono hlo hv).trans h,
    dθ, sθ.trans interior_subset, fun _ hm => one _ hm⟩

@[expose] public section

variable [MeasurableSpace E] [BorelSpace E]

/-- Ordinary expansion. The common compact C bounds joint spacetime supports;
it thus bounds the supports of slices, and lies inside the flow domain.
`rides` encodes the moving support condition. Consequently the principal symbol
(which agrees with the pull-back in the flow domain) is zero elsewhere. -/
structure Ordinary (S : System E) (a : E × E → ℂ) (J : Set ℝ)
    (b : ℕ → ST E → ℂ) (C : Set (ST E)) : Prop where
  reachable (s) : s ∈ J → tsupport a ⊆ S.vf.source (-s)
  compact : IsCompact C
  sub : C ⊆ S.vf.domain
  rides : ∀ z ∈ C, S.vf.flow z.1 z.2 ∈ tsupport a
  nice (j) : Nice (b j)
  supp (j) : tsupport (b j) ⊆ C
  principal : ∀ s ∈ J, ∀ x ∈ S.vf.source s, b 0 (s, x) = a (S.vf.flow s x)
  error : OrdinaryError S.pot a J b

theorem ordinary (ha : Nice a) (reach : tsupport a ⊆ S.vf.source (-t)) :
    ∃ J ∈ 𝓝 t, ∃ b C, Ordinary S a J b C := by
  obtain ⟨J, n, hc, cv, L, θ, T⟩ := tube_exists ha reach
  obtain ⟨c, W, buf⟩ := buffer T.compact_tube T.tube_sub
  -- At each order, solve transport against the current residual.
  let A := {r : More E → ℂ // Amplitude (tube S a L) 1 r}
  have step (j) (r : A) : ∃ (b : ST E → ℂ) (r' : A),
      Nice b ∧ tsupport b ⊆ tube S a L ∧ slice b 0 = seed a j ∧
      Link S.pot c J b r.val r'.val ∧
      (j = 0 → source r.val = 0 → ∀ s ∈ J, ∀ x ∈ S.vf.source s, b (s, x) = a (S.vf.flow s x)) := by
    obtain ⟨df, hf⟩ := r.property.source T.compact_tube.isClosed
    obtain ⟨b, nb, sb, ib, tb, pb⟩ := T.solve j _ df hf
    obtain ⟨r', hr', hl⟩ := buf.link T.compact_tube nb sb r.property tb
    exact ⟨b, ⟨r', hr'⟩, nb, sb, ib, hl, pb⟩
  choose b next nb sb ib hl pb using step
  let r : ℕ → A := Nat.rec ⟨0, Amplitude.zero⟩ next
  refine ⟨J, n, fun j => b j (r j), _, ?_, T.compact_tube, T.tube_sub,
    fun _ hz => (T.flip_maps hz).2, fun _ => nb _ _, fun _ => sb _ _,
    pb _ _ rfl (funext fun _ => neg_zero),
    telescope cv T.zero hc (fun _ => S.wellPosed) buf.cutoff (fun _ => nb _ _) (fun _ => ib _ _)
      (fun j => (r j).property.nice) rfl (fun j => hl _ _)⟩
  intro s hs x hx
  have hθ : θ (-s) ≠ 0 := by rw [(T.one s hs).self_of_nhds]; exact one_ne_zero
  exact @T.reach (-s, x) ⟨T.supp (subset_tsupport θ hθ), hx⟩

end
end OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl
