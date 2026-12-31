module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Clear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Inverting the resonant test identities

`rest` is the integral in the blankness predicate, an elementary
restriction using brightness, i.e., rapid decay when the defining
function tilts in the vertical direction. It annihilates multiples
of the defining function by integration by parts in the Fourier
variable. Under rescaling the defining function by a smooth positive
factor, `rest` transforms with the reciprocal factor. Proved here
by differentiation along the segment joining 1 to the factor,
again using integration by parts (`Book.roll_derivative`). Finally,
blankness on every level set implies vanishing by ordinary Fourier
inversion (`foliate`).

For real fields see the interface `FlatNote`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

open Set MeasureTheory
open scoped Accelerate FastAdditive

variable {f g : 𝒲 (Z → ℂ)} {a b : Z → ℂ} {φ ψ : Z → ℝ} {z : Z} {U : Set Z}

/-- A phase transverse to the horizontal wave front. -/
structure Tip (φ : Z → ℝ) (z : Z) : Prop where
  reg : ∀ᶠ w in 𝓝 z, CAt ⊤ φ w
  tilt : Tilted φ z

def dab (φ : Z → ℝ) (a : Z → ℂ) (k : ℝ) := fun w => a w * chirp k (φ w)

def row (f : 𝒲 (Z → ℂ)) (φ : Z → ℝ) (a : Z → ℂ) (k : ℝ) :=
  cPair f (dab φ a k)

/-- The resonant integral defining the blankness predicate. -/
def rest (f : 𝒲 (Z → ℂ)) (φ : Z → ℝ) (a : Z → ℂ) := ∫ k, row f φ a k

lemma blank_iff :
    Blank f φ z ↔ ∀ᶠ U in patches z, ∀ a, Test U a → rest f φ a = 0 :=
  ⟨fun ⟨_, o, b⟩ => (patches_subset o).mono fun _ i _ t => b _ (t.mono i),
    fun h => let ⟨_, o, hz, b⟩ := get_patch h; ⟨_, o.mem_nhds hz, b⟩⟩

lemma Blank.congr (h : Blank f φ z) (e : ∀ᶠ w in 𝓝 z, ∀ [Tick], f w = g w)
    (p : φ =ᶠ[𝓝 z] ψ) :
    Blank g ψ z := by
  obtain ⟨U, o, b⟩ := h
  refine ⟨_, inter_mem o (e.and p), fun a ha => ?_⟩
  refine Eq.trans ?_ (b a (ha.mono inter_subset_left))
  refine integral_congr_ae (.of_forall fun k => congrArg wlim ?_)
  funext
  exact integral_congr_ae (.of_forall fun w => by
    by_cases n : a w = 0
    · simp [n]
    rcases (ha.supp (subset_tsupport _ n)).2 with ⟨e, p⟩
    simp only [e, p])

lemma Blank.cmul (h : Blank f φ z) (ha : ∀ᶠ w in 𝓝 z, CAt ⊤ a w) :
    Blank (fun w => a w * f w) φ z := by
  obtain ⟨_, o, b⟩ := h
  refine ⟨_, inter_mem o ha, fun c t => ?_⟩
  refine Eq.trans ?_ (b _ ((t.mul (g := a) fun _ k => k.2).mono inter_subset_left))
  simp [cPair, mul_assoc, mul_left_comm, mul_comm]

lemma Blank.of_cmul (h : Blank (fun w => a w * f w) φ z)
    (ha : ∀ᶠ w in 𝓝 z, CAt ⊤ a w) (nz : a z ≠ 0) :
    Blank f φ z :=
  let n := ha.self_of_nhds.continuousAt.eventually_ne nz
  (h.cmul ((ha.and n).mono fun _ t => t.1.inv t.2)).congr
    (n.mono fun _ k => inv_mul_cancel_left₀ k _) (EventuallyEq.refl ..)

lemma Blank.flip (h : Blank f φ z) : Blank f (fun w => -φ w) z := by
  obtain ⟨_, o, b⟩ := h
  refine ⟨_, o, fun a ha => ?_⟩
  simp only [chirp_rev]
  exact (integral_neg_eq_self (row f φ a) _).trans (b a ha)

/-! ## Differentiating a row -/

private lemma dab_family (r : COn ⊤ φ U) (t : Test U a) :
    TestFamily univ U (fun x => dab φ a x.1 x.2) := by
  refine t.to_family (fun x h =>
    (t.smooth.contDiffAt.comp _ contDiffAt_snd).mul ?_) (fun _ _ e => mul_eq_zero_of_left e _)
  exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
    (((r _ h.2).clm Complex.ofRealCLM).comp x contDiffAt_snd)).mul contDiffAt_const).cexp

lemma dab_test (r : COn ⊤ φ U) (t : Test U a) (k) :
    Test U (dab φ a k) :=
  (dab_family r t).test trivial

def rot (φ : Z → ℝ) (a : Z → ℂ) := fun z => a z * φ z * Complex.I

lemma rot_test (r : COn ⊤ φ U) (t : Test U a) : Test U (rot φ a) :=
  (t.mul fun w hw => (r w hw).clm Complex.ofRealCLM).mul fun _ _ => contDiffAt_const

lemma row_deriv (v : Valid U f) (r : COn ⊤ φ U) (t : Test U a) (k) :
    HasDerivAt (row f φ a) (row f φ (rot φ a) k) k := by
  have fam := dab_family r t
  have g := v.cAction
  have d := ((g.smooth_test isOpen_univ fam k trivial).diff le_top).hasDerivAt
  rw [← pd_real, g.pd_test isOpen_univ fam (mem_univ _)] at d
  have e : (fun z => pd () (fun s => dab φ a s z) k) = dab φ (rot φ a) k := by
    funext z
    have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 k := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' k).ofReal_comp
    rw [pd_real]
    unfold dab rot chirp
    rw [(((hd.mul_const _).mul_const _).cexp.const_mul _).deriv]
    ring
  rwa [e] at d

lemma row_smul (v : Valid U f) (r : COn ⊤ φ U) (t : Test U a) (c : ℂ) (k) :
    row f φ (c • a) k = c * row f φ a k := by
  have e := v.cPair_test_smul (dab_test r t k) c
  rw [show c • dab φ a k = dab φ (c • a) k by funext; simp [dab, mul_assoc]] at e
  exact e

lemma row_add (v : Valid U f) (r : COn ⊤ φ U) (t : Test U a) (s : Test U b) (k) :
    row f φ (a + b) k = row f φ a k + row f φ b k := by
  rw [row, show dab φ (a + b) k = dab φ a k + dab φ b k by funext; simp [dab, add_mul]]
  exact v.cPair_linear.add (dab_test r t k) (dab_test r s k)

def roll (φ ψ : Z → ℝ) (t : ℝ) (z : Z) := φ z + t * ψ z

lemma row_roll (f : 𝒲 (Z → ℂ)) (φ ψ : Z → ℝ) (a) (t k) :
    row f (roll φ ψ t) a k = row f ψ (dab φ a k) (k*t) := by
  refine congrArg (cPair f) (funext fun z => ?_)
  unfold dab roll
  rw [chirp_add]
  simp only [chirp, Complex.ofReal_mul, mul_assoc]

lemma roll_deriv (v : Valid U f) (r : COn ⊤ φ U) (s : COn ⊤ ψ U)
    (ta : Test U a) (t k) :
    HasDerivAt (fun t => row f (roll φ ψ t) a k)
      (k • row f (roll φ ψ t) (rot ψ a) k) t := by
  simp only [row_roll]
  rw [show dab φ (rot ψ a) k = rot ψ (dab φ a k) by funext; unfold dab rot; ring]
  have d : HasDerivAt (fun t => k * t) k t := by simpa using (hasDerivAt_id' t).const_mul k
  exact (row_deriv v s (dab_test r ta k) (k*t)).scomp t d

/-! ## Decay and integrability -/

/-- Measurements for one phase and one neighborhood. -/
structure Page (f : 𝒲 (Z → ℂ)) (U : Set Z) (φ : Z → ℝ) : Prop where
  valid : Valid U f
  reg : COn ⊤ φ U
  integrable {a : Z → ℂ} : Test U a → Integrable (row f φ a)

/-- Measurements with integrable estimates uniform in a family. -/
structure Book (f : 𝒲 (Z → ℂ)) (U : Set Z) (S : Set ℝ) (ω : ℝ → Z → ℝ) : Prop where
  valid : Valid U f
  curve : ∀ t ∈ S, COn ⊤ (ω t) U
  bound {a : Z → ℂ} : Test U a → ∃ b : ℝ → ℝ, Integrable b ∧
    ∀ t ∈ S, ∀ k, ‖row f (ω t) a k‖ ≤ b k ∧ ‖k • row f (ω t) a k‖ ≤ b k

variable {S : Set ℝ} {t : ℝ} {ω : ℝ → Z → ℝ}

lemma row_cont (v : Valid U f) (r : COn ⊤ φ U) (ta : Test U a) :
    Continuous (row f φ a) :=
  continuous_iff_continuousAt.mpr fun _ => (row_deriv v r ta _).continuousAt

lemma Book.page (h : Book f U S ω) (ht : t ∈ S) :
    Page f U (ω t) :=
  ⟨h.valid, h.curve _ ht, fun a =>
    let ⟨_, i, u⟩ := h.bound a
    i.mono' (row_cont h.valid (h.curve _ ht) a).aestronglyMeasurable
      (.of_forall fun _ => (u _ ht _).1)⟩

def strain (f : 𝒲 (Z → ℂ)) (φ : Z → ℝ) (a : Z → ℂ) (k : ℝ) :=
  k • row f φ a k

lemma Book.volume (h : Book f U S ω) (ta : Test U a) (ht : t ∈ S) :
    Integrable (strain f (ω t) a) :=
  let ⟨_, i, u⟩ := h.bound ta
  i.mono' (continuous_id.smul
    (row_cont h.valid (h.curve _ ht) ta)).aestronglyMeasurable
    (.of_forall fun _ => (u _ ht _).2)

private lemma decay {k : ℝ} {x : ℂ} {C : ℝ}
    (h : (1 + |k|)^3 * ‖x‖ ≤ C) :
    let b := C * (1 + ‖k‖)^(-(2 : ℝ))
    ‖x‖ ≤ b ∧ ‖k • x‖ ≤ b := by
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    norm_smul, Real.norm_eq_abs]
  rw [pow_succ, mul_assoc] at h
  constructor
  · exact (le_div_iff₀' (by positivity)).mpr
      (le_trans (by gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (by simp)) h)
  · exact (le_div_iff₀' (by positivity)).mpr
      (le_trans (by gcongr; simp) h)

lemma Bright.book (h : Bright f z) (r : Spun (fun p => ω p.1 p.2) t z) :
    ∀ᶠ p in patches z ×ˢ 𝓝 t, ∃ S ∈ 𝓝 p.2, Book f p.1 S ω := by
  obtain ⟨_, hu, _, hs, p⟩ := h.rapid r
  obtain ⟨_, hv, v⟩ := h.valid
  obtain ⟨_, ht, _, hw, d⟩ := mem_nhds_prod_iff.mp r.reg
  filter_upwards [((patches_subset (inter_mem (inter_mem hu hv) hw)).prod_mk
      (eventually_eventually_nhds.mpr (inter_mem hs ht)))] with _ ⟨i, s⟩
  refine ⟨_, s,
    v.mono (fun _ h => (i h).1.2),
    fun y hy x hx => (show CAt ⊤ _ (y, x) from d ⟨hy.2, (i hx).2⟩).chain
      (f := fun x => (y, x)) (contDiffAt_const.prodMk contDiffAt_id), fun {a} ta => ?_⟩
  obtain ⟨m, C, u⟩ := p 3
  obtain ⟨B, b⟩ := ta.cBd m
  exact ⟨_, (integrable_one_add_norm (by norm_num)).const_mul (C * B), fun y hy k =>
    decay (u a (ta.mono fun _ h => (i h).1.1) _ b y hy.1 k)⟩

lemma Bright.page (h : Bright f z) (q : Tip φ z) :
    ∀ᶠ U in patches z, Page f U φ :=
  (h.book (t := 0) (ω := fun _ => φ)
    ⟨(continuousAt_snd.eventually q.reg).mono fun _ g => g.chain contDiffAt_snd,
      q.tilt⟩).curry.mono fun _ e =>
    let ⟨_, hs, p⟩ := e.self_of_nhds
    p.page (mem_of_mem_nhds hs)

namespace Page

lemma linear (h : Page f U φ) : TestLinear U (rest f φ) where
  add t s := by
    unfold rest
    simp_rw [row_add h.valid h.reg t s]
    exact integral_add (h.integrable t) (h.integrable s)
  smul t c := by
    unfold rest
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    simp_rw [row_smul h.valid h.reg t]
    exact integral_const_mul ..

lemma total (h : Page f U φ) (t : Test U a) : rest f φ (rot φ a) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (row_deriv h.valid h.reg t)
    (h.integrable (rot_test h.reg t)) (h.integrable t)

lemma zero (h : Page f U φ) (b : ∀ z ∈ U, Blank f φ z)
    (t : Test U a) : rest f φ a = 0 := by
  choose O o e using fun z : U => (b z z.2 : ∃ U ∈ 𝓝 (z : Z), ∀ a, Test U a → rest f φ a = 0)
  obtain ⟨s, g, p, rfl⟩ := t.partition (U := O) fun x hx => ⟨⟨x, hx⟩, o ⟨x, hx⟩⟩
  rw [h.linear.sum (fun i _ => (p i).mono inter_subset_left)]
  exact Finset.sum_eq_zero fun i _ => e i (g i) ((p i).mono inter_subset_right)

end Page

lemma Blank.add (a : Blank f φ z) (b : Blank g φ z)
    (hf : Bright f z) (hg : Bright g z) (r : Tip φ z) :
    Blank (f + g) φ z := by
  rw [blank_iff] at a b ⊢
  filter_upwards [a, b, hf.page r, hg.page r] with U a b h j c t
  have e : rest (f+g) φ c = rest f φ c + rest g φ c := by
    rw [rest, rest, rest, ← integral_add (h.integrable t) (j.integrable t)]
    exact integral_congr_ae (.of_forall fun k => h.valid.cPair_add j.valid (dab_test h.reg t k))
  rw [e, a c t, b c t, zero_add]

lemma Blank.phase_mul (h : Bright f z) (q : Tip φ z) :
    Blank (fun w => (φ w : ℂ) * f w) φ z := by
  refine blank_iff.mpr ((h.page q).mono fun _ p a t => ?_)
  let b := fun w => a w * Complex.I⁻¹
  have e : rot φ b = fun w => a w * (φ w : ℂ) := by
    funext w; unfold rot b
    rw [mul_right_comm, mul_assoc (a w), inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  refine Eq.trans ?_ (p.total (a := b) (t.mul fun _ _ => contDiffAt_const))
  simp [e, rest, row, cPair, dab, mul_assoc, mul_left_comm, mul_comm]

lemma Blank.off_leaf (h : Bright f z) (q : Tip φ z) (n : φ z ≠ 0) :
    Blank f φ z :=
  (Blank.phase_mul h q).of_cmul
    (a := fun w => φ w) (q.reg.mono fun _ g => g.clm Complex.ofRealCLM) (by simp [n])

/-! ## Change of resonance defining function -/

/-- A first moment `∫ k … dk` in place of the zeroth moment in `rest`. -/
def turn (f : 𝒲 (Z → ℂ)) (φ : Z → ℝ) (a : Z → ℂ) := ∫ k, strain f φ a k

/-- Integration by parts with a factor `k`: the first moment with
test `i φ a` cancels the zeroth moment with test `a`. -/
lemma Book.total (h : Book f U S ω) (ta : Test U a) (ht : t ∈ S) :
    rest f (ω t) a + turn f (ω t) (rot (ω t) a) = 0 := by
  have g := h.page ht
  have i := g.integrable ta
  have j := h.volume (rot_test g.reg ta) ht
  rw [rest, turn, ← integral_add i j]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun k => by
      rw [add_comm]
      simpa only [one_smul] using! (hasDerivAt_id' k).smul (row_deriv h.valid g.reg ta k))
    (i.add j) (h.volume ta ht)

lemma Book.deriv (h : Book f U S (roll φ ψ))
    (r : COn ⊤ φ U) (s : COn ⊤ ψ U)
    (ta : Test U a) (ht : S ∈ 𝓝 t) :
    HasDerivAt (fun t => rest f (roll φ ψ t) a)
      (turn f (roll φ ψ t) (rot ψ a)) t := by
  have t' := mem_of_mem_nhds ht
  obtain ⟨_, i, b⟩ := h.bound (rot_test s ta)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (eventually_of_mem ht fun _ e => ((h.page e).integrable ta).1)
    ((h.page t').integrable ta)
    (h.volume (rot_test s ta) t').1
    (.of_forall fun k x e => (b x e k).2)
    i (.of_forall fun _ _ _ => roll_deriv h.valid r s ta _ _)).2

/-- Vary the test amplitude linearly too. The resonant integral is constant
when the phase and amplitude vary in proportion (`ψ * a = φ * b`). -/
lemma Book.roll_derivative (h : Book f U S (roll φ ψ))
    (r : COn ⊤ φ U) (s : COn ⊤ ψ U)
    (ta : Test U a) (tb : Test U b) (e : rot ψ a = rot φ b) (ht : S ∈ 𝓝 t) :
    HasDerivAt (fun x => rest f (roll φ ψ x) (a + x • b)) 0 t := by
  have m := ta.add (tb.const_smul t)
  have g := (h.deriv r s m ht).add
    (((hasDerivAt_id' t).sub_const t).smul (h.deriv r s tb ht))
  have k : rot ψ (a + t • b) = rot (roll φ ψ t) b := by
    funext w
    simp only [rot, roll, Pi.add_apply, Pi.smul_apply,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    have k := congrFun e w
    unfold rot at k
    linear_combination k
  rw [sub_self, zero_smul, zero_add, one_smul, k, add_comm (turn ..),
    h.total tb (mem_of_mem_nhds ht)] at g
  refine g.congr_of_eventuallyEq (eventually_of_mem ht fun x hx => ?_)
  simp only [Pi.add_apply, Pi.smul_apply']
  rw [← (h.page hx).linear.smul tb (x-t),
    ← (h.page hx).linear.add m (tb.const_smul _),
    add_assoc, ← add_smul, add_sub_cancel]

/-- Use compactness to take small patches uniformly over the segment.
This exhibits a general identity: move the phase and test in tandem
so the relative factor is unchanged. -/
lemma Bright.roll_line (h : Bright f z) (r : ∀ᶠ w in 𝓝 z, CAt ⊤ φ w)
    (s : ∀ᶠ w in 𝓝 z, CAt ⊤ ψ w)
    (tilt : ∀ t ∈ Icc (0:ℝ) 1, Tilted (roll φ ψ t) z) :
    ∀ᶠ U in patches z, ∀ a b, Test U a → Test U b → rot ψ a = rot φ b →
      rest f φ a = rest f (φ + ψ) (a + b) := by
  have g : ∀ᶠ p in patches z ×ˢ 𝓝ˢ (Icc (0:ℝ) 1), ∃ S ∈ 𝓝 p.2, Book f p.1 S (roll φ ψ) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht =>
      h.book ⟨(continuousAt_snd.eventually (r.and s)).mono (fun _ k =>
        (k.1.comp _ contDiffAt_snd).add (contDiffAt_fst.mul (k.2.comp _ contDiffAt_snd))),
        tilt t ht⟩
  filter_upwards [g.curry, patches_subset r, patches_subset s] with U p r s a b ta tb e
  have d (t) (ht : t ∈ Icc (0:ℝ) 1) :=
    let ⟨_, m, v⟩ := mem_of_mem_nhds (nhds_le_nhdsSet ht p)
    v.roll_derivative (fun _ k => r k) (fun _ k => s k) ta tb e m
  rw [← uIcc_of_le zero_le_one] at d
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => 0)
    d intervalIntegrable_const
  rw [show roll φ ψ 0 = φ by funext; simp [roll],
    show roll φ ψ 1 = φ + ψ by funext; simp [roll],
    zero_smul, one_smul, add_zero, intervalIntegral.integral_zero] at i
  exact (sub_eq_zero.mp i.symm).symm

lemma tilted_iff {g : Z → ℝ} (r : CAt ⊤ φ z) (s : CAt ⊤ ψ z)
    (e : g =ᶠ[𝓝 z] fun w => φ w * ψ w) (n : φ z = 0) (nz : ψ z ≠ 0) :
    Tilted g z ↔ Tilted φ z :=
  exists_congr fun _ => by
    rw [pd_congr _ e, pd_mul _ (r.diff le_top) (s.diff le_top), n, zero_mul, add_zero]
    simp [nz]

/-- Rescaling formula at a zero. -/
lemma Bright.rescale (h : Bright f z) (q : Tip φ z) (n : φ z = 0)
    (s : ∀ᶠ w in 𝓝 z, CAt ⊤ ψ w) (pos : 0 < ψ z) :
    ∀ᶠ U in patches z, ∀ a, Test U a →
      rest f φ a = rest f (φ * ψ) (fun w => a w * ψ w) := by
  let d w := ψ w - 1
  have r : ∀ᶠ w in 𝓝 z, CAt ⊤ d w := s.mono fun _ k => k.sub contDiffAt_const
  have tilt t (ht : t ∈ Icc (0:ℝ) 1) : Tilted (roll φ (φ*d) t) z := by
    refine (tilted_iff q.reg.self_of_nhds (ψ := fun w => 1 + t * d w)
      (contDiffAt_const.add (contDiffAt_const.mul r.self_of_nhds))
      (Eventually.of_forall fun w => by simp only [roll, Pi.mul_apply]; ring) n ?_).mpr q.tilt
    unfold d
    rcases ht.1.eq_or_lt with e | e
    · simp [← e]
    · linarith only [mul_pos e pos, ht.2]
  have g := h.roll_line (ψ := φ * d) q.reg ((q.reg.and r).mono fun _ k => k.1.mul k.2) tilt
  filter_upwards [g, patches_subset r] with U p r a ta
  let b w := a w * d w
  have tb : Test U b := ta.mul fun w k => (show CAt ⊤ d w from r k).clm Complex.ofRealCLM
  rw [p a b ta tb (by funext; simp only [rot, Pi.mul_apply, Complex.ofReal_mul, b]; ring),
    show φ + φ * d = φ * ψ by funext; simp only [Pi.add_apply, Pi.mul_apply, d]; ring]
  congr 1
  funext
  simp only [Pi.add_apply, b, d, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma Blank.divide (h : Bright f z) (q : Tip φ z) (n : φ z = 0)
    (s : ∀ᶠ w in 𝓝 z, CAt ⊤ ψ w) (pos : ψ z ≠ 0)
    (b : Blank f (φ * ψ) z) : Blank f φ z := by
  suffices ∀ (ψ : Z → ℝ), (∀ᶠ w in 𝓝 z, CAt ⊤ ψ w) → 0 < ψ z →
      Blank f (φ * ψ) z → Blank f φ z by
    rcases lt_or_gt_of_ne pos with e | e
    · apply this (-ψ) (s.mono fun _ h => h.neg) (neg_pos.mpr e)
      rw [mul_neg]
      exact b.flip
    · exact this ψ s e b
  intro ψ s pos b
  rw [blank_iff] at b ⊢
  filter_upwards [b, h.rescale q n s pos, patches_subset s] with U b p s a ta
  exact (p a ta).trans (b _ (ta.mul fun w k =>
    (show CAt ⊤ ψ w from s k).clm Complex.ofRealCLM))

/-! ## Foliation -/

def folio (φ : Z → ℝ) (c : ℝ) (z : Z) := φ z - c

lemma tilted_folio (r : CAt ⊤ φ z) (c : ℝ) :
    Tilted (folio φ c) z ↔ Tilted φ z :=
  exists_congr fun _ => by
    unfold folio
    rw [pd_sub _ (r.diff le_top) (differentiableAt_const _), pd_const, sub_zero]

lemma Tip.folio (q : Tip φ z) (c) : Tip (folio φ c) z where
  reg := q.reg.mono fun _ g => g.sub contDiffAt_const
  tilt := (tilted_folio q.reg.self_of_nhds _).mpr q.tilt

lemma Page.folio_row (p : Page f U φ) (t : Test U a) (c k) :
    row f (folio φ c) a k = chirp k (-c) * row f φ a k := by
  have e := p.valid.cPair_test_smul (dab_test p.reg t k) (chirp k (-c))
  rw [show chirp k (-c) • dab φ a k = dab (folio φ c) a k by
    funext; simp only [Pi.smul_apply, dab, folio, sub_eq_add_neg, chirp_add, smul_eq_mul]; ring] at e
  exact e

lemma Page.folio (p : Page f U φ) (c) : Page f U (folio φ c) where
  valid := p.valid
  reg := fun _ h => (p.reg _ h).sub contDiffAt_const
  integrable {a} t := by
    refine (p.integrable t).mono
      (row_cont (φ := Beat.folio φ c) p.valid
        (fun _ h => (p.reg _ h).sub contDiffAt_const) t).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    show ‖row f (Beat.folio φ c) a k‖ ≤ _
    rw [p.folio_row t]
    simp [chirp, Complex.norm_exp]

open scoped FourierTransform

lemma Page.foliate (p : Page f U φ) (t : Test U a)
    (h : ∀ w ∈ U, ∀ c, Blank f (Beat.folio φ c) w) :
    cPair f a = 0 := by
  have e : 𝓕 (row f φ a) = 0 := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine Eq.trans ?_ ((p.folio (2 * Real.pi * ξ)).zero (fun w hw => h w hw _) t)
    refine integral_congr_ae (.of_forall fun k => ?_)
    rw [p.folio_row t]
    unfold chirp
    push_cast
    rw [smul_eq_mul]
    congr 2
    ring
  have i := (row_cont p.valid p.reg t).fourierInv_fourier_eq (p.integrable t)
    (by rw [e]; exact integrable_zero ..)
  rw [e] at i
  have k := congrFun i.symm 0
  rw [row, show dab φ a 0 = a by funext; simp [dab, chirp], Real.fourierInv_eq] at k
  simpa using k

/-- A fixed field, horizontal throughout a neighborhood, has zero tests
if it is blank on each leaf there. -/
lemma foliate (h : ∀ᶠ w in 𝓝 z, Bright f w ∧ Tip φ w ∧ Blank f (folio φ (φ w)) w) :
    WEq f 0 z := by
  obtain ⟨hf, q, _⟩ := h.self_of_nhds
  obtain ⟨_, o, hz, p, i⟩ := get_patch ((hf.page q).and (patches_subset h))
  refine ⟨hf.valid, .zero, _, o.mem_nhds hz, fun a ta => ?_⟩
  refine Eq.trans ?_ (pair_zero _).symm
  rw [pair_cPair_real]
  apply p.foliate (ta.clm Complex.ofRealCLM)
  intro w hw c
  by_cases e : φ w = c
  · exact e ▸ (i hw).2.2
  · exact Blank.off_leaf (i hw).1 ((i hw).2.1.folio _) (sub_ne_zero.mpr e)

/-! ## Interface for real fields -/

/-- Blankness of a real field. -/
def FlatNote (u : 𝒲 (Z → ℝ)) (φ : Z → ℝ) (z : Z) : Prop :=
  Blank (fun w => (u w : ℂ)) φ z

namespace FlatNote

variable {u v : 𝒲 (Z → ℝ)}

lemma of_zero (h : WEq u 0 z) (q : Tip φ z) : FlatNote u φ z := by
  refine ⟨_, inter_mem (h.clm Complex.ofRealCLM).near q.reg, fun a t => ?_⟩
  refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℂ)) (.of_forall fun k => ?_))
    (integral_zero _ _)
  have g := dab_test (fun _ j => j.2) t k
  exact (WEqOn.cPair_eq (fun _ j => j.1) g).trans
    ((cPair_fixed (fun _ => ((0:ℝ) : ℂ)) _).trans (by simp))

lemma congr (n : FlatNote u φ z) (e : ∀ᶠ w in 𝓝 z, ∀ [Tick], u w = v w)
    (p : φ =ᶠ[𝓝 z] ψ) :
    FlatNote v ψ z :=
  Blank.congr n (e.mono fun _ k => congrArg _ k) p

lemma divide (h : Clear u z) (q : Tip φ z) (n : φ z = 0)
    (s : ∀ᶠ w in 𝓝 z, CAt ⊤ ψ w) (nz : ψ z ≠ 0)
    (b : FlatNote u (φ * ψ) z) : FlatNote u φ z :=
  Blank.divide (h.clm Complex.ofRealCLM).bright q n s nz b

lemma adjust (b : FlatNote u φ z) (q : Tip φ z)
    (hu : Clear u z) (hv : Clear v z) :
    FlatNote (fun w => u w + φ w * v w) φ z := by
  have g := hv.clm Complex.ofRealCLM
  have p := Blank.add b (Blank.phase_mul g.bright q)
    (hu.clm Complex.ofRealCLM).bright
    (g.cmul (q.reg.mono fun _ k => k.clm Complex.ofRealCLM)).bright q
  exact p.congr (Eventually.of_forall fun w => by simp) (EventuallyEq.refl ..)

lemma foliate (h : ∀ᶠ w in 𝓝 z, Clear u w ∧ Tip φ w ∧ FlatNote u (folio φ (φ w)) w) :
    WEq u 0 z :=
  (Beat.foliate (h.mono fun _ g => ⟨(g.1.clm Complex.ofRealCLM).bright, g.2⟩)).clm
    Complex.reCLM

end FlatNote

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
