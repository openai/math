module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.Basic


open OAI.Analysis AsymptoticField.NearlyInternalMeasure
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Tests

open Relay PressureFeedback AsymptoticField Set Sieve
open scoped FastCol

variable [Scale]

/-!
## Line filters for packet testing

Both operations in the test — windowed vertical Fourier test and
projection in one of the angular variables — are convolutions
along a line. Here is the common calculus on a workspace.

Algebraic convenience: present convolutions as linear maps,
extending the integration functional linearly from the subspace
of NI functions. This way we can distribute the tests over equations
before discharging NI conditions. Of course analytic laws like
Fubini still require joint regularity.
-/

section

section
variable {I : CIvl} {f g : 𝓡 → 𝓒}

/-- Use `CIvl.vol` as a linear map. -/
def integral (I : CIvl) : (𝓡 → 𝓒) →ₗ[𝓒] 𝓒 where
  toFun := I.vol.intC
  map_add' := I.vol.intC_add
  map_smul' := I.vol.intC_const_mul

lemma integral_eq (I : CIvl) (hf : NearlyInternalOn f (uIcc I.lo I.hi)) :
    integral I f = intervalIntegral I.lo I.hi f :=
  I.intC_eq (I.uIcc_eq ▸ hf)

lemma integral_congr (h : EqOn f g (uIcc I.lo I.hi)) : integral I f = integral I g :=
  I.vol.intC_congr (show EqOn f g I.set from I.uIcc_eq ▸ h)

end

/-- Kernel on a line. -/
structure Kernel (X : Type) extends CIvl where
  d : X
  k : 𝓡 → 𝓒

namespace Kernel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable (K : Kernel X)

abbrev I := uIcc K.lo K.hi

def shift (x : X) (s : 𝓡) := x + s • K.d

def integrand (f : X → 𝓒) (x : X) (s : 𝓡) := K.k s * f (K.shift x s)

/-- Integrate f along the line segment in direction `d`, with weight `k`. -/
@[no_expose] def op : (X → 𝓒) →ₗ[𝓒] X → 𝓒 where
  toFun f x := integral K.toCIvl (K.integrand f x)
  map_add' f g := by
    ext x
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    exact mul_add _ _ _
  map_smul' z f := by
    ext x
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1
    ext
    exact mul_left_comm _ _ _

private lemma op_eq (f : X → 𝓒) (x : X) : K.op f x = integral K.toCIvl (K.integrand f x) := rfl

/-- Hypotheses for analytic use: room on each segment and unit cost. -/
structure Fits (U : Set X) : Prop where
  maps ⦃x⦄ : x ∈ U → MapsTo (K.shift x) K.I U
  length : ‖K.hi - K.lo‖ = 1
  smooth : RegularOn K.k K.I
  unit : ∀ s ∈ K.I, ‖K.k s‖ ≤ 1

lemma along {f g : X → 𝓒} {z : 𝓒} {x y : X}
    (heq : ∀ s ∈ K.I, f (K.shift x s) = z * g (K.shift y s)) :
    K.op f x = z * K.op g y := by
  rw [op_eq, op_eq, ← smul_eq_mul, ← map_smul]
  exact integral_congr fun s hs => by
    rw [Pi.smul_apply, smul_eq_mul, integrand, integrand, heq s hs, mul_left_comm]

lemma through {f g : X → 𝓒} {x y : X}
    (heq : ∀ s ∈ K.I, f (K.shift x s) = g (K.shift y s)) :
    K.op f x = K.op g y :=
  integral_congr fun s hs => congrArg (_ * ·) (heq s hs)

namespace Fits

variable {K} {f g : X → 𝓒} {x : X} {U : Set X}

lemma congr (h : K.Fits U) (e : EqOn f g U) : EqOn (K.op f) (K.op g) U :=
  fun _ hx => K.through fun _ hs => e (h.maps hx hs)

variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀]

lemma ni_line (h : K.Fits U) (hf : NearlyInternalOn f U) (hx : x ∈ U) :
    NearlyInternalOn (K.integrand f x) K.I :=
  h.smooth.ni.mul (hf.comp (.add (.const _) (.smul .id (.const _))) (h.maps hx))

lemma formula (h : K.Fits U) (hf : NearlyInternalOn f U) (hx : x ∈ U) :
    K.op f x = intervalIntegral K.lo K.hi (K.integrand f x) :=
  integral_eq _ (h.ni_line hf hx)

lemma norm (h : K.Fits U) (hf : NearlyInternalOn f U) (hx : x ∈ U) {C : ℝ}
    (bound : ∀ s ∈ K.I, ‖f (K.shift x s)‖ ≤ C) : ‖K.op f x‖ ≤ C := by
  rw [h.formula hf hx]
  exact norm_intervalIntegral_le_short (h.ni_line hf hx) h.length.le fun s hs =>
    (norm_mul_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (h.unit s hs)).trans (bound s hs)

private lemma family (h : K.Fits U)
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    {f : Z → X → 𝓒} {T : Set Z} (hf : NearlyInternalOn (Function.uncurry f) (T ×ˢ U)) :
    NearlyInternalOn (fun z => K.op (f z.1) z.2) (T ×ˢ U) := by
  apply K.toCIvl.vol.intC_niOn
  rw [CIvl.base_vol, ← CIvl.uIcc_eq]
  exact h.smooth.ni.liftRight.mul
    (hf.comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.add (NearlyInternalOn.id.snd.smul (.const _))))
      (fun _ hp => ⟨hp.1.1, h.maps hp.1.2 hp.2⟩))

lemma ni (h : K.Fits U) (hf : NearlyInternalOn f U) : NearlyInternalOn (K.op f) U :=
  (family h (f := fun _ : 𝓡 => f) (T := univ) (hf.liftRight)).holdLeft
    (mem_univ 0)

private lemma functional (h : K.Fits U) (hx : x ∈ U) :
    IsNIFunctional U (fun f => K.op f x) where
  congr he := h.congr he hx
  add _ _ := congrFun (map_add K.op _ _) x
  smul _ c := congrFun (map_smul (K.op.restrictScalars 𝓡) c _) x
  ni hf := (family h hf).holdRight hx

lemma fubini (h : K.Fits U) {f : 𝓡 → X → 𝓒} {a b : 𝓡}
    (hf : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ U)) (hx : x ∈ U) :
    K.op (fun y => intervalIntegral a b (fun t => f t y)) x =
      intervalIntegral a b (fun t => K.op (f t) x) :=
  ((functional h hx).comm_intervalIntegral hf).symm

lemma commute (h : K.Fits U) {J : Kernel X} (h' : J.Fits U)
    (hf : NearlyInternalOn f U) : EqOn (K.op (J.op f)) (J.op (K.op f)) U := by
  let g := fun s y => J.integrand f y s
  have joint : NearlyInternalOn (Function.uncurry g) (J.I ×ˢ U) :=
    h'.smooth.ni.liftLeft.mul
      (hf.comp (NearlyInternalOn.id.snd.add (NearlyInternalOn.id.fst.smul (.const _)))
        (fun _ hp => h'.maps hp.2 hp.1))
  intro x hx
  refine (h.congr (g := fun y => intervalIntegral J.lo J.hi (fun s => g s y))
    (fun _ => h'.formula hf) hx).trans ?_
  rw [h.fubini joint hx, h'.formula (h.ni hf) hx]
  refine intervalIntegral_congr fun s _ => along K (z := J.k s) fun t _ => ?_
  dsimp [g, integrand, shift]
  rw [add_right_comm x]

private lemma regular (h : K.Fits U) (hf : RegularOn f U) :
    RegularOn (fun p => K.integrand f p.1 p.2) (U ×ˢ K.I) :=
  h.smooth.liftRight.mul
    (hf.comp (RegularOn.id.fst.add (RegularOn.id.snd.smul (.const _))) fun _ hp =>
      h.maps hp.1 hp.2)

variable [FiniteDimensional 𝓡 X]

lemma reg (h : K.Fits U) (ho : IsOpen U) (hf : RegularOn f U) : RegularOn (K.op f) U :=
  ((regular h hf).intervalIntegral_const_open ho).congr fun _ => h.formula hf.ni

lemma cds_op (h : K.Fits U) (ho : IsOpen U) (hf : RegularOn f U) (vs : List X) (hx : x ∈ U) :
    cds univ vs (K.op f) x = K.op (cds univ vs f) x := by
  rw [h.formula (hf.cds_univ ho vs).ni hx]
  have e := cds_congr_nhds (S := univ) ((ho.eventually_mem hx).mono fun _ => h.formula hf.ni) vs
  refine e.trans (((regular h hf).cds_intervalIntegral_const_open ho hx vs).trans ?_)
  apply intervalIntegral_congr
  intro s hs
  have ra := hf.comp (RegularOn.id.add (.const _)) fun _ hy => h.maps hy hs
  dsimp only [integrand, shift]
  rw [(ra.regAt (ho.mem_nhds hx)).cdr.cds_const_mul, cds_comp_add_right]

lemma dirDerivWithin_op (h : K.Fits U) (ho : IsOpen U) (hf : RegularOn f U) (v : X) (hx : x ∈ U) :
    dirDerivWithin univ v (K.op f) x = K.op (dirDerivWithin univ v f) x :=
  h.cds_op ho hf [v] hx

lemma jet (h : K.Fits U) (ho : IsOpen U) (hf : RegularOn f U) {P : Set X} {C : ℝ}
    (bound : ∀ y ∈ U, JetBound P f y C) (hx : x ∈ U) :
    JetBound P (K.op f) x C := by
  refine ⟨(h.reg ho hf).regAt (ho.mem_nhds hx), fun vs hv => ?_⟩
  rw [h.cds_op ho hf vs hx]
  exact h.norm (hf.cds_univ ho vs).ni hx fun s hs => (bound _ (h.maps hx hs)).bound vs hv

end Fits
end Kernel

end

/-!
## Vertical packet window

The complex packet test, scalarized and at fixed time. It integrates
along s ∈ [-1,1] mapping to the vertical through x. Its action on
vertical derivatives is multiplication by iξ plus a new window term
at cost ‖L‖ instead of ‖ξ‖.

Two further tools here:

* Multiplication by a cheap amplitude along s can be absorbed into
  the window.
* At high frequency the packet annihilates all such amplitudes (IBP).
-/

section

abbrev interval := Ioo (-2 : 𝓡) 2
abbrev ball := {v : 𝓡 | ‖v‖ ≤ 1}
abbrev pathIvl : CIvl := ⟨-1, 1, by norm_num⟩
abbrev path := uIcc (-1 : 𝓡) 1

variable {φ : 𝓡 → 𝓒}

theorem path_sub : path ⊆ interval := by
  rw [path, uIcc_of_le (by norm_num)]
  exact fun s hs => ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩

/-- A cheap amplitude at the packet bandwidth. -/
structure Slow (b : 𝓡 → 𝓒) (A : ℝ) : Prop where
  reg : RegularOn b interval
  jet : ∀ s ∈ interval, JetBound ball b s A

theorem Slow.mono {b} {A B} (hb : Slow b A) (h : A ≤ B) : Slow b B :=
  ⟨hb.reg, fun s hs => (hb.jet s hs).mono h⟩

theorem Slow.absorb {b A} (hb : Slow b A) (hA : 0 < A) (h : Window φ) :
    ∃ ψ z, Window ψ ∧ ‖z‖ = A ∧ ∀ s, φ s * b s = z * ψ s := by
  let z : 𝓒 := cpowN (Real.log A)
  have hz : ‖z‖ = A := by simp [z, norm_cpowN, Real.exp_log hA]
  have nz : z ≠ 0 := norm_pos_iff.1 (hz.symm ▸ hA)
  refine ⟨fun s => z⁻¹ * (φ s * b s), z,
    ⟨(RegularOn.const _).mul (h.reg.mul hb.reg), ?_, ?_⟩, hz, ?_⟩
  · intro s hs
    simpa [hz, hA.ne'] using
      (JetBound.const z⁻¹).mul ((h.jet s hs).mul (hb.jet s hs))
  · intro s hs hh
    rw [h.supp _ hs hh, zero_mul, mul_zero]
  · intro s
    rw [mul_inv_cancel_left₀ nz]

abbrev diff := dirDerivWithin (Y := 𝓒) univ (1 : 𝓡)

lemma diff_window (h : Window φ) : Window (diff φ) := by
  refine ⟨h.reg.cds_univ isOpen_Ioo [1], fun s hs => (h.jet s hs).cd (by simp),
    fun s hs far => ?_⟩
  have e : Filter.EventuallyEq (nhds s) φ (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.eventually_mem hs,
      (isOpen_lt continuous_const continuous_id.abs).eventually_mem far]
      with y hy hy' using h.supp y hy hy'
  exact (dirDerivWithin_congr_near e 1).trans (dirDerivWithin_const ..)

/-! ### Window IBP -/

def tone (k : 𝓡) (φ : 𝓡 → 𝓒) (s : 𝓡) := AsymptoticField.wave (-k*s) * φ s

lemma reg_tone (h : Window φ) (k : 𝓡) : RegularOn (tone k φ) interval :=
  ((RegularOn.const _).mul .id).wave.mul h.reg

lemma bound_tone (h : Window φ) (k : 𝓡) {s} (hs : s ∈ interval) : ‖tone k φ s‖ ≤ 1 := by
  rw [tone, norm_mul, norm_wave, one_mul]
  exact (h.jet s hs).bound [] (by simp)

private lemma tone_diff (h : Window φ) (k : 𝓡) {s} (hs : s ∈ interval) :
    diff (tone k φ) s = -(cI * k) * tone k φ s + tone k (diff φ) s := by
  have hi := RegularOn.id.regAt (isOpen_Ioo.mem_nhds hs)
  have ha := (RegularAt.const (-k)).mul hi
  have hg := h.reg.regAt (isOpen_Ioo.mem_nhds hs)
  unfold tone diff
  rw [ha.wave.cdr.dirDerivWithin_mul hg.cdr, ha.cdr.dirDerivWithin_wave,
    hi.cdr.dirDerivWithin_const_mul, dirDerivWithin_univ]
  simp [mul_assoc]

private def moment (k : 𝓡) (φ f : 𝓡 → 𝓒) :=
  integral pathIvl (tone k φ * f)

private lemma fundamental {f} (hf : RegularOn f interval) :
    integral pathIvl (diff f) = f 1 - f (-1) := by
  have reg : RegularOn (diff f) interval := hf.cds_univ isOpen_Ioo [1]
  rw [integral_eq pathIvl (reg.ni.mono path_sub)]
  refine intervalIntegral_eq_sub (hf.ni.mono path_sub) fun s hs => ?_
  rw [diff, dirDerivWithin_univ]
  exact (hf.regAt (isOpen_Ioo.mem_nhds (path_sub hs))).diff.hasFDerivAt.hasDerivAt.hasDerivWithinAt

private lemma ibp {f} (h : Window φ) (hf : RegularOn f interval) (k : 𝓡) :
    moment k φ (diff f) =
      cI * k * moment k φ f - moment k (diff φ) f := by
  rw [eq_sub_iff_add_eq, ← sub_eq_zero]
  unfold moment
  rw [← map_add, ← smul_eq_mul (cI * k), ← map_smul, ← map_sub]
  have hz : integral pathIvl (diff (tone k φ * f)) = 0 := by
    refine Eq.trans (fundamental ((reg_tone h k).mul hf)) ?_
    simp [tone, h.supp 1 (by constructor <;> norm_num) (by norm_num),
      h.supp (-1) (by constructor <;> norm_num) (by norm_num)]
  refine Eq.trans (integral_congr fun s hs => ?_) hz
  have ha := isOpen_Ioo.mem_nhds (path_sub hs)
  rw [show diff (tone k φ * f) s = diff (tone k φ) s * f s + tone k φ s * diff f s from
    ((reg_tone h k).regAt ha).cdr.dirDerivWithin_mul (hf.regAt ha).cdr 1, tone_diff h k (path_sub hs)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma length : ‖(1 : 𝓡) - -1‖ = 1 := by
  rw [sub_neg_eq_add, one_add_one_eq_two, norm_ofNat_col]

private lemma killed (h : Window φ) {k : 𝓡} (hi : 1 < ‖k‖) :
    integral pathIvl (tone k φ) = 0 := by
  have kp := zero_lt_one.trans hi
  have bound (n : ℕ) : ‖integral pathIvl (tone k φ)‖ ≤ ‖k‖⁻¹ ^ n := by
    induction n generalizing φ with
    | zero =>
      have ni := (reg_tone h k).ni.mono path_sub
      rw [integral_eq pathIvl ni, pow_zero]
      exact norm_intervalIntegral_le_short ni length.le fun _ hs => bound_tone h k (path_sub hs)
    | succ n ih =>
      have d : diff 1 = 0 := funext fun _ => dirDerivWithin_const ..
      have e := ibp (f := 1) h (.const _) k
      rw [d, moment, mul_zero, map_zero, eq_comm, sub_eq_zero] at e
      have v := ih (diff_window h)
      unfold moment at e
      rw [mul_one, mul_one] at e
      rw [← e, norm_mul, norm_mul] at v
      rw [pow_succ', le_inv_mul_iff₀ kp]
      simpa using v
  have hz := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr kp.le) (inv_lt_one_of_one_lt₀ hi)) bound
  exact norm_le_zero_iff.mp hz

/-! ### The vertical test -/

/-- Space-angle variables (time suppressed). -/
abbrev Plane := AsymptoticVector3 × Ang

/-- Complex test field on the plane. -/
abbrev Fn := Plane → 𝓒
abbrev Box (U : Set AsymptoticVector3) := U ×ˢ (univ : Set Ang)

/-- Vertical unit direction on label slices. -/
def vertDir : Plane := (asymptoticUnitVec 2, 0)

def line (L : 𝓡) (p : Plane) (s : 𝓡) : Plane :=
  p + s • (L⁻¹ • vertDir)

lemma line_pair (L : 𝓡) (p : Plane) (s : 𝓡) :
    line L p s = (p.1 + (s/L) • asymptoticUnitVec 2, p.2) := by
  rw [line, vertDir, smul_smul, div_eq_mul_inv]
  exact Prod.ext rfl (by simp)

def vertical (ξ L : 𝓡) (φ : 𝓡 → 𝓒) : Kernel Plane :=
  ⟨pathIvl, L⁻¹ • vertDir, tone (ξ/L) φ⟩

/-- Probe in the vertical through one point with central frequency ξ, bandwidth L
and window φ. -/
abbrev W (ξ L : 𝓡) (φ : 𝓡 → 𝓒) : Fn →ₗ[𝓒] Fn := (vertical ξ L φ).op

/-- The room needed for W with this bandwidth. -/
structure OpenBox (L : 𝓡) (U : Set AsymptoticVector3) : Prop where
  nz : L ≠ 0
  room : IsOpen (Box U)
  lines ⦃p⦄ : p ∈ Box U → MapsTo (line L p) interval (Box U)

variable {ξ L : 𝓡} {U : Set AsymptoticVector3} {f g : Fn} {p : Plane}

lemma OpenBox.packet (o : OpenBox L U) (h : Window φ) :
    (vertical ξ L φ).Fits (Box U) :=
  ⟨fun _ hp _ hs => o.lines hp (path_sub hs), length, (reg_tone h _).mono path_sub,
    fun _ hs => bound_tone h _ (path_sub hs)⟩

private lemma W_eq (ξ L) (φ f p) : W ξ L φ f p =
    integral pathIvl (fun s => tone (ξ/L) φ s * f (line L p s)) := rfl

/-- One adjusted window for one amplitude, uniform in all fields.
Thus one can apply this across angle projections. -/
lemma shift_window (h : Window φ) {b A} (hb : Slow b A) (hA : 0 < A) :
    ∃ ψ z, Window ψ ∧ ‖z‖ = A ∧
      ∀ (ξ L : 𝓡) {f g : Fn} {p : Plane},
        (∀ s ∈ interval, f (line L p s) = b s * g (line L p s)) →
        W ξ L φ f p = z * W ξ L ψ g p := by
  obtain ⟨ψ, z, hψ, hz, e⟩ := hb.absorb hA h
  refine ⟨ψ, z, hψ, hz, fun ξ L f g p he => ?_⟩
  rw [W_eq, W_eq, ← smul_eq_mul z, ← map_smul]
  exact integral_congr fun s hs => by
    rw [he s (path_sub hs), Pi.smul_apply, tone, tone, smul_eq_mul,
      mul_assoc, ← mul_assoc (φ s), e]
    ring

lemma W_zero (h : Window φ) {A}
    (hf : Slow (fun s => f (line L p s)) A) (hi : 1 < ‖ξ/L‖) :
    W ξ L φ f p = 0 := by
  obtain ⟨ψ, z, hw, _, e⟩ := shift_window h (hf.mono (le_max_left A 1))
    (zero_lt_one.trans_le (le_max_right _ _))
  rw [e ξ L (g := 1) (fun _ _ => (mul_one _).symm), W_eq]
  simp [killed hw hi]

/-- Vertical derivative is multiplication by iξ plus a term costing ‖L‖. -/
lemma OpenBox.W_vertical (o : OpenBox L U) (h : Window φ) (hf : RegularOn f (Box U))
    (hp : p ∈ Box U) :
    W ξ L φ (dirDerivWithin univ vertDir f) p =
      cI * ξ * W ξ L φ f p - L * W ξ L (diff φ) f p := by
  let g s := f (line L p s)
  let add : 𝓡 →L[𝓡] Plane := (ContinuousLinearMap.id 𝓡 𝓡).smulRight (L⁻¹ • vertDir)
  have rg : RegularOn g interval := hf.comp (.add (.const _) (.smul .id (.const _))) (o.lines hp)
  have along (s : 𝓡) (hs : s ∈ path) :
      dirDerivWithin univ vertDir f (line L p s) = L * diff g s := by
    have at_s := hf.regAt (o.room.mem_nhds (o.lines hp (path_sub hs)))
    have dc : diff g s = dirDerivWithin univ (add 1) f (line L p s) :=
      CDR.cds_comp_affine (x := s) p add at_s.cdr [1]
    rw [dc, show add 1 = L⁻¹ • vertDir from one_smul 𝓡 _,
      dirDerivWithin_univ, dirDerivWithin_univ, map_smul]
    rw [← Algebra.smul_def, smul_inv_smul₀ o.nz]
  have ib : moment (ξ/L) φ (diff g) =
      cI * ↑(ξ/L) * W ξ L φ f p - W ξ L (diff φ) f p := ibp h rg _
  have lift : W ξ L φ (dirDerivWithin univ vertDir f) p =
      (L : 𝓒) * moment (ξ/L) φ (diff g) := by
    rw [W_eq, moment, ← smul_eq_mul (L : 𝓒), ← map_smul]
    exact integral_congr fun s hs => by rw [along s hs, mul_left_comm]; rfl
  rw [lift, ib, mul_sub, ← mul_assoc, mul_left_comm _ cI, ← map_mul, mul_div_cancel₀ _ o.nz]

end

/-!
## Projection in the probe angle

Below: `Y` tests by the vertical window and then projects onto any probe
mode; we quote estimates for this combination, including at mode
zero. The functions tested in the proof have a cutoff (in fact
standard modes, or just one pair). Consequently:

* we can propagate spectral support to `Y` by commuting the two
  operations (`Band.op` below);
* estimates on `Y` immediately estimate the vertical test by Fourier
  inversion (`Band.bound`), including a separate oscillation bound if
  desired (`Band.osc`).
-/

section

/-- Plane direction in angle i. -/
def angle (i : Index) : Plane := (0, Pi.single i 1)

lemma smul_angle (i : Index) (s : 𝓡) : s • angle i = (0, Pi.single i s) := by
  refine Prod.ext (by simp [angle]) ?_
  funext j
  by_cases e : j = i
  · subst j; simp [angle]
  · simp [angle, e]

/-- Probe turn. -/
def turn (p : Plane) (s : 𝓡) : Plane := p + s • angle probe

lemma turn_pair (p : Plane) (s : 𝓡) :
    turn p s = (p.1, p.2 + Pi.single probe s) := by
  apply Prod.ext <;> simp [turn, smul_angle]

lemma turn_mem {U : Set AsymptoticVector3} {p : Plane} (hp : p ∈ Box U) (s) : turn p s ∈ Box U := by
  rw [turn_pair]
  exact ⟨hp.1, trivial⟩

def projector (m : 𝓡) : Kernel Plane :=
  ⟨⟨0, 1, zero_le_one⟩, angle probe, cchar 1 (-m)⟩

/-- Probe-mode projector (`m = 0`: mean projection). -/
abbrev P (m : 𝓡) : Fn →ₗ[𝓒] Fn := (projector m).op

variable {U : Set AsymptoticVector3} {p : Plane} {f g : Fn} {m : 𝓡}

lemma proj (m) : (projector m).Fits (Box U) :=
  ⟨fun p hp s _ => turn_mem hp s, by simp [projector],
    (regular_cchar _ _).mono (subset_univ _), fun s _ => (norm_cchar _ _ _).le⟩

lemma P_eq (h : NearlyInternalOn f (Box U)) (hp : p ∈ Box U) (m) :
    P m f p = pcf 1 (fun s => f (turn p s)) m := by
  simp only [pcf, inv_one, one_smul]
  exact (proj m).formula h hp

lemma P_mean (h : NearlyInternalOn f (Box U)) (hp : p ∈ Box U) :
    P 0 f p = intervalIntegral 0 1 (fun s => f (turn p s)) := by
  rw [P_eq h hp, pcf_zero, inv_one, one_smul]

lemma ni_turn (h : NearlyInternalOn f (Box U))
    (hp : p ∈ Box U) : NearlyInternal (fun s => f (turn p s)) :=
  h.comp (.add (.const _) (.smul .id (.const _))) (fun s _ => turn_mem hp s)

/-- Periodicity in each angle on the workspace `U`. -/
def Wrap (U : Set AsymptoticVector3) (f : Fn) :=
  ∀ (i : Index) (p : Plane), p ∈ Box U → f (p + angle i) = f p

lemma Wrap.periodic (h : Wrap U f) (hp : p ∈ Box U) :
    Function.Periodic (fun s => f (turn p s)) 1 := by
  intro s
  simp only [turn, add_smul, one_smul, ← add_assoc]
  exact h probe _ (turn_mem hp s)

/-- Pure mode. -/
lemma Wrap.pure (h : Wrap U f) (n : NearlyInternalOn f (Box U)) (hp : p ∈ Box U) (hm : m ∈ cInt) (s) :
    P m f (turn p s) = cchar 1 m s * P m f p := by
  rw [P_eq n (turn_mem hp s), P_eq n hp,
    ← pcf_translate (ni_turn n hp) (h.periodic hp) hm s]
  simp [turn, add_smul, add_assoc]

lemma Wrap.op (h : Wrap U f) {K} (k : Kernel.Fits K (Box U)) : Wrap U (K.op f) := by
  intro i p hp
  exact K.through fun s hs => by
    rw [Kernel.shift, add_right_comm]
    exact h i _ (k.maps hp hs)

/-- Modes suitable for pointwise reconstruction; in our use, standard modes or a pair. -/
structure Recover (D : Set 𝓡) : Prop where
  int : ∀ ⦃m⦄, m ∈ D → m ∈ cInt
  /-- No loss from Fourier estimates on `D`. -/
  read {f : 𝓡 → 𝓒} : NearlyInternal f → Function.Periodic f 1 →
    (∀ m ∈ cInt, m ∉ D → pcf 1 f m = 0) →
    ∀ {A}, (∀ m ∈ D, ‖pcf 1 f m‖ ≤ A) → ‖f 0‖ ≤ A

/-- NI, periodic and spectrally supported on probe modes `D`. -/
structure Band (D : Set 𝓡) (U : Set AsymptoticVector3) (f : Fn) : Prop where
  ni : NearlyInternalOn f (Box U)
  wrap : Wrap U f
  tail ⦃m : 𝓡⦄ : m ∈ cInt → m ∉ D → EqOn (P m f) 0 (Box U)

variable {D : Set 𝓡}

lemma Band.bound (h : Band D U f) (d : Recover D) (hp : p ∈ Box U) {A}
    (b : ∀ m ∈ D, ‖P m f p‖ ≤ A) : ‖f p‖ ≤ A := by
  simpa [turn] using d.read (ni_turn h.ni hp) (h.wrap.periodic hp)
    (fun m hi hm => by rw [← P_eq h.ni hp]; exact h.tail hi hm hp)
    (fun m hm => by rw [← P_eq h.ni hp]; exact b m hm)

lemma Band.sub (h : Band D U f) (h' : Band D U g) : Band D U (f - g) where
  ni := h.ni.sub h'.ni
  wrap i p hp := congrArg₂ (· - ·) (h.wrap i p hp) (h'.wrap i p hp)
  tail m hi hm p hp := by
    rw [map_sub, Pi.sub_apply, h.tail hi hm hp, h'.tail hi hm hp, sub_self, Pi.zero_apply]

lemma project_osc (n : NearlyInternalOn f (Box U)) (w : Wrap U f) (hp : p ∈ Box U) (hm : m ∈ cInt) :
    P m (f - P 0 f) p = if m = 0 then 0 else P m f p := by
  rw [map_sub, Pi.sub_apply, P_eq ((proj 0).ni n) hp]
  simp_rw [w.pure n hp (zero_mem _), cchar_zero_left, one_mul]
  rw [pcf_const one_ne_zero _ hm]
  split
  · subst m; exact sub_self _
  · exact sub_zero _

lemma Band.op (h : Band D U f) {K} (k : Kernel.Fits K (Box U)) :
    Band D U (K.op f) := by
  refine ⟨k.ni h.ni, h.wrap.op k, fun m hi hm p hp => ?_⟩
  rw [(proj m).commute k h.ni hp, k.congr (h.tail hi hm) hp, map_zero]

lemma Band.osc (h : Band D U f) (d : Recover D) (hp : p ∈ Box U) {A}
    (ha : 0 ≤ A) (b : ∀ m ∈ D, m ≠ 0 → ‖P m f p‖ ≤ A) :
    ‖f p - P 0 f p‖ ≤ A := by
  refine (h.sub (h.op (proj 0))).bound d hp fun m hm => ?_
  rw [project_osc h.ni h.wrap hp (d.int hm)]
  split
  · simpa
  · exact b m hm ‹_›

lemma Band.smul (h : Band D U f) (z : 𝓒) : Band D U (z • f) where
  ni := (NearlyInternalOn.const _).mul h.ni
  wrap i p hp := congrArg (z * ·) (h.wrap i p hp)
  tail _ hi hm p hp := by rw [map_smul, Pi.smul_apply, h.tail hi hm hp, Pi.zero_apply, smul_zero]

lemma Band.ci {a b : 𝓡} {f : 𝓡 → Fn} (n : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ Box U))
    (h : ∀ t ∈ uIcc a b, Band D U (f t)) :
    Band D U (fun p => intervalIntegral a b (fun t => f t p)) where
  ni := NearlyInternalOn.intervalIntegral_const n.swapPair
  wrap i p hp := intervalIntegral_congr fun t ht => (h t ht).wrap i p hp
  tail m hi hm p hp := by
    exact ((proj m).fubini n hp).trans
      (intervalIntegral_eq_zero_of_uIcc fun t ht => (h t ht).tail hi hm hp)

/-! ### The two frequency ranges -/

def standard : Set 𝓡 := {m | ∃ k : ℤ, m = k}

lemma recover_standard : Recover standard where
  int := by rintro _ ⟨k, rfl⟩; exact intCast_mem _ _
  read n per tail _ b := StdBand.norm_le ⟨n, per, fun hi => tail _ hi⟩ (fun k => b _ ⟨k, rfl⟩) 0

lemma band_standard (n : NearlyInternalOn f (Box U)) (w : Wrap U f)
    (b : ∀ p ∈ Box U, StdBand (fun s => f (turn p s))) : Band standard U f where
  ni := n
  wrap := w
  tail _ hi hm p hp := (P_eq n hp _).trans ((b p hp).tail hi hm)

lemma recover_pair {l r : 𝓡} (hl : l ∈ cInt) (hr : r ∈ cInt) :
    Recover {l, r} where
  int := by simpa using And.intro hl hr
  read {f} n per tail A b := by
    refine norm_le_of_pcf_decay n per one_pos {l, r} (fun k hi => ?_) 0
    by_cases h : k ∈ ({l, r} : Set 𝓡)
    · exact ⟨k, by simpa using h, by simpa using b k h⟩
    · refine ⟨l, by simp, ?_⟩
      rw [tail k hi h, norm_zero, mul_zero]
      exact (norm_nonneg _).trans (b l (by simp))

lemma band_pair (hi : m ∈ cInt) (n : NearlyInternalOn f (Box U)) (w : Wrap U f)
    (pure : ∀ p ∈ Box U, ∃ c, ∀ s, f (turn p s) = cre (c * cchar 1 m s)) :
    Band {m, -m} U f where
  ni := n
  wrap := w
  tail l il hl p hp := by
    obtain ⟨c, hc⟩ := pure p hp
    have e : (fun s => f (turn p s)) =
        fun s => c/2 * cchar 1 m s + star c/2 * cchar 1 (-m) s := by
      funext s
      rw [hc, cre_eq_half, star_mul', star_cchar, add_div, mul_div_right_comm,
        mul_div_right_comm (star c)]
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hl
    have v k := (regular_cchar (1 : 𝓡) k).ni.mono (subset_univ (uIcc 0 1))
    rw [P_eq n hp, e, pcf_add ((NearlyInternalOn.const _).mul (v _))
      ((NearlyInternalOn.const _).mul (v _)),
      pcf_cmul _ (v _), pcf_cmul _ (v _), pcf_cchar one_ne_zero hi il,
      pcf_cchar one_ne_zero (neg_mem hi) il, ite_eq_right hl.1, ite_eq_right hl.2,
      mul_zero, mul_zero, zero_add, Pi.zero_apply]

end

/-!
## Packet testing calculus

`Y`: test and project; commutations and bounds. In particular
`Coefficient.error`: the sensitive part of the coefficient is
allowed to mix probe modes; we exploit that apart from this tiny
part the multiplication is diagonal (commutes with projection).
-/

section

/-- Combined test: `W` then `P`. -/
def Y (ξ L : 𝓡) (φ : 𝓡 → 𝓒) (m : 𝓡) : Fn →ₗ[𝓒] Fn :=
  (P m).comp (W ξ L φ)

lemma Y_apply (ξ L φ m f) : Y ξ L φ m f = P m (W ξ L φ f) := rfl

variable {ξ L : 𝓡} {φ : 𝓡 → 𝓒} {m : 𝓡} {f g : Fn} {U : Set AsymptoticVector3} {p : Plane}

lemma shift_Y (h : Window φ) {b A} (hb : Slow b A) (hA : 0 < A) (ξ L m) :
    ∃ ψ z, Window ψ ∧ ‖z‖ = A ∧
      ∀ {f g : Fn} {p},
        (∀ y s, s ∈ interval →
          f (line L (turn p y) s) = b s * g (line L (turn p y) s)) →
        Y ξ L φ m f p = z * Y ξ L ψ m g p := by
  obtain ⟨ψ, z, hψ, hz, e⟩ := shift_window h hb hA
  exact ⟨ψ, z, hψ, hz, fun he => (projector m).along (fun y _ => e ξ L (he y))⟩

namespace OpenBox

variable (o : OpenBox L U) (h : Window φ)
include o h

lemma congr (e : EqOn f g (Box U)) : EqOn (Y ξ L φ m f) (Y ξ L φ m g) (Box U) :=
  (proj m).congr ((o.packet h).congr e)

/-- Estimate from bounds before vertical testing. -/
lemma test {A : ℝ} (n : NearlyInternalOn f (Box U))
    (b : ∀ p ∈ Box U, ‖P m f p‖ ≤ A) (hp : p ∈ Box U) :
    ‖Y ξ L φ m f p‖ ≤ A := by
  have w := o.packet (ξ := ξ) h
  rw [Y_apply, (proj m).commute w n hp]
  exact w.norm ((proj m).ni n) hp fun _ hs => b _ (w.maps hp hs)

lemma reg (hf : RegularOn f (Box U)) : RegularOn (Y ξ L φ m f) (Box U) :=
  (proj m).reg o.room ((o.packet h).reg o.room hf)

lemma jet (hf : RegularOn f (Box U)) {V : Set Plane} {C : ℝ}
    (b : ∀ p ∈ Box U, JetBound V f p C) (hp : p ∈ Box U) :
    JetBound V (Y ξ L φ m f) p C :=
  (proj m).jet o.room ((o.packet h).reg o.room hf) (fun _ => (o.packet h).jet o.room hf b) hp

lemma derivative (hf : RegularOn f (Box U)) (hp : p ∈ Box U) (v) :
    Y ξ L φ m (dirDerivWithin univ v f) p = dirDerivWithin univ v (Y ξ L φ m f) p := by
  have w := o.packet (ξ := ξ) h
  symm
  exact ((proj m).dirDerivWithin_op o.room (w.reg o.room hf) v hp).trans <|
    (proj m).congr (fun _ => w.dirDerivWithin_op o.room hf v) hp

lemma vertical (hf : RegularOn f (Box U)) (hp : p ∈ Box U) :
    Y ξ L φ m (dirDerivWithin univ vertDir f) p =
      cI * ξ * Y ξ L φ m f p - L * Y ξ L (diff φ) m f p := by
  let rhs := (cI * ξ) • W ξ L φ f - (L : 𝓒) • W ξ L (diff φ) f
  have eq : EqOn (W ξ L φ (dirDerivWithin univ vertDir f)) rhs (Box U) :=
    fun _ => o.W_vertical h hf
  refine Eq.trans ((proj m).congr eq hp) ?_
  unfold rhs
  rw [map_sub, map_smul, map_smul]
  rfl

lemma family {f : 𝓡 → Fn} {T : Set 𝓡} (n : NearlyInternalOn (Function.uncurry f) (T ×ˢ Box U)) :
    NearlyInternalOn (fun z => Y ξ L φ m (f z.1) z.2) (T ×ˢ Box U) :=
  (proj m).family (f := fun t => W ξ L φ (f t)) ((o.packet h).family n)

lemma fubini {a b : 𝓡} {f : 𝓡 → Fn} (n : NearlyInternalOn (Function.uncurry f) (uIcc a b ×ˢ Box U))
    (hp : p ∈ Box U) :
    Y ξ L φ m (fun q => intervalIntegral a b (fun t => f t q)) p =
      intervalIntegral a b (fun t => Y ξ L φ m (f t) p) :=
  ((proj m).congr (fun _ => (o.packet h).fubini n) hp).trans
    ((proj m).fubini ((o.packet h).family n) hp)
end OpenBox

/-! ### Error of freezing a coefficient -/

def reset (p : Plane) := (p.1, Sound.fix p.2)

lemma reset_eq (p : Plane) : reset p = turn p (-p.2 probe) := by
  rw [turn_pair]
  refine Prod.ext rfl ?_
  funext i
  by_cases e : i = probe
  · subst i; simp [reset, Sound.fix]
  · simp [reset, Sound.fix, e]

lemma reset_turn (p : Plane) (s) : reset (turn p s) = reset p := by
  rw [turn_pair]
  refine Prod.ext rfl ?_
  funext i
  by_cases e : i = probe
  · subst i; simp [reset, Sound.fix]
  · simp [reset, Sound.fix, e]

lemma reset_mem (hp : p ∈ Box U) : reset p ∈ Box U := ⟨hp.1, trivial⟩

lemma reset_line (L p s) : reset (line L p s) = line L (reset p) s := by
  rw [line_pair, line_pair]
  rfl

private lemma reset_ni : NearlyInternalOn reset (Box U) := by
  simp_rw [show reset = _ from funext reset_eq]
  exact .add .id (.smul (NearlyInternalOn.id.snd.apply _).neg (.const _))

/-- A coefficient with slow vertical variation in the test box, and finer control on
the probe-dependent part. Variations must be small even as multipliers on test windows. -/
structure Coefficient (U : Set AsymptoticVector3) (L : 𝓡) (r τ : ℝ) (c : Fn) : Prop where
  ni : NearlyInternalOn c (Box U)
  drift ⦃p : Plane⦄ : p ∈ Box U → Slow (fun s => c (line L p s) - c p) r
  osc ⦃p : Plane⦄ : p ∈ Box U →
    Slow (fun s => c (line L p s) - c (line L (reset p) s)) τ

/-- Freeze at current x and probe angle zero. If `r` covers the oscillation cost `τ`
times the worst probe-mode price ratio, pay `r`. -/
lemma Coefficient.error (o : OpenBox L U) {c : Fn} {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ)
    (hc : Coefficient U L r τ c) {D} (d : Recover D) (b : Band D U f)
    {A : 𝓡 → ℝ} (hm : m ∈ D)
    (price : ∀ k ∈ D, τ * A k ≤ r * A m)
    (bound : ∀ k ∈ D, ∀ {ψ}, Window ψ → ∀ ⦃p⦄, p ∈ Box U → ‖Y ξ L ψ k f p‖ ≤ A k)
    (h : Window φ) (hp : p ∈ Box U) :
    ‖Y ξ L φ m (c * f) p - c (reset p) * Y ξ L φ m f p‖ ≤ r * A m := by
  let fixed := (c ∘ reset) * f
  rw [← smul_eq_mul (c (reset p)), ← Pi.smul_apply, ← map_smul,
    ← sub_add_sub_cancel _ (Y ξ L φ m fixed p),
    ← Pi.sub_apply, ← map_sub, ← Pi.sub_apply (Y ξ L φ m fixed), ← map_sub]
  refine um_add ?_ ?_
  · have n : NearlyInternalOn (c*f - fixed) (Box U) :=
      (hc.ni.mul b.ni).sub ((hc.ni.comp reset_ni (fun _ => reset_mem)).mul b.ni)
    refine (proj m).norm ((o.packet h).ni n) hp fun s _ => ?_
    have q := turn_mem hp s
    change ‖W ξ L φ (c*f - fixed) (turn p s)‖ ≤ _
    obtain ⟨ψ, z, hψ, hz, e⟩ := shift_window h (hc.osc q) ht
    rw [e ξ L (g := f), norm_mul, hz, ← le_div_iff₀' ht]
    · exact (b.op (o.packet hψ)).bound d q fun k hk =>
        (bound k hk hψ q).trans ((le_div_iff₀' ht).2 (price k hk))
    · intro t _
      simp [fixed, reset_line, sub_mul]
  · obtain ⟨ψ, z, hψ, hz, e⟩ := shift_Y h (hc.drift (reset_mem hp)) hr ξ L m
    rw [e (g := f), norm_mul, hz]
    · exact mul_le_mul_of_nonneg_left (bound m hm hψ hp) hr.le
    · intro y s _
      simp [fixed, reset_line, reset_turn, sub_mul]

end

end PressureFeedback.Vertical.Tests

end

end OAI.MathematicalPhysics.NavierStokes
