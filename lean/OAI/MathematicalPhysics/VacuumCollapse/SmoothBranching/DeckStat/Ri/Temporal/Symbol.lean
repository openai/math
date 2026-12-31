module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Symbols for graph deformation

Symbols as in `Stat`, with two extra variables `u` (amount by which
the graph moves) and `s` (natural time). We use two levels of jet
estimates: macroscopic (rate 1), and rough (with variation allowed as
fast as `knee N`). Implement the joint jet calculus here; `At` says
that a symbol is of specified size at **one point**, at some rate,
in the sense of full jets. The frequency argument is actual frequency,
so we always estimate its derivatives on scale `N`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix TangentTactic Ultra.Grow

open Ultra Micro Stat Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped Topology Matrix ContDiff
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N

/-! ## Variables -/

abbrev Z := ℝ × ℝ × PS 3

abbrev Z.u (z : Z) := z.1
abbrev Z.s (z : Z) := z.2.1
abbrev Z.x (z : Z) := z.2.2.1
abbrev Z.ξ (z : Z) := z.2.2.2

def Time (z : Z) : Prop := |z.u| < 2

variable {E F G : Type}

/-- Horizontal symbol at fixed times. -/
def slice (f : Z → E) (u s : ℝ) : PS 3 → E :=
  fun z => f (u, s, z)

/-- Extend spatially. -/
def space (f : X → E) : Z → E :=
  fun z => f z.x

/-! ### Partial derivatives

For horizontal directions we use slice derivatives. This makes contact
with the symbolic calculus direct, e.g. the composition terms can
be expanded with identities valid without any hypotheses.
-/

def eu : Z := (1, 0, 0, 0)
def es : Z := (0, 1, 0, 0)

def ex (i : Fin 3) : Z := (0, 0, Pi.single i 1, 0)
def ek (i : Fin 3) : Z := (0, 0, 0, Pi.single i 1)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Z → E} {z : Z}

def joint (v : Z) (f : Z → E) (z : Z) : E :=
  fderiv ℝ f z v

def horiz (v : PS 3) (f : Z → E) (z : Z) : E :=
  fderiv ℝ (slice f z.u z.s) z.2.2 v

abbrev du : (Z → E) → Z → E := joint eu
abbrev ds : (Z → E) → Z → E := joint es

abbrev dx (i : Fin 3) : (Z → E) → Z → E := horiz (ex i).2.2
abbrev dk (i : Fin 3) : (Z → E) → Z → E := horiz (ek i).2.2

theorem horiz_eq (h : DifferentiableAt ℝ f z) (v : PS 3) :
    horiz v f z = joint (0, 0, v) f z := by
  unfold horiz slice joint
  tangent_deriv
  · rfl
  · exact h

theorem dx_eq (h : DifferentiableAt ℝ f z) (i : Fin 3) :
    dx i f z = joint (ex i) f z := horiz_eq h _

theorem dk_eq (h : DifferentiableAt ℝ f z) (i : Fin 3) :
    dk i f z = joint (ek i) f z := horiz_eq h _

theorem joint_congr (h : f =ᶠ[𝓝 z] g) (v : Z) :
    joint v f =ᶠ[𝓝 z] joint v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congr($(hy) v)

theorem horiz_congr (h : f =ᶠ[𝓝 z] g) (v : PS 3) :
    horiz v f =ᶠ[𝓝 z] horiz v g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have h₁ : Tendsto (fun w => (y.u, y.s, w)) (𝓝 y.2.2) (𝓝 y) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have h₂ : slice f y.u y.s =ᶠ[𝓝 y.2.2] slice g y.u y.s :=
    hy.comp_tendsto h₁
  exact congr($(h₂.fderiv_eq) v)

end

theorem Time.mem {z : Z} (h : Time z) : ∀ᶠ y in 𝓝 z, Time y :=
  (isOpen_lt continuous_fst.abs continuous_const).mem_nhds h

/-! ## Periodicity -/

def step (k : Λ 3) : Z := (0, 0, grid k, 0)

def Per (f : Z → E) : Prop := ∀ z k, f (z + step k) = f z

namespace Per

variable {f : Z → E} {g : Z → F}

theorem const (a : E) : Per (fun _ => a) := fun _ _ => rfl

theorem map (T : E → F) (hf : Per f) : Per (fun z => T (f z)) :=
  fun z k => congrArg T (hf z k)

theorem map₂ (T : E → F → G) (hf : Per f) (hg : Per g) : Per (fun z => T (f z) (g z)) :=
  fun z k => congr(T $(hf z k) $(hg z k))

theorem add [Add E] {g : Z → E} (hf : Per f) (hg : Per g) : Per (fun z => f z + g z) :=
  hf.map₂ _ hg

theorem sub [Sub E] {g : Z → E} (hf : Per f) (hg : Per g) : Per (fun z => f z - g z) :=
  hf.map₂ _ hg

theorem smul [SMul E F] (hf : Per f) (hg : Per g) : Per (fun z => f z • g z) :=
  hf.map₂ _ hg

theorem mul [HMul E F G] (hf : Per f) (hg : Per g) : Per (fun z => f z * g z) :=
  hf.map₂ _ hg

theorem sum [AddCommMonoid E] {I : Type} {s : Finset I} {f : I → Z → E}
    (hf : ∀ i ∈ s, Per (f i)) : Per (fun z => ∑ i ∈ s, f i z) :=
  fun z k => Finset.sum_congr rfl (fun i hi => hf i hi z k)

theorem shifted (hf : Per f) (u s : ℝ) (x ξ : X) (k : Λ 3) :
    f (u, s, x + grid k, ξ) = f (u, s, x, ξ) := by
  simpa only [step, Prod.mk_add_mk, add_zero] using hf (u, s, x, ξ) k

theorem of_shift (h : ∀ u s x ξ k, f (u, s, x + grid k, ξ) = f (u, s, x, ξ)) : Per f := by
  rintro ⟨u, s, x, ξ⟩ k
  simpa only [step, Prod.mk_add_mk, add_zero] using h u s x ξ k

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint (hf : Per f) (v : Z) : Per (joint v f) := by
  intro z k
  unfold Temporal.joint
  rw [← fderiv_comp_add_right, show (fun z => f (z + step k)) = f from funext fun z => hf z k]

theorem horiz (hf : Per f) (v : PS 3) : Per (horiz v f) := by
  apply of_shift
  intro u s x ξ k
  change fderiv ℝ (slice f u s) (x + grid k, ξ) v = _
  have per : (fun z => slice f u s (z + (grid k, 0))) = slice f u s := by
    funext ⟨x', ξ'⟩
    rw [Prod.mk_add_mk, add_zero]
    exact hf.shifted _ _ _ _ _
  rw [show (x + grid k, ξ) = (x, ξ) + (grid k, 0) by rw [Prod.mk_add_mk, add_zero],
      ← fderiv_comp_add_right, per]
  rfl

end Per

/-! ## Jets -/

def stretch (a b : ℝ) (z : Z) : Z :=
  (a * z.u, a * z.s, a • z.x, b • z.ξ)

def liftAt (r n : ℝ) (z : Z) (y : Z) : Z :=
  z + stretch r⁻¹ n y

def lowerAt (r n : ℝ) (z : Z) (y : Z) : Z :=
  stretch r n⁻¹ (y - z)

section
open scoped SmoothAt
variable {r n : ℝ}

theorem stretch_stretch (a b c d : ℝ) (z : Z) :
    stretch a b (stretch c d z) = stretch (a * c) (b * d) z := by
  simp only [stretch, Z.u, Z.s, Z.x, Z.ξ, mul_assoc, mul_smul]

theorem stretch_one (z : Z) : stretch 1 1 z = z := by
  simp only [stretch, one_mul, one_smul]

theorem stretch_zero (a b : ℝ) : stretch a b 0 = 0 := by
  simp only [stretch, Z.u, Z.s, Z.x, Z.ξ, Prod.fst_zero, Prod.snd_zero, mul_zero, smul_zero]; rfl

theorem liftAt_zero (r n : ℝ) (z : Z) : liftAt r n z 0 = z := by
  rw [liftAt, stretch_zero, add_zero]

theorem lowerAt_self (r n : ℝ) (z : Z) : lowerAt r n z z = 0 := by
  rw [lowerAt, sub_self, stretch_zero]

theorem lift_lower (hr : r ≠ 0) (hn : n ≠ 0) (z y : Z) :
    liftAt r n z (lowerAt r n z y) = y := by
  rw [liftAt, lowerAt, stretch_stretch, inv_mul_cancel₀ hr, mul_inv_cancel₀ hn,
    stretch_one, add_sub_cancel]

theorem lower_lift (r' : ℝ) (hn : n ≠ 0) (z y : Z) :
    lowerAt r n z (liftAt r' n z y) = stretch (r * r'⁻¹) 1 y := by
  rw [lowerAt, liftAt, add_sub_cancel_left, stretch_stretch, inv_mul_cancel₀ hn]

theorem liftAt_tan (z y v : Z) : HasTan y v (liftAt r n z) (stretch r⁻¹ n v) := by
  unfold liftAt stretch Z.u Z.s Z.x Z.ξ
  tangent_deriv
  simp only [zero_mul, zero_add, zero_smul]

theorem liftAt_tendsto (r n : ℝ) (z : Z) : Tendsto (liftAt r n z) (𝓝 0) (𝓝 z) := by
  simpa only [ContinuousAt, liftAt_zero] using
    (liftAt_tan (r := r) (n := n) z 0 0).diff.continuousAt

theorem lowerAt_cd (k : ℕ∞ω) (z y : Z) : ContDiffAt ℝ k (lowerAt r n z) y := by
  unfold lowerAt stretch Z.u Z.s Z.x Z.ξ
  smooth_at

end

section
variable [Freq]

theorem nz : Ev (N ≠ 0) := Freq.huge.pos.mono fun h => h.ne'

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

def At (b : Budget) (z : Hy Z) (r A : Hy ℝ) (f : Hy (Z → E)) : Prop :=
  AllJetAt b A (fun y => f (liftAt r N z y)) 0

namespace At
open scoped Ultra.JGrow

variable {b : Budget} {z : Hy Z} {r A B : Hy ℝ} {f g : Hy (Z → E)}

theorem jet (hf : At b z r A f) :
    AllJetAt b A (fun y => f (liftAt r N z y)) 0 := hf

theorem mono (hf : At b z r A f) (h : A ≲[b] B) : At b z r B f :=
  hf.jet.mono h

theorem budget {c : Budget} (hf : At b z r A f) (h : b ≤ c) : At c z r A f :=
  hf.jet.mono_budget h

theorem val (hf : At b z r A f) : ‖f z‖ ≲[b] A := by
  simpa only [liftAt_zero] using hf.jet.val

theorem congr (hf : At b z r A f) (h : Ev (g =ᶠ[𝓝 z] f)) : At b z r A g :=
  hf.jet.congr (h.mono fun he => he.comp_tendsto (liftAt_tendsto ..))

theorem eq (hf : At b z r A f) (h : Ev (g = f)) : At b z r A g :=
  hf.congr <| h.mono fun he => he ▸ EventuallyEq.rfl

theorem point (hf : At b z r A f) {z' : Hy Z} (h : Ev (z = z')) : At b z' r A f := by
  apply hf.jet.congr
  filter_upwards [h] with i hi
  rw [hi]

theorem const {c : Hy E} (hc : ‖c‖ ≲[b] A) : At b z r A (fun _ => c) :=
  AllJetAt.const hc

theorem zero : At b z r A (fun _ => (0 : E)) :=
  AllJetAt.zero

theorem add (hf : At b z r A f) (hg : At b z r A g) :
    At b z r A (fun y => f y + g y) :=
  hf.jet.add hg.jet

theorem neg (hf : At b z r A f) : At b z r A (fun y => -f y) :=
  hf.jet.neg

theorem sub (hf : At b z r A f) (hg : At b z r A g) :
    At b z r A (fun y => f y - g y) :=
  hf.jet.sub hg.jet

theorem map (T : E →L[ℝ] F) (hf : At b z r A f) :
    At b z r A (fun y => T (f y)) :=
  hf.jet.map T

theorem bilinear (T : E →L[ℝ] F →L[ℝ] G)
    {g : Hy (Z → F)} (hf : At b z r A f) (hg : At b z r B g) :
    At b z r (A * B) (fun y => T (f y) (g y)) :=
  hf.jet.bilinear T hg.jet

theorem smul {f : Hy (Z → ℝ)} (hf : At b z r A f) (hg : At b z r B g) :
    At b z r (A * B) (fun y => f y • g y) :=
  hf.jet.smul hg.jet

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (Z → R)}
    (hf : At b z r A f) (hg : At b z r B g) :
    At b z r (A * B) (fun y => f y * g y) :=
  hf.jet.mul hg.jet

theorem sum {I : Type} {s : Finset I} {f : Hy (I → Z → E)}
    (hf : ∀ i ∈ s, At b z r A (f i)) :
    At b z r A (fun y => ∑ i ∈ s, f i y) :=
  AllJetAt.sum fun i hi => (hf i hi).jet

theorem cscale [Module ℂ E] [IsBoundedSMul ℂ E] [IsScalarTower ℝ ℂ E]
    (hf : At b z r A f) (c : ℂ) :
    At b z r A (fun y => c • f y) :=
  hf.map (ContinuousLinearMap.lsmul ℝ ℂ c)

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def times : Matrix I J ℂ →L[ℝ] Matrix J K ℂ →L[ℝ] Matrix I K ℂ :=
  let T : Matrix I J ℂ →ₗ[ℝ] Matrix J K ℂ →ₗ[ℝ] Matrix I K ℂ :=
    LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul (fun _ _ _ => Matrix.smul_mul ..)
      Matrix.mul_add (fun _ _ _ => Matrix.mul_smul ..)
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

theorem mat {f : Hy (Z → Matrix I J ℂ)} {g : Hy (Z → Matrix J K ℂ)}
    (hf : At b z r A f) (hg : At b z r B g) :
    At b z r (A * B) (fun y => f y * g y) :=
  hf.bilinear times hg

def starT : Matrix I J ℂ →L[ℝ] Matrix J I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro _ _; simp only [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply]
  }

theorem conjTranspose {f : Hy (Z → Matrix I J ℂ)} (hf : At b z r A f) :
    At b z r A (fun y => (f y)ᴴ) :=
  hf.map starT

theorem copy (v : F) {f : Hy (Z → ℝ)} (hf : At b z r A f) :
    At b z r A (fun y => f y • v) :=
  hf.map ((ContinuousLinearMap.lsmul ℝ ℝ).flip v)

end

theorem cd (hf : At b z r A f) (hr : Ev (r ≠ 0)) (k : ℕ) : Ev (ContDiffAt ℝ k f z) := by
  filter_upwards [(hf.jet k).cd, hr, nz] with i hi hr hn
  have := ContDiffAt.comp (g := fun y => f (liftAt r N z y)) z
    (by simpa only [lowerAt_self] using hi) (lowerAt_cd (r := r) (n := N) k z z)
  simpa only [Function.comp_def, lift_lower hr hn] using this

theorem diff (hf : At b z r A f) (hr : Ev (r ≠ 0)) :
    Ev (DifferentiableAt ℝ f z) :=
  (hf.cd hr 1).mono fun h => h.differentiableAt (by simp)

theorem test (hf : At b z r A f) (hr : Ev (r ≠ 0)) {w : Hy (F → Z)} {x : Hy F}
    (hw : Ev (w x = z)) (hc : AllJetAt b 1 (fun y => lowerAt r N z (w y)) x) :
    AllJetAt b A (fun y => f (w y)) x := by
  apply (hc.comp_left (hf.jet.congr_point (hw.mono fun h => by rw [h, lowerAt_self]))).congr
  filter_upwards [hr, nz] with i hr hn
  simp only [lift_lower hr hn]
  exact .rfl

theorem rate {r' : Hy ℝ} (hf : At b z r A f) (hr : Ev (r ≠ 0)) (h : r ≲[b] r') :
    At b z r' A f := by
  apply hf.test hr (.of_forall (liftAt_zero ..))
  have : AllJetAt b 1 (fun y => stretch (r * r'⁻¹) 1 y) 0 := by
    unfold stretch Z.u Z.s Z.x Z.ξ
    jgrow [h]
  apply this.congr
  filter_upwards [nz] with i hn
  exact .of_forall (lower_lift _ hn _)

theorem horiz_joint (hf : At b z r A f) (hr : Ev (r ≠ 0)) (v : Hy (PS 3)) :
    Ev (horiz v f =ᶠ[𝓝 z] joint (0, 0, v) f) := by
  filter_upwards [hf.cd hr 1] with i hi
  filter_upwards [hi.eventually (by simp)] with y hy
  exact horiz_eq (hy.differentiableAt (by simp)) _

theorem diff_joint (hf : At b z r A f) (hr : Ev (r ≠ 0)) {v : Hy Z}
    (hv : ‖stretch r N⁻¹ v‖ ≲[b] B) :
    At b z r (A * B) (joint v f) := by
  apply (hf.jet.fderiv.clm_apply (AllJetAt.const hv)).congr
  filter_upwards [hf.cd hr 1, hr, nz] with i hi hr hn
  filter_upwards [(liftAt_tendsto r N z).eventually (hi.eventually (by simp))] with y hy
  symm
  tangent_deriv [liftAt_tan]
  · rw [stretch_stretch, inv_mul_cancel₀ hr, mul_inv_cancel₀ hn, stretch_one]; rfl
  · exact hy.differentiableAt (by simp)

private theorem stretch₁ {v : Z} (hv : v.ξ = 0) :
    ‖stretch r N⁻¹ v‖ ≲[b] r := by
  have e (r n : ℝ) : stretch r n v = r • v := by
    rcases v with ⟨u, s, x, ξ⟩
    change ξ = 0 at hv
    subst ξ
    simp only [stretch, Z.u, Z.s, Z.x, Z.ξ, smul_zero, Prod.smul_mk, smul_eq_mul]
  simp only [e, norm_smul]
  ugrow []

private theorem stretch₂ (ξ : X) :
    ‖stretch r N⁻¹ (0, 0, 0, ξ)‖ ≲[b] N⁻¹ := by
  have e (r n : ℝ) : stretch r n (0, 0, 0, ξ) = n • ((0, 0, 0, ξ) : Z) := by
    simp only [stretch, Z.u, Z.s, Z.x, Z.ξ, smul_zero, mul_zero, Prod.smul_mk]
  simp only [e, norm_smul]
  ugrow []

theorem tilt (hf : At b z r A f) (hr : Ev (r ≠ 0)) :
    At b z r (A * r) (du f) :=
  hf.diff_joint hr (stretch₁ rfl)

theorem time (hf : At b z r A f) (hr : Ev (r ≠ 0)) :
    At b z r (A * r) (ds f) :=
  hf.diff_joint hr (stretch₁ rfl)

theorem x (hf : At b z r A f) (hr : Ev (r ≠ 0)) (i : Fin 3) :
    At b z r (A * r) (dx i f) :=
  (hf.diff_joint hr (v := ex i) (stretch₁ rfl)).congr (hf.horiz_joint hr _)

theorem k (hf : At b z r A f) (hr : Ev (r ≠ 0)) (i : Fin 3) :
    At b z r (A * N⁻¹) (dk i f) :=
  (hf.diff_joint hr (v := ek i) (stretch₂ _)).congr (hf.horiz_joint hr _)

theorem sliced (hf : At b z r A f) :
    GoodAt b N r A (slice f z.u z.s) z.x z.ξ := by
  have h : AllJetAt b 1 (fun y : PS 3 => ((0, 0, y) : Z)) 0 := by jgrow []
  refine (h.comp_left hf.jet).congr ?_
  exact .of_forall (.of_forall fun y => by
    simp only [slice, Z.u, Z.s, Z.x, Z.ξ, liftAt, stretch, mul_zero]
    congr 1
    exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl))

end At

end

/-! ### Hessians -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Z} {f : Z → E}

theorem joint_cd {k : ℕ∞ω} (h : ContDiffAt ℝ (k + 1) f z) (v : Z) :
    ContDiffAt ℝ k (joint v f) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem joint_second (h : ContDiffAt ℝ 2 f z) (v w : Z) :
    joint v (joint w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  unfold joint
  tangent_deriv
  · simp
  · exact (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)

theorem joint_flip (h : ContDiffAt ℝ 2 f z) (v w : Z) :
    joint v (joint w f) z = joint w (joint v f) z := by
  rw [joint_second h, joint_second h]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem horiz_agrees (h : ContDiffAt ℝ 1 f z) (v : PS 3) :
    horiz v f =ᶠ[𝓝 z] joint (0, 0, v) f := by
  filter_upwards [h.eventually (by simp)] with y hy
  exact horiz_eq (hy.differentiableAt (by simp)) v

theorem horiz_joint (h : ContDiffAt ℝ 2 f z) (v w : PS 3) :
    horiz v (horiz w f) z = joint (0, 0, v) (joint (0, 0, w) f) z := by
  rw [(horiz_congr (horiz_agrees (h.of_le (by simp)) w) v).eq_of_nhds]
  exact (horiz_agrees (joint_cd (k := 1) h _) v).eq_of_nhds

theorem horiz_flip (h : ContDiffAt ℝ 2 f z) (v w : PS 3) :
    horiz v (horiz w f) z = horiz w (horiz v f) z := by
  rw [horiz_joint h, horiz_joint h, joint_flip h]

end

/-! ## Horizontal composition calculus

Expansion of a left composition or a mixed (left times right) composition,
returned in left order. Each horizontal derivative here is taken separately
on each slice; we can still estimate the whole expansion with joint jets.

Important asymmetry in the bounds: each iteration differentiates the
**second** argument once in space, plus one frequency differentiation
(falling on either argument). Thus even a rough symbol can get a full
frequency saving in the composition error, if composing with a macro
symbol on the right. With a better spatial derivative bound than all-purpose
jet estimates would give, this also lets us charge the better bound once.
-/

abbrev MS (I J : Type) := Z → Matrix J I ℂ

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- One composition term (left times `t`-ordered). -/
def term (t : ℝ) (j : ℕ) (f : MS J K) (g : MS I J) (z : Z) : Matrix K I ℂ :=
  mixTerm (.comp 0 t 0) j (slice f z.u z.s) (slice g z.u z.s) z.2.2

/-- Sum from order `k` through cutoff `L`, both inclusive. -/
def tail (t : ℝ) (L k : ℕ) (f : MS J K) (g : MS I J) : MS I K :=
  fun z => ∑ j ∈ Finset.Icc k L, term t j f g z

section
variable (t : ℝ) (f : MS J K) (g : MS I J)

theorem tail_eq {k L : ℕ} (hk : k ≤ L) :
    tail t L k f g = fun z => term t k f g z + tail t L (k + 1) f g z := by
  have eq : Finset.Icc k L = insert k (Finset.Icc (k + 1) L) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  funext z
  rw [tail, eq, Finset.sum_insert (by simp)]
  rfl

theorem term_zero :
    term t 0 f g = fun z => f z * g z := by
  funext z
  simp only [term, mixTerm, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  rw [mixIter, Function.iterate_zero_apply]
  rfl

theorem term_succ (j : ℕ) :
    term t (j + 1) f g = fun z =>
      ((j : ℂ) + 1)⁻¹ • ∑ i,
        ((-Complex.I) • term t j (dk i f) (dx i g) z +
         (-Complex.I * t) • term t j f (dx i (dk i g)) z) := by
  funext z
  unfold term mixTerm
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_smul]
  congr 1
  rw [mixIter, Function.iterate_succ_apply', mixD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (t : ℂ) / Complex.I = -Complex.I * t := by
    rw [div_eq_mul_inv, Complex.inv_I, mul_comm]
  simp only [Mix.comp, sub_zero, neg_zero, Complex.ofReal_zero, zero_div, zero_smul,
    zero_add, add_zero, Complex.ofReal_one, one_div, Complex.inv_I, h, smul_add]
  rw [smul_comm _ (-Complex.I), smul_comm _ (-Complex.I * (t : ℂ))]
  simp only [mixIter]
  rfl

theorem term_one :
    term t 1 f g = fun z => ∑ i,
      ((-Complex.I) • (dk i f z * dx i g z) +
       (-Complex.I * t) • (f z * dx i (dk i g) z)) := by
  rw [term_succ]
  simp only [Nat.cast_zero, zero_add, inv_one, one_smul, term_zero]

theorem term_left (j : ℕ) :
    term 0 (j + 1) f g = fun z =>
      ((j : ℂ) + 1)⁻¹ • ∑ i, (-Complex.I) • term 0 j (dk i f) (dx i g) z := by
  rw [term_succ]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero]

end

variable {f : MS J K} {g : MS I J}

theorem Per.term (hf : Per f) (hg : Per g) (t : ℝ) (j : ℕ) : Per (term t j f g) := by
  induction j generalizing f g with
  | zero => rw [term_zero]; exact hf.mul hg
  | succ j ih =>
    rw [term_succ]
    refine (const _).smul (.sum fun i _ => .add ((const _).smul ?_) ((const _).smul ?_))
    · exact ih (hf.horiz _) (hg.horiz _)
    · exact ih hf ((hg.horiz _).horiz _)

theorem Per.tail (hf : Per f) (hg : Per g) (t : ℝ) (L k : ℕ) : Per (tail t L k f g) :=
  .sum fun _ _ => hf.term hg t _

section
variable [Freq] {b : Budget} {z : Hy Z} {r s A B : Hy ℝ}
variable {f : Hy (MS J K)} {g : Hy (MS I J)}

theorem At.term_exact (hf : At b z r A f) (hg : At b z s B g)
    (hs : Ev (s ≠ 0)) (hr : s ≲[b] r) (t : ℝ) (j : ℕ) :
    At b z r (A * B * (s / N) ^ j) (term t j f g) := by
  have hn : Ev (r ≠ 0) := by ugrow [hs, hr]
  induction j generalizing A B f g with
  | zero =>
    simp only [term_zero, pow_zero, mul_one]
    exact hf.mat (hg.rate hs hr)
  | succ j ih =>
    simp only [term_succ, pow_succ]
    apply cscale
    refine sum fun i _ => .add (cscale ?_ _) (cscale ?_ _)
    · exact (ih (hf.k hn i) (hg.x hs i)).mono (by ugrow [])
    · exact (ih hf ((hg.k hs i).x hs i)).mono (by ugrow [])

theorem At.term_le (hf : At b z r A f) (hg : At b z s B g)
    (hs : Ev (s ≠ 0)) (hr : s ≲[b] r) (hN : s ≲[b] N)
    (t : ℝ) {k j : ℕ} (h : k ≤ j) :
    At b z r (A * B * (s / N) ^ k) (term t j f g) := by
  refine (hf.term_exact hg hs hr t j).mono ?_
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    simp only [pow_succ]
    ugrow [ih, hN]

theorem At.tail_le (hf : At b z r A f) (hg : At b z s B g)
    (hs : Ev (s ≠ 0)) (hr : s ≲[b] r) (hN : s ≲[b] N)
    (t : ℝ) (L k : ℕ) :
    At b z r (A * B * (s / N) ^ k) (tail t L k f g) :=
  sum fun _ hj => hf.term_le hg hs hr hN t (Finset.mem_Icc.mp hj).1

theorem At.tail_dx (hf : At b z r A f) (hg : At b z r B g)
    {B' : Hy ℝ} (hd : ∀ i, At b z r B' (dx i g))
    (hr : Ev (r ≠ 0)) (hN : r ≲[b] N) (t : ℝ) (L : ℕ) :
    At b z r (A * B' / N) (tail t L 1 f g) := by
  refine sum fun j hj => ?_
  cases j with
  | zero => simp at hj
  | succ j =>
    simp only [term_succ]
    apply cscale
    refine sum fun i _ => .add (cscale ?_ _) (cscale ?_ _)
    · exact ((hf.k hr i).term_le (hd i) hr (.refl _) hN t (Nat.zero_le j)).mono (by ugrow [])
    · have h : At b z r (B' * N⁻¹) (dx i (dk i g)) := by
        apply ((hd i).k hr i).congr
        filter_upwards [hg.cd hr 2] with n hn
        filter_upwards [hn.eventually (by simp)] with y hy
        exact horiz_flip (by exact_mod_cast hy) _ _
      exact (hf.term_le h hr (.refl _) hN t (Nat.zero_le j)).mono (by ugrow [])

end

/-! ### Differences in the expansion calculus

The expansion terms are bilinear if the symbols are sufficiently smooth.
We use a local version for differences.
-/

section Differences

variable {z : Hy Z}

def Delta (z : Hy Z) [Sub E] (a b d : Hy (Z → E)) : Prop :=
  Ev (∀ᶠ y in 𝓝 z, a y - b y = d y)

theorem Delta.neg [AddCommGroup E] {a b d : Hy (Z → E)} (h : Delta z a b d) :
    Delta z (fun y => -a y) (fun y => -b y) (fun y => -d y) := by
  unfold Delta at *
  filter_upwards [h] with i hi
  filter_upwards [hi] with y hy
  rw [← hy]
  abel

theorem Delta.scale [AddCommGroup E] [Module ℂ E]
    {a b d : Hy (Z → E)} (c : ℂ) (h : Delta z a b d) :
    Delta z (fun y => c • a y) (fun y => c • b y) (fun y => c • d y) := by
  unfold Delta at *
  filter_upwards [h] with i hi
  filter_upwards [hi] with y hy
  rw [← smul_sub, hy]

theorem Delta.sum [AddCommGroup E] {L : Type} {s : Finset L}
    {a b d : Hy (L → Z → E)} (h : ∀ i, Delta z (a i) (b i) (d i)) :
    Delta z (fun y => ∑ i ∈ s, a i y) (fun y => ∑ i ∈ s, b i y)
      (fun y => ∑ i ∈ s, d i y) := by
  unfold Delta at *
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr (fun i _ => h i)] with k hk
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr hk] with y hy
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hy

variable [Freq] {b : Budget} {r A B : Hy ℝ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular pair and its difference. -/
structure Step (z : Hy Z) (a a' δ : Hy (Z → E)) : Prop where
  delta : Delta z a a' δ
  left (k : ℕ) : Ev (ContDiffAt ℝ k a z)
  right (k : ℕ) : Ev (ContDiffAt ℝ k a' z)

theorem At.step {a a' δ : Hy (Z → E)} (h : At b z r A a) (h' : At b z r B a')
    (hr : Ev (r ≠ 0)) (hd : Delta z a a' δ) : Step z a a' δ :=
  ⟨hd, h.cd hr, h'.cd hr⟩

omit [Freq]

theorem Step.der {a a' δ : Hy (Z → E)} (h : Step z a a' δ) (v : PS 3) :
    Step z (horiz v a) (horiz v a') (horiz v δ) := by
  have cd {f : Hy (Z → E)} (hf : ∀ k : ℕ, Ev (ContDiffAt ℝ k f z)) (k : ℕ) :
      Ev (ContDiffAt ℝ k (horiz v f) z) := by
    filter_upwards [hf (k + 1), hf 1] with i hi h₁
    rw [Nat.cast_add, Nat.cast_one] at hi
    exact (joint_cd hi _).congr_of_eventuallyEq (horiz_agrees h₁ v)
  refine ⟨?_, cd h.left, cd h.right⟩
  have hd := h.delta
  unfold Delta at *
  filter_upwards [h.left 1, h.right 1, hd] with i hi hj hd
  filter_upwards [hi.eventually (by simp), hj.eventually (by simp),
    horiz_congr (show (fun y => a y - a' y) =ᶠ[𝓝 z] δ from hd) v] with y hy h'y e
  have ha := hy.differentiableAt (by simp)
  have ha' := h'y.differentiableAt (by simp)
  rw [← e, horiz_eq ha, horiz_eq ha', horiz_eq (ha.fun_sub ha')]
  unfold joint
  rw [fderiv_fun_sub ha ha']
  rfl

variable {f f' δf : Hy (MS J K)} {g g' δg : Hy (MS I J)}

theorem Step.term_left (hf : Step z f f' δf) (g : Hy (MS I J)) (j : ℕ) :
    Delta z (term 0 j f g) (term 0 j f' g) (term 0 j δf g) := by
  induction j generalizing f f' δf g with
  | zero =>
    have hd := hf.delta
    unfold Delta at *
    filter_upwards [hd] with i hi
    filter_upwards [hi] with y hy
    simp only [term_zero]
    rw [← Matrix.sub_mul, hy]
  | succ j ih =>
    simp only [Temporal.term_left]
    exact .scale _ (.sum fun _ => .scale _ (ih (hf.der _) _))

theorem Step.term_right (hg : Step z g g' δg) (f : Hy (MS J K)) (j : ℕ) :
    Delta z (term 0 j f g) (term 0 j f g') (term 0 j f δg) := by
  induction j generalizing f g g' δg with
  | zero =>
    have hd := hg.delta
    unfold Delta at *
    filter_upwards [hd] with i hi
    filter_upwards [hi] with y hy
    simp only [term_zero]
    rw [← Matrix.mul_sub, hy]
  | succ j ih =>
    simp only [Temporal.term_left]
    exact .scale _ (.sum fun _ => .scale _ (ih (hg.der _) _))

theorem Step.tail_left (hf : Step z f f' δf) (g : Hy (MS I J)) (L k : ℕ) :
    Delta z (tail 0 L k f g) (tail 0 L k f' g) (tail 0 L k δf g) :=
  .sum (hf.term_left g)

theorem Step.tail_right (hg : Step z g g' δg) (f : Hy (MS J K)) (L k : ℕ) :
    Delta z (tail 0 L k f g) (tail 0 L k f g') (tail 0 L k f δg) :=
  .sum (hg.term_right f)

end Differences

/-! ## The commutator term

Moving along the graph `s = u * h(x)`, the spatial evolution symbol
is itself to be deformed. The equation we'll use involves the commutator
with `h`, giving us another inverse-frequency gain. We prepare the
product of such a commutator with another symbol, in left quantization.
-/

def eye (J : Type) [DecidableEq J] (a : Z → ℝ) : MS J J :=
  fun z => a z • 1

variable [DecidableEq J]

/-- Symbol of `[h, op(f)]`, starting at order 1. -/
def comm (L : ℕ) (h : X → ℝ) (f : MS J K) : MS J K :=
  fun z => - tail 0 L 1 f (eye J (space h)) z

/-- Just the first term in `comm`, i.e. `i∂ξf ⋅ ∇h`. -/
def kick (h : X → ℝ) (f : MS J K) : MS J K :=
  fun z => - term 0 1 f (eye J (space h)) z

/-- Product of `[h,op(f)]` and `op(g)`, after removing the leading term.
This starts at order 2. -/
def post (L : ℕ) (h : X → ℝ) (f : MS J K) (g : MS I J) : MS I K :=
  fun z => tail 0 L 0 (comm L h f) g z - kick h f z * g z

section
variable {h : X → ℝ} {a : Z → ℝ}

omit [Fintype J] in
theorem Per.eye (ha : Per a) : Per (eye J a) :=
  ha.smul (const _)

theorem Per.neg [Neg E] {f : Z → E} (hf : Per f) : Per (fun z => -f z) :=
  hf.map _

theorem Per.comm (hf : Per f) (hh : Per (space h)) (L : ℕ) : Per (comm L h f) :=
  (hf.tail hh.eye _ _ _).neg

theorem Per.kick (hf : Per f) (hh : Per (space h)) : Per (kick h f) :=
  (hf.term hh.eye _ _).neg

theorem Per.post (hf : Per f) (hg : Per g) (hh : Per (space h)) (L : ℕ) :
    Per (post L h f g) :=
  ((hf.comm hh L).tail hg _ _ _).sub ((hf.kick hh).mul hg)

theorem post_eq (f : MS J K) (g : MS I J) {L : ℕ} (hL : 1 ≤ L) :
    post L h f g = fun z =>
      tail 0 L 1 (comm L h f) g z - tail 0 L 2 f (eye J (space h)) z * g z := by
  funext z
  rw [post, tail_eq _ _ _ (Nat.zero_le L), term_zero]
  have e : comm L h f z * g z =
      kick h f z * g z - tail 0 L 2 f (eye J (space h)) z * g z := by
    rw [comm, tail_eq _ _ _ hL, kick, ← Matrix.sub_mul]
    congr 1
    exact (neg_add _ _).trans (sub_eq_add_neg ..).symm
  simp only [Nat.zero_add]
  rw [e]
  abel

end

section
variable {z : Hy Z} {f f' δf : Hy (MS J K)} {g g' δg : Hy (MS I J)}

theorem Step.kick (hf : Step z f f' δf) (h : Hy (X → ℝ)) :
    Delta z (kick h f) (kick h f') (kick h δf) :=
  (hf.term_left _ _).neg

theorem Step.comm (hf : Step z f f' δf) (h : Hy (X → ℝ)) (L : ℕ) :
    Delta z (comm L h f) (comm L h f') (comm L h δf) :=
  (hf.tail_left _ _ _).neg

theorem Step.post_left (hf : Step z f f' δf) {h : Hy (X → ℝ)} {L : ℕ}
    (hc : Step z (Temporal.comm L h f) (Temporal.comm L h f') (Temporal.comm L h δf))
    (g : Hy (MS I J)) :
    Delta z (post L h f g) (post L h f' g) (post L h δf g) := by
  have h₁ := hc.tail_left g L 0
  have h₂ := hf.kick h
  unfold Delta at *
  filter_upwards [h₁, h₂] with i hi hj
  filter_upwards [hi, hj] with y hy hj
  unfold Temporal.post
  rw [← hy, ← hj, Matrix.sub_mul, sub_sub_sub_comm]

theorem Step.post_right (hg : Step z g g' δg) (h : Hy (X → ℝ)) (L : ℕ)
    (f : Hy (MS J K)) :
    Delta z (post L h f g) (post L h f g') (post L h f δg) := by
  have h₁ := hg.tail_right (Temporal.comm L h f) L 0
  have h₂ := hg.delta
  unfold Delta at *
  filter_upwards [h₁, h₂] with i hi hj
  filter_upwards [hi, hj] with y hy hj
  unfold Temporal.post
  rw [← hy, ← hj, Matrix.mul_sub, sub_sub_sub_comm]

variable [Freq] {b : Budget} {r A A' B : Hy ℝ} {L : ℕ} {h : Hy (X → ℝ)}

/-- Parameters locally suitable for the deformation calculus at rate `r`. -/
structure Local (b : Budget) (z : Hy Z) (r : Hy ℝ) (L : ℕ) (h : Hy (X → ℝ)) : Prop where
  slow : 1 ≲[b] r
  fast : r ≲[b] N
  depth : 2 ≤ L
  atSpace : At b z 1 1 (space h)

theorem Local.one (m : Local b z r L h) : Local b z 1 L h :=
  ⟨.refl _, m.slow.trans m.fast, m.depth, m.atSpace⟩

theorem Local.ne (m : Local b z r L h) : Ev (r ≠ 0) := by ugrow [m.slow]

theorem At.eye_cost {a : Hy (Z → ℝ)} (ha : At b z r A a) : At b z r A (eye J a) :=
  ha.copy _

theorem At.kick_cost (hf : At b z r A f) (m : Local b z r L h) :
    At b z r (A / N) (kick h f) :=
  ((hf.term_exact m.atSpace.eye_cost m.one.ne m.slow 0 1).mono (by ugrow [])).neg

theorem At.comm_cost (hf : At b z r A f) (m : Local b z r L h) :
    At b z r (A / N) (comm L h f) :=
  ((hf.tail_le m.atSpace.eye_cost m.one.ne m.slow m.one.fast 0 L 1).mono (by ugrow [])).neg

/-- Symbol estimates on `f` and each of its spatial derivatives. -/
structure Slot (b : Budget) (z : Hy Z) (r A : Hy ℝ) (f : Hy (MS I K)) : Prop where
  jet : At b z r A f
  x (i : Fin 3) : At b z r A (dx i f)

omit [DecidableEq J] in
theorem At.slot (hf : At b z r A f) (hr : 1 ≲[b] r) : Slot b z r (A * r) f :=
  ⟨hf.mono (by ugrow [hr]), hf.x (by ugrow [hr])⟩

omit [DecidableEq J] in
theorem Slot.mono (hf : Slot b z r A f) (h : A ≲[b] B) : Slot b z r B f :=
  ⟨hf.jet.mono h, fun i => (hf.x i).mono h⟩

theorem At.post_cost (hf : At b z r A f) (hg : Slot b z r B g) (m : Local b z r L h) :
    At b z r (A * B / N ^ 2) (post L h f g) := by
  simp only [post_eq _ _ ((by decide : 1 ≤ 2).trans m.depth)]
  apply sub
  · exact ((hf.comm_cost m).tail_dx hg.jet hg.x m.ne m.fast 0 L).mono (by ugrow [])
  · exact ((hf.tail_le m.atSpace.eye_cost m.one.ne m.slow m.one.fast 0 L 2).mat hg.jet).mono
      (by ugrow [])

theorem At.post_left (hf : At b z r A f) (hf' : At b z r A' f') (m : Local b z r L h)
    (hd : Delta z f f' δf) (g : Hy (MS I J)) :
    Delta z (post L h f g) (post L h f' g) (post L h δf g) :=
  let t := hf.step hf' m.ne hd
  t.post_left ((hf.comm_cost m).step (hf'.comm_cost m) m.ne (t.comm h L)) g

/-- Leading (order two) part of `post`. -/
def leading (h : X → ℝ) (f : MS J K) (g : MS I J) : MS I K :=
  fun z => term 0 1 (kick h f) g z - term 0 2 f (eye J (space h)) z * g z

/-- With macro symbols, we can remove the leading contribution in
`post` and gain one more inverse frequency. -/
theorem At.post_leading (hf : At b z 1 A f) (hg : At b z 1 B g)
    (m : Local b z 1 L h) :
    At b z 1 (A * B / N ^ 3) (fun y => post L h f g y - leading h f g y) := by
  have hL : 1 ≤ L := le_trans (by decide) m.depth
  let v : Hy (MS J K) := fun y => -tail 0 L 2 f (eye J (space h)) y
  have e : Delta z (comm L h f) (kick h f) v :=
    .of_forall (.of_forall fun y => by
      simp only
      rw [comm, tail_eq _ _ _ hL, kick]
      simp only [v, Nat.reduceAdd]
      abel)
  have a := hf.comm_cost m
  have d := (a.step (hf.kick_cost m) m.ne e).term_left g 1
  have i := (hf.tail_le m.atSpace.eye_cost m.ne (.refl _) m.fast 0 L 2).neg
  change At _ _ _ _ v at i
  have e₁ := i.term_exact hg m.ne (.refl _) 0 1
  have e₂ := a.tail_le hg m.ne (.refl _) m.fast 0 L 2
  have e₃ := (hf.tail_le m.atSpace.eye_cost m.ne (.refl _) m.fast 0 L 3).mat hg
  refine (((e₁.mono ?_).add (e₂.mono ?_)).sub (e₃.mono ?_)).congr ?_
  · ugrow []
  · ugrow []
  · ugrow []
  unfold Delta at d
  filter_upwards [d] with i hi
  filter_upwards [hi] with y hy
  rw [post_eq _ _ hL, leading]
  simp only
  rw [tail_eq _ _ _ hL, tail_eq _ f _ m.depth]
  simp only [Nat.reduceAdd, Matrix.add_mul]
  rw [← hy]
  abel

end

/-! ### Leading real term in the scalar case -/

def imaginary (J : Type) [DecidableEq J] (p : Z → ℝ) : MS J J :=
  fun z => p z • (Complex.I • 1)

def normal [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X → ℝ) (p : Z → E) (z : Z) : E :=
  ∑ i, dx i (space h) z • dk i p z

def bend (h : X → ℝ) (p : Z → ℝ) (z : Z) : ℝ :=
  ∑ i, ∑ j, dk j (dk i p) z * dx j (dx i (space h)) z

/-- The real scalar correction `-∑ ∂ξᵢ k ∂xᵢ p - (p/2)∑ ∂ξⱼξᵢ p ∂xⱼxᵢ h`,
where `k = ∑ ∂xᵢ h ∂ξᵢ p`. -/
def correction (h : X → ℝ) (p : Z → ℝ) (z : Z) : ℝ :=
  -(∑ i, dk i (normal h p) z * dx i p z) - (p z / 2) * bend h p z

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Z → ℝ} {z : Z}

theorem joint_out (ha : DifferentiableAt ℝ a z) (v : Z) (w : E) :
    joint v (fun y => a y • w) z = joint v a z • w := by
  unfold joint
  tangent_deriv
  · rw [smul_zero, add_zero]
  · exact ha

theorem horiz_out (ha : DifferentiableAt ℝ a z) (v : PS 3) (w : E) :
    horiz v (fun y => a y • w) z = horiz v a z • w := by
  rw [horiz_eq (ha.smul_const w), joint_out ha, horiz_eq ha]

theorem horiz_two_out (ha : ContDiffAt ℝ 2 a z) (u v : PS 3) (w : E) :
    horiz u (horiz v (fun y => a y • w)) z = horiz u (horiz v a) z • w := by
  rw [horiz_joint (ha.fun_smul contDiffAt_const), horiz_joint ha]
  have e : joint (0, 0, v) (fun y => a y • w)
      =ᶠ[𝓝 z] (fun y => joint (0, 0, v) a y • w) := by
    filter_upwards [ha.eventually (by simp)] with y hy
    exact joint_out (hy.differentiableAt (by simp)) _ _
  rw [(joint_congr e (0, 0, u)).eq_of_nhds,
      joint_out ((joint_cd (k := 1) ha _).differentiableAt (by simp))]

end

section
variable {z : Z} {p : Z → ℝ} {h : X → ℝ}

theorem kick_eq (hh : DifferentiableAt ℝ (space h) z) (f : MS J K) :
    kick h f z = Complex.I • normal h f z := by
  rw [kick, term_one, normal]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    neg_smul, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : dx i (eye J (space h)) z = dx i (space h) z • 1 := horiz_out hh _ _
  rw [e, Matrix.mul_smul, Matrix.mul_one]

theorem kick_imaginary (hh : DifferentiableAt ℝ (space h) z)
    (hp : DifferentiableAt ℝ p z) :
    kick h (imaginary J p) z = normal h p z • (-1) := by
  rw [kick_eq hh, normal, normal, Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : dk i (imaginary J p) z = dk i p z • (Complex.I • 1) :=
    horiz_out hp _ _
  rw [e, smul_eq_mul, ← mul_smul, smul_comm Complex.I (_ * _), ← mul_smul,
      Complex.I_mul_I, neg_one_smul]

theorem term_imaginary (hp : DifferentiableAt ℝ p z) (f : MS J K) :
    term 0 1 f (imaginary J p) z =
      ∑ i, dx i p z • dk i f z := by
  rw [term_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : dx i (imaginary J p) z = dx i p z • (Complex.I • 1) :=
    horiz_out hp _ _
  rw [e, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      smul_comm (-Complex.I) (dx i p z), ← mul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]

private theorem second (hh : ContDiffAt ℝ 2 (space h) z) (hp : ContDiffAt ℝ 2 p z) :
    term 0 2 (imaginary J p) (eye J (space h)) z * imaginary J p z =
      ((p z / 2) * bend h p z) • 1 := by
  rw [show 2 = Nat.succ 1 from rfl, term_left]
  simp only [term_one, Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    Nat.cast_one, one_add_one_eq_two, Finset.smul_sum, Matrix.sum_mul,
    bend, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have dh : dx j (dx i (eye J (space h))) z = dx j (dx i (space h)) z • 1 :=
    horiz_two_out hh _ _ _
  have dp : dk j (dk i (imaginary J p)) z = dk j (dk i p) z • (Complex.I • 1) :=
    horiz_two_out hp _ _ _
  rw [dh, dp, imaginary]
  simp only [Matrix.mul_smul, Matrix.mul_one, ← Complex.coe_smul, ← mul_smul]
  congr 1
  push_cast
  generalize p z = a, dx j (dx i (space h)) z = b, dk j (dk i p) z = c
  ring_nf
  rw [show Complex.I ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
  ring

theorem horiz_cd {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → E} (hf : ContDiffAt ℝ (k + 1) f z) (v : PS 3) :
    ContDiffAt ℝ k (horiz v f) z :=
  (joint_cd hf _).congr_of_eventuallyEq (horiz_agrees (hf.of_le (by simp)) v)

theorem normal_cd {k : ℕ} (hh : ContDiffAt ℝ (k + 1) (space h) z)
    (hp : ContDiffAt ℝ (k + 1) p z) :
    ContDiffAt ℝ k (normal h p) z :=
  ContDiffAt.sum fun _ _ => (horiz_cd hh _).smul (horiz_cd hp _)

theorem leading_imaginary (hh : ContDiffAt ℝ 2 (space h) z) (hp : ContDiffAt ℝ 2 p z) :
    leading h (imaginary J p) (imaginary J p) z = correction h p z • 1 := by
  rw [leading, second hh hp, correction, sub_smul, term_imaginary (hp.differentiableAt (by simp))]
  congr 1
  have e : kick h (imaginary J p) =ᶠ[𝓝 z] fun y => normal h p y • (-1) := by
    filter_upwards [hh.eventually (by simp), hp.eventually (by simp)] with y hy hp
    exact kick_imaginary (hy.differentiableAt (by simp)) (hp.differentiableAt (by simp))
  rw [← Finset.sum_neg_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk := (normal_cd (k := 1) hh hp).differentiableAt (by simp)
  unfold dk
  rw [(horiz_congr e _).eq_of_nhds, horiz_out hk, ← mul_smul, smul_neg, neg_smul,
    mul_comm (dx i p z)]

end

theorem At.skew [Freq] {b : Budget} {z : Hy Z} {A r : Hy ℝ} {p : Hy (Z → ℝ)}
    (hp : At b z r A p) : At b z r A (imaginary J p) :=
  hp.copy _

omit [Fintype J] in
theorem Per.skew {p : Z → ℝ} (hp : Per p) : Per (imaginary J p) :=
  hp.smul (Per.const _)

theorem At.correction_error [Freq] {b : Budget} {z : Hy Z} {A : Hy ℝ}
    {p : Hy (Z → ℝ)} {h : Hy (X → ℝ)} {L : ℕ}
    (hp : At b z 1 A p) (m : Local b z 1 L h) :
    At b z 1 (A * A / N ^ 3)
      (fun y => post L h (imaginary J p) (imaginary J p) y - correction h p y • 1) := by
  apply (hp.skew.post_leading hp.skew m).congr
  filter_upwards [hp.cd m.ne 2, m.atSpace.cd m.ne 2] with i hp hh
  filter_upwards [hh.eventually (by simp), hp.eventually (by simp)] with y hh hp
  exact congrArg (_ - ·) (leading_imaginary hh hp).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
