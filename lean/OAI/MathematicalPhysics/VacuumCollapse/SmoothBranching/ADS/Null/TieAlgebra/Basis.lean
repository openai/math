module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Beat response: constructions and calculus tools

We give the formulas for the response, and set up tools for proving
its guarantees (ADS Xflat, Single-ray response).

### Contents

1. **Calculus tools** for recovering symbol estimates by blowing up
   a collision. The key principle is `Split.second_of_bound`. See also
   `secant` (handling estimates as we leave the beat plane) and
   `Halo` (bookkeeping of compact-parameter dependence with jet bounds).
2. **Construction**: discussion of the choice of continuation
   in this proof. Definitions: `Query` bundles the arguments of
   the response, `Query.ans` gives the formula for normalized
   frequencies, and `makeTieSym` packages the full response.
3. **Preliminaries**: ambient lift of the principal symbols
   and their difference quotients; margins of the cutoffs.
4. **Algebra of the residuals**: derivation of an exact identity
   for the continuation (`Query.identity`).

Further files verify the symbol specifications `TieSymOK` and
`ResidualSymOK`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra RM Action Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Compactness utilities -/

variable {E F G : Type}

section Topology

variable [TopologicalSpace E]

/-- Convergence, with the same `Hy`-argument convention as `Near`. -/
abbrev To (x : Hy E) (a : E) := Tendsto @x uf (𝓝 a)

variable [TopologicalSpace F]
variable {x y : Hy E} {a : E}

namespace To

theorem const (a : E) : To a a := tendsto_const_nhds

theorem post (hx : To x a) {f : E → F} (hf : ContinuousAt f a) :
    To (f x) (f a) := hf.tendsto.comp hx

theorem pair (hx : To x a) {z : Hy F} {b : F} (hz : To z b) :
    To (x, z) (a, b) := hx.prodMk_nhds hz

theorem ev (hx : To x a) {p : E → Prop} (hp : ∀ᶠ x in 𝓝 a, p x) : Ev (p x) :=
  hx.eventually hp

theorem of_ev (hx : To x a) (he : Ev (y = x)) : To y a :=
  hx.congr' (EventuallyEq.symm he)

theorem of_compact {s : Set E} (hs : IsCompact s) (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, To x a :=
  hs.ultrafilter_le_nhds' (Ultrafilter.map @x ultra) hx

end To
end Topology

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

namespace To

variable {x : Hy E} {a : E}

theorem of_bound [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ a, To x a := by
  obtain ⟨C, h⟩ := bound_one_iff.mp hx
  have he : Ev (x ∈ Metric.closedBall (0 : E) C) := by simpa using h
  obtain ⟨a, -, ha⟩ := of_compact (isCompact_closedBall ..) he
  exact ⟨a, ha⟩

theorem norm_bound (hx : To x a) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC⟩ := exists_gt ‖a‖
  apply bound_one_iff.mpr
  refine ⟨C, ?_⟩
  simpa [Ev] using hx.norm.eventually (ge_mem_nhds hC)

theorem norm_strict (hx : To x 0) : ‖x‖ ≺ 1 := by
  apply Little.strict _ (.of_forall one_ne_zero)
  intro C hC
  simpa [Ev] using hx.norm.eventually (ge_mem_nhds (show ‖(0 : E)‖ < C by simpa))

theorem strict {t : Hy ℝ} (ht : To t 0) : t ≺ 1 := by
  ugrow [ht.norm_strict]

theorem of_small (hx : ‖x - a‖ ≺ 1) : To x a := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  simpa [Ev, dist_eq_norm] using hx.lt_mul hr

theorem of_strict (hx : ‖x‖ ≺ 1) : To x 0 :=
  of_small (by simpa only [sub_zero])

theorem norm_size (hx : To x a) (ha : a ≠ 0) : ‖x‖ ≐ 1 := by
  obtain ⟨r, hr, hlt⟩ := exists_between (norm_pos_iff.mpr ha)
  have h : Ev (r ≤ ‖x‖) := hx.norm.eventually (le_mem_nhds hlt)
  exact ⟨hx.norm_bound, by ugrow [hr, h]⟩

end To

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Smooth in a neighborhood. -/
def SoftAt (f : E → F) (x : E) :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace SoftAt

variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : E → F} {x : E}

theorem at_point (h : SoftAt f x) : ContDiffAt ℝ ∞ f x :=
  h.self_of_nhds

theorem cont (h : SoftAt f x) : ContinuousAt f x :=
  h.at_point.continuousAt

theorem comp (hf : SoftAt f x) {g : F → G} (hg : SoftAt g (f x)) :
    SoftAt (fun x => g (f x)) x := by
  filter_upwards [hf.cont.eventually hg, hf] with y hg hf using hg.comp y hf

theorem of_global (h : ContDiff ℝ ∞ f) : SoftAt f x :=
  .of_forall fun _ => h.contDiffAt

theorem pre (hf : ContDiff ℝ ∞ f) {g : F → G} (hg : SoftAt g (f x)) :
    SoftAt (fun x => g (f x)) x :=
  (of_global hf).comp hg

theorem post (hf : SoftAt f x) {g : F → G} (hg : ContDiff ℝ ∞ g) :
    SoftAt (fun x => g (f x)) x :=
  hf.comp (of_global hg)

theorem pair (hf : SoftAt f x) {g : E → G} (hg : SoftAt g x) :
    SoftAt (fun x => (f x, g x)) x := by
  filter_upwards [hf, hg] with y hf hg using hf.prodMk hg

end SoftAt

/-! ## Smooth division by a coordinate -/

namespace Split

/-- Divide by the last coordinate. -/
def step (f : E × ℝ → F) := Division.quot Prod.snd f

variable {f : E × ℝ → F}

theorem eqn {x : E × ℝ} (h : x.2 = 0 → f x = 0) :
    f x = x.2 • step f x :=
  (Division.smul_quot h).symm

private theorem submersion (x : E × ℝ) :
    fderiv ℝ Prod.snd x ≠ 0 := by
  rw [fderiv_snd]
  intro h
  exact one_ne_zero (DFunLike.congr_fun h (0, 1))

def Vanishes (f : E × ℝ → F) (x : E × ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, y.2 = 0 → f y = 0

theorem soft [FiniteDimensional ℝ E] [CompleteSpace F] {x : E × ℝ}
    (hf : SoftAt f x) (h : Vanishes f x) :
    SoftAt (step f) x := by
  filter_upwards [hf, h.eventually_nhds] with y hf h
  exact Division.contDiffAt_quot le_rfl contDiffAt_snd
    (by simpa using hf) (submersion y) h

end Split

/-- Secant: difference quotient in direction `v` (scalar step `t`).
Only the endpoints need lie in the region of smoothness. -/
def secant (f : E → F) : (E × E) × ℝ → F :=
  Split.step fun z => f (z.1.1 + z.2 • z.1.2) - f z.1.1

theorem secant_eq (f : E → F) (x v : E) (t : ℝ) :
    f (x + t • v) - f x = t • secant f ((x, v), t) := by
  unfold secant
  refine Split.eqn (x := ((x, v), t)) (f := fun z => f (z.1.1 + z.2 • z.1.2) - f z.1.1) ?_
  change t = 0 → f (x + t • v) - f x = 0
  rintro rfl; simp

theorem secant_soft [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : E → F} {z : (E × E) × ℝ} (h : SoftAt f z.1.1)
    (h' : SoftAt f (z.1.1 + z.2 • z.1.2)) :
    SoftAt (secant f) z := by
  refine Split.soft ?_ (.of_forall fun y hy => by simp [hy])
  have h₁ : SoftAt (fun u => f u.1.1) z := SoftAt.pre contDiff_fst.fst h
  have h₂ : SoftAt (fun u => f (u.1.1 + u.2 • u.1.2)) z :=
    SoftAt.pre (contDiff_fst.fst.add (contDiff_snd.smul contDiff_fst.snd)) h'
  filter_upwards [h₂, h₁] with y h₂ h₁ using h₂.sub h₁

/-! ## Quadratic vanishing -/

namespace Split

variable {f : E × ℝ → F} {x : E × ℝ}

theorem vanishes_of_bound (hx : x.2 = 0) (hf : SoftAt f x)
    (h : ∀ y : Hy (E × ℝ), To y x → Ev (y.2 ≠ 0) → ‖f y‖ ≲ y.2) :
    Vanishes f x := by
  have he : ∀ᶠ y in 𝓝 x, y.2 ≠ 0 → ‖f y‖ ^ 2 ≤ |y.2| := by
    refine eventually_iff_near.mpr fun y hy => ev_imp.mpr fun hne => ?_
    have ht : To (y.2) 0 := hx ▸ hy.tendsto.snd_nhds
    ugrow [ht.strict, h y hy hne]
  filter_upwards [hf, he.eventually_nhds] with ⟨z, t⟩ hf he
  rintro (ht : t = 0)
  subst t
  have hz : Tendsto (fun s : ℝ => (z, s)) (𝓝[>] 0) (𝓝 (z, 0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have : ‖f (z, 0)‖ ^ 2 ≤ |(0 : ℝ)| := by
    refine le_of_tendsto_of_tendsto ((hf.continuousAt.tendsto.comp hz).norm.pow 2)
      hz.snd_nhds.abs ?_
    filter_upwards [hz.eventually he, self_mem_nhdsWithin] with s hs hp
    exact hs (ne_of_gt hp)
  rw [abs_zero, sq_nonpos_iff, norm_eq_zero] at this
  exact this

/-- Smooth divisibility by the square of the last coordinate. -/
def Second (f : E × ℝ → F) (x : E × ℝ) :=
  ∃ g : E × ℝ → F, SoftAt g x ∧ ∀ᶠ y in 𝓝 x, f y = y.2 ^ 2 • g y

section
variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem second_of_steps (hf : SoftAt f x)
    (h : Vanishes f x) (h' : Vanishes (step f) x) : Second f x := by
  refine ⟨_, soft (soft hf h) h', ?_⟩
  filter_upwards [h, h'] with y hy hy'
  rw [eqn hy, eqn hy', smul_smul, pow_two]

/-- Resolving directions at a collision.

For instance, in a problem of showing quadratic vanishing at a
subspace one can use the last coordinate as a scale multiplying
a transverse displacement. We can input a mere size bound, even
on punctured scales, and obtain quadratic vanishing at the level
of jets (including derivatives along the subspace). -/
theorem second_of_bound (hx : x.2 = 0) (hf : SoftAt f x)
    (h : ∀ y : Hy (E × ℝ), To y x → Ev (y.2 ≠ 0) → ‖f y‖ ≲ y.2 ^ 2) :
    Second f x := by
  have h₁ : Vanishes f x := vanishes_of_bound hx hf (by
    intro y hy hn
    have ht : To (y.2) 0 := hx ▸ hy.snd_nhds
    ugrow [ht.strict, h y hy hn])
  refine second_of_steps hf h₁ (vanishes_of_bound hx (soft hf h₁) ?_)
  intro y hy hn
  have he : Ev (f y = y.2 • step f y) := (hy.ev h₁).mono fun hh => eqn hh
  vgrow [hn, he, h y hy hn]

theorem second_of_tangent (hf : SoftAt f x)
    (h : ∀ᶠ y in 𝓝 x, y.2 = 0 → f y = 0 ∧ HasDerivAt (fun t => f (y.1, t)) 0 0) :
    Second f x := by
  have h₁ : Vanishes f x := h.mono fun _ h hz => (h hz).1
  refine second_of_steps hf h₁ ?_
  filter_upwards [hf, h, h₁.eventually_nhds] with ⟨z, t⟩ hf h h₁
  rintro (ht : t = 0)
  subst t
  have hd := hf.differentiableAt (by decide)
  have he := Division.fderiv_eq_smul_quot contDiffAt_snd rfl (submersion (z, 0)) hd h₁ (0, 1)
  simp only [fderiv_snd, ContinuousLinearMap.coe_snd', one_smul] at he
  have hv := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const _ z).prodMk (hasDerivAt_id' _))
  exact he.symm.trans (hv.unique (h rfl).2)

end

theorem Second.bound (hf : Second f x) {y : Hy (E × ℝ)} (hy : To y x) :
    ‖f y‖ ≲ y.2 ^ 2 := by
  obtain ⟨g, hg, he⟩ := hf
  vgrow [hy.ev he, (hy.post hg.cont).norm_bound]

end Split

theorem SoftAt.lip {f : E → F} {x y : Hy E} {x₀ : E} (hf : SoftAt f x₀)
    (hx : To x x₀) (hy : To y x₀) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  obtain ⟨K, s, hs, h⟩ := (hf.at_point.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  apply Ultra.Bound.of_at K
  filter_upwards [hx.ev (eventually_mem_set.mpr hs), hy.ev (eventually_mem_set.mpr hs)]
    with i hx hy
  simpa only [dist_eq_norm, abs_norm] using h.dist_le_mul _ hx _ hy

/-! ## Compact jets -/

/-- Priced variations with standard part. Here the value at the
base point needs to be genuinely bounded, not just modulo a budget. -/
structure Halo (b : Budget) (x : Hy (E → F)) (x₀ : F) : Prop where
  jet : CapJet b 1 x
  lim : To (x 0) x₀

variable [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Halo

variable {b : Budget} {x : Hy (E → F)} {x₀ : F}

theorem const {x : Hy F} (h : To x x₀) : Halo b (fun _ : E => x) x₀ :=
  ⟨.const (by ugrow [h.norm_bound]), h⟩

theorem smooth (hx : Halo b x x₀) {f : F → G} (hf : SoftAt f x₀) :
    Halo b (fun v => f (x v)) (f x₀) :=
  ⟨hx.jet.comp_left (.of_near hf hx.lim), hx.lim.post hf.cont⟩

theorem pair (hx : Halo b x x₀) {y : Hy (E → G)} {y₀ : G} (hy : Halo b y y₀) :
    Halo b (fun v => (x v, y v)) (x₀, y₀) :=
  ⟨hx.jet.prodMk hy.jet, hx.lim.pair hy.lim⟩

theorem pulls (hx : Halo b x x₀) {P : F → Prop} (h : ∀ᶠ x in 𝓝 x₀, P x) :
    Ev (∀ᶠ v in 𝓝 0, P (x v)) := by
  filter_upwards [hx.lim.ev h.eventually_nhds, hx.jet.sm] with i h hx
  exact hx.continuousAt.eventually h

end Halo

theorem Split.Second.jet {b : Budget} {f : F × ℝ → G}
    {x : Hy (E → F)} {x₀ : F} {t : Hy ℝ}
    (hf : Split.Second f (x₀, 0)) (hx : Halo b x x₀) (ht : To t 0) :
    CapJet b (t ^ 2) (fun v => f (x v, t)) := by
  obtain ⟨g, hg, he⟩ := hf
  have h := hx.pair (.const ht)
  have hj : CapJet b (t ^ 2) (fun v => t ^ 2 • g (x v, t)) := by
    jgrow [(h.smooth hg).jet]
  exact hj.congr (h.pulls he)

/-! ## Operations in finite dimensions -/

section

/-- A formulation that makes it easy to use unbundled operations
(e.g. matrix-vector multiplication). -/
def LinearOp (f : E → F) : Prop :=
  ∃ L : E →L[ℝ] F, f = L

def BilinearOp (f : E → F → G) : Prop :=
  ∃ L : E →L[ℝ] F →L[ℝ] G, f = fun x y => L x y

namespace LinearOp

variable {f : E → F}

theorem mk [FiniteDimensional ℝ E] (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (t : ℝ) x, f (t • x) = t • f x) : LinearOp f :=
  ⟨LinearMap.toContinuousLinearMap { toFun := f, map_add' := ha, map_smul' := hs }, rfl⟩

theorem smooth (h : LinearOp f) : ContDiff ℝ ∞ f := by
  obtain ⟨L, rfl⟩ := h
  exact L.contDiff

theorem bound (h : LinearOp f) (x : Hy E) : ‖f x‖ ≲ ‖x‖ := by
  obtain ⟨L, rfl⟩ := h
  exact Ultra.Bound.of_at ‖L‖ (.of_forall (by intro; simpa using L.le_opNorm x))

theorem jet (h : LinearOp f) {b : Budget} {x : Hy (G → E)}
    {A : Hy ℝ} (hx : CapJet b A x) :
    CapJet b A (fun v => f (x v)) := by
  obtain ⟨L, rfl⟩ := h
  exact hx.map L

end LinearOp

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace BilinearOp

variable {f : E → F → G}

theorem mk [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : IsBilinearMap ℝ f) : BilinearOp f :=
  ⟨LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap), rfl⟩

theorem smooth (h : BilinearOp f) :
    ContDiff ℝ ∞ (fun p : E × F => f p.1 p.2) := by
  obtain ⟨L, rfl⟩ := h
  exact L.isBoundedBilinearMap.contDiff

theorem bound (h : BilinearOp f) (x : Hy E) (y : Hy F) :
    ‖f x y‖ ≲ ‖x‖ * ‖y‖ := by
  obtain ⟨L, rfl⟩ := h
  exact Ultra.Bound.of_at ‖L‖
    (.of_forall (by intro; simpa [abs_mul, ← mul_assoc] using L.le_opNorm₂ x y))

theorem jet (h : BilinearOp f) {b : Budget} {x : Hy (H → E)} {y : Hy (H → F)}
    {A B : Hy ℝ} (hx : CapJet b A x) (hy : CapJet b B y) :
    CapJet b (A * B) (fun v => f (x v) (y v)) := by
  obtain ⟨L, rfl⟩ := h
  exact hx.bilinear L hy

end BilinearOp

namespace To

theorem lin {x : Hy E} {a : E} {f : E → F}
    (hx : To x a) (h : LinearOp f) : To (f x) (f a) :=
  hx.post h.smooth.continuous.continuousAt

theorem bil {x : Hy E} {y : Hy F} {a : E} {b : F} {f : E → F → G}
    (hx : To x a) (hy : To y b) (h : BilinearOp f) : To (f x y) (f a b) :=
  (hx.pair hy).post h.smooth.continuous.continuousAt

end To

namespace SoftAt

variable {z : H} {x : H → E}

theorem lin (hx : SoftAt x z) {f : E → F} (h : LinearOp f) :
    SoftAt (fun v => f (x v)) z :=
  hx.post h.smooth

theorem bil (hx : SoftAt x z) {y : H → F} (hy : SoftAt y z)
    {f : E → F → G} (h : BilinearOp f) :
    SoftAt (fun v => f (x v) (y v)) z :=
  (hx.pair hy).post h.smooth

end SoftAt

namespace Halo

variable {b : Budget} {x : Hy (H → E)} {x₀ : E}

theorem lin (hx : Halo b x x₀) {f : E → F} (h : LinearOp f) :
    Halo b (fun v => f (x v)) (f x₀) :=
  hx.smooth (.of_global h.smooth)

theorem bil (hx : Halo b x x₀) {y : Hy (H → F)} {y₀ : F} (hy : Halo b y y₀)
    {f : E → F → G} (h : BilinearOp f) :
    Halo b (fun v => f (x v) (y v)) (f x₀ y₀) :=
  (hx.pair hy).smooth (.of_global h.smooth)

end Halo
end

/-! ### Linear and bilinear operations -/

theorem lin_space : LinearOp (space : V 4 → V 3) := .mk (fun _ _ => rfl) (fun _ _ => rfl)

theorem lin_vecT : LinearOp (fun p : ℝ × V 3 => vecT p.1 p.2) := by
  apply LinearOp.mk
  · intro x y
    funext i
    fin_cases i <;> rfl
  · intro t x
    funext i
    fin_cases i <;> rfl

theorem lin_time : LinearOp (fun x : V 4 => x 0) := .mk (fun _ _ => rfl) (fun _ _ => rfl)

theorem lin_fst : LinearOp (Prod.fst : E × F → E) :=
  ⟨ContinuousLinearMap.fst .., rfl⟩

theorem lin_snd : LinearOp (Prod.snd : E × F → F) :=
  ⟨ContinuousLinearMap.snd .., rfl⟩

theorem bil_smul : BilinearOp (fun (r : ℝ) (x : E) => r • x) :=
  ⟨ContinuousLinearMap.lsmul ℝ ℝ, rfl⟩

section

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]

theorem lin_star : LinearOp (star : (I → ℂ) → (I → ℂ)) :=
  .mk star_add (fun r x => by rw [star_smul, star_trivial])

theorem lin_dag : LinearOp (conjTranspose : Matrix I K ℂ → Matrix K I ℂ) :=
  .mk conjTranspose_add (fun r x => by rw [conjTranspose_smul, star_trivial])

variable {𝕜 : Type} [RCLike 𝕜]

theorem bil_dot : BilinearOp (fun x y : I → 𝕜 => x ⬝ᵥ y) :=
  .mk ⟨add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul⟩

theorem bil_mv : BilinearOp (fun (A : Matrix I K 𝕜) x => A *ᵥ x) :=
  .mk ⟨add_mulVec, smul_mulVec, mulVec_add, fun _ _ _ => mulVec_smul ..⟩

theorem bil_mm : BilinearOp (fun (A : Matrix I K 𝕜) (B : Matrix K L 𝕜) => A * B) :=
  .mk ⟨Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, fun _ _ _ => Matrix.mul_smul ..⟩

end

/-!
## Construction

Here we describe and define our continuation in terms of the
principal reduction. Assume for this explanation:

* exchange and high covectors ξ and π normalized,
* π near the signed sheet, determining the time-normalized ray n,
* |ξ(n)| not too large (so ξ has spatial component bounded below).

Write b for the point of the beat plane (the annihilator of n)
obtained by changing the time component of ξ, and B for the
metric square of b. Thus B is comparable to the square of
the spatial angle from ξ to π (up to sign).

At b the inverse of K can be expressed as
E − U C Uᴴ / B; here C comes from factoring the characteristic
quadratic. We regularize this formula as applied to the current j.
Both Uᴴ j and jᴴ E j are smoothly quadratically vanishing
in the angle. Set

  c = coefficient of projection of space ξ onto space π
  r = ξ(n) − c π(n)
  h = aperture² times a cutoff near projective alignment
  D = B + r² + h.

Then D is comparable to the square of the projective separation
plus aperture². We take

  t = −E j + U C Uᴴ j / D,

with all symbols evaluated at b. Thus we still extend via the
beat plane as in ADS; we add regularizing terms in a denominator,
rather than cutting a quotient off abruptly at the angular scale.

At b itself we have

  K t + j = (r² + h) V Uᴴ j / D,
  jᴴ t = −(r² + h) jᴴ E j / D.

(The second uses exact tie cancellation on the beat plane.)
To change from b to ξ costs ξ(n), and this is handled by smooth
difference quotients `timeSlope`. Split r² into terms carrying
ξ(n), π(n), respectively. This yields the symbols of the residuals.

Finally we include cutoffs; in particular when |ξ(n)| is not small
we can afford to use zero response and book j in the residual,
writing j = ξ(n) [j / ξ(n)].
-/

/-! ### Basic formulas -/

abbrev Column := Ix.State → ℂ

abbrev Reply := Column × ℂ

/-- Choose sheet when near the cone. -/
def sheet (π : V 4) : Sense := if π 0 < 0 then .pos else .neg

def high (π : V 4) :=
  Real.smoothTransition (2 - 16 * ((π 0) ^ 2 - 0.5) ^ 2)

def low (l : ℝ) := Real.smoothTransition (2 - 4 * l ^ 2)
def outside (l : ℝ) := (1 - low l) / l

def gapVec (ξ π : V 4) := ξ - ((ξ ⬝ᵥ π) / (π ⬝ᵥ π)) • π

/-- Cutoff term regularizing the innermost cap. -/
def seed (a : ℝ) (ξ π : V 4) :=
  let v := a⁻¹ • gapVec ξ π
  a ^ 2 * Real.smoothTransition (2 - v ⬝ᵥ v)

/-- Coefficient of the spatial projection. -/
def spCoeff (ξ π : V 4) :=
  (space ξ ⬝ᵥ space π) / (space π ⬝ᵥ space π)

def angleVec (ξ π : V 4) := ξ - spCoeff ξ π • π

def clock : V 4 := vecT 1 0

/-- Lift from space to the beat plane. -/
def beatLift (n : V 4) (v : V 3) := vecT (-(v ⬝ᵥ space n)) v

def quadraticForm (e : Mat 4 4) (ζ : V 4) := ζ ⬝ᵥ raised e ζ

def complement (e : Mat 4 4) (ζ : V 4) (s : Sense) : ℝ :=
  let g := solderMetric e
  s.val * g⁻¹ 0 0 * (ζ 0 - rootCov g (-s) (space ζ) 0)

def C (e : Mat 4 4) (ζ : V 4) : Matrix WaveIx WaveIx ℂ :=
  diagonal fun k => complement e ζ k.1

def readScale (e : Mat 4 4) (n : V 4) :=
  (rad (space (solderMetric e *ᵥ n)))⁻¹

def readLow (e : Mat 4 4) (n : V 4) := readScale e n • probe e n n

section
variable [KitSym]

def J (q : S3) (e : Mat 4 4) (ζ n : V 4) : Column :=
  (symConn q e ζ)ᴴ *ᵥ readLow e n

/-- Coupling to wave polarizations. -/
def coupling (q : S3) (e : Mat 4 4) (ζ n : V 4) :=
  (symU q e ζ)ᴴ *ᵥ J q e ζ n

def pairing (q : S3) (e : Mat 4 4) (ζ n : V 4) :=
  star (J q e ζ n) ⬝ᵥ (symE q e ζ *ᵥ J q e ζ n)

end

/-! ### Secants of symbols -/

abbrev SymArg := V 4 × Mat 4 4 × V 4

def ambient {I L : Type} (sym : ASym I L) (x : SymArg) :=
  sym (sph.toSph x.1) x.2.1 x.2.2

def timeSlope {I L : Type} [Fintype I] [Fintype L]
    (sym : ASym I L) (q : S3) (e : Mat 4 4) (ζ : V 4) (l : ℝ) :=
  secant (ambient sym) (((q.1, e, ζ), (0, 0, clock)), l)

/-! ### Response -/

structure Query where
  q : S3
  e : Mat 4 4
  a : ℝ
  ξ : V 4
  π : V 4

namespace Query

variable (w : Query)

def normalize : Query := {w with ξ := dir w.ξ, π := dir w.π}

def n := rootRay (solderMetric w.e) (sheet w.π) (space w.π)

def l := w.ξ ⬝ᵥ w.n
def u := w.π ⬝ᵥ w.n

def b := beatLift w.n (space w.ξ)
def B := quadraticForm w.e w.b

def r := angleVec w.ξ w.π ⬝ᵥ w.n
def h := seed w.a w.ξ w.π
def D := w.B + w.r ^ 2 + w.h

variable [KitSym]

def wavePart := w.D⁻¹ • coupling w.q w.e w.b w.n

def inner : Column :=
  symU w.q w.e w.b *ᵥ (C w.e w.b *ᵥ w.wavePart) -
  symE w.q w.e w.b *ᵥ J w.q w.e w.b w.n

def rem : Reply :=
  (symV w.q w.e w.b *ᵥ w.wavePart, -(w.D⁻¹ • pairing w.q w.e w.b w.n))

def jDiff :=
  (timeSlope symConn w.q w.e w.b w.l)ᴴ *ᵥ readLow w.e w.n

def diff : Reply :=
  (timeSlope symK w.q w.e w.b w.l *ᵥ w.inner + w.jDiff,
    star w.jDiff ⬝ᵥ w.inner)

def ans : Column :=
  high w.π • low w.l • w.inner

def rayTerm : Reply :=
  high w.π • (low w.l • (w.diff + w.r • w.rem) +
    outside w.l • ((J w.q w.e w.ξ w.n, 0) : Reply))

def offTerm : Reply :=
  high w.π • low w.l • (-(spCoeff w.ξ w.π * w.r)) • w.rem

def error : Reply :=
  high w.π • low w.l • w.h • w.rem

end Query

@[instance_reducible] def makeTieSym [KitSym] : TieSym where
  jLow := readLow
  rayGram q e π := (rad (space π) / 2) • (symV q e π * (symV q e π)ᴴ)
  response q e a ξ π := (rad ξ)⁻¹ • (Query.mk q e a ξ π).normalize.ans

@[instance_reducible] def makeResidualSym [KitSym] : ResidualSym where
  rColumn q e a ξ π := (rad ξ)⁻¹ ^ 2 • (Query.mk q e a ξ π).normalize.rayTerm.1
  rScalar q e a ξ π := (rad ξ)⁻¹ ^ 3 • (Query.mk q e a ξ π).normalize.rayTerm.2
  eColumn q e a ξ π := (rad ξ)⁻¹ • (Query.mk q e a ξ π).normalize.error.1
  eScalar q e a ξ π := (rad ξ)⁻¹ ^ 2 • (Query.mk q e a ξ π).normalize.error.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Null.TieAlgebra.makeTieSym SmoothBranching.ADS.Null.TieAlgebra.makeResidualSym

/-! ## Symbols on the ambient space -/

theorem sph_id (q : S3) : sph.toSph q.1 = q := sph.toSph_incl q

section

variable {I L : Type} {sym : ASym I L}

theorem ambient_at (q : S3) (e : Mat 4 4) (ζ : V 4) :
    ambient sym (q.1, e, ζ) = sym q e ζ := by rw [ambient, sph_id]

variable [Fintype I] [Fintype L]

theorem ambient_soft {r : ℝ} (hs : CompactSym r sym)
    (q : S3) {ζ : V 4} (hζ : ζ ≠ 0) :
    SoftAt (ambient sym) (q.1, 1, ζ) := by
  have he : ContinuousAt (fun x : SymArg => x.2.1) (q.1, 1, ζ) := continuousAt_snd.fst
  filter_upwards [he.eventually hs, continuousAt_snd.snd.eventually_ne hζ,
    continuousAt_fst.eventually_ne (sph.incl_ne_zero q)]
    with ⟨y, e, w⟩ he hw hy
  let p : S3 := sph.toSph y
  let c := (rad y)⁻¹
  have hc : 0 < c := inv_pos.mpr (rad_pos_iff.mpr hy)
  have hp : p.1 = c • y := sph.incl_toSph hy
  have h : ContDiffAt ℝ ∞ (ambient sym) (p.1, e, w) := (he p w hw).1
  rw [hp] at h
  have h' : ContDiffAt ℝ ∞ (fun x : SymArg => (c • x.1, x.2)) (y, e, w) :=
    ((contDiffAt_const (c := c)).smul contDiffAt_fst).prodMk contDiffAt_snd
  refine (h.comp (f := fun x : SymArg => (c • x.1, x.2)) _ h').congr_of_eventuallyEq (.of_forall ?_)
  intro x
  simp only [ambient, Function.comp_apply, sph.toSph_smul hc]

theorem timeSlope_eq (q : S3) (e : Mat 4 4) (ζ : V 4) (l : ℝ) :
    sym q e (ζ + l • clock) - sym q e ζ =
      l • timeSlope sym q e ζ l := by
  have h := secant_eq (ambient sym) (q.1, e, ζ) (0, 0, clock) l
  rw [show (q.1, e, ζ) + l • ((0, 0, clock) : SymArg) = (q.1, e, ζ + l • clock)
    from Prod.ext (by simp) (Prod.ext (by simp) rfl), ambient_at, ambient_at] at h
  exact h

namespace Halo

variable {r : ℝ} {b : Budget}
variable {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)} {ζ : Hy (E → V 4)}
variable {q₀ : S3} {ζ₀ : V 4}

theorem symbol (hs : CompactSym r sym) (hne : ζ₀ ≠ 0)
    (hq : Halo b (fun v => (q v).1) q₀.1) (he : Halo b e 1) (hζ : Halo b ζ ζ₀) :
    Halo b (fun v => sym (q v) (e v) (ζ v)) (sym q₀ 1 ζ₀) := by
  simpa only [ambient, sph_id] using
    (hq.pair (he.pair hζ)).smooth (ambient_soft hs q₀ hne)

theorem slope {l : Hy (E → ℝ)} {l₀ : ℝ}
    (hs : CompactSym r sym) (hne : ζ₀ ≠ 0) (hne' : ζ₀ + l₀ • clock ≠ 0)
    (hq : Halo b (fun v => (q v).1) q₀.1) (he : Halo b e 1) (hζ : Halo b ζ ζ₀)
    (hl : Halo b l l₀) :
    Halo b (fun v => timeSlope sym (q v) (e v) (ζ v) (l v))
      (timeSlope sym q₀ 1 ζ₀ l₀) := by
  let d : SymArg := (0, 0, clock)
  have h := ((hq.pair (he.pair hζ)).pair (.const (.const d))).pair hl
  have ha : SoftAt (ambient sym) ((q₀.1, 1, ζ₀) + l₀ • d) := by
    rw [show (q₀.1, 1, ζ₀) + l₀ • d = (q₀.1, 1, ζ₀ + l₀ • clock)
      from Prod.ext (by simp [d]) (Prod.ext (by simp [d]) rfl)]
    exact ambient_soft hs q₀ hne'
  exact h.smooth (secant_soft (ambient_soft hs q₀ hne) ha)

end Halo
end

/-! ## Margins of the cutoffs -/

theorem dot_split (x y : V 4) :
    x ⬝ᵥ y = x 0 * y 0 + space x ⬝ᵥ space y := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  rfl

theorem rad_split (x : V 4) :
    rad x ^ 2 = (x 0) ^ 2 + rad (space x) ^ 2 := by
  rw [rad_sq, dot_split, rad_sq, pow_two]

theorem vec_ext {x y : V 4} (h : x 0 = y 0) (hs : space x = space y) : x = y :=
  (vecT_space x).symm.trans (by rw [h, hs, vecT_space])

theorem beatLift_space (n : V 4) (v : V 3) : space (beatLift n v) = v :=
  space_vecT ..

theorem beatLift_add {n : V 4} (hn : n 0 = 1) (ξ : V 4) :
    beatLift n (space ξ) + (ξ ⬝ᵥ n) • clock = ξ := by
  apply vec_ext
  · rw [beatLift, dot_split, hn, clock, Pi.add_apply, vecT_zero,
      Pi.smul_apply, vecT_zero, smul_eq_mul, mul_one, mul_one]
    rw [add_comm (ξ 0), neg_add_cancel_left]
  · change space (beatLift n (space ξ)) + (ξ ⬝ᵥ n) • space clock = _
    rw [beatLift_space, clock, space_vecT, smul_zero, add_zero]

theorem beatLift_dot {n : V 4} (hn : n 0 = 1) (v : V 3) :
    beatLift n v ⬝ᵥ n = 0 := by
  rw [beatLift, dot_split, vecT_zero, hn, space_vecT, mul_one, neg_add_cancel]

theorem low_smooth : ContDiff ℝ ∞ low :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem low_neg (l : ℝ) : low (-l) = low l := by rw [low, neg_sq]; rfl

theorem low_one : ∀ᶠ l in 𝓝 (0 : ℝ), low l = 1 := by
  have h : ContinuousAt (fun l : ℝ => 2 - 4 * l ^ 2) 0 :=
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
  filter_upwards [h.eventually (le_mem_nhds (by norm_num : (1 : ℝ) < 2 - 4 * 0 ^ 2))]
    using fun _ hl => Real.smoothTransition.one_of_one_le hl

theorem outside_smooth : ContDiff ℝ ∞ outside := by
  apply contDiff_iff_contDiffAt.mpr
  intro l
  by_cases h : l = 0
  · subst l
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [low_one] with l hl using (by rw [outside, hl, sub_self, zero_div])
  · exact (contDiffAt_const.sub low_smooth.contDiffAt).div contDiffAt_id h

theorem outside_mul (l : ℝ) : l * outside l = 1 - low l := by
  by_cases h : l = 0
  · rw [h, low_one.self_of_nhds, sub_self, zero_mul]
  · exact mul_div_cancel₀ _ h

theorem low_zero {n ξ : V 4} (hn : n 0 = 1) (hx : rad ξ = 1) (h : space ξ = 0) :
    ∀ᶠ l in 𝓝 (ξ ⬝ᵥ n), low l = 0 := by
  have hr := rad_split ξ
  rw [hx, h, rad_zero, zero_pow (by decide), add_zero, one_pow] at hr
  rw [dot_split, hn, h, zero_dotProduct, add_zero, mul_one]
  have h : ContinuousAt (fun l : ℝ => 2 - 4 * l ^ 2) (ξ 0) :=
    continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
  have hn : 2 - 4 * ξ 0 ^ 2 < 0 := by rw [← hr]; norm_num
  filter_upwards [h.eventually (ge_mem_nhds hn)] with l hl using
    Real.smoothTransition.zero_of_nonpos hl

private theorem high_arg :
    ContDiff ℝ ∞ (fun π : V 4 => 2 - 16 * ((π 0) ^ 2 - 0.5) ^ 2) :=
  contDiff_const.sub (contDiff_const.mul
    (((lin_time.smooth.pow 2).sub contDiff_const).pow 2))

theorem high_smooth : ContDiff ℝ ∞ high :=
  Real.smoothTransition.contDiff.comp high_arg

theorem high_neg (π : V 4) : high (-π) = high π := by
  rw [high, Pi.neg_apply, neg_sq]; rfl

theorem high_zero {π : V 4} (hp : rad π = 1)
    (h : π 0 = 0 ∨ space π = 0) :
    ∀ᶠ π' in 𝓝 π, high π' = 0 := by
  have hn : 2 - 16 * ((π 0) ^ 2 - 0.5) ^ 2 < 0 := by
    rcases h with h | h
    · rw [h]; norm_num
    · have hr := rad_split π
      rw [hp, h, rad_zero, zero_pow (by decide), add_zero, one_pow] at hr
      rw [← hr]; norm_num
  filter_upwards [(high_arg.continuous.continuousAt (x := π)).eventually
    (ge_mem_nhds hn)] with x hx using Real.smoothTransition.zero_of_nonpos hx

theorem sheet_neg {π : V 4} (h : π 0 ≠ 0) : sheet (-π) = -sheet π := by
  rcases h.lt_or_gt with h | h
  · rw [sheet, Pi.neg_apply, ite_eq_right (neg_pos.mpr h).not_gt, sheet, ite_eq_left h]; rfl
  · rw [sheet, Pi.neg_apply, ite_eq_left (neg_lt_zero.mpr h), sheet, ite_eq_right h.not_gt]; rfl

theorem sheet_near {π : V 4} (h : π 0 ≠ 0) : ∀ᶠ π' in 𝓝 π, sheet π' = sheet π := by
  have hc := lin_time.smooth.continuous.continuousAt (x := π)
  rcases h.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with π' h'
    rw [sheet, ite_eq_left h', sheet, ite_eq_left h]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with π' h'
    rw [sheet, ite_eq_right (not_lt_of_ge (le_of_lt h')), sheet, ite_eq_right h.not_gt]

def OnCone (π : V 4) (s : Sense) :=
  |π 0 + s.val * rad (space π)| ≤ 0.05 * rad (space π)

theorem OnCone.smul {π : V 4} {s : Sense} (h : OnCone π s)
    {r : ℝ} (hr : 0 < r) : OnCone (r • π) s := by
  change |r * π 0 + s.val * rad (r • space π)| ≤ 0.05 * rad (r • space π)
  rw [rad_smul, abs_of_pos hr, mul_left_comm s.val, mul_left_comm 0.05, ← mul_add, abs_mul,
    abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left h hr.le

theorem OnCone.dir {π : V 4} {s : Sense} (h : OnCone π s)
    (hp : π ≠ 0) : OnCone (dir π) s :=
  h.smul (inv_pos.mpr (rad_pos_iff.mpr hp))

private theorem cone_sq {x y : ℝ} (hx : |x - y| ≤ 0.05 * y)
    (he : x ^ 2 + y ^ 2 = 1) : 0 < x ∧ 1 ≤ 2 - 16 * (x ^ 2 - 0.5) ^ 2 := by
  have hy : 0 ≤ y := by linarith only [hx, abs_nonneg (x - y)]
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have hlo : 0.95 * y ≤ x := by linarith only [hl]
  have hhi : x ≤ 1.05 * y := by linarith only [hr]
  have hlo' : 0 ≤ 0.95 * y := by positivity
  have ha : 0.25 ≤ x ^ 2 := by
    linarith only [pow_le_pow_left₀ hlo' hlo 2, he]
  have hb : x ^ 2 ≤ 0.75 := by
    linarith only [pow_le_pow_left₀ (hlo'.trans hlo) hhi 2, he]
  constructor
  · refine lt_of_le_of_ne (hlo'.trans hlo) ?_
    rintro rfl; norm_num at ha
  · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem OnCone.full {π : V 4} {s : Sense} (h : OnCone π s) (hp : rad π = 1) :
    high π = 1 ∧ sheet π = s := by
  have hr := (rad_split π).symm
  rw [hp, one_pow] at hr
  cases s with
  | pos =>
    have h' : |(-π 0) - rad (space π)| ≤ 0.05 * rad (space π) := by
      rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
      simpa only [OnCone, Sense.val, one_mul] using h
    obtain ⟨hn, hc⟩ := cone_sq h' (by simpa only [neg_sq])
    rw [neg_sq] at hc
    exact ⟨Real.smoothTransition.one_of_one_le hc, ite_eq_left (neg_pos.mp hn)⟩
  | neg =>
    have ⟨hn, hc⟩ := cone_sq (by simpa only [OnCone, Sense.val, neg_one_mul, ← sub_eq_add_neg]
      using h) hr
    exact ⟨Real.smoothTransition.one_of_one_le hc, ite_eq_right hn.not_gt⟩

/-! ## Algebra of the residuals

Here we work just from two properties. At a beat-plane frequency
we will have both `Reducer` (normalized reduction and dispersion
factorization) and `Cancellation` (coming from the exact tie).
-/

section

variable [KitSym]

structure Reducer (q : S3) (e : Mat 4 4) (ζ : V 4) : Prop
    extends SymbolFiber q e ζ where
  divide : symK q e ζ * symU q e ζ * C e ζ =
    (-quadraticForm e ζ) • symV q e ζ

def Cancellation (q : S3) (e : Mat 4 4) (ζ n : V 4) :=
  star (coupling q e ζ n) ⬝ᵥ (C e ζ *ᵥ coupling q e ζ n) =
    quadraticForm e ζ • pairing q e ζ n

def numerator (q : S3) (e : Mat 4 4) (ζ n : V 4) : Column :=
  symU q e ζ *ᵥ (C e ζ *ᵥ coupling q e ζ n) -
    quadraticForm e ζ • (symE q e ζ *ᵥ J q e ζ n)

variable {q : S3} {e : Mat 4 4} {ζ n : V 4}

theorem Reducer.onWave (h : Reducer q e ζ) (a : WaveIx → ℂ) :
    symK q e ζ *ᵥ (symU q e ζ *ᵥ (C e ζ *ᵥ a)) =
      (-quadraticForm e ζ) • (symV q e ζ *ᵥ a) := by
  rw [mulVec_mulVec, mulVec_mulVec, h.divide, smul_mulVec]

theorem Reducer.onRest (h : Reducer q e ζ) :
    symK q e ζ *ᵥ (symE q e ζ *ᵥ J q e ζ n) =
      J q e ζ n - symV q e ζ *ᵥ coupling q e ζ n := by
  have g := congrArg conjTranspose h.reconstruction
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    h.k_herm, h.e_herm, conjTranspose_one] at g
  rw [eq_sub_iff_add_eq, add_comm, coupling, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, g,
    one_mulVec]

theorem Reducer.num_eq (h : Reducer q e ζ) :
    symK q e ζ *ᵥ numerator q e ζ n = (-quadraticForm e ζ) • J q e ζ n := by
  rw [numerator, mulVec_sub, mulVec_smul, h.onWave, h.onRest, smul_sub, neg_smul, neg_smul,
    sub_sub_eq_add_sub, neg_add_cancel, zero_sub]

theorem dot_wave (a : WaveIx → ℂ) :
    star (J q e ζ n) ⬝ᵥ (symU q e ζ *ᵥ a) = star (coupling q e ζ n) ⬝ᵥ a := by
  rw [dotProduct_mulVec, coupling, star_mulVec, conjTranspose_conjTranspose]

theorem cancel_num :
    Cancellation q e ζ n ↔ star (J q e ζ n) ⬝ᵥ numerator q e ζ n = 0 := by
  rw [numerator, dotProduct_sub, dot_wave, dotProduct_smul, sub_eq_zero]
  rfl

end

namespace Query

variable [KitSym] (w : Query)

def mismatch (ζ : V 4) (a : Column) : Reply :=
  (symK w.q w.e ζ *ᵥ a + J w.q w.e ζ w.n,
    star (J w.q w.e ζ w.n) ⬝ᵥ a)

omit [KitSym] in
private theorem column_balance {X : Type} [AddCommGroup X] [Module ℝ X]
    (j v : X) (hd : w.D ≠ 0) :
    (-w.B) • w.D⁻¹ • v - (j - v) + j = (w.r ^ 2 + w.h) • w.D⁻¹ • v := by
  rw [show w.r ^ 2 + w.h = w.D - w.B by rw [D]; abel,
    sub_smul, smul_inv_smul₀ hd, neg_smul]
  abel

omit [KitSym] in
private theorem scalar_balance (s : ℂ) (hd : w.D ≠ 0) :
    w.D⁻¹ • w.B • s - s = (w.r ^ 2 + w.h) • -(w.D⁻¹ • s) := by
  rw [show w.r ^ 2 + w.h = w.D - w.B by rw [D]; abel,
    smul_neg, sub_smul, smul_inv_smul₀ hd, smul_comm w.D⁻¹, neg_sub]

theorem mismatch_beat (hd : w.D ≠ 0) (hr : Reducer w.q w.e w.b)
    (hc : Cancellation w.q w.e w.b w.n) :
    w.mismatch w.b w.inner = (w.r ^ 2 + w.h) • w.rem := by
  rw [mismatch, inner, rem]
  apply Prod.ext
  · rw [mulVec_sub, hr.onWave, hr.onRest, wavePart, mulVec_smul]
    exact w.column_balance _ _ hd
  · rw [dotProduct_sub, dot_wave, wavePart, mulVec_smul, dotProduct_smul, hc]
    exact w.scalar_balance _ hd

theorem mismatch_slope (hn : w.n 0 = 1) :
    w.mismatch w.ξ w.inner = w.l • w.diff + w.mismatch w.b w.inner := by
  have hw : w.b + w.l • clock = w.ξ := beatLift_add hn _
  have hk := timeSlope_eq (sym := symK) w.q w.e w.b w.l
  rw [hw, sub_eq_iff_eq_add] at hk
  have hj : J w.q w.e w.ξ w.n =
      w.l • w.jDiff + J w.q w.e w.b w.n := by
    have h := timeSlope_eq (sym := symConn) w.q w.e w.b w.l
    rw [hw, sub_eq_iff_eq_add] at h
    rw [J, J, h, conjTranspose_add, conjTranspose_smul, star_trivial,
      add_mulVec, smul_mulVec, jDiff]
  rw [mismatch, hk, hj, add_mulVec, smul_mulVec, star_add, star_smul, star_trivial,
    add_dotProduct, smul_dotProduct, add_add_add_comm, ← smul_add]
  rfl

private theorem mismatch_low (ζ : V 4) (a : Column) (c : ℝ) :
    w.mismatch ζ (c • a) = c • w.mismatch ζ a +
      (1 - c) • ((J w.q w.e ζ w.n, 0) : Reply) := by
  rw [mismatch, mismatch, mulVec_smul, dotProduct_smul]
  set j := J w.q w.e ζ w.n
  set v := symK w.q w.e ζ *ᵥ a
  set z := star j ⬝ᵥ a
  apply Prod.ext
  · change c • v + j = c • (v + j) + (1 - c) • j
    rw [smul_add, add_assoc, ← add_smul, add_sub_cancel, one_smul]
  · change c • z = c • z + (1 - c) • (0 : ℂ)
    rw [smul_zero, add_zero]

omit [KitSym] in
theorem r_eq : w.r = w.l - spCoeff w.ξ w.π * w.u := by
  rw [r, l, u, angleVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]

omit [KitSym] in
private theorem recombine {X : Type} [AddCommGroup X] [Module ℝ X]
    (l u r h c : ℝ) (he : r = l - c * u) (F A J : X) :
    low l • (l • F + (r ^ 2 + h) • A) + (1 - low l) • J =
      l • (low l • (F + r • A) + outside l • J) +
        u • low l • (-(c * r)) • A + low l • h • A := by
  rw [← outside_mul]
  subst r
  module

theorem identity (hn : w.n 0 = 1) (hp : high w.π = 1)
    (h : low w.l ≠ 0 → w.D ≠ 0 ∧ Reducer w.q w.e w.b ∧
      Cancellation w.q w.e w.b w.n) :
    w.mismatch w.ξ w.ans = w.l • w.rayTerm + w.u • w.offTerm + w.error := by
  have h₀ : low w.l • w.mismatch w.ξ w.inner =
      low w.l • (w.l • w.diff + (w.r ^ 2 + w.h) • w.rem) := by
    by_cases hl : low w.l = 0
    · rw [hl, zero_smul, zero_smul]
    · have ⟨hd, hr, hc⟩ := h hl
      rw [w.mismatch_slope hn, w.mismatch_beat hd hr hc]
  simp only [ans, rayTerm, offTerm, error, hp, one_smul]
  rw [mismatch_low, h₀]
  exact recombine _ _ _ _ _ w.r_eq _ _ _

end Query

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra
