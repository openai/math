module
public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeLinear
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

/-!
# Infinitesimal control along legs and periods

Paper I §B. A varying-duration route has a transfer matrix germ
with constant symplectic multiplier. We track its rank via the
logarithmic derivative. Full rank gives control, with a linear cost
bound, for changes of symplectic frame along the route.

We also give the single-leg time reversal rule.

Performance note: concrete row matrices can be expensive under defeq,
e.g., when instantiating ring lemmas on goals involving `stepS`. We
sometimes `generalize` to hide that structure.
-/

public section
noncomputable section

open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM
open Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {p : ℕ}

-- Optional typeclass cache for use with FastBox+FastBoxCLM (same assumptions).
namespace FastRow
scoped instance : FastBox (SiteRow (Fin p)) := inferInstance
scoped instance : FastBox (RowEnd p) := inferInstance
end FastRow

open scoped FastRow

namespace RowEnd

variable {A B X Z : RowEnd p}

/-! ### Pullback of infinitesimal changes -/

lemma inverse_one : (1 : RowEnd p).inverse = 1 :=
  ContinuousLinearMap.inverse_id

lemma self_inverse (ha : A.IsInvertible) : A * A.inverse = 1 :=
  ha.self_comp_inverse

lemma inverse_self (ha : A.IsInvertible) : A.inverse * A = 1 :=
  ha.inverse_comp_self

lemma inverse_mul (ha : A.IsInvertible) :
    (A * B).inverse = B.inverse * A.inverse :=
  ha.inverse_comp_of_left

lemma self_inverse_mul (ha : A.IsInvertible) (X : RowEnd p) :
    A * (A.inverse * X) = X := by
  rw [← mul_assoc, self_inverse ha, one_mul]

lemma inverse_self_mul (ha : A.IsInvertible) (X : RowEnd p) :
    A.inverse * (A * X) = X := by
  rw [← mul_assoc, inverse_self ha, one_mul]

lemma left_cancel (ha : A.IsInvertible) (h : A * X = A * Z) : X = Z := by
  rw [← inverse_self_mul ha X, h, inverse_self_mul ha]

lemma right_cancel (ha : A.IsInvertible) (h : X * A = Z * A) : X = Z := by
  rw [← mul_one X, ← self_inverse ha, ← mul_assoc, h, mul_assoc, self_inverse ha, mul_one]

@[expose] def mulL (p : ℕ) : RowEnd p →L[ℝ] RowEnd p →L[ℝ] RowEnd p :=
  ContinuousLinearMap.compL ℝ _ _ _

/-- Conjugating pulled back along A. -/
@[expose] def transport (A : RowEnd p) : RowEnd p →L[ℝ] RowEnd p :=
  ((mulL p).flip A).comp (mulL p A.inverse)

lemma transport_apply (A X : RowEnd p) :
    transport A X = A.inverse * X * A := rfl

lemma mul_transport (ha : A.IsInvertible) (X) :
    A * transport A X = X * A := by
  rw [transport_apply, ← mul_assoc, self_inverse_mul ha]

lemma transport_inverse_mul (ha : A.IsInvertible) (X) :
    transport A.inverse X * A = A * X := by
  rw [transport_apply, ha.inverse_inverse, mul_assoc, inverse_self ha, mul_one]

lemma transport_one (X : RowEnd p) : transport 1 X = X := by
  rw [transport_apply, inverse_one, one_mul, mul_one]

lemma transport_mul (ha : A.IsInvertible) (X) :
    transport (A * B) X = transport B (transport A X) := by
  rw [transport_apply, inverse_mul ha, transport_apply, transport_apply]
  simp only [mul_assoc]

lemma transport_inverse_transport (ha : A.IsInvertible) (X) :
    transport A.inverse (transport A X) = X := by
  rw [← transport_mul ha, self_inverse ha, transport_one]

lemma transport_transport_inverse (ha : A.IsInvertible) (X) :
    transport A (transport A.inverse X) = X := by
  rw [← transport_mul ha.inverse, inverse_self ha, transport_one]

lemma transport_injective (ha : A.IsInvertible) :
    Function.Injective (transport A) :=
  Function.LeftInverse.injective (transport_inverse_transport ha)

/-! ### Hamiltonian condition -/

lemma ham_zero : Hamiltonian (p := p) 0 :=
  (Symp.spAlg (Ω p)).zero_mem

lemma Hamiltonian.add (hx : X.Hamiltonian) (hz : Z.Hamiltonian) :
    (X+Z).Hamiltonian :=
  (Symp.spAlg (Ω p)).add_mem hx hz

lemma Hamiltonian.sub (hx : X.Hamiltonian) (hz : Z.Hamiltonian) :
    (X-Z).Hamiltonian :=
  (Symp.spAlg (Ω p)).sub_mem hx hz

lemma Multiplies.ham_transport {c : ℝ} (h : A.Multiplies c)
    (hc : c ≠ 0) (hx : X.Hamiltonian) :
    (transport A X).Hamiltonian := by
  intro x y
  apply mul_left_cancel₀ hc
  rw [mul_neg, ← h, ← h]
  simp only [transport_apply, mul_apply_eq_comp, (h.isInvertible hc).self_apply_inverse]
  exact hx (A x) (A y)

lemma Multiplies.ham {c : ℝ} (h : A.Multiplies c)
    (hc : c ≠ 0) (hx : X.Hamiltonian) :
    (A * X * A.inverse).Hamiltonian := by
  simpa only [transport_apply, (h.isInvertible hc).inverse_inverse] using
    (h.inverse hc).ham_transport (inv_ne_zero hc) hx

lemma rev_rev : (SiteRow.rev : RowEnd p) * SiteRow.rev = 1 :=
  ContinuousLinearMap.ext fun x => SiteRow.rev_rev x

lemma rev_inverse : (SiteRow.rev : RowEnd p).inverse = SiteRow.rev :=
  have hr := (multiplies_rev (p := p)).isInvertible (neg_ne_zero.mpr one_ne_zero)
  left_cancel hr ((self_inverse hr).trans rev_rev.symm)

lemma Hamiltonian.rev (hx : X.Hamiltonian) :
    Hamiltonian (SiteRow.rev * X * SiteRow.rev) := by
  simpa only [rev_inverse] using multiplies_rev.ham (neg_ne_zero.mpr one_ne_zero) hx

/-! ### Full rank for transfer families -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differential pulled back to identity. -/
@[expose] def logDiff (f : E → RowEnd p) (x : E) : E →L[ℝ] RowEnd p :=
  (mulL p (f x).inverse).comp (fderiv ℝ f x)

@[expose] def Full (f : E → RowEnd p) (x : E) : Prop :=
  ∀ X : RowEnd p, X.Hamiltonian → ∃ v, logDiff f x v = X

lemma logDiff_apply (f : E → RowEnd p) (x v) :
    logDiff f x v = (f x).inverse * fderiv ℝ f x v := rfl

variable {f g : E → RowEnd p} {x : E}

lemma mul_logDiff (hf : (f x).IsInvertible) (v) :
    f x * logDiff f x v = fderiv ℝ f x v := by
  rw [logDiff_apply, self_inverse_mul hf]

lemma logDiff_const (A : RowEnd p) (x v : E) : logDiff (fun _ => A) x v = 0 := by
  rw [logDiff_apply, fderiv_const_apply, zero_apply, mul_zero]

lemma logDiff_comp {u : F → E} {y : F}
    (hf : DifferentiableAt ℝ f (u y)) (hu : DifferentiableAt ℝ u y) (v) :
    logDiff (fun z => f (u z)) y v = logDiff f (u y) (fderiv ℝ u y v) := by
  rw [logDiff_apply, logDiff_apply, fderiv_fun_comp y hf hu]
  rfl

lemma D_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  rw [fderiv_fun_mul' hf hg]
  rfl

lemma logDiff_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hi : (f x).IsInvertible) (v) :
    logDiff (fun y => f y * g y) x v =
      logDiff g x v + transport (g x) (logDiff f x v) := by
  rw [logDiff_apply, logDiff_apply, logDiff_apply, D_mul hf hg, inverse_mul hi, mul_assoc, mul_add,
    inverse_self_mul hi, mul_add, transport_apply]
  simp only [mul_assoc]

lemma ham_logDiff (hf : DifferentiableAt ℝ f x) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, (f y).Multiplies c) (v) :
    (logDiff f x v).Hamiltonian := by
  have hs := isSymp (p := p)
  have hs' := hs.smul hc
  have ht := Symp.spAdj_fderiv_mem hs' hs.skew hf (h.mono fun _ hy => hy.preserves) v
  have ha := h.self_of_nhds
  rw [ha.preserves.spAdj_eq hs' (ha.isInvertible hc)] at ht
  intro u w
  apply mul_left_cancel₀ hc
  rw [mul_neg, logDiff_apply]
  exact ht u w

private lemma lift [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (P : F →L[ℝ] F) (h : ∀ y, ∃ x, L x = P y) :
    ∃ D : F →L[ℝ] E, ∀ y, L (D y) = P y := by
  obtain ⟨d, hd⟩ := Module.projective_lifting_property L.toLinearMap.rangeRestrict
    (P.toLinearMap.codRestrict _ (fun y => h y)) L.toLinearMap.surjective_rangeRestrict
  exact ⟨d.toContinuousLinearMap,
    fun y => congrArg Subtype.val (LinearMap.congr_fun hd y)⟩

lemma Full.section_map (h : Full f x) :
    ∃ D : RowEnd p →L[ℝ] E, ∀ X : RowEnd p, X.Hamiltonian → logDiff f x (D X) = X := by
  obtain ⟨D, hD⟩ := lift (logDiff f x) (Symp.spProjL (Ω p))
    (fun Y => h _ (Symp.spProjL_mem isSymp Y))
  exact ⟨D, fun X hX => (hD X).trans (Symp.spProjL_of_mem isSymp hX)⟩

end RowEnd

open RowEnd

/-! ### Single legs and time reversal -/

namespace Leg

lemma control_zero (l : Leg p) (m : Mass (SplitIx p)) (g : Gain) (t : ℝ) :
    l.Control m g t 0 0 0 := by
  rw [Control, zero_mul, mul_zero, zero_smul, add_zero]

lemma cd_stepS_clm (l : Leg p)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E}
    {m : E → Mass (SplitIx p)} {g : E → Gain} {t : E → ℝ}
    (hm : ContDiffAt ℝ n m x) (hg : ContDiffAt ℝ n g x) (ht : ContDiffAt ℝ n t x)
    (hp : (m x).Pos) (hg' : (g x).Pos) (ht' : 0 < t x) :
    ContDiffAt ℝ n (fun y => l.stepS (m y) (g y) (t y)) x :=
  Y.cd_columns fun _ => l.cd_stepS hm hg ht contDiffAt_const hp hg' ht'

variable (l : Leg p) {m : Mass (SplitIx p)} {g : Gain} {t : ℝ}

lemma hasDerivAt_stepS (hm : m.Pos) (hg : g.Pos) (ht : 0 < t) :
    HasDerivAt (l.stepS m g) (deriv (l.stepS m g) t) t :=
  ((l.cd_stepS_clm contDiffAt_const contDiffAt_const contDiffAt_id hm hg ht).differentiableAt
    one_ne_zero).hasDerivAt

lemma isInvertible_stepS (hm : m.Pos) (hg : g.Pos) (ht : 0 < t) :
    (l.stepS m g t).IsInvertible :=
  (l.multiplies_stepS hm g ht).isInvertible hg.multiplier_pos.ne'

private lemma reverse_algebra {R : Type} [Ring R] {S B J dS dB U V : R}
    (hS : Function.Injective (fun X => X * S))
    (hJ : J * J = 1)
    (he : B * J * S = J)
    (hd : dB * J * S + B * J * dS = 0)
    (hc : V * S = S * U + dS) :
    J * U * J * B = B * (J * V * J) + dB := by
  suffices hz : J * U * J * B * J = (B * (J * V * J) + dB) * J by
    simpa only [mul_assoc, hJ, mul_one] using congrArg (· * J) hz
  apply hS
  change _ * S = _ * S
  rw [add_mul, add_mul]
  have hc' : B * J * (V * S) = J * U + B * J * dS := by
    rw [hc, mul_add, ← mul_assoc, he]
  rw [mul_assoc (J * U * J), mul_assoc (J * U * J), he,
      mul_assoc (J * U), hJ, mul_one]
  rw [mul_assoc B _ J, mul_assoc (J * V), hJ, mul_one, ← mul_assoc B,
      mul_assoc (B * J), hc', add_assoc, add_comm (B * J * dS), hd, add_zero]

private lemma reverse_aux {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {S B : ℝ → R} {J S' B' U V : R} {q dt : ℝ}
    (hs : HasDerivAt S S' t) (hb : HasDerivAt B B' (t / q))
    (hi : Function.Injective (fun X => X * S t)) (hJ : J * J = 1)
    (he : ∀ᶠ s in 𝓝 t, B (s/q) * J * S s = J)
    (hc : V * S t = S t * U + dt • S') :
    J * U * J * B (t/q) = B (t/q) * (J * V * J) + (dt/q) • B' := by
  refine reverse_algebra hi hJ he.self_of_nhds ?_ hc
  have hd : ((1/q) • B') * J * S t + B (t/q) * J * S' = 0 :=
    (((hb.scomp t ((hasDerivAt_id' t).div_const q)).mul_const J).mul hs).unique
      ((hasDerivAt_const t J).congr_of_eventuallyEq he)
  rw [show dt/q = dt * (1/q) by rw [← mul_div_assoc, mul_one], mul_smul,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_add, hd, smul_zero]

lemma Control.reverse {l : Leg p} {dt : ℝ} {U V : RowEnd p}
    (hc : l.Control m g t dt U V) (hm : m.Pos) (hg : g.Pos) (ht : 0 < t) :
    l.reverse.Control m g⁻¹ (t/g.time) (dt/g.time)
      (SiteRow.rev * V * SiteRow.rev) (SiteRow.rev * U * SiteRow.rev) := by
  have hs := l.hasDerivAt_stepS hm hg ht
  have hb := l.reverse.hasDerivAt_stepS hm hg.inv (div_pos ht hg.time_pos)
  have hi := l.isInvertible_stepS hm hg ht
  have he : ∀ᶠ s in 𝓝 t,
      l.reverse.stepS m g⁻¹ (s/g.time) * SiteRow.rev * l.stepS m g s = SiteRow.rev := by
    filter_upwards [lt_mem_nhds ht] with s hs
    apply ContinuousLinearMap.ext; intro x
    rw [mul_apply_eq_comp, mul_apply_eq_comp, l.stepS_reverse hm hs hg]
  simp only [Control] at hc ⊢
  generalize l.stepS m g = S at *
  generalize l.reverse.stepS m g⁻¹ = B at *
  exact reverse_aux hs hb (fun _ _ => right_cancel hi) rev_rev he hc

end Leg

/-! ### Control along a route -/

namespace Route

variable {P : ℕ}
local notation "Times" => (Fin P → ℝ)

variable (r : Route p P)

@[expose] def total (m : Mass (SplitIx p)) (g : Gain) (t : Times) : RowEnd p :=
  r.pre m g t (Fin.last P)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E}
    {m : E → Mass (SplitIx p)} {g : E → Gain} {t : E → Fin P → ℝ}
    (hm : ContDiffAt ℝ n m x) (hg : ContDiffAt ℝ n g x) (ht : ContDiffAt ℝ n t x)
    (hp : (m x).Pos) (hg' : (g x).Pos) (ht' : ∀ i, 0 < t x i)
include hm hg ht hp hg' ht'

lemma cd_pre (i : Fin (P+1)) :
    ContDiffAt ℝ n (fun y => r.pre (m y) (g y) (t y) i) x := by
  induction i using Fin.induction with
  | zero =>
    simp only [pre_zero]
    exact contDiffAt_const
  | succ i ih =>
    simp only [pre_succ]
    exact ((r i).cd_stepS_clm hm hg (Y.cd_eval ht i) hp hg' (ht' i)).mul ih

lemma cd_total :
    ContDiffAt ℝ n (fun y => r.total (m y) (g y) (t y)) x :=
  r.cd_pre hm hg ht hp hg' ht' _

end

section
variable {m : Mass (SplitIx p)} {g : Gain} {t : Fin P → ℝ}
  (hm : m.Pos) (hg : g.Pos) (ht : ∀ i, 0 < t i)
include hm hg ht

lemma differentiableAt_pre (i : Fin (P+1)) :
    DifferentiableAt ℝ (fun u => r.pre m g u i) t :=
  (r.cd_pre contDiffAt_const contDiffAt_const contDiffAt_id hm hg ht i).differentiableAt
    one_ne_zero

lemma differentiableAt_total : DifferentiableAt ℝ (r.total m g) t :=
  r.differentiableAt_pre hm hg ht _

omit hg in
lemma multiplies_total (g : Gain) :
    (r.total m g t).Multiplies (g.multiplier ^ P) :=
  r.multiplies_pre g hm ht (Fin.last P)

lemma isInvertible_total :
    (r.total m g t).IsInvertible :=
  r.isInvertible_pre hm hg ht (Fin.last P)

end

lemma eventually_pos {t : Times} (ht : ∀ i, 0 < t i) :
    ∀ᶠ u in 𝓝 t, ∀ i, 0 < u i :=
  eventually_all.mpr fun i =>
    ((continuous_apply (A := fun _ => ℝ) i).tendsto t).eventually (lt_mem_nhds (ht i))

private lemma cost {E F G ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]
    (B : ι → E × E →L[ℝ] F) (d : E × E →L[ℝ] G) :
    ∃ C : ℝ, ∀ u v, ‖fun i => B i (u, v)‖ + ‖d (u, v)‖ ≤ C * (‖u‖ + ‖v‖) := by
  let b := ContinuousLinearMap.pi B
  refine ⟨‖b‖ + ‖d‖, fun u v => ?_⟩
  refine (add_le_add (b.le_opNorm (u, v)) (d.le_opNorm (u, v))).trans ?_
  rw [← add_mul, Prod.norm_mk]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Lift two prescribed endpoint variations by varying the parameter.
If `F i` are prefix products, the resulting variation `B` satisfies
single-edge compatibility, by differentiation. -/
private lemma interpolate {ι E : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ι} (F : ι → E → RowEnd p) {x : E} (c : ι → ℝ)
    (ha : F a = fun _ => 1)
    (hb : Full (F b) x)
    (hd : ∀ i, DifferentiableAt ℝ (F i) x)
    (hc : ∀ i, c i ≠ 0)
    (hf : ∀ i, ∀ᶠ y in 𝓝 x, (F i y).Multiplies (c i)) :
    ∃ C : ℝ, ∀ U V : RowEnd p, U.Hamiltonian → V.Hamiltonian →
      ∃ (B : ι → RowEnd p) (v : E),
        B a = U ∧ B b = V ∧
        (∀ i, (B i).Hamiltonian) ∧
        (∀ i, B i * F i x = F i x * U + fderiv ℝ (F i) x v) ∧
        ‖B‖ + ‖v‖ ≤ C * (‖U‖ + ‖V‖) := by
  obtain ⟨D, hD⟩ := hb.section_map
  let L := ContinuousLinearMap.fst ℝ (RowEnd p) (RowEnd p)
  let R := ContinuousLinearMap.snd ℝ (RowEnd p) (RowEnd p)
  let d := D.comp ((transport (F b x)).comp R - L)
  let B (i) := (transport (F i x).inverse).comp (L + (logDiff (F i) x).comp d)
  obtain ⟨C, hC⟩ := cost B d
  refine ⟨C, fun U V hu hv => ⟨fun i => B i (U, V), d (U, V), ?_⟩⟩
  have hB (i) : B i (U, V) =
      transport (F i x).inverse (U + logDiff (F i) x (d (U, V))) := rfl
  have hm (i) := (hf i).self_of_nhds
  have hi (i) := (hm i).isInvertible (hc i)
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, hC U V⟩ <;> dsimp only
  · rw [hB, ha, logDiff_const, add_zero, inverse_one, transport_one]
  · have h : logDiff (F b) x (d (U, V)) = transport (F b x) V - U :=
      hD _ (((hm b).ham_transport (hc b) hv).sub hu)
    rw [hB, h, add_sub_cancel, transport_inverse_transport (hi b)]
  · rw [hB]
    exact ((hm i).inverse (hc i)).ham_transport (inv_ne_zero (hc i))
      (hu.add (ham_logDiff (hd i) (hc i) (hf i) _))
  · rw [hB, transport_inverse_mul (hi i), mul_add, mul_logDiff (hi i)]

private lemma edge {ι R : Type} [Fintype ι] [NormedRing R] [NormedAlgebra ℝ R]
    {S : ℝ → R} {S' : R} (i : ι) {t v : ι → ℝ}
    {F G : (ι → ℝ) → R} {U X Y : R}
    (hs : HasDerivAt S S' (t i))
    (hf : DifferentiableAt ℝ F t) (he : ∀ a, G a = S (a i) * F a)
    (hi : Function.Injective (fun Z => Z * F t))
    (hx : X * F t = F t * U + fderiv ℝ F t v)
    (hy : Y * G t = G t * U + fderiv ℝ G t v) :
    Y * S (t i) = S (t i) * X + v i • S' := by
  have hd : fderiv ℝ G t v = S (t i) * fderiv ℝ F t v + (v i • S') * F t := by
    let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have d := (hs.hasFDerivAt.comp t p.hasFDerivAt).mul' hf.hasFDerivAt
    rw [show G = (S ∘ p) * F from funext he, d.fderiv]
    rfl
  apply hi
  change _ * F t = _ * F t
  rw [mul_assoc, ← he, hy, hd, he, add_mul, mul_assoc, mul_assoc _ X, hx, mul_add, add_assoc]

/-- Full rank implies control with linear cost bound. -/
lemma controllable {m : Mass (SplitIx p)} (hm : m.Pos)
    {g : Gain} (hg : g.Pos) {t : Times} (ht : ∀ i, 0 < t i)
    (h : Full (r.total m g) t) :
    r.Controllable m g t := by
  let F (i) (a) := r.pre m g a i
  have hf (i) : DifferentiableAt ℝ (F i) t := r.differentiableAt_pre hm hg ht i
  obtain ⟨C, hC⟩ := interpolate (a := 0) (b := Fin.last P) F
    (fun i => g.multiplier ^ i.val)
    (funext (fun _ => r.pre_zero ..)) h hf
    (fun _ => pow_ne_zero _ hg.multiplier_pos.ne')
    (fun i => (eventually_pos ht).mono fun _ hu => r.multiplies_pre g hm hu i)
  refine ⟨C, fun U V hu hv => ?_⟩
  obtain ⟨B, v, h₀, h₁, hB, hD, hn⟩ := hC U V hu hv
  refine ⟨B, v, h₀, h₁, hB, fun i => ?_, hn⟩
  have hi : (F i.castSucc t).IsInvertible := r.isInvertible_pre hm hg ht _
  have he (a) : F i.succ a = (r i).stepS m g (a i) * F i.castSucc a :=
    r.pre_succ ..
  clear_value F
  have hs := (r i).hasDerivAt_stepS hm hg (ht i)
  unfold Leg.Control
  generalize (r i).stepS m g = S at hs he ⊢
  exact edge i hs (hf i.castSucc) he
    (fun _ _ => right_cancel hi) (hD i.castSucc) (hD i.succ)

end Route
end OAI.MathematicalPhysics.NewtonianGravity.One
