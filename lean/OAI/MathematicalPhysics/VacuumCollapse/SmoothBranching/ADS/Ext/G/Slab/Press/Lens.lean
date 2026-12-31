module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# The slab press: jet magnification calculus

We use jets of representatives at a power zoom in two ways:

* Fixed numbers of derivatives in the ordinary coordinates.
* Every standard derivative, but taken after rescaling by a soft width.

This file has combinators for both. We build in smoothness (full real
smoothness on a neighborhood); the operations are local, and budgets allow
losses smaller than any positive power.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction

open ZoomCalc
open Bill Ax Cal Ultra Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Lens (k : ℕ∞) (a : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) : Prop where
  smooth : Ev (SmoothNear f x)
  jet (n : ℕ) (hn : n ≤ k) : JetAt thin n a f x

variable {k : ℕ∞} {x : Hy X} {a b : Hy ℝ} {f g : Hy (X → Y)}

namespace Lens

theorem val (h : Lens k a f x) : ‖f x‖ ≲[thin] a := (h.jet 0 (by simp)).val

theorem real {f : Hy (X → ℝ)} (h : Lens k a f x) : f x ≲[thin] a := by
  aprice [h.val]

theorem all (h : Lens ⊤ a f x) : AllJetAt thin a f x :=
  fun n => h.jet n le_top

theorem cd (h : Lens k a f x) : Ev (ContDiffAt ℝ ∞ f x) :=
  h.smooth.mono fun h => h.contDiffAt

theorem mono (h : Lens k a f x) (ha : a ≲[thin] b) : Lens k b f x :=
  ⟨h.smooth, fun n hn => (h.jet n hn).mono ha⟩

theorem low (h : Lens k a f x) {j : ℕ∞} (hj : j ≤ k) : Lens j a f x :=
  ⟨h.smooth, fun n hn => h.jet n (hn.trans hj)⟩

theorem point (h : Lens k a f x) {y : Hy X} (he : Ev (x=y)) : Lens k a f y := by
  refine ⟨?_, fun n hn => (h.jet n hn).congr_point he⟩
  filter_upwards [he, h.smooth] with _ e s using e ▸ s

theorem congr (h : Lens k a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Lens k a g x := by
  refine ⟨?_, fun n hn => (h.jet n hn).congr he⟩
  filter_upwards [he, h.smooth] with _ e s using s.congr e.symm

theorem eq (h : Lens k a f x) (he : Ev (∀ y, g y = f y)) : Lens k a g x :=
  h.congr (he.mono fun e => .of_forall e)

theorem const {y : Hy Y} (hy : ‖y‖ ≲[thin] a) : Lens k a (fun _ => y) x :=
  ⟨.of_forall (.of_contDiff contDiff_const), fun _ _ => .const hy⟩

theorem constR {y : Hy ℝ} (hy : y ≲[thin] a) : Lens k a (fun _ => y) x :=
  .const (by aprice [hy])

theorem fixed (y : Y) : Lens k 1 (fun _ => y) x := .const (by aprice [])

theorem zero : Lens k a (fun _ => (0 : Y)) x := .const (by simp only [norm_zero]; aprice [])

theorem neg (h : Lens k a f x) : Lens k a (fun y => -f y) x :=
  ⟨h.smooth.mono fun s => s.mono (fun _ e => e.neg),
    fun n hn => (h.jet n hn).neg⟩

theorem add (h : Lens k a f x) (i : Lens k a g x) :
    Lens k a (fun y => f y + g y) x :=
  ⟨(h.smooth.and i.smooth).mono fun s => (s.1.and s.2).mono (fun _ e => e.1.add e.2),
    fun n hn => (h.jet n hn).add (i.jet n hn)⟩

theorem sub (h : Lens k a f x) (i : Lens k a g x) :
    Lens k a (fun y => f y - g y) x :=
  (h.add i.neg).eq (.of_forall fun _ => sub_eq_add_neg ..)

theorem pair {g : Hy (X → Z)} (h : Lens k a f x) (i : Lens k a g x) :
    Lens k a (fun y => (f y, g y)) x :=
  ⟨(h.smooth.and i.smooth).mono fun s => (s.1.and s.2).mono (fun _ e => e.1.prodMk e.2),
    fun n hn => (h.jet n hn).prodMk (i.jet n hn)⟩

theorem map (L : Y →L[ℝ] Z) (h : Lens k a f x) :
    Lens k a (fun y => L (f y)) x :=
  ⟨h.smooth.mono fun s => s.mono (fun _ e => L.contDiff.contDiffAt.comp _ e),
    fun n hn => (h.jet n hn).map L⟩

theorem fst {f : Hy (X → Y × Z)} (h : Lens k a f x) :
    Lens k a (fun y => (f y).1) x := h.map (.fst ..)

theorem snd {f : Hy (X → Y × Z)} (h : Lens k a f x) :
    Lens k a (fun y => (f y).2) x := h.map (.snd ..)

protected theorem id (hx : ‖x‖ ≲[thin] 1) :
    Lens k 1 (fun y => y) x :=
  ⟨.of_forall (.of_contDiff contDiff_id),
    fun _ _ => .id hx⟩

theorem bilinear (L : Y →L[ℝ] Z →L[ℝ] V) {g : Hy (X → Z)}
    (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => L (f y) (g y)) x :=
  ⟨(h.smooth.and i.smooth).mono fun s => (s.1.and s.2).mono (fun _ e =>
     (L.contDiff.contDiffAt.comp _ e.1).clm_apply e.2),
    fun n hn => (h.jet n hn).bilinear L (i.jet n hn) (.const _)⟩

theorem thenDo {g : Hy (Y → Z)} (h : Lens k 1 f x) (i : Lens k a g (f x)) :
    Lens k a (fun y => g (f y)) x :=
  ⟨(h.smooth.and i.smooth).mono fun s => s.2.comp s.1,
    fun n hn => (h.jet n hn).comp_left (i.jet n hn) (.const _)⟩

theorem centered {g : Hy (Y → Z)}
    (h : Lens k 1 (fun y => f y - f x) x) (i : Lens k a g (f x)) :
    Lens k a (fun y => g (f y)) x := by
  refine ⟨?_, fun n hn => (i.jet n hn).comp_centered (f := f) (h.jet n hn) (.const _)⟩
  filter_upwards [h.smooth, i.smooth] with _ u v
  apply v.comp
  filter_upwards [u] with t s
  simpa only [sub_add_cancel] using (s.add (contDiffAt_const (c := f x)))

section
variable {f : Hy (X → ℝ)} {g : Hy (X → Y)}

theorem smul (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => f y • g y) x :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) i

theorem smul₁ (h : Lens k 1 f x) (i : Lens k a g x) :
    Lens k a (fun y => f y • g y) x :=
  by simpa using h.smul i

theorem smul₂ (h : Lens k a f x) (i : Lens k 1 g x) :
    Lens k a (fun y => f y • g y) x :=
  by simpa using h.smul i

end

section
variable {f : Hy (X → ℝ)} {g : Hy (X → ℝ)}

theorem mul (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => f y * g y) x :=
  h.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) i

theorem mul₁ (h : Lens k 1 f x) (i : Lens k a g x) :
    Lens k a (fun y => f y * g y) x :=
  by simpa using h.mul i

theorem mul₂ (h : Lens k a f x) (i : Lens k 1 g x) :
    Lens k a (fun y => f y * g y) x :=
  by simpa using h.mul i

end

section
variable {f : Hy (X → Y →L[ℝ] Z)} {g : Hy (X → Y)}

theorem app (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => f y (g y)) x :=
  h.bilinear (ContinuousLinearMap.id ℝ _) i

theorem app₁ (h : Lens k 1 f x) (i : Lens k a g x) :
    Lens k a (fun y => f y (g y)) x :=
  by simpa using h.app i

theorem app₂ (h : Lens k a f x) (i : Lens k 1 g x) :
    Lens k a (fun y => f y (g y)) x :=
  by simpa using h.app i

end

/-! ## Derivatives -/

theorem deriv {j : ℕ∞} (h : Lens k a f x) (hj : j + 1 ≤ k) :
    Lens j a (fderiv ℝ f) x :=
  ⟨h.smooth.mono fun s => s.fderiv_right,
    fun n hn => (h.jet (n+1) (by push_cast; exact (add_le_add_left hn _).trans hj)).fderiv⟩

theorem derivAll (h : Lens ⊤ a f x) : Lens ⊤ a (fderiv ℝ f) x :=
  h.deriv le_top

theorem of_deriv (hs : Ev (SmoothNear f x)) (hv : ‖f x‖ ≲[thin] a)
    (hd : ∀ j : ℕ∞, j + 1 ≤ k → Lens j a (fderiv ℝ f) x) :
    Lens k a f x := by
  refine ⟨hs, ?_⟩
  intro n hn
  cases n with
  | zero => exact .of_order_zero (hs.mono fun s => s.contDiffAt.of_le (by simp)) hv
  | succ n =>
    exact ((hd n (by simpa using hn)).jet n le_rfl).of_hasFDerivAt hv
      (hs.mono fun s => s.eventually.mono fun _ q => q.differentiableAt.hasFDerivAt)

theorem shift (x : Hy X) : Lens k 1 (fun y => y - x) x := by
  refine .of_deriv (.of_forall (.of_contDiff (contDiff_id.sub contDiff_const)))
    (by simp; aprice []) (fun _ _ => ?_)
  exact (fixed (ContinuousLinearMap.id ℝ X)).eq
    (.of_forall fun y => ((hasFDerivAt_id y).sub_const x).fderiv)

/-! ## Composition with a fixed smooth map -/

theorem compact {f : X → Y} {K : Set X}
    (hc : IsCompact K) (hf : ∀ y ∈ K, SmoothNear f y) (hx : Ev (x ∈ K)) :
    Lens k 1 f x :=
  ⟨hx.mono fun h => hf _ h, fun _ _ => JetAt.of_compact hc
    (fun y hy => (hf y hy).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx⟩

theorem evalOn {K : Set Y} (h : Lens k 1 f x) {g : Y → Z}
    (hc : IsCompact K) (hg : ∀ y ∈ K, SmoothNear g y) (hx : Ev (f x ∈ K)) :
    Lens k 1 (fun y => g (f y)) x :=
  h.thenDo (.compact hc hg hx)

/-- Composition by a fixed smooth map if values are bounded in the
ordinary (not thin) sense. -/
theorem eval [ProperSpace Y] (h : Lens k 1 f x) {g : Y → Z}
    (hg : ContDiff ℝ ∞ g) (hx : ‖f x‖ ≲ 1) :
    Lens k 1 (fun y => g (f y)) x := by
  obtain ⟨c, hc⟩ := hx
  apply h.evalOn (isCompact_closedBall (0 : Y) c)
    (fun _ _ => SmoothNear.of_contDiff hg)
  filter_upwards [hc.2] with _ hv
  simpa [Metric.mem_closedBall] using hv

theorem inv {f : Hy (X → ℝ)} (h : Lens k a f x)
    (hne : Ev (f x ≠ 0)) (hl : a ≲[thin] f x) :
    Lens k (f x)⁻¹ (fun y => (f y)⁻¹) x := by
  have hu : Lens k 1 (fun y => (f x)⁻¹ * f y) x :=
    ((constR (.refl _)).mul h).mono (by aprice [hl])
  have hv : Lens k 1 (fun y => ((f x)⁻¹ * f y)⁻¹) x := by
    refine hu.evalOn (g := fun z => z⁻¹) (isCompact_singleton (x := (1 : ℝ))) ?_ ?_
    · rintro _ rfl
      filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with y hy
      exact contDiffAt_id.inv hy
    · exact hne.mono fun h => inv_mul_cancel₀ h
  exact ((constR (.refl _)).mul₂ hv).eq (hne.mono fun h y => by
    rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ h, one_mul])

theorem inv_unit {f : Hy (X → ℝ)} (h : Lens k 1 f x) (hl : 1 ≲[thin] f x) :
    Lens k 1 (fun y => (f y)⁻¹) x :=
  (h.inv (by aprice [hl]) hl).mono (by aprice [hl])

/-! ## Finite operations -/

variable {ι : Type}

theorem sum (s : Finset ι) {f : Hy (ι → X → Y)}
    (h : ∀ i, Lens k a (f i) x) :
    Lens k a (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (k := k) (a := a) (x := x) (Y := Y))
  | @insert i _ hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod (s : Finset ι) {f : Hy (ι → X → ℝ)}
    (h : ∀ i, Lens k 1 (f i) x) :
    Lens k 1 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fixed _
  | @insert i _ hi ih => simpa only [Finset.prod_insert hi] using (h i).mul₁ ih

section
variable [Fintype ι] {f : Hy (X → ι → Y)}

theorem get (h : Lens k a f x) (i : ι) : Lens k a (fun y => f y i) x :=
  h.map (.proj i)

theorem pi (h : ∀ i, Lens k a (fun y => f y i) x) : Lens k a f x := by
  refine ⟨?_, fun n hn => JetAt.pi (fun i => (h i).jet n hn)⟩
  have hs : Ev (∀ i, SmoothNear (fun y => f y i) x) :=
    eventually_all.mpr fun i => (h i).smooth
  exact hs.mono fun s => SmoothNear.pi.mpr s

end

section Matrix
variable {f g : Hy (X → M4)}

theorem entry (h : Lens k a f x) (i j : Fin 4) :
    Lens k a (fun y => f y i j) x :=
  (get h i).get j

theorem matrix (h : ∀ i j, Lens k a (fun y => f y i j) x) :
    Lens k a f x := pi fun i => pi (h i)

theorem transpose (h : Lens k a f x) : Lens k a (fun y => (f y)ᵀ) x :=
  matrix fun i j => h.entry j i

theorem mm (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => f y * g y) x :=
  matrix fun u v => sum (f := fun r y => f y u r * g y r v) Finset.univ
    (fun _ => (h.entry ..).mul (i.entry ..))

theorem mm₁ (h : Lens k 1 f x) (i : Lens k a g x) :
    Lens k a (fun y => f y * g y) x :=
  by simpa using h.mm i

theorem mm₂ (h : Lens k a f x) (i : Lens k 1 g x) :
    Lens k a (fun y => f y * g y) x :=
  by simpa using h.mm i

theorem det (h : Lens k 1 f x) : Lens k 1 (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ
  exact (fixed _).mul₁ (prod _ (fun i => h.entry (σ i) i))

theorem adjugate (h : Lens k 1 f x) : Lens k 1 (fun y => (f y).adjugate) x := by
  apply matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  apply matrix
  intro u v
  by_cases e : u = j
  · subst u
    simp only [Matrix.updateRow_self]
    exact fixed _
  · simpa [e] using h.entry u v

theorem inv_matrix (h : Lens k 1 f x) (hl : 1 ≲[thin] (f x).det) :
    Lens k 1 (fun y => (f y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (h.det.inv_unit hl).smul₁ h.adjugate

end Matrix

end Lens

/-- Restrict a derivative to selected directions. -/
def pick (L : Z →L[ℝ] X) : (X →L[ℝ] Y) →L[ℝ] Z →L[ℝ] Y :=
  L.precomp Y

def rightD (f : X → Y → Z) (p : X × Y) :=
  fderiv ℝ (f p.1) p.2

omit [Zoom] in
theorem rightD_eq {f : X → Y → Z} {p : X × Y}
    (h : DifferentiableAt ℝ (Function.uncurry f) p) :
    DifferentiableAt ℝ (f p.1) p.2 ∧
    rightD f p = pick (.inr ..) (fderiv ℝ (Function.uncurry f) p) := by
  have t := h.hasFDerivAt.comp p.2 (f := fun y => (p.1, y))
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  exact ⟨t.differentiableAt, t.fderiv⟩

namespace Lens

theorem deriv_right {f : Hy (X → Y → Z)} {p : Hy (X × Y)}
    (h : Lens k a (Function.uncurry f) p) {j : ℕ∞} (hj : j + 1 ≤ k) :
    Lens j a (rightD f) p := by
  refine ((h.deriv hj).map (pick (.inr ..))).congr ?_
  exact h.smooth.mono fun s => s.eventually.mono fun _ t =>
    (rightD_eq t.differentiableAt).2

theorem jac_right {f : Hy (X → X4 → X4)} {p : Hy (X × X4)}
    (h : Lens k a (Function.uncurry f) p) {j : ℕ∞} (hj : j + 1 ≤ k) :
    Lens j a (fun q => Jac (f q.1) q.2) p := by
  apply matrix
  intro i l
  refine (((h.deriv_right hj).app₂ (fixed (Pi.single l 1))).get i).congr ?_
  refine h.smooth.mono fun s => s.eventually.mono fun q t => ?_
  dsimp only
  rw [Shutter.jac_eq (rightD_eq t.differentiableAt).1, LinearMap.toMatrix'_apply]
  rfl

end Lens

/-! ## Joint magnification -/

def blow (δ : ℝ) (x : X) (f : X → Y) (v : X) := f (x + δ • v)

/-- All-orders control after rescaling by δ. -/
abbrev Rapid (δ a : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) :=
  Lens ⊤ a (blow δ x f) 0

variable {δ : Hy ℝ}

/-- Use a rapid estimate on a jet-sized probe. -/
theorem Rapid.eval {g : Hy (Y → Z)} (h : Lens k a (blow δ (f x) g) 0) (hd : Ev (δ ≠ 0))
    (hf : Lens k δ (fun y => f y - f x) x) :
    Lens k a (fun y => g (f y)) x := by
  have hi : Lens k 1 (fun y => δ⁻¹ • (f y - f x)) x :=
    ((Lens.constR (.refl _)).smul hf).mono (by aprice [])
  have hp := hi.thenDo (h.point (.of_forall (by simp)))
  exact hp.eq (hd.mono fun h y => by rw [blow, smul_inv_smul₀ h, add_sub_cancel])

theorem Lens.magnify (h : Lens k a f x) (hd : δ ≲[thin] 1) :
    Lens k a (blow δ x f) 0 := by
  have hi : Lens k 1 (fun v : X => δ • v) 0 :=
    (Lens.constR hd).smul₁ (.id (by simp; aprice []))
  exact Lens.centered (f := fun v => x + δ • v)
    (hi.eq (.of_forall fun v => by simp)) (h.point (.of_forall (by simp)))

omit [Zoom] in
theorem deriv_blow (δ : ℝ) (x : X) (f : X → Y) (v : X) :
    fderiv ℝ (blow δ x f) v = δ • blow δ x (fderiv ℝ f) v := by
  unfold blow
  rw [fderiv_comp_smul (f := fun y => f (x+y)), fderiv_comp_add_left]

theorem Rapid.deriv (h : Rapid δ a f x) (hd : Ev (δ ≠ 0)) :
    Rapid δ (δ⁻¹ * a) (fderiv ℝ f) x :=
  ((Lens.constR (.refl _)).smul h.derivAll).eq
    (hd.mono fun he v => by rw [deriv_blow, inv_smul_smul₀ he])

/-- Ordinary unit jet on a δ-rescaled test has nonconstant part of size δ. -/
theorem Lens.motion (h : Lens k 1 f x) (hd : δ ≲[thin] 1) :
    Lens k δ (fun v => blow δ x f v - f x) 0 := by
  have hw := (h.magnify hd).sub (.const h.val)
  refine .of_deriv hw.smooth (by simp [blow]; aprice []) (fun j hj => ?_)
  exact ((Lens.constR (.refl _)).smul₂ ((h.deriv hj).magnify hd)).eq
    (.of_forall fun v => by rw [fderiv_sub_const, deriv_blow])

theorem Rapid.follow {g : Hy (Y → Z)}
    (h : Rapid δ a g (f x)) (hf : Lens ⊤ 1 f x) (hd : Ev (δ ≠ 0)) (hu : δ ≲[thin] 1) :
    Rapid δ a (fun y => g (f y)) x :=
  Rapid.eval (f := blow δ x f) (by simpa [blow]) hd (by simpa [blow] using hf.motion hu)

theorem Rapid.smoothNear (h : Rapid δ a f x) (hd : Ev (δ ≠ 0)) :
    Ev (SmoothNear f x) := by
  filter_upwards [h.smooth, hd] with _ hs he
  have hp : SmoothNear (blow δ x f) (δ⁻¹ • (x - x)) := by simpa
  simpa [blow, smul_inv_smul₀ he] using hp.comp (g := fun y => δ⁻¹ • (y - x))
    (SmoothNear.of_contDiff (by fun_prop))

theorem Rapid.deriv_right {f : Hy (X → Y → Z)} {p : Hy (X × Y)}
    (h : Rapid δ a (Function.uncurry f) p) (hd : Ev (δ ≠ 0)) :
    Rapid δ (δ⁻¹ * a) (rightD f) p := by
  refine ((h.deriv hd).map (pick (.inr ..))).congr ?_
  filter_upwards [h.smoothNear hd] with _ hs
  have t : Tendsto (fun v => p + δ • v) (𝓝 0) (𝓝 p) := by
    simpa [ContinuousAt] using (show ContinuousAt (fun v => p + δ • v) 0 from by fun_prop)
  exact t.eventually (hs.eventually.mono fun _ hu => (rightD_eq hu.differentiableAt).2)

theorem Lens.of_iter (hs : Ev (SmoothNear f x))
    (hi : ∀ n : ℕ, (n : ℕ∞) ≤ k → ‖iteratedFDeriv ℝ n f x‖ ≲[thin] a) :
    Lens k a f x := by
  refine ⟨hs, fun n hn => ?_⟩
  have hs' : Ev (ContDiffAt ℝ n f x) :=
    hs.mono fun h => h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  apply JetAt.of_iter hs'
  intro i hi'
  have hv : ∃ j ≤ n, Ev (i = j) := by
    by_contra! hc
    have hw : Ev (∀ j : Fin (n+1), i ≠ j) :=
      eventually_all.mpr fun j => ultra.eventually_not.mpr (hc j (by omega))
    exact (hi'.and hw).exists.elim fun _ e => e.2 ⟨_, Nat.lt_succ_iff.mpr e.1⟩ rfl
  obtain ⟨j, hj, hj'⟩ := hv
  refine Budget.Bound.trans ?_ (hi j ((Nat.cast_le.mpr hj).trans hn))
  exact .of_ev_eq (hj'.mono fun e => by rw [e])

omit [Zoom] in
theorem smooth_blow {f : X → Y} {x : X} (hs : SmoothNear f x) (δ : ℝ) :
    SmoothNear (blow δ x f) 0 := by
  have h : SmoothNear f (x + δ • 0) := by simpa
  exact h.comp (g := fun v => x + δ • v) (SmoothNear.of_contDiff (by fun_prop))

omit [Zoom] in
theorem iter_blow (δ : ℝ) (n : ℕ) {f : X → Y} {x : X} (hs : SmoothNear f x) :
    ‖iteratedFDeriv ℝ n (blow δ x f) 0‖ = |δ|^n * ‖iteratedFDeriv ℝ n f x‖ := by
  induction n generalizing Y with
  | zero => simp [blow]
  | succ n ih =>
    have h := hs.fderiv_right
    have hc := (smooth_blow h δ).contDiffAt
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (blow δ x f) = δ • blow δ x (fderiv ℝ f) from funext (deriv_blow δ x f),
      iteratedFDeriv_const_smul_apply (hc.of_le (WithTop.coe_le_coe.mpr le_top)),
      norm_smul, Real.norm_eq_abs, ih h, norm_iteratedFDeriv_fderiv, pow_succ', mul_assoc]

theorem rapid_of_rate {p r : ℝ}
    (hs : Ev (SmoothNear f x))
    (hd : δ ≲[thin] stepR r)
    (hr : ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≲[thin] stepR (p - n*r)) :
    Rapid δ (stepR p) f x :=
  Lens.of_iter (hs.mono fun s => smooth_blow s _) fun n _ => by
    have he : Ev (‖iteratedFDeriv ℝ n (blow δ x f) 0‖ = |δ|^n * ‖iteratedFDeriv ℝ n f x‖) :=
      hs.mono fun s => iter_blow _ _ s
    eprice [he, hd, hr n]

/-- Recover sharp jet prices from coarse prices and value prices. -/
theorem Lens.restore {p q : ℝ}
    (hc : ∀ y : Hy X, ‖y-x‖ ≺[thin] 1 → Lens ⊤ (stepR p) f y)
    (hv : ∀ y : Hy X, ‖y-x‖ ≺[thin] 1 → ‖f y‖ ≲[thin] stepR q) :
    Lens ⊤ (stepR q) f x := by
  have h := hc x (by simp; aprice [])
  refine .of_iter h.smooth fun n _ => thin_close fun r hr => ?_
  obtain ⟨θ, hθ, hθ', hm⟩ : ∃ θ, 0 < θ ∧ θ ≤ 1 ∧ r < q * (1-θ) + p*θ := by
    have hl : ContinuousAt (fun t => q * (1-t) + p*t) 0 := by fun_prop
    apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
      hl.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hr))]
        with θ a b using ⟨a.1, a.2, b⟩
  have hi := AllJetAt.interp hv (fun y hy => (hc y hy).all) hθ hθ' n
  exact (hi.iter (.of_forall le_rfl)).trans (by eprice [hm])

/-! ## Moving the center -/

theorem lipschitz {y : Hy X}
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[thin] a) :
    ‖f y - f x‖ ≲[thin] a * ‖y-x‖ := by
  have hs : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  obtain ⟨C, hb, hp, hc⟩ := thin.uniform (· ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => a) (fun z hz => (h z hz).2)
  refine ⟨C, hb, hp, ?_⟩
  filter_upwards [hs, hc] with _ hd he
  simpa [abs_mul, mul_assoc] using (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => (le_abs_self _).trans (he z hz))
    (left_mem_segment ..) (right_mem_segment ..)

theorem Lens.change {v : Hy X}
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x (x+v)) → Lens (k+1) a f z) :
    Lens k (a * ‖v‖) (fun y => f (y+v) - f y) x := by
  have hx := (h x (.of_forall (left_mem_segment ..))).smooth
  have hy := (h (x+v) (.of_forall (right_mem_segment ..))).smooth
  have hg : Ev (SmoothNear (fun y => f (y+v)) x) :=
    hy.mono fun s => s.comp (g := fun y => y + v)
      (.of_contDiff (contDiff_id.add contDiff_const))
  refine .of_iter ((hg.and hx).mono fun s => (s.1.and s.2).mono fun _ t =>
    t.1.sub t.2) fun n hn => ?_
  have hw := lipschitz (f := iteratedFDeriv ℝ n f) (x := x) (y := x+v) (a := a) (by
    intro z hz
    have t := h z hz
    refine ⟨t.cd.mono fun u => u.differentiableAt_iteratedFDeriv ?_, ?_⟩
    · exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    · simpa only [norm_fderiv_iteratedFDeriv] using
        (t.jet (n+1) (by push_cast; exact add_le_add_left hn _)).iter (.of_forall le_rfl))
  simp only [add_sub_cancel_left] at hw
  refine Budget.Bound.trans (.of_ev_eq ?_) hw
  filter_upwards [hg, hx] with _ s t
  have e : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact congrArg norm ((iteratedFDeriv_sub_apply (s.contDiffAt.of_le e)
    (t.contDiffAt.of_le e)).trans (by rw [iteratedFDeriv_comp_add_right]))

/-! ## Positive roots and space coordinates -/

namespace Lens

theorem sqrt_unit {f : Hy (X → ℝ)} (h : Lens k 1 f x) (hl : 1 ≲[thin] f x)
    (hp : Ev (0 < f x)) : Lens k 1 (fun y => √(f y)) x := by
  have iu : (f x)⁻¹ ≲[thin] 1 := by aprice [hl]
  have hu := (constR iu).mul₁ h
  have hv : Lens k 1 (fun y => √((f x)⁻¹ * f y)) x := by
    refine hu.evalOn (g := Real.sqrt) (isCompact_singleton (x := (1 : ℝ))) ?_ ?_
    · rintro _ rfl
      filter_upwards [eventually_ne_nhds (one_ne_zero (α := ℝ))] with y hy
      exact contDiffAt_id.sqrt hy
    · exact hp.mono fun p => inv_mul_cancel₀ p.ne'
  have hc : √(f x) ≲[thin] 1 := by aprice [h.real]
  exact ((constR hc).mul₁ hv).eq (hp.mono fun p y => by
    rw [← Real.sqrt_mul p.le, ← mul_assoc, mul_inv_cancel₀ p.ne', one_mul])

theorem time {f : Hy (X → X4)} (h : Lens k a f x) :
    Lens k a (fun y => f y 0) x := h.get 0

theorem space {f : Hy (X → X4)} (h : Lens k a f x) :
    Lens k a (fun y => sp (f y)) x := h.map (spCLM 3)

protected theorem tx {f : Hy (X → ℝ)} {g : Hy (X → X3)}
    (h : Lens k a f x) (i : Lens k a g x) :
    Lens k a (fun y => tx (f y) (g y)) x :=
  (h.pair i).map (txCLE 3).toContinuousLinearMap

theorem dot {f g : Hy (X → X3)} (h : Lens k a f x) (i : Lens k b g x) :
    Lens k (a*b) (fun y => f y ⬝ᵥ g y) x :=
  sum (f := fun j y => f y j * g y j) Finset.univ fun j => (h.get j).mul (i.get j)

theorem dot_unit {f g : Hy (X → X3)} (h : Lens k 1 f x) (i : Lens k 1 g x) :
    Lens k 1 (fun y => f y ⬝ᵥ g y) x := by simpa using h.dot i

theorem radial {f : Hy (X → X3)} (h : Lens k 1 f x) (hl : 1 ≲[thin] SmoothBranching.rad (f x)) :
    Lens k 1 (fun y => SmoothBranching.rad (f y)) x := by
  have he : Ev (SmoothBranching.rad (f x)^2 = f x ⬝ᵥ f x) := .of_forall (rad_sq _)
  exact (h.dot_unit h).sqrt_unit (by aprice [he, hl]) (by aprice [he, hl])

theorem axis {f : Hy (X → X3)} (h : Lens k 1 f x) (hl : 1 ≲[thin] SmoothBranching.rad (f x)) :
    Lens k 1 (fun y => dir (f y)) x :=
  ((h.radial hl).inv_unit hl).smul₁ h

end Lens

/-! ## Shutter geometry at zoom prices -/

theorem norm_from_radius {x : Hy X4} (ht : x 0 ≲[thin] a) (hr : srad x ≲[thin] a) :
    ‖x‖ ≲[thin] a := by
  have he : Ev (‖x‖ = max ‖x 0‖ ‖sp x‖) := .of_forall (fun {i} => by simpa using norm_tx (x 0) (sp x))
  have hs : Ev (‖sp x‖ ≤ srad x) := .of_forall (norm_le_rad _)
  aprice [he, hs, ht, hr]

theorem radius_cost (x : Hy X4) : srad x ≲[thin] ‖x‖ := by
  have hs : Ev (0 ≤ srad x ∧ srad x ≤ √(3 : ℕ) * ‖sp x‖ ∧ ‖sp x‖ ≤ ‖x‖) :=
    .of_forall ⟨rad_nonneg _, rad_le _, norm_sp_le _⟩
  aprice [hs]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem pair_norm {y : Hy Y} (hx : ‖x‖ ≲[thin] a) (hy : ‖y‖ ≲[thin] a) :
    ‖(x,y)‖ ≲[thin] a := by
  change max ‖x‖ ‖y‖ ≲[thin] a
  aprice [hx, hy]

theorem segment_size {y : Hy X} (h : Ev (y ∈ segment ℝ 0 x)) : ‖y‖ ≲[thin] ‖x‖ := by
  have e : Ev (‖y‖ ≤ ‖x‖) := by
    filter_upwards [h] with _ hy
    have := (convex_closedBall (0 : X) ‖x‖).segment_subset
      (by simp) (by simp) hy
    simpa using this
  aprice [e]

theorem Lens.fix_first {f : Hy (X × Y → Z)} {y : Hy Y}
    (h : Lens k a f (x,y)) : Lens k a (fun v => f (x,v)) y := by
  refine centered ?_ h
  exact (zero.pair (shift y)).eq (.of_forall fun _ => by ext <;> simp)

/-- Jet motion in the parameter, zero base. -/
theorem shake {f : Hy (X × Y → Z)} {y : Hy Y}
    (h : ∀ v : Hy X, ‖v‖ ≲[thin] ‖x‖ → Lens (k+1) 1 f (v,y)) :
    Lens k ‖x‖ (fun z => f (x,z) - f (0,z)) y := by
  have t := Lens.change (k := k) (f := f) (a := 1) (x := (0,y)) (v := (x,0)) (by
    intro z hz
    have hv : Ev (z.1 ∈ segment ℝ 0 x ∧ (z.1,y) = z) := by
      filter_upwards [hz] with _ hz
      obtain ⟨c,d,hc,hd,e,r⟩ := hz
      rw [← r]
      constructor
      · exact ⟨c,d,hc,hd,e,by simp⟩
      · ext
        · rfl
        · simp [← add_smul,e]
    exact (h z.1 (segment_size (hv.mono fun i => i.1))).point (hv.mono fun i => i.2))
  simpa using t.fix_first

namespace Shutter

/-- Price guards at a body point. -/
structure Safe (x : Hy X4) : Prop where
  size : ‖x‖ ≲[thin] 1
  lower : 1 ≲[thin] srad x
  wall : Ev (0 ≤ depth x)

namespace Safe

variable {x : Hy X4} (h : Safe x)
include h

theorem pos : Ev (0 < srad x) := by
  have h0 : Ev (0 ≤ srad x) := .of_forall (rad_nonneg _)
  aprice [h0, h.lower]

theorem point : Lens ⊤ 1 (fun y => y) x := .id h.size

theorem radius : Lens ⊤ 1 srad x := h.point.space.radial h.lower

theorem axis : Lens ⊤ 1 normal x := h.point.space.axis h.lower

theorem deep : Lens ⊤ 1 depth x := (Lens.fixed _).sub h.radius

theorem glaze_jet : Lens ⊤ 1 glaze x :=
  h.deep.evalOn isCompact_Icc
    (fun _ _ => .of_contDiff (cd_sinc.of_le le_top))
    (show Ev (depth x ∈ Set.Icc 0 (Real.pi/2)) from
      h.wall.mono fun hd => ⟨hd, sub_le_self _ (rad_nonneg _)⟩)

theorem glaze_price : glaze x ≐[thin] 1 := by
  have he : Ev (1/2 ≤ glaze x) := h.wall.mono fun hw => glaze_low hw
  aprice [h.glaze_jet.real, he]

theorem omega_price : omegaR x ≐[thin] depth x := by
  have he : Ev (depth x * glaze x = omegaR x) := .of_forall (scale_depth _)
  aprice [he, h.glaze_price]

theorem encoding : Lens ⊤ 1 code x :=
  h.point.time.tx (h.deep.smul₁ h.axis)

theorem move {y : Hy X4}
    (hn : ‖y‖ ≲[thin] 1)
    (hd : srad y - srad x ≺[thin] 1)
    (hw : Ev (0 ≤ depth y)) :
    Safe y :=
  ⟨hn, by aprice [h.lower, hd], hw⟩

end Safe

structure Pairing (x q : Hy X4) : Prop where
  safe : Safe x
  tiny : ‖q‖ ≺[thin] 1

abbrev Pair := X4 × X4

namespace Pairing
open scoped RealArith

variable {x q : Hy X4} (h : Pairing x q)
include h

theorem smaller {r : Hy X4} (hr : ‖r‖ ≲[thin] ‖q‖) : Pairing x r :=
  ⟨h.safe, by aprice [hr, h.tiny]⟩

theorem inputs : Lens ⊤ 1 (fun y => y) (q,x) :=
  .id (pair_norm h.tiny.bound h.safe.size)

theorem narrow : Ev (srad q < 1/2) := by
  aprice [radius_cost q, h.tiny]

theorem small : Ev (srad q < 1) :=
  h.narrow.mono fun s => s.trans (by rarith)

theorem width_low : 1 ≲[thin] widen x q := by
  have h' : Ev (1/2 ≤ widen x q) :=
    (h.narrow.and h.safe.pos).mono fun k =>
      (show 1/2 ≤ 1 - srad q from by rarith [k.1]).trans (widen_low k.2 q)
  aprice [h']

theorem way :
    Lens ⊤ 1 (fun p : Pair => normal p.2 + sp p.1) (q,x) :=
  (h.inputs.snd.thenDo h.safe.axis).add h.inputs.fst.space

theorem width :
    Lens ⊤ 1 (fun p : Pair => widen p.2 p.1) (q,x) :=
  h.way.radial h.width_low

theorem motion {f : Pair → ℝ}
    (hf : ∀ r : Hy X4, Pairing x r → Lens ⊤ 1 f (r,x)) :
    f (q,x) - f (0,x) ≲[thin] ‖q‖ :=
  (shake (k := ⊤) (fun r hr => hf r (h.smaller hr))).real

theorem width_near : widen x q - 1 ≲[thin] ‖q‖ := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (h.motion (f := fun p => widen p.2 p.1) fun _ s => s.width)
  exact h.safe.pos.mono fun e => by rw [widen_zero e]

theorem aims : Lens ⊤ 1 (fun p : Pair => aim p.2 p.1) (q,x) :=
  (Lens.fixed _).sub ((h.inputs.snd.thenDo h.safe.deep).mul₁ h.width)

theorem aim_near : aim x q - srad x ≲[thin] ‖q‖ := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (h.motion (f := fun p => aim p.2 p.1) fun _ s => s.aims)
  exact h.safe.pos.mono fun e => by rw [(slide_zero e).aims]

theorem goes : Lens ⊤ 1 (fun p : Pair => go p.2 p.1) (q,x) :=
  (h.inputs.snd.time.add h.inputs.fst.time).tx (h.aims.smul₁ (h.way.axis h.width_low))

theorem slide : Ev (Slide x q (go x q)) := by
  have ha : Ev (0 < aim x q) := by
    aprice [h.safe.lower, h.safe.pos, h.aim_near, h.tiny]
  filter_upwards [h.safe.pos, h.small, ha] with _ p s t using slide_go p s t

theorem go_radius : srad (go x q) - srad x ≲[thin] ‖q‖ :=
  Budget.Bound.trans (.of_ev_eq (h.slide.mono fun s => by rw [s.aims])) h.aim_near

theorem forward : Safe (go x q) :=
  h.safe.move h.goes.val (by aprice [h.go_radius, h.tiny])
    ((h.slide.and h.safe.wall).mono fun ⟨s,e⟩ => by rw [s.depths]; exact mul_nonneg e s.pos.le)

theorem go_near : ‖go x q - x‖ ≲[thin] ‖q‖ :=
  Budget.Bound.trans (.of_ev_eq (h.safe.pos.mono fun e => by rw [(slide_zero e).goes]))
    (shake (k := ⊤) (f := fun p => go p.2 p.1) (fun _ hr => (h.smaller hr).goes)).val

theorem catches : Lens ⊤ 1 (fun p : Pair => catchment p.2 p.1) (q,x) := by
  have n := h.inputs.snd.thenDo h.safe.axis
  have v := h.inputs.fst.space
  have d := n.dot_unit v
  have r : Lens ⊤ 1 (fun p : Pair => radicand p.2 p.1) (q,x) := by
    simp only [radicand, sq]
    exact (d.mul₁ d).add ((Lens.fixed _).sub (v.dot_unit v))
  have e : Ev (1/2 ≤ radicand x q) := by
    filter_upwards [h.narrow] with _ he
    rw [radicand, ← rad_sq]
    have ne : SmoothBranching.rad (sp q)^2 ≤ (1/2)^2 :=
      pow_le_pow_left₀ (rad_nonneg _) he.le _
    rarith [ne, sq_nonneg (normal x ⬝ᵥ sp q)]
  exact d.add (r.sqrt_unit (by aprice [e]) (h.small.mono fun s => radicand_pos x s))

theorem catches_near : catchment x q - 1 ≲[thin] ‖q‖ := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (h.motion (f := fun p => catchment p.2 p.1) fun _ s => s.catches)
  exact h.safe.pos.mono fun e => by rw [← (slide_zero e).width, widen_zero e]

theorem catches_low : 1 ≲[thin] catchment x q := by
  aprice [h.catches_near, h.tiny]

theorem targets : Lens ⊤ 1 (fun p : Pair => target p.2 p.1) (q,x) := by
  simp only [target, div_eq_mul_inv]
  exact (Lens.fixed _).sub
    ((h.inputs.snd.thenDo h.safe.deep).mul₁ (h.catches.inv_unit h.catches_low))

theorem target_near : target x q - srad x ≲[thin] ‖q‖ := by
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (h.motion (f := fun p => target p.2 p.1) fun _ s => s.targets)
  exact h.safe.pos.mono fun e => by rw [(slide_zero e).targets]

theorem backs : Lens ⊤ 1 (fun p : Pair => back p.2 p.1) (q,x) :=
  (h.inputs.snd.time.sub h.inputs.fst.time).tx
    (h.targets.smul₁ ((h.catches.smul₁ (h.inputs.snd.thenDo h.safe.axis)).sub h.inputs.fst.space))

theorem sat : Ev (Slide (back x q) q x) := by
  have ha : Ev (0 < target x q) := by
    aprice [h.safe.lower, h.safe.pos, h.target_near, h.tiny]
  filter_upwards [h.safe.pos, h.small, ha] with _ p s t using slide_back p s t

theorem back_radius : srad (back x q) - srad x ≲[thin] ‖q‖ :=
  Budget.Bound.trans (.of_ev_eq (h.sat.mono fun s => by rw [s.targets])) h.target_near

theorem backward : Safe (back x q) :=
  h.safe.move h.backs.val (by aprice [h.back_radius, h.tiny])
    ((h.sat.and h.safe.wall).mono fun ⟨s,e⟩ =>
      (mul_nonneg_iff_of_pos_right s.pos).mp (s.depths ▸ e))

theorem back_near : ‖back x q - x‖ ≲[thin] ‖q‖ :=
  Budget.Bound.trans (.of_ev_eq (h.safe.pos.mono fun e => by rw [(slide_zero e).backs]))
    (shake (k := ⊤) (f := fun p => back p.2 p.1) (fun _ hr => (h.smaller hr).backs)).val

end Pairing

end Shutter

theorem Lens.response {g : Hy (Y → Z)}
    (h : Lens k 1 g (f x)) (hn : Ev (δ ≠ 0)) (hd : δ ≲[thin] 1)
    (hf : Lens k δ (fun y => f y - f x) x) :
    Lens k δ (fun y => g (f y) - g (f x)) x :=
  Rapid.eval (g := fun y => g y - g (f x)) (h.motion hd) hn hf

namespace Shutter

structure Screen (b : Hy Box) : Prop where
  safe : Safe b.x
  wall : Ev (0 < depth b.x)
  pos : Ev (0 < b.δ)
  tiny : b.δ ≺[thin] 1

namespace Screen

variable {b : Hy Box} (h : Screen b)
include h

theorem blue : Ev (Blue b.x) := h.safe.pos.and h.wall

theorem ne : Ev (b.δ ≠ 0) := h.pos.mono fun p => p.ne'

theorem depth_ne : Ev (depth b.x ≠ 0) := h.wall.mono fun p => p.ne'

theorem size_inv : 1 ≲[thin] (depth b.x)⁻¹ := by
  aprice [h.wall, h.safe.deep.real]

theorem read {x : Hy X4} (s : Safe x) :
    Lens ⊤ (b.δ⁻¹ * (depth b.x)⁻¹) b.read x := by
  have hf := s.encoding.sub (.const h.safe.encoding.val)
  exact (Lens.constR (.refl _)).smul
    ((hf.time.mono h.size_inv).tx ((Lens.constR (.refl _)).smul₂ hf.space))

theorem center : Ev (b.U 0 = b.x) := by
  filter_upwards [h.safe.pos] with _ hp
  rw [Box.U, smul_zero, (slide_zero hp).goes]

section
variable {u : Hy X4} (hu : ‖u‖ ≲[thin] 1)
include hu

omit h in
theorem param : Lens ⊤ b.δ (fun v => b.δ • v) u :=
  (Lens.constR (.refl _)).smul₂ (.id hu)

theorem pair : Pairing b.x (b.δ • u) :=
  ⟨h.safe, by aprice [h.tiny, (param (b := b) hu).val]⟩

theorem input : Lens ⊤ 1 (fun v => (b.δ • v, b.x)) u :=
  ((param (b := b) hu).mono h.tiny.bound).pair (.const h.safe.size)

theorem opens : Ev (b.Open u) := by
  filter_upwards [h.pos, h.blue, (h.pair hu).slide] with _ a b' c using ⟨a,b',c⟩

theorem atU : Safe (b.U u) := (h.pair hu).forward

theorem width : Lens ⊤ 1 b.W u :=
  (h.input hu).thenDo (h.pair hu).width

theorem width_low : 1 ≲[thin] b.W u := (h.pair hu).width_low

theorem width_near : b.W u - 1 ≲[thin] b.δ :=
  (h.pair hu).width_near.trans (param (b := b) hu).val

theorem chart : Lens ⊤ 1 b.U u :=
  (h.input hu).thenDo (h.pair hu).goes

theorem motion : Lens ⊤ b.δ (fun v => b.U v - b.U u) u :=
  (h.pair hu).goes.response (f := fun v => (b.δ • v, b.x)) h.ne h.tiny.bound
    ((((param (b := b) hu).sub (.const (param (b := b) hu).val)).pair .zero).eq
      (.of_forall fun _ => by ext <;> simp))

theorem moved : ‖b.U u - b.x‖ ≲[thin] b.δ :=
  (h.pair hu).go_near.trans (param (b := b) hu).val

theorem depth_price : depth (b.U u) ≐[thin] depth b.x := by
  have e : Ev (depth (b.U u) = depth b.x * b.W u) :=
    (h.opens hu).mono fun s => s.slide.depths
  aprice [e, h.width_low hu, (h.width hu).real]

theorem omega_price : omegaR (b.U u) ≐[thin] depth b.x :=
  by aprice [(h.atU hu).omega_price, h.depth_price hu]

theorem dep : Lens ⊤ (depth b.x) (fun v => depth (b.U v)) u := by
  refine ((Lens.constR (.refl _)).mul₂ (h.width hu)).congr ?_
  exact (h.opens hu).mono fun s => s.nhds.mono fun _ t => t.slide.depths

theorem omega_jet : Lens ⊤ (depth b.x) (fun v => omegaR (b.U v)) u :=
  ((h.dep hu).mul₂ ((h.chart hu).thenDo (h.atU hu).glaze_jet)).eq
    (.of_forall fun _ => (scale_depth _).symm)

theorem volume : Lens ⊤ (b.δ^4 * depth b.x) b.vol u := by
  have g := h.chart hu |>.thenDo (h.atU hu).radius
  have i := (h.width hu).inv_unit (h.width_low hu)
  have k := g.mul₁ i
  unfold Box.vol
  simp only [sq, div_eq_mul_inv]
  exact (Lens.constR (.refl _)).mul₂ (k.mul₁ k)

theorem volume_price : b.vol u ≐[thin] b.δ^4 * depth b.x := by
  refine ⟨(h.volume hu).real, ?_⟩
  unfold Box.vol
  aprice [h.width_low hu, (h.width hu).real, (h.atU hu).lower]

theorem substitute {v : Hy X4} (hv : ‖v‖ ≲[thin] 1) :
    Lens ⊤ 1 (fun r => b.S r v) u :=
  let g := (Lens.const hv).sub (Lens.id hu)
  g.time.tx (((h.width hu).inv_unit (h.width_low hu)).smul₁ g.space)

omit [Zoom] h hu in
private theorem retake_eq {b : Box} {u : X4} {f : X4 → X}
    (s : b.Open u) (hf : SmoothNear (f ∘ b.U) u) :
    fderiv ℝ f (b.U u) =
      (fderiv ℝ (f ∘ b.U) u).comp (fderiv ℝ b.read (b.U u)) := by
  have hr := b.cd_read s.blue.1
  have hs : b.Open (b.read (b.U u)) := s.left.symm ▸ s
  have he : f =ᶠ[𝓝 (b.U u)] (f ∘ b.U) ∘ b.read := by
    filter_upwards [s.blue.nhds, hr.continuousAt.eventually hs.nhds] with x hx hx'
    exact congrArg f (hx'.right hx).symm
  rw [he.fderiv_eq, fderiv_comp (f := b.read) _ _ (hr.differentiableAt (by simp)), s.left]
  rw [s.left]
  exact hf.differentiableAt

theorem retake {f : Hy (X4 → X)} (hf : Lens ⊤ a (fun v => f (b.U v)) u) :
    Lens ⊤ (a * (b.δ⁻¹ * (depth b.x)⁻¹)) (fun v => fderiv ℝ f (b.U v)) u := by
  refine (hf.derivAll.bilinear (.compL ..) ((h.chart hu).thenDo
    (h.read (h.atU hu)).derivAll)).congr ?_
  filter_upwards [hf.smooth, h.opens hu] with _ g s
  filter_upwards [g.eventually, s.nhds] with v gv sv
  exact retake_eq sv gv

end
end Screen

end Shutter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
