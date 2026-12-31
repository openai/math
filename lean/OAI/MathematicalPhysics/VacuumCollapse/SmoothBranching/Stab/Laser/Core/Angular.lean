module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreHodge
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Polynomial sampling on an angular variable

An auxiliary diagonal density lemma to pass from Hodge tests to
arbitrary angular dependence. In brief: let `F(x,y)` be a C¹ family
compactly supported in `y`. Let `r(x)` be C¹. Then `F(x,r(x))` is
approximated through one derivative, over a compact set of `x`,
by linear combinations of samples
`p(r(x)) • F(x,a)`, for polynomial `p`. Also an even version.

We test all moments in the translation variable of
`F(x,r(x) + t)`. The identity of moments with those expressed in
the variable `y` holds even for the jets, by integration by parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Angular

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

local notation "Y" => V 3
local notation "J" => Fin 3

inductive Poly : (Y → ℝ) → Prop
| const (c : ℝ) : Poly (fun _ => c)
| add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x)
| step (i : J) {f} (hf : Poly f) : Poly (fun x => x i * f x)

namespace Poly

variable {f g : Y → ℝ}

theorem scale (hf : Poly f) (a : ℝ) : Poly (fun x => a * f x) := by
  induction hf with
  | const => exact .const _
  | add _ _ h g => simpa only [mul_add] using h.add g
  | step i _ h => simpa only [mul_left_comm _ a] using h.step i

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  induction hf with
  | const => exact hg.scale _
  | add _ _ h g => simpa only [add_mul] using h.add g
  | step i _ h => simpa only [mul_assoc] using h.step i

theorem coord (i : J) : Poly (fun x => x i) := by
  simpa using (Poly.const 1).step i

theorem reflect (hf : Poly f) (y : Y) : Poly (fun z => f (y-z)) := by
  induction hf with
  | const => exact .const _
  | add _ _ h g => exact h.add g
  | step i _ h =>
    exact (show Poly (fun z => (y-z) i) from by
      simpa [sub_eq_add_neg] using (Poly.const (y i)).add ((coord i).scale (-1))).mul h

theorem cd (hf : Poly f) : ContDiff ℝ 1 f := by
  induction hf <;> fun_prop

def algebra : Subalgebra ℝ C(Y, ℝ) where
  carrier := {f | Poly f}
  mul_mem' := fun h g => Poly.mul h g
  add_mem' := fun h g => Poly.add h g
  algebraMap_mem' := fun c => Poly.const c

theorem separates : algebra.SeparatesPoints := by
  intro x y d
  obtain ⟨i,w⟩ := Function.ne_iff.mp d
  exact ⟨_,⟨⟨_,continuous_apply i⟩,coord i,rfl⟩,w⟩

theorem moments (c : Continuous f) (k : HasCompactSupport f)
    (h : ∀ p, Poly p → ∫ y, p y * f y = 0) (y : Y) :
    f y = 0 := by
  by_contra hy
  let a := ∫ y, f y * f y
  let b := ∫ y, ‖f y‖
  have int {g : Y → ℝ} (t : Continuous g) : Integrable (fun y => g y * f y) :=
    (t.mul c).integrable_of_hasCompactSupport (k.mul_left)
  have u : 0 < a :=
    integral_pos_of_integrable_nonneg_nonzero (c.mul c) (int c)
      (fun _ => mul_self_nonneg _) (mul_ne_zero hy hy)
  have v : 0 ≤ b := integral_nonneg fun _ => norm_nonneg _
  let ε := a / (b+1)
  have pos : 0 < ε := by unfold ε; positivity

  obtain ⟨p,hp,d⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨_,c⟩ k pos
  have t : a ≤ ε * b := by
    calc
      _ = ∫ y, (f y * f y - p y * f y) := by
        rw [integral_sub (int c) (int p.continuous), h _ hp, sub_zero]
      _ ≤ ∫ y, ε * ‖f y‖ := (Real.le_norm_self _).trans <| norm_integral_le_of_norm_le
        ((c.integrable_of_hasCompactSupport k).norm.const_mul _) (.of_forall fun y => by
          rw [← sub_mul,norm_mul,norm_sub_rev]
          by_cases hy : f y = 0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_right (d y (subset_tsupport f hy)).le (norm_nonneg _))
      _ = _ := integral_const_mul ..
  have e : ε * (b+1) = a := div_mul_cancel₀ _ (by positivity)
  linarith

end Poly

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem moments_subspace [CompleteSpace E]
    {f : Y → E} (c : Continuous f) (k : HasCompactSupport f)
    (S : Submodule ℝ E)
    (h : ∀ p, Poly p → ∃ g : Y → E, Integrable g ∧ (∀ y, g y ∈ S) ∧
      (∫ y, p y • f y) = ∫ y, g y) :
    f 0 ∈ S.topologicalClosure := by
  let U := S.topologicalClosure
  have : IsClosed (U : Set E) := S.isClosed_topologicalClosure
  obtain ⟨L,-,d⟩ := exists_dual_vector'' ℝ (U.mkQL (f 0))
  let M := L.comp U.mkQL
  have t : M (f 0) = 0 := by
    apply Poly.moments (M.continuous.comp c) (k.comp_left M.map_zero)
    intro p hp
    obtain ⟨g,i,m,e⟩ := h p hp
    have a : Integrable (fun y => p y • f y) :=
      (hp.cd.continuous.smul c).integrable_of_hasCompactSupport k.smul_left
    have w y : M (g y) = 0 := by
      have : U.mkQL (g y) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
        (S.le_topologicalClosure (m y))
      exact (congrArg L this).trans L.map_zero
    simp only [Function.comp_apply,← smul_eq_mul,← map_smul]
    rw [M.integral_comp_comm a,e,← M.integral_comp_comm i]
    simp [w]
  have n : ‖U.mkQL (f 0)‖ = 0 := d.symm.trans t
  exact (Submodule.Quotient.mk_eq_zero U).mp (norm_eq_zero.mp n)

variable {K : Set X}

/-- Testing jets in bounded directions. -/
abbrev Probe (K : Set X) :=
  K × (Icc (0:ℝ) 1) × (Metric.closedBall (0:X) 1)

def jet (f : X → E) (w : Probe K) :=
  (w.2.1 : ℝ) • f w.1 + fderiv ℝ f w.1 w.2.2

structure Good (K : Set X) (f : X × Y → E) : Prop where
  cd : ∀ x ∈ K, ∀ y, ContDiffAt ℝ 1 f (x,y)
  supp : ∃ B, IsCompact B ∧ ∀ x ∈ K, ∀ y ∉ B, f =ᶠ[𝓝 (x,y)] 0

def row (f : X × Y → E) (y : Y) (x : X) := f (x,y)

namespace Good

variable {f : X × Y → E} (h : Good K f)
include h

theorem at_row {x} (hx : x ∈ K) (y) : ContDiffAt ℝ 1 (row f y) x :=
  (h.cd x hx y).comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem row_jet (y : Y) (w : Probe K) :
    jet (row f y) w =
      (w.2.1 : ℝ) • f (w.1,y) + fderiv ℝ f (w.1,y) (w.2.2,0) := by
  have d := (h.cd _ w.1.property y).differentiableAt (by decide)
  unfold jet row
  have q := (d.hasFDerivAt.comp (f := fun x => (x,y)) _
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const y _))).fderiv
  simp only [Function.comp_def] at q
  rw [q]
  rfl

theorem continuous : Continuous (fun v : Y × Probe K => jet (row f v.1) v.2) := by
  simp_rw [h.row_jet]
  apply continuous_iff_continuousAt.mpr
  intro w
  have d := h.cd _ w.2.1.property w.1
  let a (v : Y × Probe K) : X × Y := (v.2.1,v.1)
  have t : ContinuousAt a w := by unfold a; fun_prop
  exact (ContinuousAt.smul (by fun_prop) (d.continuousAt.comp (f := a) t)).add
    (((d.continuousAt_fderiv (by decide)).comp (f := a) t).clm_apply (by fun_prop))

def map (y : Y) : C(Probe K,E) :=
  ⟨jet (row f y), h.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem cont : Continuous h.map := ContinuousMap.continuous_of_continuous_uncurry _ h.continuous

theorem compact : HasCompactSupport h.map := by
  obtain ⟨B,b,g⟩ := h.supp
  apply HasCompactSupport.of_support_subset_isCompact b
  intro y d
  by_contra hy
  apply d
  ext w
  have e := g _ w.1.property _ hy
  change jet _ w = 0
  rw [h.row_jet,e.self_of_nhds,e.fderiv_eq]
  simp

variable {r : X → Y} (hr : ∀ x ∈ K, ContDiffAt ℝ 1 r x)
include hr

omit h hr in
def slide (r : X → Y) (f : X × Y → E) (a : X × Y) := f (a.1,a.2 + r a.1)

theorem slide_good (k : IsCompact K) : Good K (slide r f) := by
  obtain ⟨B,b,g⟩ := h.supp
  let L := r '' K
  have l : IsCompact L :=
    k.image_of_continuousOn fun x hx => (hr x hx).continuousAt.continuousWithinAt
  have q x hx (y : Y) :
      ContDiffAt ℝ 1 (fun a : X × Y => (a.1,a.2 + r a.1)) (x,y) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add ((hr x hx).comp _ contDiffAt_fst))
  refine ⟨fun x hx y => (h.cd x hx _).comp (f := fun a : X × Y => (a.1,a.2 + r a.1)) (x,y) (q x hx y),
    _,(b.prod l).image (continuous_fst.sub continuous_snd),?_⟩
  intro x hx y hy
  have d : y + r x ∉ B := fun e => hy ⟨(_, _),⟨e,x,hx,rfl⟩,add_sub_cancel_right ..⟩
  exact (q x hx y).continuousAt.eventually (g x hx _ d)

theorem slide_jet (y : Y) (w : Probe K) :
    jet (row (slide r f) y) w =
      jet (row f (y+r w.1)) w +
        fderiv ℝ (fun a => f (w.1,a)) (y+r w.1)
          (fderiv ℝ r w.1 w.2.2) := by
  have dr := ((hr _ w.1.property).differentiableAt (by decide)).hasFDerivAt
  have df := ((h.cd _ w.1.property (y+r w.1)).differentiableAt (by decide)).hasFDerivAt
  have a := (df.comp (f := fun x => (x,y+r x)) _ ((hasFDerivAt_id _).prodMk
    (dr.const_add y))).fderiv
  have b := (df.comp (f := fun t => ((w.1:X),t)) _
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv
  simp only [Function.comp_def] at a b
  rw [h.row_jet]
  unfold jet row slide
  rw [a,b]
  simp [add_assoc,← map_add]

variable [CompactSpace (Probe K)]

omit hr in
theorem int : Integrable h.map :=
  h.cont.integrable_of_hasCompactSupport h.compact

variable [CompleteSpace E]

theorem integral_slide (k : IsCompact K) :
    (∫ y, (h.slide_good hr k).map y) = ∫ y, h.map y := by
  ext w
  rw [ContinuousMap.integral_apply (h.slide_good hr k).int, ContinuousMap.integral_apply h.int]
  let g (a : Y) := f (w.1,a)
  let v := fderiv ℝ r w.1 w.2.2
  have cg : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.mpr fun a =>
    (h.cd _ w.1.property a).comp a (contDiffAt_const.prodMk contDiffAt_id)
  have s : HasCompactSupport g :=
    let ⟨_,b,e⟩ := h.supp
    HasCompactSupport.of_support_subset_isCompact b fun y hy => by_contradiction fun h =>
      hy (e _ w.1.property y h).self_of_nhds
  have d : Integrable (fun y => fderiv ℝ g y v) :=
    ((cg.continuous_fderiv (by decide)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (s.fderiv_apply ℝ v)
  have z : ∫ y, fderiv ℝ g y v = 0 := by
    simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := fun _ => (1:ℝ)) (g := g) (μ := volume) (v := v)
      (by simp) (by simpa) (by simpa using cg.continuous.integrable_of_hasCompactSupport s)
      (fun _ _ => differentiableAt_const _) (fun _ _ => cg.differentiable (by decide) _)

  have i : Integrable (fun y => h.map y w) := (ContinuousMap.evalCLM ℝ w).integrable_comp h.int
  calc
    _ = ∫ y, (fun a => h.map a w + fderiv ℝ g a v) (y + r w.1) :=
      integral_congr_ae (.of_forall fun y => h.slide_jet hr y w)
    _ = _ := by
      rw [integral_add_right_eq_self (fun a => h.map a w + fderiv ℝ g a v), integral_add i d, z, add_zero]

omit h hr [CompactSpace (Probe K)] [CompleteSpace E] in
theorem scale (a : ℝ) (u : X → E) (w : Probe K) : jet (a • u) w = a • jet u w := by
  unfold jet
  rw [fderiv_const_smul_field]
  simp [smul_add,smul_comm a]

variable {p : Y → ℝ} (hp : Poly p)
include hp

omit [CompactSpace (Probe K)] [CompleteSpace E] in
theorem weight : Good K (fun a => p (a.2 - r a.1) • f a) := by
  obtain ⟨B,b,g⟩ := h.supp
  refine ⟨fun x hx y => (hp.cd.contDiffAt.comp _
    (contDiffAt_snd.sub ((hr _ hx).comp _ contDiffAt_fst))).smul (h.cd x hx y),
    B,b,fun x hx y hy => ?_⟩
  filter_upwards [g x hx y hy] with t e
  simp [e]

theorem moment (k : IsCompact K) :
    (∫ y, p y • (h.slide_good hr k).map y) = ∫ y, (h.weight hr hp).map y := by
  rw [← (h.weight hr hp).integral_slide hr k]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  ext w
  change p y • jet (E := E) _ w = jet (E := E) _ w
  rw [← scale]
  congr 1
  ext x
  simp [row,slide]

end Good

open Hodge

/-- Angular monomial of even degree. -/
def mono (w : Word) (y : Y) :=
  (w.map (fun t => y t.1 * y t.2)).prod

theorem mono_zero (y : Y) : mono 0 y = 1 := by simp [mono]

theorem mono_cons (t : Tag) (w : Word) (y : Y) :
    mono (t ::ₘ w) y = (y t.1 * y t.2) * mono w y := by simp [mono]

theorem mono_neg (w : Word) (y : Y) : mono w (-y) = mono w y := by simp [mono]

theorem mono_poly (w : Word) : Poly (mono w) := by
  induction w using Multiset.induction_on with
  | empty => rw [show mono 0 = _ from funext mono_zero]; exact .const _
  | cons t w h =>
      rw [show mono (t ::ₘ w) = _ from funext (mono_cons t w)]
      exact ((Poly.coord _).mul (Poly.coord _)).mul h

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem even_mem (S : Submodule ℝ (X → E)) {r : X → Y} {f : X → E}
    (m : ∀ w, (fun x => mono w (r x) • f x) ∈ S) {p} (hp : Poly p) :
    (fun x => (p (r x) + p (-r x)) • f x) ∈ S := by
  suffices ∀ w : Word, (fun x => ((p (r x) + p (-r x)) * mono w (r x)) • f x) ∈ S ∧
      ∀ j, (fun x => (r x j * (p (r x) - p (-r x)) * mono w (r x)) • f x) ∈ S by
    simpa only [mono_zero,mul_one] using (this 0).1
  have ext {g h : X → E} (m : g ∈ S) (e : ∀ x, h x = g x) : h ∈ S := (funext e).symm ▸ m
  have sm (x : X) {a b : ℝ} (e : a = b) : a • f x = b • f x := by rw [e]
  induction hp with
  | const c =>
    intro w
    constructor
    · exact ext (S.smul_mem (c+c) (m w)) fun x => mul_smul _ _ _
    · intro
      simp only [sub_self,mul_zero,zero_mul,zero_smul]
      exact S.zero_mem
  | add _ _ h g =>
    intro w
    constructor
    · exact ext (S.add_mem (h w).1 (g w).1) fun x => by
        rw [Pi.add_apply, ← add_smul]; exact sm x (by ring)
    · intro j
      exact ext (S.add_mem ((h w).2 j) ((g w).2 j)) fun x => by
        rw [Pi.add_apply, ← add_smul]; exact sm x (by ring)
  | step i _ h =>
    intro w
    exact ⟨ext ((h w).2 i) (fun x => sm x (by simp only [Pi.neg_apply]; ring)),
      fun j => ext (h ((i,j) ::ₘ w)).1 fun x => sm x (by simp only [Pi.neg_apply,mono_cons]; ring)⟩

def On (K : Set X) (u : X → E) := ∀ x ∈ K, ContDiffAt ℝ 1 u x

theorem add_jet {u v : X → E} (hu : On K u) (hv : On K v) (w : Probe K) :
    jet (u+v) w = jet u w + jet v w := by
  have d := fderiv_add ((hu _ w.1.property).differentiableAt (by decide))
    ((hv _ w.1.property).differentiableAt (by decide))
  unfold jet
  rw [Pi.add_apply,d,smul_add,add_apply]
  abel

def cloud (K : Set X) (S : Submodule ℝ (X → E)) : Submodule ℝ C(Probe K,E) where
  carrier := {v | ∃ u ∈ S, On K u ∧ ∀ w, v w = jet u w}
  zero_mem' := ⟨0,S.zero_mem,fun _ _ => contDiffAt_const,by simp [jet]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,p,a⟩ ⟨g,hg,q,b⟩
    refine ⟨f+g,S.add_mem hf hg,fun x hx => (p x hx).add (q x hx),fun w => ?_⟩
    rw [ContinuousMap.add_apply,a,b,add_jet p q]
  smul_mem' := by
    rintro r _ ⟨f,hf,p,a⟩
    refine ⟨r • f,S.smul_mem _ hf,fun x hx => contDiffAt_const.smul (p x hx),fun w => ?_⟩
    rw [ContinuousMap.smul_apply,a,Good.scale]

namespace Good

variable {f : X × Y → E} (h : Good K f)
  {r : X → Y} (hr : ∀ x ∈ K, ContDiffAt ℝ 1 r x)
  (S : Submodule ℝ (X → E))
  (m : ∀ w y, (fun x => mono w (r x) • f (x,y)) ∈ S)

theorem neg_dir : (∀ x ∈ K, ContDiffAt ℝ 1 r x) → ∀ x ∈ K, ContDiffAt ℝ 1 (-r) x :=
  fun g x hx => (g x hx).neg

include h hr m

theorem two_maps {p} (hp : Poly p) (y : Y) :
    (h.weight hr hp).map y + (h.weight (neg_dir hr) hp).map y ∈ cloud K S := by
  let g := h.weight hr hp
  let g' := h.weight (neg_dir hr) hp
  have a := @g.at_row
  have b := @g'.at_row
  refine ⟨_ + _,?_,fun x hx => (a hx y).add (b hx y),fun w =>
    (add_jet (fun _ hx => a hx y) (fun _ hx => b hx y) w).symm⟩
  convert even_mem S (fun w => m w y) (hp.reflect y) using 1
  ext
  simp [row,add_smul]

variable [CompleteSpace E]

theorem closure_even [CompactSpace (Probe K)] (k : IsCompact K) :
    (h.slide_good hr k).map 0 + (h.slide_good (neg_dir hr) k).map 0
      ∈ (cloud K S).topologicalClosure := by
  let a := h.slide_good hr k
  let b := h.slide_good (neg_dir hr) k
  apply moments_subspace (a.cont.add b.cont) (a.compact.add b.compact)
  intro p hp
  refine ⟨_, (h.weight hr hp).int.add (h.weight (neg_dir hr) hp).int,
    h.two_maps hr S m hp,?_⟩
  simp only [Pi.add_apply,smul_add]
  rw [integral_add, h.moment hr hp k, h.moment (neg_dir hr) hp k]
  · exact (integral_add (h.weight hr hp).int (h.weight (neg_dir hr) hp).int).symm
  · exact (hp.cd.continuous.smul a.cont).integrable_of_hasCompactSupport a.compact.smul_left
  · exact (hp.cd.continuous.smul b.cont).integrable_of_hasCompactSupport b.compact.smul_left

omit h hr m [CompleteSpace E] in
def diagonal (f : X × Y → E) (r : X → Y) (x : X) :=
  f (x,r x) + f (x,-r x)

theorem approx_even [ProperSpace X] (k : IsCompact K) {ε : ℝ} (pos : 0 < ε) :
    ∃ g ∈ S, On K g ∧ ∀ x ∈ K,
      ‖diagonal f r x - g x‖ ≤ ε ∧
      ‖fderiv ℝ (diagonal f r) x - fderiv ℝ g x‖ ≤ ε := by
  have := isCompact_iff_compactSpace.mp k
  obtain ⟨G,⟨g,hg,d,q⟩,lt⟩ := Metric.mem_closure_iff.mp (h.closure_even hr S m k) ε pos
  refine ⟨g,hg,d,?_⟩
  have a := h.slide_good hr k
  have b := h.slide_good (neg_dir hr) k
  have e : diagonal f r = row (slide r f) 0 + row (slide (-r) f) 0 := by
    ext
    simp [diagonal,row,slide]
  have bd (w : Probe K) : ‖jet (diagonal f r) w - jet g w‖ ≤ ε := by
    have u : dist ((a.map 0 + b.map 0) w) (G w) ≤ ε :=
      (ContinuousMap.dist_apply_le_dist w).trans lt.le
    rw [q,dist_eq_norm] at u
    rw [e,add_jet (fun _ hx => a.at_row hx _) (fun _ hx => b.at_row hx _)]
    exact u
  intro x hx
  constructor
  · simpa [jet] using bd (⟨x,hx⟩,⟨1,by simp⟩,⟨0,by simp⟩)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm pos.le
    intro y hy
    simpa [jet] using bd (⟨x,hx⟩,⟨0,by simp⟩,⟨y,by simp [hy]⟩)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Angular
