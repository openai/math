module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Dots for symbolic differentiation in the rank argument

Dots are derivations on finite-dimensional observations of an infinite-dimensional
parameter. They can be witnessed on any finitely many observations by **one**
two-parameter jet (rectangle): both single derivatives of all observations vanish,
and the dot is their mixed derivative. Actually we give a filter of rectangles with
these properties. This makes chain rules easy, including prolongations.

We use dots in place of mixed derivatives in the Md3 beat tests, to keep all symbolic
calculations in the rank argument first-order.

This file:
* Rectangle calculus.
* `Dot`, chain rule.
* `Dot.exists_dot`: construction from annihilator condition, including the linear algebra
  ensuring we need only one rectangle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff FastInstances

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E}

/-- Rectangle: the two partial derivatives and the mixed derivative at a point. -/
@[ext] structure Rect (E : Type) where
  u : E
  v : E
  w : E

namespace Rect

def surface (r : Rect E) (x : E) (s t : ℝ) : E :=
  x + s • r.u + t • (r.v + s • r.w)

def prod (r : Rect E) (r' : Rect F) : Rect (E × F) :=
  ⟨(r.u, r'.u), (r.v, r'.v), (r.w, r'.w)⟩

def pure (y : E) : Rect E := ⟨0, 0, y⟩

/-- Pushforward by a twice differentiable map. -/
def map (r : Rect E) (f : E → F) (x : E) : Rect F :=
  ⟨fderiv ℝ f x r.u, fderiv ℝ f x r.v,
   fderiv ℝ (fderiv ℝ f) x r.u r.v + fderiv ℝ f x r.w⟩

/-- Relation to a parameterized surface; take outer derivative in first parameter. -/
structure Has (φ : ℝ → ℝ → E) (x : E) (r : Rect E) : Prop where
  eq : φ 0 0 = x
  fst : HasDerivAt (fun s => φ s 0) r.u 0
  snd : HasDerivAt (φ 0) r.v 0
  eventually : ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ (φ s) 0
  mixed : HasDerivAt (fun s => deriv (φ s) 0) r.w 0

variable {φ : ℝ → ℝ → E} {r : Rect E}

theorem Has.unique {r' : Rect E} (h : Has φ x r) (h' : Has φ x r') : r = r' :=
  Rect.ext (h.fst.unique h'.fst) (h.snd.unique h'.snd) (h.mixed.unique h'.mixed)

private theorem has_of {w : ℝ → E} (he : φ 0 0 = x)
    (hu : HasDerivAt (fun s => φ s 0) r.u 0) (hv : w 0 = r.v)
    (hd : ∀ᶠ s in 𝓝 0, HasDerivAt (φ s) (w s) 0)
    (hw : HasDerivAt w r.w 0) :
    Has φ x r :=
  ⟨he, hu, hv ▸ hd.self_of_nhds, hd.mono fun _ => HasDerivAt.differentiableAt,
    hw.congr_of_eventuallyEq (hd.mono fun _ => HasDerivAt.deriv)⟩

private theorem line (x y : E) (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • y) y s :=
  ((ContinuousLinearMap.toSpanSingleton ℝ y).hasFDerivAt.const_add x)

theorem has_surface (r : Rect E) (x : E) : Has (r.surface x) x r := by
  refine has_of (w := fun s => r.v + s • r.w) (by simp [surface]) ?_ (by simp)
    (Eventually.of_forall fun _ => line ..) (line ..)
  simp only [surface, zero_smul, add_zero]
  exact line ..

theorem contDiff_surface (r : Rect E) (x : E) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : ℝ × ℝ => r.surface x p.1 p.2) := by
  unfold surface
  fun_prop

theorem Has.prod {ψ : ℝ → ℝ → F} {y : F} {r' : Rect F}
    (h : Has φ x r) (h' : Has ψ y r') :
    Has (fun s t => (φ s t, ψ s t)) (x, y) (r.prod r') := by
  refine has_of (Prod.ext h.eq h'.eq) (h.fst.prodMk h'.fst)
    (Prod.ext h.snd.deriv h'.snd.deriv) ?_ (h.mixed.prodMk h'.mixed)
  filter_upwards [h.eventually, h'.eventually] with s hs hs'
  exact hs.hasDerivAt.prodMk hs'.hasDerivAt

variable {f : E → F}

theorem Has.map (h : Has φ x r) (hf : ContDiffAt ℝ 2 f x) :
    Has (fun s t => f (φ s t)) (f x) (r.map f x) := by
  refine has_of (w := fun s => fderiv ℝ f (φ s 0) (deriv (φ s) 0))
    (congrArg _ h.eq)
    ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 h.fst h.eq.symm) ?_ ?_ ?_
  · rw [h.eq, h.snd.deriv]; rfl
  · have ht := h.fst.continuousAt.tendsto
    rw [h.eq] at ht
    filter_upwards [h.eventually, ht.eventually (hf.eventually (by decide))] with s hs hd
    exact (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hs.hasDerivAt
  · have hf' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hd := hf'.hasFDerivAt.comp_hasDerivAt_of_eq 0 h.fst h.eq.symm
    have hw := hd.clm_apply h.mixed
    rw [Function.comp_apply, h.eq, h.snd.deriv] at hw
    exact hw

theorem map_comp {g : F → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    r.map (fun y => g (f y)) x = (r.map f x).map g (f x) :=
  ((r.has_surface x).map (hg.comp x hf)).unique (((r.has_surface x).map hf).map hg)

theorem map_id : r.map (fun x => x) x = r :=
  ((r.has_surface x).map contDiffAt_id).unique (r.has_surface x)

theorem map_prod {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    r.map (fun y => (f y, g y)) x = (r.map f x).prod (r.map g x) :=
  ((r.has_surface x).map (hf.prodMk hg)).unique
    (((r.has_surface x).map hf).prod ((r.has_surface x).map hg))

theorem map_const (y : F) : r.map (fun _ => y) x = pure 0 := by
  simp [map, pure]

theorem map_affine (L : E →L[ℝ] F) (b : F) :
    r.map (fun y => b + L y) x = ⟨L r.u, L r.v, L r.w⟩ := by
  have : fderiv ℝ (fun y => b + L y) = fun _ => L :=
    funext fun _ => (L.hasFDerivAt.const_add b).fderiv
  rw [map, this, fderiv_fun_const]
  simp

theorem map_clm (L : E →L[ℝ] F) :
    r.map L x = ⟨L r.u, L r.v, L r.w⟩ := by
  simpa only [zero_add] using (map_affine (r := r) (x := x) L 0)

theorem map_pure (y : E) : (pure y).map f x = pure (fderiv ℝ f x y) := by
  simp [map, pure]

theorem map_congr {g : E → F} (h : f =ᶠ[𝓝 x] g) :
    r.map f x = r.map g x := by
  rw [map, map, h.fderiv_eq, h.fderiv.fderiv_eq]

/-- A rectangle supported on a subspace. -/
def In (r : Rect E) (S : Submodule ℝ E) : Prop := r.u ∈ S ∧ r.v ∈ S ∧ r.w ∈ S

theorem map_congr_line {S : Submodule ℝ E} {g : E → F} (hr : r.In S)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h : ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = g (x + t • v)) :
    r.map f x = r.map g x := by
  have diag (v) (hv : v ∈ S) :
      fderiv ℝ f x v = fderiv ℝ g x v ∧
      fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fderiv ℝ g) x v v := by
    let L := ContinuousLinearMap.toSpanSingleton ℝ v
    have hd : ContDiffAt ℝ 2 (fun t => x + L t) 0 :=
      contDiffAt_const.add L.contDiff.contDiffAt
    have h' : (fun t => f (x + L t)) =ᶠ[𝓝 0] (fun t => g (x + L t)) := h v hv
    have he := map_congr (r := ⟨1, 1, 0⟩) h'
    rw [map_comp hd (by simpa using hf), map_comp hd (by simpa using hg),
      map_affine, map_zero, add_zero] at he
    simp only [map, show L 1 = v from one_smul ℝ _, map_zero, add_zero, Rect.mk.injEq] at he
    exact he.2
  have h₁ := diag _ hr.1
  have h₂ := diag _ hr.2.1
  rw [map, map, h₁.1, h₂.1, (diag _ hr.2.2).1]
  congr 2
  have hz := (diag _ (S.add_mem hr.1 hr.2.1)).2
  simp only [map_add, add_apply, h₁.2, h₂.2,
    hf.isSymmSndFDerivAt (by simp) r.v r.u,
    hg.isSymmSndFDerivAt (by simp) r.v r.u] at hz
  have aux (a b c d : F) (he : a + c + (c + b) = a + d + (d + b)) : c = d := by
    rw [add_assoc, add_assoc a, add_right_inj, ← add_assoc, ← add_assoc d, add_left_inj] at he
    exact smul_right_injective F (show (2 : ℝ) ≠ 0 by norm_num)
      (show (2 : ℝ) • c = (2 : ℝ) • d by rw [two_smul, two_smul]; exact he)
  exact aux _ _ _ _ hz

end Rect

/-- Derivation with rectangular realizations. -/
structure Dot (x : E) where
  filter : Filter (Rect E)
  neBot : filter.NeBot
  stable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) :
    ∃ d, ∀ᶠ r in filter, r.map f x = Rect.pure d

attribute [instance] Dot.neBot

namespace Dot

variable (D : Dot x)

def In (S : Submodule ℝ E) : Prop := ∀ᶠ r in D.filter, r.In S

section
variable [FiniteDimensional ℝ F] {f g : E → F}

/-- Apply the derivation to an observable. -/
def on (f : E → F) : F := (D.stable f).choose

theorem realize (f : E → F) :
    ∀ᶠ r in D.filter, r.map f x = Rect.pure (D.on f) :=
  (D.stable f).choose_spec

theorem on_eq {d} (h : ∀ᶠ r in D.filter, (r.map f x).w = d) : D.on f = d := by
  obtain ⟨r, he, hf⟩ := (h.and (D.realize f)).exists
  rw [hf] at he
  exact he

theorem congr (h : f =ᶠ[𝓝 x] g) : D.on f = D.on g := by
  apply D.on_eq
  filter_upwards [D.realize g] with _ he
  rw [Rect.map_congr h, he]
  rfl

theorem congr_line {S : Submodule ℝ E} (hS : D.In S)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h : ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = g (x + t • v)) :
    D.on f = D.on g := by
  apply D.on_eq
  filter_upwards [hS, D.realize g] with _ hr he
  rw [Rect.map_congr_line hr hf hg h, he]
  rfl

theorem const (y : F) : D.on (fun _ => y) = 0 :=
  D.on_eq (Eventually.of_forall fun _ => by rw [Rect.map_const]; rfl)

variable [FiniteDimensional ℝ G]

theorem prodMk {g : E → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    D.on (fun y => (f y, g y)) = (D.on f, D.on g) := by
  apply D.on_eq
  filter_upwards [D.realize f, D.realize g] with _ he he'
  rw [Rect.map_prod hf hg, he, he']
  rfl

theorem post {g : F → G} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    D.on (fun y => g (f y)) = fderiv ℝ g (f x) (D.on f) := by
  apply D.on_eq
  filter_upwards [D.realize f] with _ he
  rw [Rect.map_comp hf hg, he, Rect.map_pure]
  rfl

theorem clm (L : F →L[ℝ] G) (hf : ContDiffAt ℝ 2 f x) :
    D.on (fun y => L (f y)) = L (D.on f) := by
  rw [D.post hf L.contDiff.contDiffAt, L.hasFDerivAt.fderiv]

theorem chain {g : E → F → G}
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 (fun p : E × F => g p.1 p.2) (x, f x)) :
    D.on (fun y => g y (f y)) =
      D.on (fun y => g y (f x)) + fderiv ℝ (g x) (f x) (D.on f) := by
  apply D.on_eq
  filter_upwards [D.realize f, D.realize (fun y => g y (f x))] with r he he'
  let g' (p : E × F) := g p.1 p.2
  change (r.map (fun y => g' (y, f y)) x).w = _
  have h : D.on (fun y => g y (f x)) = (r.map (fun y => g' (y, f x)) x).w :=
    (congrArg Rect.w he').symm
  have hd : fderiv ℝ (g x) (f x) =
      (fderiv ℝ g' (x, f x)).comp (ContinuousLinearMap.inr ℝ E F) :=
    ((hg.differentiableAt (by decide)).hasFDerivAt.comp (f x)
      ((hasFDerivAt_const x _).prodMk (hasFDerivAt_id _))).fderiv
  change ContDiffAt ℝ 2 g' (x, f x) at hg
  have hi : ContDiffAt ℝ 2 (fun y => y) x := contDiffAt_id
  rw [h, hd, Rect.map_comp (hi.prodMk hf) hg,
    Rect.map_comp (hi.prodMk contDiffAt_const) hg,
    Rect.map_prod hi hf, Rect.map_prod hi contDiffAt_const,
    he, Rect.map_const]
  simp only [Rect.map, Rect.pure, Rect.prod, ContinuousLinearMap.comp_apply]
  rw [add_assoc, ← map_add]
  simp

end

def dir (x v : E) : Dot x where
  filter := pure (Rect.pure v)
  neBot := inferInstance
  stable _ := ⟨_, eventually_pure.mpr (Rect.map_pure _)⟩

theorem dir_in {S : Submodule ℝ E} {v : E} (hv : v ∈ S) :
    (dir x v).In S :=
  eventually_pure.mpr ⟨S.zero_mem, S.zero_mem, hv⟩

theorem dir_on [FiniteDimensional ℝ F] (f : E → F) (v : E) :
    (dir x v).on f = fderiv ℝ f x v :=
  on_eq _ (eventually_pure.mpr (by rw [Rect.map_pure]; rfl))

/-! ## Construction by double duality

We prescribe values on some rectangles and extend to evaluate all observables.
Algebraically the obstruction is vanishing mixed response whenever the rectangle
is in the support and its first leg is in a fixed finite-codimensional subspace.
We have to show this purely linear notion suffices even for the nonlinear problem
of realizing responses on actual rectangles. -/

/-- Obstruction space: vanishes on rectangles in `S` when the first leg is
in a subspace of finite codimension. -/
def Hidden (S : Submodule ℝ E) (q : Rect E → ℝ) : Prop :=
  ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℝ Z) (_ : FiniteDimensional ℝ Z)
    (C : E →ₗ[ℝ] Z),
    ∀ r : Rect E, r.In S → C r.u = 0 → q r = 0

theorem Hidden.finite {S : Submodule ℝ E} {q} (h : Hidden S q) :
    ∃ (n : ℕ) (C : E →ₗ[ℝ] (Fin n → ℝ)),
      ∀ r : Rect E, r.In S → C r.u = 0 → q r = 0 := by
  obtain ⟨Z, _, _, _, L, hL⟩ := h
  let e := (Module.finBasis ℝ Z).equivFun
  exact ⟨_, e.toLinearMap.comp L,
    fun r hr he => hL _ hr (e.injective (he.trans (map_zero e).symm))⟩

open Module

variable {S : Submodule ℝ E} {Z : Type} [AddCommGroup Z] [Module ℝ Z]

private def hiddenSpace (S : Submodule ℝ E) : Submodule ℝ (Rect E → ℝ) where
  carrier := {q | Hidden S q}
  zero_mem' := ⟨ℝ, inferInstance, inferInstance, inferInstance, 0, fun _ _ _ => rfl⟩
  smul_mem' c _ := by
    rintro ⟨Z, _, _, _, C, h⟩
    exact ⟨Z, inferInstance, inferInstance, inferInstance, C,
      fun r hr he => by rw [Pi.smul_apply, h r hr he, smul_zero]⟩
  add_mem' := by
    rintro p q ⟨Y, _, _, _, A, ha⟩ ⟨Z, _, _, _, B, hb⟩
    refine ⟨Y × Z, inferInstance, inferInstance, inferInstance, A.prod B, fun r hr he => ?_⟩
    rw [Pi.add_apply, ha r hr (congrArg Prod.fst he), hb r hr (congrArg Prod.snd he), add_zero]

private def pull (f : Rect E → Z) : Dual ℝ Z →ₗ[ℝ] (Rect E → ℝ) where
  toFun l r := l (f r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extension [FiniteDimensional ℝ Z] (f : Rect E → Z) (y : Z)
    (h : ∀ l : Dual ℝ Z, Hidden S (fun r => l (f r)) → l y = 0) :
    ∃ L : Dual ℝ (Rect E → ℝ), (∀ q, Hidden S q → L q = 0) ∧
      ∀ l : Dual ℝ Z, L (fun r => l (f r)) = l y := by
  let Q := (hiddenSpace S).mkQ
  let P := Q.comp (pull f)
  have hm : evalEquiv ℝ Z y ∈ P.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro l hl
    have hh : pull f l ∈ hiddenSpace S := (Submodule.Quotient.mk_eq_zero _).mp hl
    exact h l hh
  obtain ⟨L, hL⟩ := hm
  refine ⟨L.comp Q, fun q hq => ?_, fun l => LinearMap.congr_fun hL l⟩
  have : Q q = 0 := (Submodule.Quotient.mk_eq_zero (hiddenSpace S)).mpr hq
  rw [LinearMap.comp_apply, this, map_zero]

variable (A : E →ₗ[ℝ] Z) (B : E →ₗ[ℝ] E →ₗ[ℝ] Z)

private def response (r : Rect E) := B r.u r.v + A r.w

/-- Rectangular realization: at a first leg maximizing linear rank in the
remaining legs, mixed responses modulo the attainable subspace are hidden. -/
private theorem rectangle [FiniteDimensional ℝ Z] (y : Z)
    (h : ∀ l : Dual ℝ Z, Hidden S (fun r => l (response A B r)) → l y = 0) :
    ∃ r : Rect E, r.In S ∧ A r.u = 0 ∧ A r.v = 0 ∧ response A B r = y := by
  let fst := S.subtype.comp (LinearMap.fst ℝ S S)
  let snd := S.subtype.comp (LinearMap.snd ℝ S S)
  let P (u : E) : S × S →ₗ[ℝ] Z × Z :=
    (A.comp fst).prod ((B u).comp fst + A.comp snd)
  have add (u v : E) (p : S × S) :
      P (u + v) p = P u p + (0, B v (fst p)) :=
    Prod.ext (add_zero _).symm (by
      change B (u + v) _ + _ = B u _ + _ + _
      rw [map_add]
      exact add_right_comm ..)
  let ranges := {M | ∃ u ∈ S, A u = 0 ∧ (P u).range = M}
  have hne : ranges.Nonempty := ⟨_, 0, S.zero_mem, map_zero _, rfl⟩
  obtain ⟨_, ⟨u, hu, hau, rfl⟩, hm⟩ := (IsNoetherian.wf inferInstance).has_min _ hne
  let M := (P u).range
  obtain ⟨i, hi⟩ := (P u).rangeRestrict.exists_rightInverse_of_surjective
    (P u).range_rangeRestrict
  let C : E →ₗ[ℝ] M →ₗ[ℝ] Z := (LinearMap.lcomp ℝ Z (fst.comp i)).comp B
  suffices (0, y) ∈ M by
    obtain ⟨⟨v, w⟩, he⟩ := this
    exact ⟨⟨u, v, w⟩, ⟨hu, v.property, w.property⟩, hau, congrArg Prod.fst he, congrArg Prod.snd he⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := M),
    Submodule.mem_dualCoannihilator]
  intro l hl
  apply h (l.comp (LinearMap.inr ℝ Z Z))
  refine ⟨_, inferInstance, inferInstance, inferInstance, A.prod C, ?_⟩
  rintro ⟨v, a, b⟩ ⟨hv, ha, hb⟩ he
  have hav : A v = 0 := congrArg Prod.fst he
  have hcv : C v = 0 := congrArg Prod.snd he
  have hle : M ≤ (P (u + v)).range := by
    intro z hz
    let t : M := ⟨z, hz⟩
    have hz₀ : P u (i t) = z := congrArg Subtype.val (LinearMap.congr_fun hi t)
    have hv₀ : B v (fst (i t)) = 0 := LinearMap.congr_fun hcv t
    refine ⟨i t, ?_⟩
    rw [add, hz₀, hv₀]
    exact add_zero _
  have hs : (P (u + v)).range ≤ M := by
    by_contra hn
    exact hm _ ⟨_, S.add_mem hu hv, by rw [map_add, hau, hav, add_zero], rfl⟩
      (lt_of_le_not_ge hle hn)
  apply (Submodule.mem_dualAnnihilator _).mp hl (0, B v a + A b)
  let p : S × S := (⟨a, ha⟩, 0)
  have hd : (0, B v a) ∈ M := by
    have hf : P (u + v) p - P u p ∈ M :=
      M.sub_mem (hs ⟨_, rfl⟩) ⟨_, rfl⟩
    rw [add, add_sub_cancel_left] at hf
    exact hf
  have hb' : (0, A b) ∈ M := by
    refine ⟨(0, ⟨b, hb⟩), ?_⟩
    change (A 0, B u 0 + A b) = _
    rw [map_zero, map_zero, zero_add]
  simpa only [Prod.mk_add_mk, add_zero] using M.add_mem hd hb'

private def Tests (L : Dual ℝ (Rect E → ℝ)) (r : Rect E) : Prop :=
  A r.u = 0 ∧ A r.v = 0 ∧
  ∀ l : Dual ℝ Z, l (response A B r) = L (fun t => l (response A B t))

private def basis (S : Submodule ℝ E) (L : Dual ℝ (Rect E → ℝ)) : Filter (Rect E) where
  sets := {s | ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℝ Z)
      (_ : FiniteDimensional ℝ Z) (A : E →ₗ[ℝ] Z) (B : E →ₗ[ℝ] E →ₗ[ℝ] Z),
    ∀ r : Rect E, r.In S → Tests A B L r → r ∈ s}
  univ_sets := ⟨ℝ, inferInstance, inferInstance, inferInstance, 0, 0, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨Z, h, m, f, A, B, h⟩ hs
    exact ⟨Z, inferInstance, m, f, A, B, fun r hr he => hs (h r hr he)⟩
  inter_sets := by
    rintro _ _ ⟨Y, _, _, _, A, B, h⟩ ⟨Z, _, _, _, C, D, k⟩
    let T : E →ₗ[ℝ] E →ₗ[ℝ] Y × Z :=
      { toFun := fun u => (B u).prod (D u)
        map_add' := fun u v => by rw [map_add, map_add]; rfl
        map_smul' := fun c u => by rw [map_smul, map_smul]; rfl }
    refine ⟨_, inferInstance, inferInstance, inferInstance, A.prod C, T, ?_⟩
    rintro r hr ⟨hu, hv, hp⟩
    exact ⟨h r hr ⟨congrArg Prod.fst hu, congrArg Prod.fst hv,
      fun l => hp (l.comp (LinearMap.fst ..))⟩,
      k r hr ⟨congrArg Prod.snd hu, congrArg Prod.snd hv,
        fun l => hp (l.comp (LinearMap.snd ..))⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem target [FiniteDimensional ℝ Z] (L : Dual ℝ (Rect E → ℝ)) (f : Rect E → Z) :
    ∃ y, ∀ l : Dual ℝ Z, L (fun r => l (f r)) = l y := by
  obtain ⟨y, hy⟩ := (evalEquiv ℝ Z).surjective (L.comp (pull f))
  exact ⟨y, fun _ => LinearMap.congr_fun hy.symm _⟩

private theorem basis_neBot {L : Dual ℝ (Rect E → ℝ)} (h : ∀ q, Hidden S q → L q = 0) :
    (basis S L).NeBot := by
  refine ⟨fun he => ?_⟩
  have he' : ∅ ∈ basis S L := by rw [he]; trivial
  revert he'
  rintro ⟨Z, _, _, _, A, B, he⟩
  obtain ⟨y, hy⟩ := target L (response A B)
  obtain ⟨r, hr, hu, hv, hf⟩ := rectangle (S := S) A B y
    (fun l hl => (hy l).symm.trans (h _ hl))
  exact he r hr ⟨hu, hv, fun l => by rw [hf, hy]⟩

private theorem realize_basis {L : Dual ℝ (Rect E → ℝ)}
    [FiniteDimensional ℝ F] (f : E → F) {y : F}
    (hy : ∀ l : Dual ℝ F, L (fun r => l (r.map f x).w) = l y) :
    ∀ᶠ r in basis S L, r.map f x = Rect.pure y := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let B : E →ₗ[ℝ] E →ₗ[ℝ] F :=
    { toFun := fun u => (H u).toLinearMap
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  refine ⟨F, inferInstance, inferInstance, inferInstance, (fderiv ℝ f x).toLinearMap, B, ?_⟩
  rintro r _ ⟨hu, hv, h⟩
  refine Rect.ext hu hv (sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff ℝ _).mp ?_))
  intro l
  rw [map_sub]
  exact sub_eq_zero.mpr ((h l).trans (hy l))

/-- To obtain a supported dot hitting a prescribed target, it suffices to show
that every covector seeing only hidden responses annihilates the target. -/
theorem exists_dot [FiniteDimensional ℝ F] {f : E → F} {y : F}
    (h : ∀ l : F →L[ℝ] ℝ, Hidden S (fun r => l (r.map f x).w) → l y = 0) :
    ∃ D : Dot x, D.In S ∧ D.on f = y := by
  obtain ⟨L, hL, hy⟩ := extension (S := S) (fun r => (r.map f x).w) y
    (fun l => h (LinearMap.toContinuousLinearMap l))
  let D : Dot x :=
    { filter := basis S L
      neBot := basis_neBot hL
      stable := fun g =>
        (target L (fun r => (r.map g x).w)).imp (fun _ => realize_basis g) }
  exact ⟨D,
    ⟨ℝ, inferInstance, inferInstance, inferInstance, 0, 0, fun _ hr _ => hr⟩,
    D.on_eq ((realize_basis f hy).mono fun _ hr => congrArg Rect.w hr)⟩

end Dot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
