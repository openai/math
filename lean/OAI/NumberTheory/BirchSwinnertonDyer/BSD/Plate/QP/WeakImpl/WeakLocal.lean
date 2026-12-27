module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl.WeakForms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Perturb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber
import Mathlib.Topology.Baire.CompleteMetrizable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resonance.Resonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Local calculation: vanishing for densely many cuts, on a framed affine

* Divisibility by cut equation after wedging its differential
  (`Frame.divides_wedge`).
* Resonance argument, shifting coefficients inside any analytic open:
  `Frame.dense`, relative vanishing computed using global forms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

variable {X Y : QP ℂ} {I : Type} [Fintype I]

section Blade

variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

def cov (f : E →ₗ[ℂ] ℂ) : Blade E :=
  Blade.of (f.restrictScalars ℝ)

def project (f : E →ₗ[ℂ] ℂ) (v : E) : E →ₗ[ℂ] E :=
  LinearMap.id - f.smulRight v

def projects (f : E →ₗ[ℂ] ℂ) (v : E) (α : Blade E) : Prop :=
  cov f * Blade.pull ((project f v).restrictScalars ℝ) α = cov f * α

variable (f : E →ₗ[ℂ] ℂ) (v : E)

lemma project_cov (g : E →ₗ[ℂ] ℂ) :
    Blade.pull ((project f v).restrictScalars ℝ) (cov g) =
      cov g - g v • cov f := by
  rw [cov, Blade.pull_of, cov, ← map_smul, ← map_sub]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  change g (x - f x • v) = g x - g v * f x
  rw [map_sub, map_smul, smul_eq_mul, mul_comm]

lemma projects_cov_mul (g : E →ₗ[ℂ] ℂ) {α : Blade E} (h : projects f v α) :
    projects f v (cov g * α) := by
  unfold projects
  rw [map_mul, project_cov, ← mul_assoc, mul_sub, mul_smul_comm]
  have sq : cov f * cov f = 0 := Blade.of_sq _
  have swap : cov f * cov g = -(cov g * cov f) := Blade.of_swap ..
  rw [sq, smul_zero, sub_zero]
  rw [← mul_assoc (cov f), swap, neg_mul, neg_mul, mul_assoc, mul_assoc, h]

variable {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- For a (complex-bilinear-generator) blade restricting to zero on ker f,
its product with f vanishes. -/
lemma cov_zero (α : Blade E) (l : F →ₗ[ℂ] E)
    (h : ∀ v, projects f v α)
    (hl : ∀ x, f x = 0 → x ∈ Set.range l)
    (hz : Blade.pull (l.restrictScalars ℝ) α = 0) :
    cov f * α = 0 := by
  by_cases hf : f = 0
  · rw [hf]
    simp [cov]
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_ne_zero hf 1
  have hp x : project f v x ∈ LinearMap.range l := by
    apply hl
    change f (x - f x • v) = 0
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  obtain ⟨m,hm⟩ := Module.projective_lifting_property l.rangeRestrict
    ((project f v).codRestrict _ hp) (LinearMap.surjective_rangeRestrict _)
  have hm' : (project f v).restrictScalars ℝ =
      (l.restrictScalars ℝ).comp (m.restrictScalars ℝ) :=
    LinearMap.ext fun x => (congrArg Subtype.val (LinearMap.congr_fun hm x)).symm
  rw [← h v, hm', ← Blade.pull_pull, hz, map_zero, mul_zero]

end Blade

lemma projects_printed (c : X.space.AffChart)
    {α : X.Raw} (ha : X.Printed c α)
    (x : X.space.All) (hx : x ∈ c.region)
    (f : X.space.Tangent x.pt →ₗ[ℂ] ℂ) (v : X.space.Tangent x.pt) :
    projects f v (α x) := by
  induction ha with
  | fn => rw [X.fn_apply, projects, map_smul, map_one]
  | add _ _ h k => rw [Pi.add_apply, projects, map_add, mul_add, h, k, mul_add]
  | df a _ h =>
    rw [Pi.mul_apply, X.df_value c a hx]
    exact projects_cov_mul _ _ _ h

lemma projects_raw (c : X.space.AffChart)
    (s : A X) (x : X.space.All) (hx : x ∈ c.region)
    (f : X.space.Tangent x.pt →ₗ[ℂ] ℂ) (v : X.space.Tangent x.pt) :
    projects f v (raw s x) := by
  have := projects_printed c (Printed.on_region (fun y _ => valid s y)) x hx f v
  rwa [Pi.smul_apply', c.value_eq hx, map_one, one_smul] at this

namespace Frame

variable {d : ℕ} {e : X ⟶ affine ℂ I} (f : Frame e d)
variable (q : X ⟶ ga ℂ) (u : Y ⟶ X) [IsClosedImmersion u.hom.scheme.left]

def coordQ : f.p.c.S := q.hom.app f.p.c.a f.p.c.pt

lemma val_eq : val q = f.p.c.value (f.coordQ q) :=
  funext fun x => val_chart q f.p.c (f.all x)

variable (eqns : f.p.c.CutEquations u.hom (fun _ : Unit => f.coordQ q))
include eqns

/-- Pointwise vanishing of dq ∧ α at the zeros of q. -/
lemma wedge_at_zero (s : A X) (hs : pull u s = 0) (y : Y.space.All) :
    raw (wedge q s) (u.hom.allApp y) = 0 := by
  let x := u.hom.allApp y
  have hx := f.all x
  rw [raw_wedge, Pi.mul_apply, f.val_eq, X.df_value _ _ hx]
  refine cov_zero (f.p.c.dcoord hx (f.coordQ q)) (raw s x)
    (u.hom.tangent y.pt)
    (projects_raw f.p.c s x hx _)
    (fun v hv => (eqns.tangent_range (x := y.pt) hx v).mpr (fun _ => hv))
    ?_
  change u.raw (raw s) y = 0
  rw [← raw_pull, hs, map_zero]
  rfl

/-- If pointwise zero there, divide by q in the monomial basis. -/
lemma divide (t : A X)
    (ht : ∀ y, raw t (u.hom.allApp y) = 0) :
    ∃ s, t = times q s := by
  obtain ⟨b,rfl⟩ := f.expand_surjective t
  have coeff J y : f.p.c.value (b J) (u.hom.allApp y) = 0 := by
    exact f.p.coeff_eq (f.all (u.hom.allApp y)) (Boundary.mem_inner_none _)
      (fun K => f.p.c.value (b K) (u.hom.allApp y))
      (fun _ => 0) (by rw [← raw_expand, ht]; simp) J
  have aux (J) : ∃ a, ∀ x, f.p.c.value (b J) x = val q x * f.p.c.value a x := by
    obtain ⟨a,ha⟩ := Sch.AlgAt.ker_region eqns _
      (fun _ hx => f.p.c.algAt hx (b J)) (fun y _ => coeff _ y)
    refine ⟨a (), fun x => ?_⟩
    rw [ha x (f.all x), Fintype.sum_unique, mul_comm, f.val_eq]
  choose a ha using aux
  refine ⟨f.expand a, raw_injective ?_⟩
  funext x
  rw [raw_times, X.fn_mul, Pi.smul_apply', raw_expand, raw_expand]
  simp only [ha, mul_smul, Finset.smul_sum]

end Frame

section

variable (q : X ⟶ ga ℂ) (h : (Cut.scalar q.hom).Regular)

abbrev zeroIncl := X.zeroι _ h

lemma zeroEqns (c : X.space.AffChart) :
    c.CutEquations (zeroIncl q h).hom (fun _ : Unit => q.hom.app c.a c.pt) := by
  intro S _ s i hi
  have eq : q.hom.app s (X.space.map i hi c.pt) = i (q.hom.app c.a c.pt) :=
    q.hom.naturality i hi _
  beta_reduce
  rw [← eq]
  constructor
  · rintro ⟨y,hy⟩ -
    rw [← hy]
    exact y.property
  · intro hz
    exact ⟨⟨_, hz ()⟩, rfl⟩

lemma pull_times (s) : pull (zeroIncl q h) (times q s) = 0 := by
  apply raw_injective
  have e : val q ∘ (zeroIncl q h).hom.allApp = 0 :=
    funext fun y => y.pt.property
  rw [raw_pull, raw_times, map_mul, Hom.raw_fn, e, map_zero, zero_mul, map_zero]

/-- For a form restricting to zero, its product with dq is divisible by q. -/
lemma Frame.divides_wedge {d : ℕ} {e : X ⟶ affine ℂ I} (f : Frame e d)
    (s : A X) (hs : pull (zeroIncl q h) s = 0) :
    ∃ t, wedge q s = times q t :=
  f.divide q (zeroIncl q h) (zeroEqns q h _) _
    (f.wedge_at_zero q (zeroIncl q h) (zeroEqns q h _) s hs)

lemma reduce_fiber {M N : DG} (u : M.Hom N)
    (hu : Function.Surjective u) (i : ℤ)
    (exact_low : ∀ x, M.d x = 0 → u x = 0 →
      ∃ z, u z = 0 ∧ M.part i (x - M.d z) = 0) :
    u.Fiber.H.Vanishes i := by
  rw [DG.vanishes_H_iff]
  intro a ha hcycle
  obtain ⟨hx,hy⟩ := (DG.Hom.Fiber.cycle_iff _).mp hcycle
  obtain ⟨w,hw⟩ := hu a.2
  obtain ⟨z,hz,he⟩ := exact_low (a.1 - M.d w)
    (by rw [map_sub, M.d_d, sub_zero, hx])
    (by rw [map_sub, ← DG.Hom.d_apply₀, hw, hy, sub_self])
  let b : u.Fiber := (w+z,0)
  have e : u.Fiber.part i (a - u.Fiber.d b) = 0 := by
    apply Prod.ext
    · change M.part i (a.1 - M.d (w+z)) = 0
      rwa [map_add, ← sub_sub]
    · change N.part (i-1) (a.2 - (u (w+z) - N.d 0)) = 0
      rw [map_add, hz, add_zero, map_zero, sub_zero, hw, sub_self, map_zero]
  rw [map_sub, ha, sub_eq_zero, DG.part_d] at e
  exact ⟨_,e.symm⟩

lemma Frame.local_of_contraction {d : ℕ} {e : X ⟶ affine ℂ I} (f : Frame e d)
    [IsAffine X.space.scheme.left]
    (hc : ∀ x y, (A X).d x = 0 → wedge q x = times q y →
      ∃ z, ∀ i, f.axis i (x - (A X).d (times q z)) = 0) :
    (pull (zeroIncl q h)).Fiber.H.GE d := by
  intro n hn
  apply reduce_fiber
  · have := isAffine_of_isAffineHom (zeroIncl q h).hom.scheme.left
    exact Hom.surjective_formsPull_Γ _
  intro x hx hx'
  obtain ⟨y,hy⟩ := f.divides_wedge q h x hx'
  obtain ⟨z,hz⟩ := hc x y hx hy
  exact ⟨times q z, pull_times q h z, f.low _ hz n hn⟩

end

variable [DecidableEq I]

def shift (a : Option I → ℂ) (j : Option I) (t : ℂ) (i : Option I) : ℂ :=
  a i + if i = j then t else 0

omit [Fintype I] in
lemma shift_many {U : Set (Option I → ℂ)} (h : IsOpen U)
    (a : U) (j : Option I) {S : Set ℂ} (hs : ∀ t, shift a.val j t ∈ U → t ∈ S) :
    ¬ S.Countable := by
  intro hc
  have hd : Dense (⋂ t ∈ S, ({t} : Set ℂ)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl)
      hc (fun _ _ => dense_compl_singleton _)
  have cont : Continuous (shift a.val j) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = j <;> simp only [shift, hi, ↓reduceIte] <;> fun_prop
  have hz : shift a.val j 0 ∈ U := by
    rw [show shift a.val j 0 = a.val from funext fun _ => by simp [shift]]
    exact a.property
  obtain ⟨t,ht,hn⟩ := hd.inter_open_nonempty _ (h.preimage cont) ⟨0,hz⟩
  exact Set.mem_iInter₂.mp hn t (hs t ht) rfl

variable (e : X ⟶ affine ℂ I) (g : X ⟶ ga ℂ) (a : Option I → ℂ)

lemma shift_some (j : I) (t : ℂ) :
    funForm (perturb e g (shift a (some j) t)) =
      funForm (perturb e g a) + t • funForm (e ≫ affineπ _ j) := by
  apply raw_injective
  funext x
  rw [map_add, Pi.add_apply, raw_smul]
  simp only [raw_funForm, X.fn_apply, smul_smul, ← add_smul]
  congr 1
  simp only [val, perturb_app, shift, Option.some.injEq, reduceCtorEq, ↓reduceIte,
    add_zero, map_add, add_mul, Finset.sum_add_distrib, apply_ite x.r,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  rw [← add_assoc, add_right_comm]
  rfl

lemma shift_none (t : ℂ) :
    funForm (perturb e g (shift a none t)) =
      funForm (perturb e g a) + t • unit X := by
  apply raw_injective
  funext x
  rw [map_add, Pi.add_apply, raw_smul, raw_unit, Pi.one_apply]
  simp only [raw_funForm, X.fn_apply, ← add_smul]
  congr 1
  simp only [val, perturb_app, shift, reduceCtorEq, ↓reduceIte, map_add, add_zero]
  ac_rfl

variable {e}

omit [DecidableEq I] in
/-- Low-degree vanishing (on the complex of global algebraic forms,
relative to the cut's global forms) for analytically densely many cuts. -/
theorem Frame.dense {d : ℕ} (f : Frame e d)
    [IsAffine X.space.scheme.left]
    {U : Set (Option I → ℂ)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∀ h, (pull (zeroIncl (perturb e g a) h)).Fiber.H.GE d := by
  classical
  have := hne.coe_sort
  let D : A X →ₗ[ℂ] A X :=
    {(A X).d with map_smul' := fun c x => (A X).d_smul c x}
  refine Exists.elim (Resonance.exists_contraction
    D f.axis (fun a : U => times (perturb e g a.val))
    (fun a : U => wedge (perturb e g a.val))
    f.rank (A X).d_d (fun _ => square _)
    (fun _ => wedge_times _ _) (fun _ _ => wedge_times _ _)
    (fun _ => d_times _) (fun _ => d_wedge _)
    (fun i x => (neg_neg _).symm.trans (congrArg Neg.neg (d_wedge (f.coordMap i) x).symm))
    (fun _ _ => anti _ _) (fun _ => square _) f.free ?_ ?_)
    (fun a hc => ⟨a.val, a.property, fun h => f.local_of_contraction _ h hc⟩)
  · intro a i
    refine shift_many ho a (some (f.index i))
      (fun t ht => ⟨⟨_,ht⟩, fun x => ?_⟩)
    simp only [axis, coordMap, wedge]
    rw [shift_some, map_add, DG.d_smul, map_add, map_smul]
    rfl
  · intro a
    refine shift_many ho a none (fun t ht => ⟨⟨_,ht⟩, ?_, fun x => ?_⟩)
    · have he : (A X).d (unit X) = 0 := (Boundary.none X).cycle_one .alg
      simp only [wedge]
      rw [shift_none, map_add, DG.d_smul, he, smul_zero, add_zero]
    · simp only [times]
      rw [shift_none, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, mul_unit_left]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.WeakImpl
