module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.CleanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecArithmetic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly

/-!
# The writing stencil: chain rule with a launch ramp

As part of converting the local wave operator to the p-coordinates,
also record the coefficients for commuting with a function of time.
(The chart need not preserve the time coordinate.)

Implements contracts in `ArenaAPI`, for Cr–Cs:

* Calculate the operator (`pass`) for any chart jet; `resid_formula`
  is the exact chain rule at any point on the germ of a field synthesized
  in those coordinates, with a time factor.
* Show this operator can be prepared as a feasible polynomial stencil
  with accurate replacement on the writing patch.
  `projectorData`, `stencil_ok`, `accurate` are the providers.
* There is a `trim` operation on the nominal part so that away from that
  patch we still have the smallness of certain weak second-order terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Code Stab Param Cal Feas EAlg WJ Low Bridge
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open scoped Topology FastInstances.Normed

local notation "Op" => LC SymIx ℝ

/-! ## Exact passage -/

/-- Operator in new coordinates, including ramp commutator. -/
def pass (f : Jet2 (V 4)) (l : Op) : Stencil :=
  (-l.push f, fun k => -(∑ i, (l.a 0 i + l.a i 0) * f.1.2 i k), -l.b 0, -l.a 0 0)

def com (s : Stencil) (j : Jet2 (Ten ℝ)) : Ten ℝ :=
  (∑ i, s.m i • j.1.2 i) + s.low *ᵥ j.1.1

/-- Real counterpart of `Stencil.run`. -/
def applyTime (s : Stencil) (χ : ℝ → ℝ) (t : ℝ) (j : Jet2 (Ten ℝ)) : Ten ℝ :=
  χ t • (-s.1.resid j) + deriv χ t • com s j + iteratedDeriv 2 χ t • s.d • j.1.1

section
open SmoothBranching.Extensions

variable {x : V 4} {χ : ℝ → ℝ}

private theorem pd_time (h : DifferentiableAt ℝ χ (x 0)) (i : Fin 4) :
    pd i (fun y => χ (y 0)) x = if i = 0 then deriv χ (x 0) else 0 := by
  rw [pd_fun_comp h (differentiableAt_apply 0 x), pd_proj]
  by_cases h' : i = 0
  · rw [ite_eq_left h'.symm, ite_eq_left h']
    rfl
  · rw [ite_eq_right (Ne.symm h'), ite_eq_right h', map_zero]

private theorem jet_time (h : ContDiffAt ℝ 2 χ (x 0)) :
    j2 (fun y => χ (y 0)) x =
    ((χ (x 0), fun i => if i = 0 then deriv χ (x 0) else 0), fun i j =>
      if j = 0 then if i = 0 then iteratedDeriv 2 χ (x 0) else 0 else 0) := by
  refine Prod.ext (Prod.ext rfl (funext (pd_time (h.differentiableAt (by decide))))) ?_
  funext i j
  change pd i (pd j _) x = _
  have e : pd j (fun y : V 4 => χ (y 0)) =ᶠ[𝓝 x]
      (if j = 0 then fun y => deriv χ (y 0) else 0) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (h.eventually (by decide))] with y hy
    rw [pd_time (hy.differentiableAt (by decide))]
    split <;> rfl
  rw [e.pd_eq]
  have hd : ContDiffAt ℝ 1 (deriv χ) (x 0) :=
    (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  dsimp only
  split
  · rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact pd_time (hd.differentiableAt (by decide)) i
  · exact pd_zero

private theorem comm_time (h : ContDiffAt ℝ 2 χ (x 0)) (l : Op) (u : Jet1 (Ten ℝ)) :
    l.resid (Laser.jcomm (j2 (fun y => χ (y 0)) x) u) =
    deriv χ (x 0) • (- (∑ i, (l.a 0 i + l.a i 0) • u.2 i) - l.b 0 *ᵥ u.1) +
      iteratedDeriv 2 χ (x 0) • (-l.a 0 0) • u.1 := by
  simp [jet_time h, LC.resid, LC.lower, boxJet, Laser.jcomm, smul_add, add_smul,
    ite_smul, smul_ite, Finset.sum_add_distrib, apply_ite (Matrix.mulVec _),
    Matrix.mulVec_smul, sub_eq_add_neg, smul_comm (l.a ..), ← Finset.smul_sum]
  abel

private theorem com_expr (l : Op) (f : Jet2 (V 4)) (j : Jet2 (Ten ℝ)) :
    com (pass f l) j =
      - (∑ i, (l.a 0 i + l.a i 0) • (j.1.comp f.1).2 i) - l.b 0 *ᵥ j.1.1 := by
  simp [com, pass, Stencil.m, Stencil.low, Jet1.comp, Matrix.neg_mulVec,
    Finset.sum_smul, Finset.smul_sum, mul_smul, sub_eq_add_neg]
  rw [Finset.sum_comm]

theorem ramp (l : Op) {g : Fld} {f : V 4 → V 4}
    (h : ContDiffAt ℝ 2 χ (x 0)) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    l.resid (j2 ((fun y : V 4 => χ (y 0)) • (g ∘ f)) x) =
      applyTime (pass (j2 f x) l) χ (x 0) (j2 g (f x)) := by
  have n (p : Op) j : (-p).resid j = -p.resid j := by
    simpa using LC.smul_resid p (-1) j
  have t : ContDiffAt ℝ 2 (fun y => χ (y 0)) x :=
    h.comp (f := fun y => y 0) x (by fun_prop)
  rw [Laser.j2_smul t (hg.comp x hf), LC.resid_add, LC.resid_smul,
    comm_time h, ← show (j2 (g ∘ f) x).1 = j1 (g ∘ f) x from rfl, j2_comp hg hf,
    add_comm, ← add_assoc, applyTime, com_expr]
  simp only [pass, n, neg_neg, LC.resid_push]
  rfl

end

open ContinuousLinearMap

def twice : Ten ℂ →L[ℝ] Ten ℝ :=
  piMap fun _ => (2:ℝ) • Complex.reCLM

theorem twice_run (s : Stencil) (χ : ℝ → ℝ) (t : ℝ) (j : Jet2 (Ten ℂ)) :
    real2 (s.run χ t j) = applyTime s χ t (jetMap twice j) := by
  have mat (M : Matrix SymIx SymIx ℝ) v :
      twice ((M.map Complex.ofReal) *ᵥ v) = M *ᵥ twice v := by
    let L := (2:ℝ) • Complex.reCLM
    funext i
    change L (∑ k, M i k • v k) = ∑ k, M i k • L (v k)
    simp only [map_sum, map_smul]
  have r : twice (s.1.toComplex.resid j) = s.1.resid (jetMap twice j) :=
    s.1.intertwines_ofComplex _ j
  change twice (s.run χ t j) = _
  simp only [Stencil.run, Stencil.act, Stencil.com, map_add, map_smul, map_neg,
    r, mat, map_sum]
  rfl

private theorem jshift (f : V 4 → V 4) (x z) :
    j2 (fun y => f (y - z)) x = j2 f (x - z) := by
  simp only [sub_eq_add_neg]
  have d (g : V 4 → V 4) i : pd i (fun y => g (y + -z)) = fun y => pd i g (y + -z) :=
    funext fun y => by rw [pd, fderiv_comp_add_right, ← pd]
  unfold j2 j1 hess grad
  simp only [d]

theorem resid_formula (l : Op) {f : V 4 → V 4} {g : CFld} {χ : ℝ → ℝ} {F : Fld}
    {x z : V 4} (he : F =ᶠ[𝓝 x] fun y => real2 (χ (y 0) • g (f (y-z))))
    (hf : ContDiffAt ℝ 2 f (x-z)) (h : ContDiffAt ℝ 2 χ (x 0))
    (hg : ContDiffAt ℝ 2 g (f (x-z))) :
    l.resid (j2 F x) =
      applyTime (pass (j2 f (x-z)) l) χ (x 0) (jetMap twice (j2 g (f (x-z)))) := by
  let t := fun y => f (y - z)
  have ht : ContDiffAt ℝ 2 t x := hf.comp (f := fun y => y - z) x (by fun_prop)
  have e : F =ᶠ[𝓝 x] (fun y : V 4 => χ (y 0)) • ((twice ∘ g) ∘ t) := by
    filter_upwards [he] with y hy
    exact hy.trans (twice.map_smul _ _)
  rw [j2_congr e, ramp l h ht (twice.contDiff.contDiffAt.comp _ hg), j2_clm_comp twice hg,
    show j2 t x = _ from jshift f x z]

def comL : Stencil →L[ℝ] Jet2 (Ten ℝ) →L[ℝ] Ten ℝ :=
  bundle₂ com
    (by
      intro s t j
      simp [com, Stencil.m, Stencil.low, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
      rw [add_add_add_comm])
    (by
      simp [com, Stencil.m, Stencil.low, Matrix.smul_mulVec, mul_smul, smul_add, Finset.smul_sum])
    (by
      intro s j k
      simp [com, smul_add, Finset.sum_add_distrib, Matrix.mulVec_add]
      rw [add_add_add_comm])
    (fun s r j => by simp [com, smul_comm _ r, smul_add, Finset.smul_sum, Matrix.mulVec_smul])

theorem applyTime_sub (s u : Stencil) (χ : ℝ → ℝ) (t : ℝ) (j : Jet2 (Ten ℝ)) :
    applyTime s χ t j - applyTime u χ t j = applyTime (s - u) χ t j := by
  unfold applyTime
  simp only [← LC.residL_apply, show com = fun x y => comL x y from rfl, Prod.fst_sub,
    map_sub, sub_apply, show (s - u).d = s.d - u.d from rfl]
  module

section
variable [Scale] {a b : Hy ℝ}

section
variable {R S T : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma through (f : R →L[ℝ] S) {x : Hy R} (hx : Cost a x) : Cost a (f x) :=
  ((Cost.const ‖f‖).mul_left hx.norm).of_le (.of_forall (f.le_opNorm _))

lemma through₂ [Fact Scale.Ok] (f : R →L[ℝ] S →L[ℝ] T) {x : Hy R} {y : Hy S}
    (hx : Cost a x) (hy : Cost b y) : Cost (a+b) (f x y) :=
  ((through f hx).norm.mul hy.norm).of_le (.of_forall ((f x).le_opNorm _))

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
lemma first {z : Hy (R × S)} (hz : Cost a z) : Cost a z.1 :=
  hz.of_norm_le (.of_forall (le_max_left ..))

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
lemma second {z : Hy (R × S)} (hz : Cost a z) : Cost a z.2 :=
  hz.of_norm_le (.of_forall (le_max_right ..))

lemma jcost {g : Hy (V 4 → R)} {x : Hy (V 4)} (u : JetAt sub 2 (hh ^ b) g x) :
    Cost b (j2 g x) := by
  have u1 := u.of_le (j := 1) (.of_forall (Nat.le_succ _))
  have v : JetAt sub 0 (hh ^ b) (j2 g) x :=
    ((u.of_le (.of_forall (Nat.zero_le _))).prodMk (.pi fun (i : Fin 4) => u1.pd i)).prodMk
      (.pi fun (i : Fin 4) => .pi fun (j : Fin 4) => (u.pd (k := 1) j).pd i)
  exact v.val

end

variable [Fact Scale.Ok] {c : Hy ℝ}

private theorem combine_three {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f g h t : Hy ℝ} {x y z : Hy R}
    (hf : Cost c f) (hg : Cost c g) (hh₁ : Cost c h)
    (hx : Cost (a+b) x) (hy : Cost (a+b) y) (ht : Cost a t) (hz : Cost b z) :
    Cost (c+(a+b)) (f • (-x) + g • y + h • t • z) :=
  ((hf.smul hx.neg).add (hg.smul hy)).add (hh₁.smul (ht.smul hz))

lemma applyTime_cost {s : Hy Stencil} {j : Hy (Jet2 (Ten ℝ))} {χ : Hy (ℝ → ℝ)} {t : Hy ℝ}
    (hs : Cost a s) (hj : Cost b j) (h : Jet 2 0 c χ t) :
    Cost (c + (a + b)) (applyTime s χ t j) := by
  have hi (i : ℕ) (hi : i ≤ 2) : Cost c (iteratedDeriv i χ t) := by
    simpa only [Cost, mul_zero, sub_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      h.iter (j := i) (.of_forall hi)
  have d : Cost c (deriv χ t) := by simpa using hi 1 (by decide)
  unfold applyTime
  refine combine_three (a := a) (b := b) (Cost.of_bound h.val) d (hi 2 le_rfl) ?_ ?_ ?_ ?_
  · exact through₂ (LC.residL SymIx ℝ) (first hs) hj
  · exact through₂ comL hs hj
  · exact second (second (second hs))
  · exact first (first hj)

theorem error {l : Hy Op} {s : Hy Stencil} {f : Hy (V 4 → V 4)} {g : Hy CFld}
    {χ : Hy (ℝ → ℝ)} {F : Hy Fld} {x z : Hy (V 4)}
    (hs : Cost a (pass (j2 f (x-z)) l - s))
    (he : Ev (F =ᶠ[𝓝 x] fun y => real2 (χ (y 0) • g (f (y-z)))))
    (hf : Ev (ContDiffAt ℝ 2 f (x-z))) (h : Jet 2 0 c χ (x 0))
    (hg : Jet 2 0 b g (f (x-z))) :
    Cost (c + (a + b)) (l.resid (j2 F x) - real2 (s.run χ (x 0) (j2 g (f (x-z))))) := by
  have J := jcost (Jet.zero_iff.mp hg)
  refine (applyTime_cost hs (through (jetMap twice) J) h).of_eq ?_
  refine (((he.and hf).and h.cd).and hg.cd).mono ?_
  rintro _ ⟨⟨⟨he', hf'⟩, hc⟩, hd⟩
  rw [resid_formula l he' hf' hc hd, twice_run, applyTime_sub]

end

/-! ## Properties of passage -/

/-- We also use this linearity on spaces of polynomials. -/
def passL (f : Jet2 (V 4)) : Op →ₗ[ℝ] Stencil where
  toFun := pass f
  map_add' l p := by
    unfold pass
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [LC.add_push, neg_add, Prod.fst_add]
    · funext k
      simp only [LC.a, Prod.fst_add, Matrix.add_apply, Pi.add_apply, Prod.snd_add, ← neg_add,
        ← Finset.sum_add_distrib, ← add_mul]
      simp only [add_add_add_comm (l.1 0 _) (p.1 0 _)]
    · simp only [LC.b, Prod.snd_add, Prod.fst_add, Pi.add_apply, neg_add]
    · simp only [LC.a, Prod.snd_add, Prod.fst_add, Matrix.add_apply, neg_add]
  map_smul' t l := by
    unfold pass
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [LC.smul_push]
    · funext k
      simp [LC.a, ← mul_add, mul_assoc, Finset.mul_sum]
    · simp [LC.b]
    · simp [LC.a]

section

variable {b : Budget}
local notation "pb" => PolyBound 1241 b

variable {R S T : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {u : Hy (V 4 → R)} {v : Hy (V 4 → S)} {r : Hy ℝ}

private theorem bil₁ (L : R →L[ℝ] S →L[ℝ] T) (hu : pb u 1) (hv : pb v r) :
    pb (fun x => L (u x) (v x)) r :=
  (hu.bilinear L hv).mono (.of_ev_eq (.of_forall (one_mul _)))

private theorem bil₂ (L : R →L[ℝ] S →L[ℝ] T) (hu : pb u r) (hv : pb v 1) :
    pb (fun x => L (u x) (v x)) r :=
  (hu.bilinear L hv).mono (.of_ev_eq (.of_forall (mul_one _)))

private theorem bsum {v : Hy (V 4 → Fin 4 → R)}
    (h : ∀ i : Fin 4, pb (fun x => v x i) r) :
    pb (fun x => ∑ i, v x i) r :=
  PolyBound.sum (f := fun i x => v x i) (h 0).powers (fun i _ => h i)

private def product44 : Mat 4 4 →L[ℝ] Mat 4 4 →L[ℝ] Mat 4 4 :=
  bundle₂ (· * ·) add_mul (fun _ _ _ => Matrix.smul_mul ..)
    mul_add (fun _ _ _ => Matrix.mul_smul ..)

def cell (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable {f : Hy (V 4 → Jet2 (V 4))} {l : Hy (V 4 → Op)}

private theorem push_poly (hf : pb f 1) (hl : pb l r) :
    pb (fun x => (l x).push (f x)) r := by
  unfold LC.push
  refine PolyBound.prodMk ?_ (PolyBound.prodMk (.pi hf.powers (fun k => ?_)) hl.snd.snd)
  · have jt : pb (fun x => (f x).1.jacᵀ) 1 :=
      hf.fst.snd.map (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    have j : pb (fun x => (f x).1.jac) 1 :=
      jt.map (Matrix.transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap
    exact bil₂ product44 (bil₁ product44 j hl.fst) jt
  · refine PolyBound.add (bsum (fun i => ?_)) ?_
    · exact bil₁ (lsmul ℝ ℝ) ((hf.fst.snd.apply i).apply k) (hl.snd.fst.apply i)
    · exact ((bil₂ (boxJetL _) hl.fst hf.snd).apply k).map (toSpanSingleton ℝ 1)

theorem pass_poly (hf : pb f 1) (hl : pb l r) :
    pb (fun x => pass (f x) (l x)) r := by
  unfold pass
  have a i j := hl.fst.map (cell i j)
  refine (push_poly hf hl).neg.prodMk (.prodMk (.pi hf.powers (fun k => ?_))
    (.prodMk (hl.snd.fst.apply 0).neg (a 0 0).neg))
  refine PolyBound.neg (bsum fun i => ?_)
  exact bil₂ (mul ℝ ℝ) ((a 0 i).add (a i 0)) ((hf.fst.snd.apply i).apply k)

end

section
variable {P : Feas.Plan} {W : Work} {f : Var (Jet2 (V 4))} {l : Var Op}
local notation "cp" => Comp P W

private theorem push_comp (hf : cp f) (hl : cp l) : cp (l.push f) := by
  have j (i k : Fin 4) := (hf.fst.snd.app i).app k
  have jm : cp f.1.jac := .matrix_fixed fun i k => j k i
  have jt : cp f.1.jacᵀ := .matrix_fixed j
  unfold LC.push
  refine ((jm.mat_mul hl.fst).mat_mul jt).pair (.pair (.pi_fixed (fun k => ?_)) hl.snd.snd)
  have b : cp (boxJet l.a f.2) := by
    unfold boxJet
    exact .sum_univ _ fun i => .sum_univ _ fun k =>
      (hl.fst.entry i k).smul ((hf.snd.app i).app k)
  exact .add (.sum_univ _ fun i => (j i k).smul (hl.snd.fst.app i)) ((b.app k).smul .mat_one)

theorem pass_comp (hf : cp f) (hl : cp l) : cp (pass f l) := by
  have a i j := hl.fst.entry i j
  unfold pass
  refine (push_comp hf hl).neg.pair (.pair (.pi_fixed (fun k => ?_))
    (.pair (hl.snd.fst.app 0).neg (a 0 0).neg))
  exact .neg (.sum_univ _ fun i => ((a 0 i).add (a i 0)).mul ((hf.fst.snd.app i).app k))

end

/-! ## Trimming and tools for comparison -/

/-- Discard from the nominal stencil its weak second-order coefficients:
these are tiny on the patch. This way there is no need to pay for high
derivatives of their defects off the patch. -/
def trim : Stencil →L[ℝ] Stencil :=
  LinearMap.toContinuousLinearMap {
    toFun s :=
      ((Matrix.of (fun i j =>
        if (i = 1 ∧ j ≠ 0) ∨ (j = 1 ∧ i ≠ 0) then 0 else s.a i j), s.1.2), s.2)
    map_add' s t := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      ext i j
      simp only [Matrix.of_apply, Prod.fst_add, Matrix.add_apply]
      split
      · exact (add_zero _).symm
      · rfl
    map_smul' c s := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      ext i j
      simp only [Matrix.of_apply, Prod.smul_fst, Matrix.smul_apply]
      split
      · exact (smul_zero ..).symm
      · rfl
  }

theorem trim_a (s : Stencil) (i j : Fin 4) :
    (trim s).a i j =
      if (i = 1 ∧ j ≠ 0) ∨ (j = 1 ∧ i ≠ 0) then 0 else s.a i j := rfl

theorem trim_comp {P : Feas.Plan} {W : Work} {s : Var Stencil} (hs : Comp P W s) :
    Comp P W (trim s) := by
  refine Comp.prod (.prod (.matrix_fixed (fun i j => ?_)) hs.fst.snd) hs.snd
  change Comp P W ((trim s).a i j)
  simp only [trim_a]
  split
  · exact .zero
  · exact hs.fst.fst.entry i j

section

variable [Scale] [Fact Scale.Ok] {a : Hy ℝ}

local notation "pb" => PolyBound 1241 sub

/-- Parametrize the difference by a small input into a polynomial. -/
private theorem segment {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {x y : Hy R} (hx : Cost 0 x) (h : Cost a (x-y)) :
    ∃ p : Hy (V 4 → R), pb p 1 ∧ Ev (p 0 = x) ∧ Ev (p (fun _ => hh^a) = y) := by
  have unit := ExactCost.base a
  have c : Cost 0 ((hh^a)⁻¹ • (x-y)) := by
    simpa only [neg_add_cancel] using unit.inv.cost.smul h
  refine ⟨fun t => x - t 0 • ((hh^a)⁻¹ • (x-y)),
    (PolyBound.const sub_power hx.bound_one).sub
      (bil₁ (lsmul ℝ ℝ) ((PolyBound.id sub_power).apply 0) (.const sub_power c.bound_one)),
    .of_forall (by simp), unit.pos.mono ?_⟩
  intro _ hp
  dsimp only
  rw [smul_inv_smul₀ hp.ne', sub_sub_cancel]

theorem pass_diff {f g : Hy (Jet2 (V 4))} {l p : Hy Op}
    (ha : Ev (0 ≤ a)) (hf : Cost 0 f) (hl : Cost 0 l) (hd : Cost a (f-g)) (he : Cost a (l-p)) :
    Cost a (pass f l - pass g p) := by
  obtain ⟨u, up, u0, u1⟩ := segment hf hd
  obtain ⟨v, vp, v0, v1⟩ := segment hl he
  let t : Hy (V 4) := fun _ => hh^a
  have c : Cost a t :=
    (ExactCost.base a).cost.of_norm_eq (.of_forall (by simp [t]))
  have h := (pass_poly up vp).lip_one (PB.zero _) (c.mono ha).bound_one
  simp only [zero_sub, norm_neg] at h
  refine (Cost.of_bound (h.trans c.bound)).congr ?_
  filter_upwards [u0, v0, u1, v1] with _ e e' d d'
  dsimp only [t]
  rw [e,e',d,d']

end

private theorem pass_principal {F : V 4 → V 4} {x} (h : DifferentiableAt ℝ F x)
    (l : Op) (i j : Fin 4) :
    (pass (j2 F x) l).a i j =
    -bil l.a (grad (fun y => F y i) x) (grad (fun y => F y j) x) := by
  change -(jacmat F x * l.a * (jacmat F x)ᵀ) i j = _
  rw [mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacmat_apply, bil, Matrix.mulVec,
    dotProduct, grad, pd_apply h]

private theorem pass_symm {l : Op} (hl : l.a.IsSymm) (f : Jet2 (V 4)) :
    (pass f l).a.IsSymm := by
  change (-(f.1.jac * l.a * f.1.jacᵀ)).IsSymm
  apply Matrix.IsSymm.neg
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    hl.eq, mul_assoc]

private theorem pass_mixed {F : V 4 → V 4} {x} (h : DifferentiableAt ℝ F x) {l : Op}
    (hl : l.a.IsSymm) (i : Fin 4) :
    (pass (j2 F x) l).m i =
    -(2 * bil l.a (Pi.single 0 1) (grad (fun y => F y i) x)) := by
  rw [bil, single_dotProduct, one_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [pass, Stencil.m, j2, j1, grad, pd_apply h, ← mul_assoc, two_mul]
  simp_rw [hl.apply 0]

private theorem trim_self {s : Stencil} (h : s.a.IsSymm)
    (he : ∀ i, i ≠ 0 → s.a i 1 = 0) :
    trim s = s := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  ext i j
  change (trim s).a i j = s.a i j
  rw [trim_a]
  split
  next g =>
    rcases g with ⟨rfl, hj⟩|⟨rfl, hi⟩
    · rw [h.apply, he _ hj]
    · rw [he _ hi]
  · rfl

/-! ## Preparing the stencil -/

open Quad

variable [Built] [Device] [WriterMap] [Cal.Program] [Ribbons] [Bench] [Stock] [Colors] [Annual]
variable [Playback] [RedRead]
variable [Scope] [Arena]

def topPass : Hy (ℤ → Lane → V 4 → Stencil) :=
  fun k l x =>
    pass (j2 (tvy k l) x) (nom (jobGate k l) (cal.write k) x)

def newPass : Hy (ℤ → Lane → Fld → V 4 → Stencil) :=
  fun k l m x =>
    pass (j2 (tvy k l) x) (vary (jobGate k l) (cal.write k) m x)

def layer : Hy (ℤ → Lane → Fld → V 4 → Stencil) :=
  fun k l m x => trim (topPass k l x) + h k • newPass k l m x

/-- Prepared Stencil: differentiate, then express in the approximate inverse
coordinates. -/
@[instance_reducible]
def projectorData : Projector where
  stencil k l m p := layer k l m (back k l p)
  pmark k l :=
    (topPass k l 0).a 0 1 + (topPass k l 0).a 1 0
  rmark k l := (topPass k l 0).m 1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Chamber.projectorData

attribute [local instance] projectorData

-- The lemmas below keep a common context.

set_option linter.unusedSectionVars false

variable [WriterOK] [AnnualOK] [ColorsOK] [MarkReady] [CanvasOK]
variable [CleanOK] [Angular] [ArenaOK]

/-! ## Execution -/

section
variable [AnnualExec] [Session] {W : Work}

local notation "run" => Comp (plan Precision.low) W
variable {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} (j : WriteHere W k b s)
variable {l : Hy Lane} (hl : Ev (l ∈ active))
include j hl

variable {x : Var (V 4)}

lemma chart_jet_comp (hx : run x) : run (j2 (tvy k l) x) := by
  have p : ∀ [Point], Active W → PolyBound 1241 sub (tvy k l) 1 :=
    fun a => (ArenaOK.laws (j.job hl a)).tvy_poly
  have c := ArenaOK.comp j hl
  exact ((c.tvy hx).pair (.pi_fixed fun i => pd_comp p c.tvy hx i)).pair
    (.pi_fixed fun i => .pi_fixed fun i' =>
      pd_comp (fun a => (p a).pd i') (fun hy => pd_comp p c.tvy hy i') hx i)

lemma write_feasible : Trial.Feasible .low W (actual (cal.label (cal.write k))) := by
  simp only [label]
  exact feasible j

lemma place : Ev (writeGate b (s,l) ∈ circuit.gates) :=
  (work_gate j hl).mono fun g => (circuit.mem_writes.mp g).1

lemma top_comp (hx : run x) : run (topPass k l x) :=
  pass_comp (chart_jet_comp j hl hx)
    ((CleanOK.nom_comp (place j hl) (write_feasible j hl) hx).congr
      (here_all by dsimp only; rw [¿(j.gate (l := l))]))

lemma new_comp {m : Var Fld} (hm : ReadExec .low W (start k) m)
    (hx : run x) : run (newPass k l m x) :=
  pass_comp (chart_jet_comp j hl hx)
    ((CleanOK.vary_comp (place j hl) (write_feasible j hl) hm hx).congr
      (here_all by dsimp only; rw [¿(j.gate (l := l))]))

lemma stencil_comp [DeviceOK] : StencilComp W k l where
  pmark :=
    let c := (top_comp j hl .zero).fst.fst
    (c.entry 0 1).add (c.entry 1 0)
  rmark := (top_comp j hl .zero).snd.fst.app 1
  stencil hm _ hp :=
    let c := (ArenaOK.comp j hl).back hp
    (trim_comp (top_comp j hl c)).add (j.year.wavelength.smul (new_comp j hl hm c))

end

/-! ## Polynomial bounds -/
section
variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

lemma valid : Ev (jobGate k l ∈ circuit.gates) :=
  (gate_valid j).mono fun h => (circuit.mem_writes.mp h).1

lemma result : CleanResult (jobGate k l) (cal.write k) :=
  CleanOK.result j.write (valid j)

lemma arc : ReadPoly (stencil k l) := by
  intro m hm
  let n : Hy (V 4 → Stencil) := fun p => trim (topPass k l (back k l p))
  let L : Hy (LCPoly →ₗ[ℝ] V 4 → Stencil) :=
    LinearMap.pi fun p =>
      let x := back k l p
      h k • (passL (j2 (tvy k l) x)).comp (LinearMap.proj x)
  exact (APoly.const n).add (((result j).poly m hm).map L)

local notation "pb" => PolyBound 1241 sub

lemma nominal : pb (nom (jobGate k l) (cal.write k)) 1 :=
  ⟨sub_power, ⟨_, qstd, .of_forall (isPoly_nom ..)⟩, (result j).nom_unit⟩

lemma chart_jet : pb (j2 (tvy k l)) 1 :=
  let p := (ArenaOK.laws j).tvy_poly
  (p.prodMk (.pi sub_power fun (i : Fin 4) => p.pd i)).prodMk
    (.pi sub_power fun (i : Fin 4) => .pi sub_power fun (i' : Fin 4) => (p.pd i').pd i)

lemma top_poly : pb (topPass k l) 1 :=
  pass_poly (chart_jet j) (nominal j)

lemma size_h : h k ≐[sub] hh := by
  change cal.h (cal.yearOfStack k) ≐[sub] hh
  ugrow [j.year.2.2, level_le_sub]

lemma h_cost : Cost 1 (h k) := by
  apply Cost.of_real
  simpa only [Real.rpow_one] using (size_h j).1

omit j in
lemma at_a {s : Hy Stencil} {r : Hy ℝ} (hs : Cost r s) (i j : Fin 4) :
    Cost r (s.a i j) :=
  through (cell i j) (first (first hs))

omit j in
lemma at_m {s : Hy Stencil} {r : Hy ℝ} (hs : Cost r s) (i : Fin 4) :
    Cost r (s.m i) :=
  through (ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ) (first (second hs))

section
variable {m : Hy Fld} (hm : ReadCost 0 m)
include hm

lemma new_poly : pb (newPass k l m) 1 :=
  pass_poly (chart_jet j)
    ⟨sub_power, ⟨_, qstd, .of_forall (isPoly_vary ..)⟩, (result j).vary_unit hm⟩

lemma layer_poly : pb (layer k l m) 1 :=
  let p := new_poly j hm
  let c : pb (fun _ : V 4 => h k) 1 :=
    .const sub_power ((h_cost j).mono (by upar)).bound_one
  ((top_poly j).map trim).add (bil₁ (lsmul ℝ ℝ) c p)

lemma stencil_poly : pb (stencil k l m) 1 :=
  (layer_poly j hm).comp (ArenaOK.laws j).back_poly

lemma stencil_err {p : Hy (V 4)} (hp : Cost 0 p) :
    Cost 1 (stencil k l m p - trim (topPass k l (back k l p))) := by
  have hx := (ArenaOK.laws j).back_poly.val hp.bound_one
  exact ((h_cost j).smul_right (.of_one ((new_poly j hm).val hx))).of_eq
    (.of_forall (add_sub_cancel_left ..))

lemma stencil_zero :
    Cost 1 (stencil k l m 0 - trim (topPass k l 0)) :=
  (stencil_err j hm .zero).congr ((ArenaOK.laws j).back_zero.mono fun h => by rw [h])

lemma weak {p : Hy (V 4)} (hp : Cost 0 p) (i : Fin 4) (hi : i ≠ 0) :
    Cost 1 ((stencil k l m p).a 1 i) ∧ Cost 1 ((stencil k l m p).a i 1) := by
  have e (r c : Fin 4) (hc : (r = 1 ∧ c ≠ 0) ∨ (c = 1 ∧ r ≠ 0)) :
      Cost 1 ((stencil k l m p).a r c) := by
    have t : Cost 1 ((stencil k l m p).a r c - (trim (topPass k l (back k l p))).a r c) :=
      at_a (stencil_err j hm hp) r c
    simpa only [trim_a, ite_eq_left hc, sub_zero] using t
  exact ⟨e _ _ (.inl ⟨rfl, hi⟩), e _ _ (.inr ⟨rfl, hi⟩)⟩

lemma principal :
    Cost 1 ((stencil k l m 0).a 0 1 + (stencil k l m 0).a 1 0 - pmark k l) := by
  change Cost 1 (_ + _ - ((topPass k l 0).a 0 1 + (topPass k l 0).a 1 0))
  simp only [add_sub_add_comm]
  exact (at_a (stencil_zero j hm) 0 1).add (at_a (stencil_zero j hm) 1 0)

lemma mixed_err : Cost 1 ((stencil k l m 0).m 1 - rmark k l) :=
  at_m (stencil_zero j hm) 1

end

end

/-! ## Accuracy

We transport the strong gap from `Quad.Match` to a gap in the
nominal stencil. The ideal stencil at the writing gate (and its
whole patch) has the exact weak vanishing, by the optics. Hence
trimming is legal; the full stencil comparison will follow from
`Quad.CleanAgrees`.
-/

variable [BootPlan] [ColorsGloss]

def idealPass : Hy (ℤ → Lane → V 4 → Stencil) :=
  fun k l x =>
    let y := (jobCanvas k l).mark + x
    pass (j2 (jobRed k l).chart y) (linT (st k) y)

section

variable [Scale] [Fact Scale.Ok] {k : Hy ℤ} {l : Hy Lane} (j : Job k l)
include j

local notation "ca" => jobCanvas k l
local notation "rd" => jobRed k l

private theorem matched : Match (ca).mark (nom (jobGate k l) (cal.write k)) (linT (st k)) := by
  simpa only [scene, label] using! (result j).matched

variable {x : Hy (V 4)} (hx : Patch x)
include hx

local notation "X" => Canvas.mark ca + x

lemma chart_gap :
    JetAt sub 2 (hh ^ (200 * (A : ℝ)))
      (fun z => tvy k l z - (rd).chart ((ca).mark + z)) x := by
  have q := patch_q hx
  have r := red j
  simp only [tvy, RedFuse.chart, ← tx_sub]
  exact ((r.T.gap x q).prodMk
    (((r.V.gap x q).prodMk (r.Y.gap x q)).map (txCLE 2).toContinuousLinearMap)).map
      (txCLE 3).toContinuousLinearMap

lemma raw_cd : Ev (ContDiffAt ℝ 2 (tvy k l) x) :=
  ((tvy_poly j).contDiff 2).mono fun h => h.contDiffAt

lemma shifted_cd : Ev (ContDiffAt ℝ 2 (fun z => (rd).chart ((ca).mark + z)) x) := by
  filter_upwards [raw_cd j hx, (chart_gap j hx).cd] with _ a b
  simpa only [sub_sub_cancel] using a.sub b

lemma chart_diff : Ev (DifferentiableAt ℝ (rd).chart (X)) := by
  filter_upwards [shifted_cd j hx] with _ d
  have e : DifferentiableAt ℝ (fun z => (rd).chart ((ca).mark + z)) (X - (ca).mark) := by
    rw [add_sub_cancel_left]
    exact d.differentiableAt (by decide)
  simpa only [Function.comp_def, add_sub_cancel] using
    e.comp (f := fun z => z - (ca).mark) (X) (by fun_prop)

lemma nominal_gap :
    Cost (200 * A) (topPass k l x - idealPass k l x) := by
  refine pass_diff (by upar) (.of_one ((chart_jet j).val (patch_lim hx)))
    (.of_one ((nominal j).val (patch_lim hx))) ?_ (gap (matched j) hx)
  refine (jcost (chart_gap j hx)).congr ?_
  filter_upwards [raw_cd j hx, shifted_cd j hx] with _ a d
  refine (Laser.j2_sub a d).trans ?_
  have e : j2 (fun z => (rd).chart ((ca).mark + z)) x = j2 (rd).chart (X) := by
    simpa only [sub_neg_eq_add, add_comm _ (ca).mark] using jshift (rd).chart x (-(ca).mark)
  rw [e]

lemma patch_luster : Gloss.LusterRed (Gloss.field (st k) (X)) (rd) (X) :=
  ((ColorsGloss.gloss (live j).tiny).writes (gate_valid j) _).halo (halo j hx)

lemma trim_ideal : Ev (trim (idealPass k l x) = idealPass k l x) := by
  have h := patch_luster j hx
  filter_upwards [chart_diff j hx, h.isSymm, h.char, h.Y] with _ d a c y
  unfold idealPass
  dsimp only
  apply trim_self (pass_symm a _)
  intro i hi
  rw [pass_principal d, neg_eq_zero]
  fin_cases i
  · exact (hi rfl).elim
  · exact c
  · exact y 0
  · exact y 1

lemma trim_error : Cost (200 * A) (topPass k l x - trim (topPass k l x)) := by
  have e := nominal_gap j hx
  refine e.tri (Cost.symm ((through trim e).congr ?_))
  filter_upwards [trim_ideal j hx] with _ h
  rw [map_sub, h]

local notation "YB" => level YY

lemma ideal_units :
    ((idealPass k l x).a 0 1 + (idealPass k l x).a 1 0 ≐[YB] 1) ∧
      (idealPass k l x).m 1 ≐[YB] 1 := by
  have h := patch_luster j hx
  constructor
  · have e : Ev ((idealPass k l x).a 0 1 + (idealPass k l x).a 1 0 =
        -(2 * bil (Reduced.psym (Gloss.field (st k) (X)))
          (grad (rd).T (X)) (grad (rd).V (X)))) := by
      filter_upwards [chart_diff j hx, h.isSymm] with _ d a
      have s : (idealPass k l x).a.IsSymm := pass_symm a _
      rw [add_comm, s.apply, ← two_mul]
      dsimp only [idealPass]
      rw [pass_principal d, mul_neg]
      rfl
    ugrow [h.rate, e]
  · have e : Ev ((idealPass k l x).m 1 =
        -(2 * bil (Reduced.psym (Gloss.field (st k) (X))) (Pi.single 0 1) (grad (rd).V (X)))) := by
      filter_upwards [chart_diff j hx, h.isSymm] with _ d a
      exact pass_mixed d a 1
    ugrow [h.speed, e]

omit hx in
lemma units : (pmark k l ≐[YB] 1) ∧ rmark k l ≐[YB] 1 := by
  have u {a b : Hy ℝ} (hb : b ≐[YB] 1) (e : Cost (200 * A) (a-b)) : a ≐[YB] 1 := by
    ugrow [hb, e.strict (.const zero_lt_one) (by upar) (by upar) (.const _), level_le_sub]
  have i := ideal_units j Cost.zero
  have g := nominal_gap j Cost.zero
  refine ⟨u i.1 ?_, u i.2 (at_m g 1)⟩
  change Cost (200 * A) ((topPass k l 0).a 0 1 + (topPass k l 0).a 1 0 - _)
  simp only [add_sub_add_comm]
  exact (at_a g 0 1).add (at_a g 1 0)

omit hx in
lemma stencil_laws : StencilLaws k l :=
  ⟨(units j).1, (units j).2, arc j, stencil_poly j, weak j, principal j, mixed_err j⟩

variable {m : Hy Fld} (hm : ReadCost 0 m)
include hm

lemma layer_err :
    Cost (100 * A) (layer k l m x - stencil k l m (tvy k l x)) := by
  have z := patch_lim hx
  have a := ArenaOK.laws j
  exact ((layer_poly j hm).lip_one z (a.back_poly.val (a.tvy_poly.val z))).trans
    (a.left hx).symm.bound

variable [Clock] [Drum] [CleanAgrees] {n : Hy Fld} (hn : ValidN n)
    (hr : ReadsJob k l m n)
include hn hr

local notation "D" => 1.995 * (A : ℝ)
local notation "here" => Quad.clean (jobGate k l) (cal.write k) (h k)

lemma clean_err :
    Cost (D) (lc n (gateMark k l + x) - here m x) := by
  have e : Ev ((scene (jobGate k l) (cal.write k)).mark = gateMark k l) := by
    simp only [scene, label]
    exact mark_eq j
  refine (Cost.of_bound (CleanAgrees.approx j.write (valid j)
    (.of_forall (cal.h_pos _)) (size_h j) hm hn ?_ (patch_q hx))).congr
      (e.mono fun g => by rw [g]; rfl)
  intro z hz
  apply hr
  unfold Lim at hz ⊢
  exact .trans (.of_ev_eq (e.mono fun g => by dsimp only; rw [g]; rfl)) hz

lemma pass_err :
    Cost (D) (pass (j2 (tvy k l) x) (lc n (gateMark k l + x)) -
      stencil k l m (tvy k l x)) := by
  refine Cost.tri ?_ ((layer_err j hx hm).mono (by upar))
  have g := pass_poly (chart_jet j)
    (.const sub_power (clean_err j hx hm hn hr).bound)
  have e := Cost.of_bound (g.val (patch_lim hx))
  refine (e.add ((trim_error j hx).mono (by upar))).congr (.of_forall ?_)
  intro
  suffices ∀ (L : Op →ₗ[ℝ] Stencil) (p q r : Op) (c : ℝ),
      L (p - (q + c • r)) + (L q - trim (L q)) = L p - (trim (L q) + c • L r) from
    this (passL (j2 (tvy k l) x)) _ _ _ _
  intro L p q r c
  rw [map_sub, map_add, map_smul]
  abel

end

theorem stencil_ok [AnnualExec] [DeviceOK] : StencilOK where
  laws j :=
    letI : Fact Scale.Ok := ⟨j.year.ok⟩
    stencil_laws j
  comp j _ hl := stencil_comp j hl

theorem accurate [Clock] [Drum] [CleanAgrees] : StencilAccurate where
  agrees j _ _ hm hn hr _ _ _ _ hx he h hg := by
    have : Fact Scale.Ok := ⟨j.year.ok⟩
    have s := pass_err j hx hm hn hr
    simp only [add_sub_cancel] at s
    exact (error s he (raw_cd j hx) h hg).mono (by upar)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Write.Chamber.stencil_ok SmoothBranching.CPU.Write.Chamber.accurate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Chamber
