module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.NegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Differentiation and border calculation for the negative (Ci)

The mixed Hessian's determinant is normalized exactly using the ingress
Jacobian of the ray family. This pure calculation only assumes regularity
and stationarity.

Enlarge the Hessian into a bordered Jacobian by adding as columns the final
chart coordinate variations, and as rows (the "flank") the three readings
of label and transverse momentum at the start. Compute in two ways.

* Pull back along the critical family: in Jacobian terms a unit triangular
  shear on columns. The new determinant factors into the Hessian determinant
  and a three-by-three determinant obtained from ingress.
* Use block triangularity in a suitable ordering. The diagonal determinants,
  up to sign, give the product of the face Jacobians and all the short-phase
  Jacobians.

For ordering-independence we do the calculation with the coordinates
themselves as indices (no global enumeration is needed).

Also, differentiation lemmas for using the calculation, in particular with
a chain length that depends on the scale. The estimates here are pointwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Bichar Ultra Param Ch
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open _root_.Filter _root_.Matrix

namespace Border

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {f : (E → ℝ) → (E → ℝ)} {e : E → ℝ}

omit [DecidableEq E] in
lemma jac_pi {g : (I → ℝ) → E → ℝ} {t} (h : DifferentiableAt ℝ g t) (j i) :
    jacmat g t j i = pd i (fun t => g t j) t := by
  unfold jacmat pd
  rw [fderiv_apply h]; rfl

/-- For a curve (or higher dimensional plot) through a point, evaluate
the row restrictions of the Jacobian on its tangent. -/
lemma plot {c : (I → ℝ) → (E → ℝ)} {t : I → ℝ}
    {B : Type} [Fintype B] (r : B → E)
    (h : DifferentiableAt ℝ f e) (hc : DifferentiableAt ℝ c t) (he : c t = e)
    {g : (I → ℝ) → B → ℝ} (hg : (fun u b => f (c u) (r b)) =ᶠ[𝓝 t] g)
    (i : I) (b : B) :
    (jacmat f e * jacmat c t) (r b) i = jacmat g t b i := by
  subst e
  rw [← jacmat_comp h hc, ← hg.jacmat_eq]
  have d := h.comp t hc
  rw [jac_pi d]
  exact (jac_pi (differentiableAt_pi.mpr (fun j => differentiableAt_pi.mp d (r j))) b i).symm

omit [Fintype E] [DecidableEq E] [Fintype I] in
lemma jac_zero (t : I → ℝ) (w : E → ℝ) : jacmat (fun _ => w) t = 0 := by
  ext
  simp [jacmat, pd]

lemma block {B : Type} [Fintype B] (r : B → E) {c : I → E}
    (hc : Function.Injective c)
    (h : DifferentiableAt ℝ f e)
    (g : (I → ℝ) → B → ℝ)
    (hg : ∀ q, (∀ j, j ∉ Set.range c → q j = e j) → f q ∘ r = g (q ∘ c)) (b i) :
    jacmat f e (r b) (c i) = jacmat g (e ∘ c) b i := by
  let p (z : I → ℝ) := Function.extend c z e
  let t := e ∘ c
  have on z i : p z (c i) = z i := hc.extend_apply ..
  have off z j (hj : j ∉ Set.range c) : p z j = e j := Function.extend_apply' _ _ _ hj
  have pe : p t = e := by
    funext j
    by_cases h : j ∈ Set.range c
    · obtain ⟨i, rfl⟩ := h
      exact on _ _
    exact off _ _ h
  have d : DifferentiableAt ℝ p t := by
    refine differentiableAt_pi.mpr fun j => ?_
    by_cases h : j ∈ Set.range c
    · obtain ⟨i, rfl⟩ := h
      simp only [on]
      exact differentiableAt_apply _ _
    · simp_rw [off _ _ h]
      exact differentiableAt_const _
  have ep : (fun u b => f (p u) (r b)) =ᶠ[𝓝 t] g := .of_forall fun z => by
    simpa only [show p z ∘ c = z from funext (on z)] using! hg (p z) (off z)
  have jp j : jacmat p t j i = if j = c i then 1 else 0 := by
    rw [jac_pi d]
    by_cases h : j ∈ Set.range c
    · obtain ⟨k, rfl⟩ := h
      simp only [on, hc.eq_iff]
      have z := jac_pi (differentiableAt_id (𝕜 := ℝ) (x := t)) k i
      simpa only [jacmat_id, id_eq, one_apply] using z.symm
    · simp only [off _ _ h, ite_eq_right (show j ≠ c i from fun e => h ⟨i, e.symm⟩)]
      simp [pd]
  simpa only [mul_apply, jp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using plot r h d pe ep i b

/-- Triangular dependence in a given ordering of blocks. -/
lemma triangular {α : Type} [Fintype α] [DecidableEq α] (rk : α → ℕ)
    (rk_inj : Function.Injective rk)
    {J : α → Type} [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
    (row col : Sigma J → E) (hr : Function.Bijective row) (hc : Function.Bijective col)
    (h : DifferentiableAt ℝ f e)
    (g : ∀ a, (J a → ℝ) → (J a → ℝ))
    (hg : ∀ a q, (∀ b, rk b < rk a → ∀ i, q (col ⟨b, i⟩) = e (col ⟨b, i⟩)) →
      f q ∘ row ∘ Sigma.mk a = g a (q ∘ col ∘ Sigma.mk a)) :
    |(jacmat f e).det| = ∏ a : α, |(jacmat (g a) (e ∘ col ∘ Sigma.mk a)).det| := by
  let R a := row ∘ Sigma.mk a
  let C a := col ∘ Sigma.mk a
  have ci a : Function.Injective (C a) := hc.1.comp sigma_mk_injective
  have disj {a b} (h : rk a < rk b) (i) : C a i ∉ Set.range (C b) := by
    rintro ⟨j, e⟩
    exact h.ne (congrArg (rk ∘ Sigma.fst) (hc.1 e).symm)

  let M := (jacmat f e).submatrix row col
  have hm : |M.det| = |(jacmat f e).det| :=
    abs_det_submatrix_equiv_equiv (Equiv.ofBijective _ hr) (Equiv.ofBijective _ hc) _
  let : LinearOrder α := LinearOrder.lift' (fun a => OrderDual.toDual (rk a)) rk_inj
  have tri : BlockTriangular M Sigma.fst := by
    rintro ⟨a, i⟩ ⟨b, j⟩ (hab : rk a < rk b)
    have ec : jacmat f e (R a i) (C b j) = 0 := by
      rw [block (R a) (ci b) h (fun _ => g a (e ∘ C a)) _ i j, jac_zero]
      · rfl
      intro q hq
      exact (hg a q (fun c hc i => hq _ (disj (hc.trans hab) i))).trans
        (congrArg (g a) (funext fun i => hq _ (disj hab i)))
    exact ec
  rw [← hm, tri.det_fintype, Finset.abs_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  let ρ : J a ≃ {i : Sigma J // i.fst = a} := Equiv.ofBijective (fun i => ⟨⟨a, i⟩, rfl⟩)
    ⟨fun _ _ h => sigma_mk_injective (congrArg Subtype.val h), by
      rintro ⟨⟨b, i⟩, (rfl : b = a)⟩
      exact ⟨i, rfl⟩⟩
  have eq : (M.toSquareBlock Sigma.fst a).submatrix ρ ρ = jacmat (g a) (e ∘ C a) := by
    ext i j
    exact block (R a) (ci a) h (g a) (fun q hq => hg a q (fun b hb i => hq _ (disj hb i))) i j
  rw [← det_submatrix_equiv_self ρ, eq]

open Sum in
lemma slice {F : ((E ⊕ I) → ℝ) → ((E ⊕ I) → ℝ)}
    {z : (E ⊕ I) → ℝ} (h : DifferentiableAt ℝ F z)
    {c : (I → ℝ) → ((E ⊕ I) → ℝ)} {t : I → ℝ} (hc : DifferentiableAt ℝ c t)
    (hz : c t = z) (hid : ∀ x, c x ∘ inr = x)
    (g : (I → ℝ) → (I → ℝ))
    (hg : ∀ᶠ x in 𝓝 t, F (c x) ∘ inl = 0 ∧ F (c x) ∘ inr = g x) :
    (jacmat F z).det = (jacmat (fun y => F (Sum.elim y (z ∘ inr)) ∘ inl) (z ∘ inl)).det *
      (jacmat g t).det := by
  let A := jacmat (fun y => F (Sum.elim y (z ∘ inr)) ∘ inl) (z ∘ inl)
  let B := (jacmat F z).submatrix inr inl
  let D := (jacmat c t).submatrix inl id
  let T : Matrix (E ⊕ I) (E ⊕ I) ℝ := fromBlocks 1 D 0 1
  have ll i j : T i (inl j) = if i = inl j then 1 else 0 := by cases i <;> simp [T, one_apply]
  have rr i j : T i (inr j) = jacmat c t i j := by
    rcases i with i|i
    · rfl
    · rw [jac_pi hc]
      simp only [show (fun x => c x (inr i)) = (fun x => x i)
        from funext fun x => congrFun (hid x) i]
      change (1 : Matrix I I ℝ) i j = _
      rw [← jacmat_id (z := t), jac_pi differentiableAt_id]; rfl
  have eq : jacmat F z * T = fromBlocks A 0 B (jacmat g t) := by
    ext i j
    rcases j with j|j
    · simp only [mul_apply, ll, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rcases i with i|i
      · refine block inl inl_injective h _ ?_ i j
        intro q hq
        have e : Sum.elim (q ∘ inl) (z ∘ inr) = q := by
          funext j
          rcases j with j|j
          · rfl
          · exact (hq (inr j) (by simp)).symm
        rw [e]
      · rfl
    · simp only [mul_apply, rr]
      rw [← mul_apply]
      rcases i with i|i
      · rw [plot inl h hc hz (g := fun _ => 0) (hg.mono fun _ => And.left), jac_zero]
        rfl
      · exact plot inr h hc hz (g := g) (hg.mono fun _ => And.right) j i
  have td : T.det = 1 := by rw [show T = fromBlocks 1 D 0 1 from rfl,
    det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  rw [← mul_one (jacmat F z).det, ← td, ← det_mul, eq, det_fromBlocks_zero₁₂]

end Border

namespace Negative
variable {n : ℕ}

def target (z : W) := sp (pose z).2

def vary (z : W) (v : V 3) := repack (z .q) ((pose z).1, tx ((pose z).2 0) v)

@[local simp] lemma vary_self (z : W) : vary z (target z) = z := by simp [vary, target]

@[local simp] lemma pose_vary (z : W) (v : V 3) :
    pose (vary z v) = ((pose z).1, tx ((pose z).2 0) v) := pose_repack ..

lemma vary_q (z : W) (v : V 3) : vary z v .q = z .q := rfl

lemma vary_dst (z : W) (v : V 3) : vary z v (.dst 0) = z (.dst 0) := rfl

lemma diff_vary (z : W) (v : V 3) : DifferentiableAt ℝ (vary z) v := by
  exact repackCLE.differentiableAt.comp v ((differentiableAt_const _).prodMk
    ((differentiableAt_const _).prodMk ((txCLE _).differentiableAt.comp v
      ((differentiableAt_const _).prodMk differentiableAt_id))))

/-- Chart coordinates at source. -/
def seat (z : W) (u : ℝ) := tx u (sp (pose z).1)

abbrev Ext (n : ℕ) := Ix n ⊕ Fin 3
abbrev Sheet (n : ℕ) := Ext n → ℝ

variable (N : Negative n) (z : W)

def LJac (u : ℝ) := jacmat (N.src.pos (z (.src 0))) (seat z u)

def RJac := jacmat (N.dst.pos (z (.dst 0))) (target z)

def lip (y : Y n) := y.k 0 ᵥ* N.LJac z (y .u)

/-- Explicit gradient (see `Regular.grad`). -/
def temperature (y : Y n) : Y n
  | .inl _ => z .q - N.lip z y 0
  | .inr (.inl (i, a)) => (N.pred z y i - N.x z y i) a
  | .inr (.inr (i, a)) => (N.p z y i - y.k (i+1)) a

def flank (y : Y n) := tx (y .u) (-sp (N.lip z y))

open Sum in
/-- Output with flank rows adjoined, varying the terminal spatial coordinate. -/
def sheet (e : Sheet n) : Sheet n :=
  let w := vary z (e ∘ inr)
  let y := e ∘ inl
  Sum.elim (N.temperature w y) (N.flank w y)

def joint (i : ℕ) (xk : V 3 × V 3) : ℝ :=
  N.S (N.time z i) (N.time z (i+1)) xk.1 xk.2

def atPair (y : Y n) (i : ℕ) := (N.x z y (i+1), y.k i)

structure Regular (y : Y n) : Prop where
  src : ContDiffAt ℝ 2 (N.src.pos (z (.src 0))) (seat z (y .u))
  dst : ContDiffAt ℝ 2 (N.dst.pos (z (.dst 0))) (target z)
  slot (i) : i ≤ n → ContDiffAt ℝ 2 (N.joint z i) (N.atPair z y i)

@[local simp] lemma time_vary (v : V 3) (i) : N.time (vary z v) i = N.time z i := rfl

@[local simp] lemma lip_vary (v : V 3) (y) : N.lip (vary z v) y = N.lip z y := rfl

@[local simp] lemma left_vary (v : V 3) : N.left (vary z v) = N.left z := rfl

lemma right_vary (v : V 3) : N.right (vary z v) = N.dst.pos (z (.dst 0)) v := by
  simp [right, vary_dst]

def Ξ (i : ℕ) (xk : V 3 × V 3) := Band.y N.S (N.time z i) (N.time z (i+1)) xk.1 xk.2

def Kout (i : ℕ) (xk : V 3 × V 3) := Band.p N.S (N.time z i) (N.time z (i+1)) xk.1 xk.2

namespace Regular
variable {N z} {y : Y n} (h : Regular N z y)
include h

lemma dleft : DifferentiableAt ℝ (N.left z) (y .u) :=
  (h.src.differentiableAt (by decide)).comp _
    ((txCLE _).differentiableAt.comp _ (differentiableAt_id.prodMk (differentiableAt_const _)))

lemma dlip : DifferentiableAt ℝ (N.lip z) y := by
  refine differentiableAt_pi.mpr fun a => ?_
  have k : DifferentiableAt ℝ (fun y : Y n => y.k 0) y := by
    unfold Y.k
    simp only [dite_eq_left (Nat.zero_lt_succ _)]
    exact differentiableAt_pi.mpr fun _ => differentiableAt_apply _ _
  refine k.dotProduct ?_
  change DifferentiableAt ℝ (fun y : Y n =>
    fderiv ℝ (N.src.pos _) (seat z (y .u)) (Pi.single a 1)) y
  exact (((h.src.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).comp y
    ((txCLE _).differentiableAt.comp y ((differentiableAt_apply _ _).prodMk
      (differentiableAt_const _)))).clm_apply (differentiableAt_const _)

lemma dΞ {i} (hi : i ≤ n) :
    DifferentiableAt ℝ (N.Ξ z i) (N.atPair z y i) := by
  let f (p : V 3 × V 3) (v) := N.joint z i (p.1, v)
  let g (p : V 3 × V 3) := p.2
  let p := N.atPair z y i
  have u : ContDiffAt ℝ 2 (Function.uncurry f) (p, g p) :=
    (h.slot _ hi).comp (p, g p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have d := (u.fderiv (g := g) (m := 1) contDiffAt_snd le_rfl).differentiableAt one_ne_zero
  exact differentiableAt_pi.mpr fun a => d.clm_apply (differentiableAt_const (Pi.single a 1))

lemma dKout {i} (hi : i ≤ n) :
    DifferentiableAt ℝ (N.Kout z i) (N.atPair z y i) := by
  let f (p : V 3 × V 3) (v) := N.joint z i (v, p.2)
  let g (p : V 3 × V 3) := p.1
  let p := N.atPair z y i
  have u : ContDiffAt ℝ 2 (Function.uncurry f) (p, g p) :=
    (h.slot _ hi).comp (p, g p) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have d := (u.fderiv (g := g) (m := 1) contDiffAt_fst le_rfl).differentiableAt one_ne_zero
  exact differentiableAt_pi.mpr fun a => d.clm_apply (differentiableAt_const (Pi.single a 1))

omit h in
lemma dk (i : ℕ) : DifferentiableAt ℝ (fun y => Y.k y i) y := by
  unfold Y.k
  by_cases l : i < n+1
  · simp only [dite_eq_left l]
    exact differentiableAt_pi.mpr fun _ => differentiableAt_apply _ _
  · simp only [dite_eq_right l]; exact differentiableAt_const _

lemma dx' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {v : E → V 3} {g : E → Y n} (hv : DifferentiableAt ℝ v u)
    (hg : DifferentiableAt ℝ g u) (ve : v u = target z) (ge : g u = y) (i : ℕ) :
    DifferentiableAt ℝ (fun a => N.x (vary z (v a)) (g a) i) u := by
  subst y
  simp only [x, left_vary, right_vary]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact h.dleft.comp (f := fun a => g a .u) (g := N.left z) u (differentiableAt_pi.mp hg .u)
  simp only [ite_eq_right hi]
  by_cases l : i - 1 < n
  · simp only [dite_eq_left l]
    exact differentiableAt_pi.mpr fun _ => differentiableAt_pi.mp hg _
  simp only [dite_eq_right l]
  exact (ve.symm ▸ h.dst.differentiableAt (by decide) :
    DifferentiableAt ℝ (N.dst.pos _) (v u)).comp u hv

lemma dx (i : ℕ) : DifferentiableAt ℝ (fun w => N.x z w i) y := by
  simpa only [vary_self, id_eq] using
    h.dx' (differentiableAt_const _) differentiableAt_id rfl rfl i

lemma dphase : DifferentiableAt ℝ (N.phase z) y := by
  refine ((differentiableAt_apply _ _).const_mul _).add
    (.fun_sum fun i hi => ?_)
  have d := (h.slot i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).differentiableAt (by decide)
  exact (d.comp y ((h.dx (i+1)).prodMk (dk i))).sub ((h.dx i).dotProduct (dk i))

open Sum in
lemma dsheet : DifferentiableAt ℝ (N.sheet z) (Sum.elim y (target z)) := by
  let e := Sum.elim y (target z)
  let g (e : Sheet n) := e ∘ inl
  let v (e : Sheet n) := e ∘ inr
  let w (q) := vary z (v q)
  let m i q := N.atPair (w q) (g q) i
  have dv : DifferentiableAt ℝ v e := differentiableAt_pi.mpr fun _ => differentiableAt_apply _ _
  have dg : DifferentiableAt ℝ g e := differentiableAt_pi.mpr fun _ => differentiableAt_apply _ _
  have p := h.dlip.comp e dg
  have x := h.dx' dv dg rfl rfl
  have dm i : DifferentiableAt ℝ (m i) e := (x (i+1)).prodMk ((dk i).comp e dg)
  have me i : m i e = N.atPair z y i := by change N.atPair (vary z (target z)) y i = _; rw [vary_self]
  refine differentiableAt_pi.mpr ?_
  rintro (j|b)
  · change DifferentiableAt ℝ (fun q => N.temperature (w q) (g q) j) e
    refine Ix.cases j ((differentiableAt_const (z .q)).sub (differentiableAt_pi.mp p 0))
      (fun i a => ?_) (fun i a => ?_)
    · have d := h.dΞ (Nat.lt_succ_iff.mp i.isLt)
      rw [← me] at d
      exact differentiableAt_pi.mp ((d.comp e (dm i)).sub (x i)) a
    · have d := h.dKout i.isLt.le
      rw [← me] at d
      exact differentiableAt_pi.mp ((d.comp e (dm i)).sub ((dk (i+1)).comp e dg)) a
  · change DifferentiableAt ℝ (fun q => tx (g q .u) (-sp ((N.lip z ∘ g) q)) b) e
    refine Fin.cases (differentiableAt_pi.mp dg _) (fun i => ?_) b
    simp only [tx_succ]
    exact (differentiableAt_pi.mp p i.succ).neg

omit h in
lemma lip_zero_of (d₀ : DifferentiableAt ℝ (N.src.pos (z (.src 0))) (seat z (y .u))) :
    N.lip z y 0 = deriv (N.left z) (y .u) ⬝ᵥ y.k 0 := by
  have g : HasDerivAt (seat z) (Pi.single 0 1) (y .u) := by
    refine hasDerivAt_pi.mpr ?_
    intro a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [seat, tx_zero, Pi.single_eq_same]
      exact hasDerivAt_id' _
    · simp only [seat, tx_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      exact hasDerivAt_const _ _
  have d := d₀.hasFDerivAt.comp_hasDerivAt _ g
  have e : deriv (N.left z) (y .u) = fun i => N.LJac z (y .u) i 0 := d.deriv
  rw [e, dotProduct_comm]; rfl

lemma lip_zero : N.lip z y 0 = deriv (N.left z) (y .u) ⬝ᵥ y.k 0 :=
  lip_zero_of (h.src.differentiableAt (by decide))

omit h in
private lemma pair_partial {f : V 3 × V 3 → ℝ} {x y : V 3}
    (d : DifferentiableAt ℝ f (x, y)) (v w : V 3) :
    fderiv ℝ f (x, y) (v, w) =
      (fun a => pd a (fun u => f (u, y)) x) ⬝ᵥ v + (fun a => pd a (fun t => f (x, t)) y) ⬝ᵥ w := by
  have l := d.hasFDerivAt.comp (f := fun u => (u, y)) x ((hasFDerivAt_id _).prodMk (hasFDerivAt_const y x))
  have r := d.hasFDerivAt.comp (f := fun v => (x, v)) y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id _))
  have lv : fderiv ℝ (fun u => f (u, y)) x v = fderiv ℝ f (x, y) (v, 0) :=
    DFunLike.congr_fun l.fderiv _
  have rw' : fderiv ℝ (fun t => f (x, t)) y w = fderiv ℝ f (x, y) (0, w) :=
    DFunLike.congr_fun r.fderiv _
  rw [show (v, w) = (v, 0) + (0, w) by simp, map_add, ← lv, ← rw',
      fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd, dotProduct_comm _ v, dotProduct_comm _ w]
  rfl

lemma variation {c : ℝ → Y n} {t : ℝ} (e : c t = y) {v} (dv : HasDerivAt c v t) :
    HasDerivAt (N.phase z ∘ c) (N.temperature z y ⬝ᵥ v) t := by
  subst y
  let X i r := N.x z (c r) i
  let K i r := (c r).k i
  let B i := N.pred z (c t) i - X i t
  let P i := N.p z (c t) i
  let A i := deriv (X i) t
  have dx i : HasDerivAt (X i) (A i) t := ((h.dx i).comp t dv.differentiableAt).hasDerivAt
  have du := hasDerivAt_pi.mp dv .u
  have dk (i : Fin (n+1)) : HasDerivAt (K i) (v.k i) t := by
    simp only [K, Y.k_idx]
    exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mp dv (.k i a)
  have ds (i : Fin (n+1)) : HasDerivAt (fun r => N.slot z i (c r))
      (B i ⬝ᵥ v.k i + P i ⬝ᵥ A (i+1) - K i t ⬝ᵥ A i) t := by
    have d : DifferentiableAt ℝ (N.joint z i) (X (i+1) t, K i t) :=
      (h.slot _ (Nat.lt_succ_iff.mp i.isLt)).differentiableAt (by decide)
    have d' := d.hasFDerivAt.comp_hasDerivAt (f := fun r => (X (i+1) r, K i r)) t
      ((dx (i+1)).prodMk (dk i))
    rw [pair_partial d] at d'
    change HasDerivAt _ (P i ⬝ᵥ A (i+1) + N.pred z (c t) i ⬝ᵥ v.k i) t at d'
    exact (d'.sub ((dx i).dotProduct (dk i))).congr_deriv (by
      rw [dotProduct_comm (A i)]
      simp only [B, sub_dotProduct]
      abel)
  have last : A (n+1) = 0 := by
    simp [A, X]
  have idx (i : Fin n) : A (i+1) = fun a => v (.x i a) := by
    simp only [A, X, x_idx]
    exact (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mp dv (.x i a)).deriv
  have left : A 0 = v .u • deriv (N.left z) (c t .u) := by
    simp only [A, X, x_zero]
    exact (h.dleft.hasDerivAt.scomp (h := fun r => c r .u) t du).deriv
  have ex : N.temperature z (c t) ⬝ᵥ v =
      (z .q - N.lip z (c t) 0) * v .u +
      ((∑ i : Fin (n+1), B i ⬝ᵥ v.k i) +
        ∑ i : Fin n, (P i - K (i+1) t) ⬝ᵥ A (i+1)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Y.k_idx, idx,
      Fintype.sum_unique]
    rfl
  simp only [phase, Function.comp_def, Finset.sum_range]
  refine ((du.const_mul _).add (HasDerivAt.fun_sum fun i _ => ds i)).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fin.sum_univ_succ (fun i => K i t ⬝ᵥ A i),
    Fin.sum_univ_castSucc (fun i => P i ⬝ᵥ A (i+1)), ex]
  have dot : K 0 t ⬝ᵥ A 0 = N.lip z (c t) 0 * v .u := by
    rw [left, dotProduct_smul, dotProduct_comm, h.lip_zero, mul_comm]
    rfl
  simp only [Fin.val_castSucc, Fin.val_last, last, dotProduct_zero, add_zero, Fin.val_zero,
    dot, Fin.val_succ, sub_dotProduct, Finset.sum_sub_distrib, sub_mul]
  abel

lemma grad : N.grad z y = N.temperature z y := by
  funext i
  let v : Y n := Pi.single i 1
  let c (t : ℝ) := y + t • v
  have e : c 0 = y := by simp [c]
  have d : HasDerivAt c v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have f := h.dphase.hasFDerivAt
  rw [← e] at f
  have g := (f.comp_hasDerivAt _ d).unique (h.variation e d)
  rw [e] at g
  simpa only [v, dotProduct_single, mul_one] using! g

lemma eventually : ∀ᶠ u in 𝓝 y, N.Regular z u := by
  have c : ContinuousAt (fun y : Y n => seat z (y .u)) y :=
    (txCLE _).continuous.continuousAt.comp (f := fun y : Y n => (y .u, sp (pose z).1))
      ((continuous_apply _).continuousAt.prodMk continuousAt_const)
  have u := c.eventually (h.src.eventually (by decide))
  have v (i : Fin (n+1)) :
      ∀ᶠ u in 𝓝 y, ContDiffAt ℝ 2 (N.joint z i) (N.atPair z u i) :=
    ((h.dx _).prodMk (dk _)).continuousAt.eventually
      ((h.slot _ (Nat.lt_succ_iff.mp i.isLt)).eventually (by decide))
  filter_upwards [u, eventually_all.mpr v] with _ hu hv
  exact ⟨hu, h.dst, fun i hi => hv ⟨i, Nat.lt_succ_iff.mpr hi⟩⟩

lemma jac : jacmat (N.temperature z) y = N.H z y :=
  Filter.EventuallyEq.jacmat_eq <| h.eventually.mono fun _ hu => hu.grad.symm

end Regular

/-! The second Jacobian calculation uses the block order u, k₀, x₁, k₁, ...
(the final spatial block is in chart coordinates). -/

namespace Blocks
open Sum

abbrev Name (n : ℕ) := Unit ⊕ Fin (n+1) ⊕ Fin (n+1)

def rank : Name n → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i * 2 + 1
  | .inr (.inr i) => i * 2 + 2

lemma inj : Function.Injective (rank (n := n)) := by
  rintro (_|i|i) (_|j|j)
  all_goals simp only [rank]; intro e
  all_goals first | rfl | omega | rw [show i = j by omega]

def J : Name n → Type
  | .inl _ => Unit
  | .inr _ => Fin 3

instance : ∀ a : Name n, Fintype (J a)
  | .inl _ => inferInstanceAs (Fintype Unit)
  | .inr _ => inferInstanceAs (Fintype (Fin 3))

instance : ∀ a : Name n, DecidableEq (J a)
  | .inl _ => inferInstanceAs (DecidableEq Unit)
  | .inr _ => inferInstanceAs (DecidableEq (Fin 3))

def colX (i : Fin (n+1)) (a : Fin 3) : Ext n :=
  Fin.lastCases (.inr a) (fun j => .inl (.x j a)) i

def rowK (i : Fin (n+1)) (a : Fin 3) : Ext n :=
  Fin.cases (Fin.cases (.inl .u) (fun b => .inr b.succ) a)
    (fun j => .inl (.x j a)) i

def col : Sigma (J (n := n)) → Ext n
  | ⟨.inl _, _⟩ => .inl .u
  | ⟨.inr (.inl i), a⟩ => .inl (.k i a)
  | ⟨.inr (.inr i), a⟩ => colX i a

def row : Sigma (J (n := n)) → Ext n
  | ⟨.inl _, _⟩ => .inr 0
  | ⟨.inr (.inl i), a⟩ => rowK i a
  | ⟨.inr (.inr i), a⟩ => .inl (.k i a)

lemma cards : Fintype.card (Sigma (J (n := n))) = Fintype.card (Ext n) := by
  have a (u) : Fintype.card (J (n := n) (.inl u)) = 1 := rfl
  have b (s) : Fintype.card (J (n := n) (.inr s)) = 3 := Fintype.card_fin _
  simp [Name, Ext, a, b]
  omega

lemma col_bij : Function.Bijective (col (n := n)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, cards⟩
  rintro (i|a)
  · refine Ix.cases i ⟨⟨.inl (), ()⟩, rfl⟩
      (fun j b => ⟨⟨.inr (.inl j), b⟩, rfl⟩)
      (fun j b => ⟨⟨.inr (.inr j.castSucc), b⟩, by simp [col, colX]⟩)
  · exact ⟨⟨.inr (.inr (Fin.last n)), a⟩, by simp [col, colX]⟩

lemma row_bij : Function.Bijective (row (n := n)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, cards⟩
  rintro (i|a)
  · refine Ix.cases i ⟨⟨.inr (.inl 0), (0:Fin 3)⟩, rfl⟩
      (fun j b => ⟨⟨.inr (.inr j), b⟩, rfl⟩)
      (fun j b => ⟨⟨.inr (.inl j.succ), b⟩, by simp [row, rowK]⟩)
  · exact Fin.cases ⟨⟨.inl (), ()⟩, rfl⟩
      (fun b => ⟨⟨.inr (.inl 0), b.succ⟩, by simp [row, rowK]⟩) a

def shape (i : Fin (n+1)) : V 3 → V 3 :=
  Fin.lastCases (N.dst.pos (z (.dst 0))) (fun _ => id) i

variable (y : Y n)

def g0 (v : V 3) := Pi.single 0 (z .q) - v ᵥ* N.LJac z (y .u)

def gK (i : Fin (n+1)) (v : V 3) : V 3 :=
  Fin.cases (g0 N z y v) (fun j => N.p z y j - v) i

def gX (i : Fin (n+1)) (v : V 3) : V 3 :=
  N.Ξ z i (shape N z i v, y.k i) - N.x z y i

def g : ∀ a : Name n, (J a → ℝ) → (J a → ℝ)
  | .inl _ => id
  | .inr (.inl i) => gK N z y i
  | .inr (.inr i) => gX N z y i

def base : Sheet n := Sum.elim y (target z)

variable {N z y}

-- Sheet readings

def X (N : Negative n) (z : W) (q : Sheet n) :=
  N.x (vary z (q ∘ inr)) (q ∘ inl)

lemma readX (q : Sheet n) (i : Fin (n+1)) :
    X N z q (i+1) = shape N z i (q ∘ colX i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have e : colX (Fin.last n) = inr := by funext; simp [colX]
    simp [X, right_vary, shape, e]
  · simp [X, shape]
    funext
    simp [colX]

lemma baseX (i : ℕ) : X N z (base z y) i = N.x z y i := by
  change N.x (vary z (target z)) y i = _
  rw [vary_self]

def Prior (z : W) (y : Y n) (q : Sheet n) (m : ℕ) : Prop :=
  ∀ b, rank b < m → ∀ i, q (col ⟨b, i⟩) = base z y (col ⟨b, i⟩)

variable {q : Sheet n} {m : ℕ}

lemma Prior.u (h : Prior z y q m) (hm : 0 < m) : q (.inl .u) = y .u :=
  h (.inl ()) hm ()

lemma Prior.x (h : Prior z y q m) (i : ℕ) (hi : i ≤ n+1) (hm : i * 2 < m) :
    X N z q i = N.x z y i := by
  rcases i with _ | i
  · rw [X, x_zero, left_vary, x_zero, Function.comp_apply, h.u (by omega)]
  let j : Fin (n+1) := ⟨i, hi⟩
  rw [← baseX]
  change X N z q (j+1) = X N z (base z y) (j+1)
  rw [readX, readX]
  exact congrArg _ (funext (h (.inr (.inr j)) (by simp [rank, j]; omega)))

lemma Prior.k (h : Prior z y q m) (i : Fin (n+1)) (hm : i * (2:ℕ) + 1 < m) :
    Y.k (q ∘ inl) i = y.k i := by
  rw [Y.k_idx, Y.k_idx]
  exact funext (h (.inr (.inl i)) hm)

lemma readK0 (h : Prior z y q 1) (a : Fin 3) :
    N.sheet z q (rowK 0 a) =
      g0 N z y (Y.k (q ∘ inl) 0) a := by
  have l : N.lip z (q ∘ inl) = Y.k (q ∘ inl) 0 ᵥ* N.LJac z (y .u) := by
    rw [lip, Function.comp_apply, h.u Nat.zero_lt_one]
  refine Fin.cases ?_ (fun b => ?_) a
  · change z .q - N.lip z (q ∘ inl) 0 = _
    simp [g0, l]
  · have r : rowK (0 : Fin (n+1)) b.succ = .inr b.succ := by simp [rowK]
    rw [r]
    change N.flank z (q ∘ inl) b.succ = _
    simp [flank, sp_apply, g0, l]

lemma readK (i : Fin (n+1)) (h : Prior z y q ((i:ℕ)*2+1)) (a : Fin 3) :
    N.sheet z q (rowK i a) =
      gK N z y i (Y.k (q ∘ inl) i) a := by
  revert h
  refine Fin.cases (fun h => readK0 h a) (fun j h => ?_) i
  simp only [gK, rowK, Fin.cases_succ]
  change (N.Kout z j (X N z q (j+1), Y.k (q ∘ inl) j) - Y.k (q ∘ inl) j.succ) a = _
  have e : Y.k (q ∘ inl) j = y.k j := h.k j.castSucc (by simp)
  rw [h.x _ (by omega) (by simp), e]
  rfl

lemma read (a : Name n) (q : Sheet n) (h : Prior z y q (rank a)) :
    N.sheet z q ∘ row ∘ Sigma.mk a = g N z y a (q ∘ col ∘ Sigma.mk a) := by
  funext j
  rcases a with _|i|i
  · rfl
  · have e := readK (N := N) i h j
    rw [Y.k_idx] at e
    exact e
  · change (N.Ξ z i (X N z q (i+1), Y.k (q ∘ inl) i) - X N z q i) j = _
    rw [readX, h.k _ (by simp [rank]), h.x _ (by omega) (by simp [rank])]
    rfl

lemma jac_mulVec (M : Mat 3 3) (x : V 3) : jacmat (M *ᵥ ·) x = M := by
  let L := M.toLin'.toContinuousLinearMap
  ext i j
  change fderiv ℝ L x (Pi.single j 1) i = _
  rw [L.fderiv]
  change (M *ᵥ Pi.single j 1) i = _
  rw [mulVec_single_one]; rfl

lemma jac_sub (f : V 3 → V 3) (x c : V 3) :
    jacmat (fun v => f v - c) x = jacmat f x := by
  ext
  simp only [jacmat_apply, pd]
  rw [fderiv_sub_const]

lemma det_sub (f : V 3 → V 3) (x c : V 3) :
    |(jacmat (fun v => c - f v) x).det| = |(jacmat f x).det| := by
  have e : jacmat (fun v => c - f v) x = -jacmat f x := by
    ext
    simp only [jacmat_apply, pd]
    rw [fderiv_const_sub]; rfl
  rw [e, det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

variable (N z y)

def factor (a : Name n) := |(jacmat (g N z y a) (base z y ∘ col ∘ Sigma.mk a)).det|

lemma factor_K0 :
    factor N z y (.inr (.inl 0)) = |(N.LJac z (y .u)).det| := by
  change |(jacmat (g0 N z y) _).det| = _
  unfold g0
  simp_rw [← mulVec_transpose]
  erw [det_sub, jac_mulVec, det_transpose]

lemma factor_Ks (j : Fin n) :
    factor N z y (.inr (.inl j.succ)) = 1 := by
  have e : gK N z y j.succ = fun v => N.p z y j - id v := by funext; simp [gK]
  change |(jacmat (gK N z y j.succ) _).det| = _
  erw [e, det_sub id, jacmat_id, det_one, abs_one]

lemma det_fderiv (f : V 3 → V 3) (x : V 3) :
    (jacmat f x).det = (fderiv ℝ f x).det := by
  let l := (fderiv ℝ f x).toLinearMap
  have e : jacmat f x = LinearMap.toMatrix' l := by
    ext; rw [LinearMap.toMatrix'_apply]; rfl
  rw [e, LinearMap.det_toMatrix']

def shapeJac (i : Fin (n+1)) := |(jacmat (shape N z i) (base z y ∘ colX i)).det|

lemma prod_shapeJac : ∏ i, shapeJac N z y i = |(N.RJac z).det| := by
  have hi (j : Fin n) : shapeJac N z y j.castSucc = 1 := by simp [shapeJac, shape, jacmat_id]
  have e : colX (Fin.last n) = inr := by funext; simp [colX]
  rw [Fin.prod_univ_castSucc]
  simp only [hi, Finset.prod_const_one, one_mul]
  simp only [shapeJac, e, shape, Fin.lastCases_last]
  rfl

lemma factor_X (h : N.Regular z y) (i : Fin (n+1)) :
    factor N z y (.inr (.inr i)) = N.jac z y i ^ 2 * shapeJac N z y i := by
  have d (i) : DifferentiableAt ℝ (shape N z i) (base z y ∘ colX i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : colX (Fin.last n) = inr := by funext; simp [colX]
      simp only [shape, Fin.lastCases_last, e]
      exact h.dst.differentiableAt (by decide)
    · simp only [shape, Fin.lastCases_castSucc]
      exact differentiableAt_id
  let f x := N.Ξ z i (x, y.k i)
  have e : shape N z i (base z y ∘ colX i) = N.x z y (i+1) := by rw [← readX, baseX]
  have df : DifferentiableAt ℝ f (shape N z i (base z y ∘ colX i)) := by
    rw [e]
    exact (h.dΞ (Nat.lt_succ_iff.mp i.isLt)).comp
      (f := fun x => (x, y.k i)) (g := N.Ξ z i) (N.x z y (i+1))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have J : N.jac z y i ^ 2 = |(jacmat f (N.x z y (i+1))).det| := by
    rw [det_fderiv]
    exact Real.sq_sqrt (abs_nonneg _)
  change |(jacmat (fun v => (f ∘ shape N z i) v - N.x z y i) (base z y ∘ colX i)).det| = _
  rw [jac_sub (f ∘ _), jacmat_comp df (d i), det_mul, abs_mul, e, J]
  rfl

lemma sheet_det (h : N.Regular z y) :
    |(jacmat (N.sheet z) (base z y)).det| =
      |(N.LJac z (y .u)).det| *
      ((∏ i ∈ Finset.range (n+1), N.jac z y i)^2 * |(N.RJac z).det|) := by
  have u : factor N z y (.inl ()) = 1 := by
    change |(jacmat (id : (Unit → ℝ) → _) _).det| = _
    erw [jacmat_id, det_one, abs_one]
  trans ∏ a, factor N z y a
  · exact Border.triangular rank inj row col row_bij col_bij h.dsheet
      (g N z y) (fun a q h => read a q h)
  · rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sum_type,
      Fin.prod_univ_succ, factor_K0, Finset.prod_range]
    simp only [show (default : Unit) = () from rfl, u, one_mul, factor_Ks, Finset.prod_const_one,
      mul_one, factor_X _ _ _ h, Finset.prod_mul_distrib, prod_shapeJac, Finset.prod_pow]

end Blocks

private lemma jac_diag (f : V 3 → V 3) (x : V 3) (d : V 3) (hd : ∀ i, d i ≠ 0) :
    jacmat ((diagonal d *ᵥ ·) ∘ f) x = diagonal d * jacmat f x := by
  have D (M : Mat 3 3) (x : V 3) : DifferentiableAt ℝ (M *ᵥ ·) x :=
    M.toLin'.toContinuousLinearMap.differentiableAt
  by_cases h : DifferentiableAt ℝ f x
  · rw [jacmat_comp (D _ _) h, Blocks.jac_mulVec]
  have g : ¬DifferentiableAt ℝ ((diagonal d *ᵥ ·) ∘ f) x := by
    intro hg
    have u := (D (diagonal d⁻¹) _).comp x hg
    have e : (diagonal d⁻¹ *ᵥ ·) ∘ (diagonal d *ᵥ ·) ∘ f = f := by
      funext y i
      simp [mulVec_diagonal, hd]
    exact h (e ▸ u)
  have z (g : V 3 → V 3) (h : ¬DifferentiableAt ℝ g x) : jacmat g x = 0 := by
    ext
    rw [jacmat_apply, pd, fderiv_zero_of_not_differentiableAt h]
    rfl
  rw [z _ g, z _ h, mul_zero]

variable {N z} {b : Bow}

lemma center_k (i : ℕ) (hi : i ≤ n) :
    (N.center z b).k i = z .q • (b.path (pose z) (N.time z i)).2 := Y.k_tab hi ..

lemma center_start (src : b.src = N.src) :
    (N.center z b).k 0 = z .q • (b.start (pose z)).2 := by
  rw [center_k 0 (Nat.zero_le _),
    show N.time z 0 = b.l (pose z) by rw [Bow.l, src, time_zero]; rfl,
    Bow.path, ray_self]

lemma lip_center (src : b.src = N.src) :
    N.lip z (N.center z b) =
      z .q • b.cot (pose z) (b.u (pose z)) (b.start (pose z)).2 := by
  rw [lip, center_start src, Bow.cot, src, smul_vecMul]
  rfl

private lemma flank_center (src : b.src = N.src) :
    N.flank z (N.center z b) =
      diagonal (tx 1 (fun _ => -z .q)) *ᵥ b.ingress (pose z) := by
  rw [flank, lip_center src, Bow.ingress]
  funext i
  rw [mulVec_diagonal]
  refine Fin.cases ?_ (fun a => ?_) i
  · rw [tx_zero, tx_zero, tx_zero, one_mul]; rfl
  simp [sp_apply]

/-- Normalization of the Hessian determinant by the ingress Jacobian. -/
lemma Regular.normalization (h : N.Regular z (N.center z b))
    (src : b.src = N.src) (q : z .q ≠ 0)
    (dc : DifferentiableAt ℝ (fun w => N.center w b) z)
    (stat : ∀ᶠ w in 𝓝 z, N.temperature w (N.center w b) = 0) :
    |(N.H z (N.center z b)).det| * ((z .q)^2 * |b.jac (pose z)|) =
      |(N.LJac z ((N.center z b) .u)).det| *
      ((∏ i ∈ Finset.range (n+1), N.jac z (N.center z b) i)^2 * |(N.RJac z).det|) := by
  let c v := Sum.elim (N.center (vary z v) b) v
  let g v := b.ingress ((pose z).1, tx ((pose z).2 0) v)
  let d : V 3 := tx 1 (fun _ => -z .q)
  have dv := diff_vary z (target z)
  have cd : DifferentiableAt ℝ c (target z) := by
    have e : DifferentiableAt ℝ (fun w => N.center w b) (vary z (target z)) := by rwa [vary_self]
    refine differentiableAt_pi.mpr ?_
    rintro (i|i)
    · exact differentiableAt_pi.mp (e.comp _ dv) i
    · exact differentiableAt_apply _ _
  rw [← Blocks.sheet_det _ _ _ h, Blocks.base,
      Border.slice h.dsheet cd (by simp [c]) (fun _ => rfl)
    ((diagonal d *ᵥ ·) ∘ g)]
  · change _ = |(jacmat (N.temperature (vary z (target z))) (N.center z b)).det *
        (jacmat _ _).det|
    have nd (i) : d i ≠ 0 := by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [d, q]
    have dd : (diagonal d).det = (z .q)^2 := by
      rw [det_diagonal, Fin.prod_univ_succ]
      simp [d]
    rw [vary_self, h.jac, jac_diag _ _ _ nd, det_mul, dd, abs_mul, abs_mul ((z .q)^2),
      abs_of_nonneg (sq_nonneg (z .q))]
    rfl
  · have t : Tendsto (vary z) (𝓝 (target z)) (𝓝 z) := by
      simpa only [ContinuousAt, vary_self] using dv.continuousAt
    filter_upwards [t.eventually stat] with v hv
    refine ⟨hv, ?_⟩
    change N.flank (vary z v) (N.center (vary z v) b) = _
    rw [flank_center src, pose_vary]
    rfl

end Negative

/-! ## Jet estimates -/

namespace Negative

section
variable [Scale] [Fact Scale.Ok]
variable {E F G : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
  [∀ [UIdx], NormedAddCommGroup G] [∀ [UIdx], NormedSpace ℝ G]

/-- Jet operating at a "cost-zero" derivative scale (value controlled
separately). Even absolute time fits. -/
def LocalJet (k : Hy ℕ) (p : Hy ℝ) (f : Family (E → F)) (x : Family E) :=
  XJet k p p (fun z => f z - f x) x

namespace LocalJet
variable {k : Hy ℕ} {p : Hy ℝ} {f g : Family (E → F)} {x : Family E}

lemma id : LocalJet k p (fun z => z) x := XJet.id_sub

lemma const (v : Family F) : LocalJet k p (fun _ => v) x := by
  simpa only [LocalJet, sub_self] using (XJet.zero (k := k) (a := p) (p := p) (x := x) (F := F))

omit [Fact Scale.Ok] in
lemma const_add (hf : LocalJet k p f x) (v : Family F) :
    LocalJet k p (fun z => v + f z) x := by
  simpa only [LocalJet, add_sub_add_left_eq_sub] using hf

omit [Fact Scale.Ok] in
lemma congr (hf : LocalJet k p f x) (he : Ev (g = f)) : LocalJet k p g x :=
  XJet.congr hf (he.mono fun h => Filter.Eventually.of_forall fun _ => by beta_reduce; rw [h])

lemma zero_cost (hf : LocalJet k p f x) (hp : Ev (0 ≤ p)) (h : ‖f x‖ ≲[sub] 1) :
    XJet k p 0 f x := by
  have c : ‖f x‖ ≲[sub] hh ^ (0:ℝ) := by simpa using h
  simpa only [sub_add_cancel] using (hf.mono_cost hp).add (XJet.const c)

lemma comp {g : Family (F → G)} (hg : LocalJet k p g (f x)) (hf : LocalJet k p f x)
    (hk : Std YY k) : LocalJet k p (fun z => g (f z)) x :=
  hg.comp_centered hf hk

lemma pair {g : Family (E → G)} (hf : LocalJet k p f x) (hg : LocalJet k p g x) :
    LocalJet k p (fun z => (f z, g z)) x := hf.prodMk hg

lemma fst {f : Family (E → F × G)} (h : LocalJet k p f x) :
    LocalJet k p (fun z => (f z).1) x := XJet.fst h
lemma snd {f : Family (E → F × G)} (h : LocalJet k p f x) :
    LocalJet k p (fun z => (f z).2) x := XJet.snd h

variable {I : Hy Type} [∀ [UIdx], Fintype I]
lemma eval {f : Family (E → I → F)} (h : LocalJet k p f x) (i : Family I) :
    LocalJet k p (fun z => f z i) x := XJet.apply h i
lemma pi [∀ [UIdx], Nonempty I] {f : Family (E → I → F)}
    (h : ∀ i : Family I, LocalJet k p (fun z => f z i) x) :
    LocalJet k p f x := XJet.pi h

lemma fixed {H H' : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H'] [NormedSpace ℝ H']
    {f : Family (E → H)} (hf : LocalJet k p f x) (m : H →L[ℝ] H') :
    LocalJet k p (fun z => m (f z)) x := by
  simpa only [LocalJet, ← map_sub] using hf.clm (m := m) (.const _)

end LocalJet
end

section
variable [Scale] [Fact Scale.Ok]
variable {E : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
variable {k : Hy ℕ} {p a : Hy ℝ} {x : Family E}

lemma direction {f : Family (E → ℝ)} (hf : XJet (k+1) p a f x)
    {v : Family E} (hv : ‖v‖ ≲[sub] 1) (hk : Std YY k) :
    XJet k p (a-p) (fun z => fderiv ℝ f z v) x := by
  have hv' : XJet k p 0 (fun _ => v) x := .const (by simpa using hv)
  simpa only [add_zero] using hf.fderiv.clm_apply hv' hk

lemma prod_zero {f g : Family (E → ℝ)} (hf : XJet k p 0 f x)
    (hg : XJet k p 0 g x) (hk : Std YY k) :
    XJet k p 0 (fun z => f z * g z) x := by
  simpa only [add_zero, smul_eq_mul] using hf.smul hg hk

lemma dot_zero {f g : Family (E → V 3)} (hf : XJet k p 0 f x)
    (hg : XJet k p 0 g x) (hk : Std YY k) :
    XJet k p 0 (fun z => f z ⬝ᵥ g z) x :=
  .sum (f := fun i z => f z i * g z i)
    (fun i _ => prod_zero (hf.apply i) (hg.apply i) hk) (.const _)

end

def args {n : ℕ} (N : Negative n) (z : W) (y : Y n) (i : ℕ) : Ch.Args :=
  (N.time z i, N.time z (i+1), N.x z y (i+1), y.k i)

section
open scoped FilterAll
variable [Scale] [Fact Scale.Ok] {n k : Hy ℕ} {p : Hy ℝ}
variable {N : Family (Negative n)} {z : Hy W} {y : Family (Y n)}

/-- Differentiated gradient as a function of the joint variables. -/
lemma grad_jet (hk : Std YY k)
    (hf : XJet (k+1) p 0 (Function.uncurry N.phase) (z, y)) :
    XJet k p (-p) (Function.uncurry N.grad) (z, y) := by
  refine XJet.congr_cost (a := 0-p) ?_ (.of_forall (zero_sub _))
  let : ∀ [UIdx], Nonempty (Ix n) := ⟨.u⟩
  refine XJet.pi fun i => ?_
  let v : Family (W × Y n) := (0, Pi.single i 1)
  have hv : ‖v‖ ≲[sub] 1 := .of_ev_eq (.of_forall (by simp [v, Prod.norm_def, Pi.norm_single]))
  refine (direction hf hv hk).congr ?_
  filter_upwards [hf.cd] with _ h
  filter_upwards [h.eventually (by simp)] with t ht
  have d := (ht.differentiableAt (by simp)).hasFDerivAt.comp (f := fun r => (t.1, r)) t.2
    ((hasFDerivAt_const t.1 t.2).prodMk (hasFDerivAt_id t.2))
  exact DFunLike.congr_fun d.fderiv _

lemma coord_q : LocalJet k p (fun w => w.1 .q) (z, y) := .eval (.fst .id) _

lemma coord_u : LocalJet k p (fun w => w.2 .u) (z, y) := .eval (.snd .id) _

lemma coord_time (i : Hy ℕ) : LocalJet k p (fun w => N.time w.1 i) (z, y) := by
  by_cases h : Ev (i = 0)
  · refine ((LocalJet.id (x := (z, y))).fst.eval (.src 0) |>.const_add (N.src.center 0)).congr ?_
    exact filter_all _ => funext fun _ => by beta_reduce; rw [¡h, time_zero]
  by_cases h' : Ev (i = n+1)
  · refine ((LocalJet.id (x := (z, y))).fst.eval (.dst 0) |>.const_add (N.dst.center 0)).congr ?_
    exact filter_all _ => funext fun _ => by beta_reduce; rw [¡h', time_last]
  refine (LocalJet.const (N.tick i)).congr ?_
  exact filter_all _ => funext fun _ => by
    rw [time, ite_eq_right ¡(ev_not.mpr h), ite_eq_right ¡(ev_not.mpr h')]

lemma coord_k (i : Hy ℕ) (h : Ev (i ≤ n)) :
    LocalJet k p (fun w => w.2.k i) (z, y) := by
  let j : Family (Fin (n+1)) := Fin.ofNat _ i
  have hj : Ev (i = j.val) :=
    h.mono fun l => (Nat.mod_eq_of_lt (Nat.lt_succ_of_le l)).symm
  refine LocalJet.pi fun a => ?_
  refine ((LocalJet.id (x := (z, y))).snd.eval (.k j a)).congr ?_
  exact filter_all _ => funext fun _ => by rw [¡hj, Y.k_idx]

lemma coord_seat :
    LocalJet k p (fun w => seat w.1 (w.2 .u)) (z, y) :=
  (coord_u.pair
    ((((LocalJet.id (x := (z, y))).fst.fixed poseL).fst.fixed
      (txCLE 2).symm.toContinuousLinearMap).snd)).fixed (txCLE 2).toContinuousLinearMap

lemma coord_target : LocalJet k p (fun w => target w.1) (z, y) :=
  (((LocalJet.id (x := (z, y))).fst.fixed poseL).snd.fixed
      (txCLE 3).symm.toContinuousLinearMap).snd

structure Slots (N : Family (Negative n)) (k : Hy ℕ) (p : Hy ℝ)
    (z : Hy W) (y : Family (Y n)) : Prop where
  order : Std YY k
  pos : Ev (0 ≤ p)
  size : ↑(n+1) ≲[sub] 1
  src : LocalJet k p (Function.uncurry N.src.pos) (z (.src 0), seat z (y .u))
  dst : LocalJet k p (Function.uncurry N.dst.pos) (z (.dst 0), target z)
  slot {i : Hy ℕ} : Ev (i ≤ n) → Jet k p 0 (Band.all N.S) (N.args z y i)
  x {i : Hy ℕ} : Ev (i ≤ n+1) → ‖N.x z y i‖ ≲[sub] 1
  kfreq {i : Hy ℕ} : Ev (i ≤ n) → ‖y.k i‖ ≲[sub] 1
  q : ‖z .q‖ ≲[sub] 1
  u : ‖y .u‖ ≲[sub] 1

lemma Slots.x_jet (h : Slots N k p z y) {i : Hy ℕ} (hi : Ev (i ≤ n+1)) :
    LocalJet k p (fun w => N.x w.1 w.2 i) (z, y) := by
  by_cases h₀ : Ev (i = 0)
  · have hl : LocalJet k p (fun w => N.left w.1 (w.2 .u)) (z, y) := by
      have c := LocalJet.comp (f := fun w : W × Y n => (w.1 (.src 0), seat w.1 (w.2 .u)))
        (x := (z, y)) h.src (((LocalJet.id (x := (z, y))).fst.eval (.src 0)).pair coord_seat) h.order
      exact c
    exact hl.congr (filter_all _ => funext fun _ => by rw [¡h₀, x_zero])
  by_cases h₁ : Ev (i = n+1)
  · have hr : LocalJet k p (fun w => N.right w.1) (z, y) := by
      have c := LocalJet.comp (f := fun w : W × Y n => (w.1 (.dst 0), target w.1))
        (x := (z, y)) h.dst (((LocalJet.id (x := (z, y))).fst.eval (.dst 0)).pair coord_target) h.order
      exact c
    exact hr.congr (filter_all _ => funext fun _ => by rw [¡h₁, x_last])
  refine LocalJet.pi fun a => ?_
  let j : Family (Ix n) := if h : i-1 < n then .x ⟨i-1, h⟩ a else .u
  refine ((LocalJet.id (x := (z, y))).snd.eval j).congr ?_
  filter_upwards [hi, ev_not.mpr h₀, ev_not.mpr h₁] with _ hi h₀ h₁
  simp [j, Negative.x, h₀, show i-1<n by omega]

lemma Slots.phase (h : Slots N k p z y) :
    XJet k p 0 (Function.uncurry N.phase) (z, y) := by
  have q := prod_zero (coord_q.zero_cost h.pos h.q (x := (z, y)))
    (coord_u.zero_cost h.pos h.u) h.order
  have u : XJet k p 0 (fun w => ∑ i ∈ Finset.range (n+1), N.slot w.1 i w.2) (z, y) := by
    refine XJet.sum (f := fun i (w : W × Y n) => N.slot w.1 i w.2) (fun i hi => ?_) ?_
    · simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
      have hi₀ : Ev (i ≤ n+1) := hi.mono fun l => Nat.le_succ_of_le l
      have hi₁ : Ev (i+1 ≤ n+1) := hi.mono fun l => Nat.succ_le_succ l
      have hk : LocalJet k p (fun w => w.2.k i) (z, y) := coord_k i hi
      have arg : LocalJet k p (fun w => N.args w.1 w.2 i) (z, y) :=
        (coord_time i).pair ((coord_time (i+1)).pair ((h.x_jet hi₁).pair hk))
      have s := (h.slot hi).xJet.comp_centered (x := (z, y)) (f := fun w : W × Y n => N.args w.1 w.2 i)
        arg h.order
      exact s.sub (dot_zero ((h.x_jet hi₀).zero_cost h.pos (h.x hi₀))
        (hk.zero_cost h.pos (h.kfreq hi)) h.order)
    · simp only [Finset.card_range]
      exact h.size
  exact q.add u

lemma Slots.symm (h : Slots N k p z y) (hk : Ev (2 ≤ k)) : Ev (N.H z y).IsSymm := by
  filter_upwards [(h.phase.of_le hk).cd] with _ h
  have u : ContDiffAt ℝ 2 (N.phase z) y :=
    h.comp (f := fun y => (z, y)) y (contDiffAt_const.prodMk contDiffAt_id)
  have g : DifferentiableAt ℝ (N.grad z) y :=
    differentiableAt_pi.mpr fun i => (u.pd i (m := 1) le_rfl).differentiableAt one_ne_zero
  exact Matrix.IsSymm.ext fun i j => (Border.jac_pi g j i).trans
    ((pd_comm u i j).trans (Border.jac_pi g i j).symm)

omit [Fact Scale.Ok] in
lemma Slots.regular (h : Slots N k p z y) (hk : Ev (2 ≤ k)) : Ev (N.Regular z y) := by
  have slot : Ev (∀ i ≤ n, ContDiffAt ℝ 2 (N.joint z i) (N.atPair z y i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      ((h.slot hi).xJet.of_le hk).cd.mono fun s => s.comp _ (f := fun p =>
        (N.time z i, N.time z (i+1), p)) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  filter_upwards [slot, (h.src.of_le hk).cd, (h.dst.of_le hk).cd] with _ s l r
  have m (f : Face) (t x)
      (h : ContDiffAt ℝ 2 (fun a : ℝ × V 3 => f.pos a.1 a.2 - f.pos t x) (t, x)) :
      ContDiffAt ℝ 2 (f.pos t) x := by
    have d := h.add (contDiffAt_const (c := f.pos t x))
    simp only [sub_add_cancel] at d
    exact d.comp x (f := fun y => (t, y)) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨m _ _ _ l, m _ _ _ r, s⟩

end

private lemma matrix_est {I : Type} [Fintype I] [DecidableEq I]
    {f : (I → ℝ) → I → ℝ} {x} (h : (fderiv ℝ f x).IsInvertible) :
    (jacmat f x).det ≠ 0 ∧ ‖(jacmat f x)⁻¹‖ ≤ ‖(fderiv ℝ f x).inverse‖ := by
  let B := Matrix.of fun i j => (fderiv ℝ f x).inverse (Pi.single j 1) i
  have e : jacmat f x * B = 1 := by
    ext i j
    change (jacmat f x *ᵥ (fderiv ℝ f x).inverse (Pi.single j 1)) i = _
    rw [jacmat_mulVec, h.self_apply_inverse, Matrix.one_apply, Pi.single_apply]
  refine ⟨(Matrix.isUnit_det_of_right_inverse e).ne_zero, ?_⟩
  rw [Matrix.inv_eq_right_inv e]
  refine (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j =>
    (norm_le_pi_norm _ i).trans (((fderiv ℝ f x).inverse.le_opNorm (Pi.single j 1)).trans ?_)
  rw [Pi.norm_single, norm_one, mul_one]

lemma matrix [Scale] {n : Hy ℕ} {N : Family (Negative n)} {z : Hy W} {y : Family (Y n)}
    (h : VUnit sub (fderiv ℝ (N.grad z) y)) :
    Ev ((N.H z y).det ≠ 0) ∧ ‖(N.H z y)⁻¹‖ ≲[sub] 1 :=
  ⟨h.isInvertible.mono fun hh => (matrix_est hh).1,
   .norm_of_le (h.isInvertible.mono fun hh => (matrix_est hh).2) h.bound⟩

private lemma endpoint {S : Band} {s t : ℝ} {x k : V 3}
    (h : DifferentiableAt ℝ S.all (s, t, x, k)) (a : Fin 3) :
    S.y s t x k a = fderiv ℝ S.all (s, t, x, k) (0, 0, 0, Pi.single a 1) ∧
    S.p s t x k a = fderiv ℝ S.all (s, t, x, k) (0, 0, Pi.single a 1, 0) := by
  constructor
  · have d := h.hasFDerivAt.comp (f := fun u => (s, t, x, u)) k
      ((hasFDerivAt_const _ _).prodMk
        ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))))
    exact DFunLike.congr_fun d.fderiv _
  · have d := h.hasFDerivAt.comp (f := fun u => (s, t, u, k)) x
      ((hasFDerivAt_const _ _).prodMk
        ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))))
    exact DFunLike.congr_fun d.fderiv _

private lemma endpoint_le {S : Band} {s t : ℝ} {x y k : V 3}
    (hx : DifferentiableAt ℝ S.all (s, t, x, k))
    (hy : DifferentiableAt ℝ S.all (s, t, y, k)) :
    max ‖S.y s t x k - S.y s t y k‖ ‖S.p s t x k - S.p s t y k‖ ≤
      ‖fderiv ℝ S.all (s, t, x, k) - fderiv ℝ S.all (s, t, y, k)‖ := by
  rw [max_le_iff, pi_norm_le_iff_of_nonneg (norm_nonneg _),
    pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  constructor
  · intro a
    rw [Pi.sub_apply, (endpoint hx a).1, (endpoint hy a).1, ← _root_.sub_apply]
    exact (ContinuousLinearMap.le_opNorm ..).trans (by simp [Prod.norm_def, Pi.norm_single])
  · intro a
    rw [Pi.sub_apply, (endpoint hx a).2, (endpoint hy a).2, ← _root_.sub_apply]
    exact (ContinuousLinearMap.le_opNorm ..).trans (by simp [Prod.norm_def, Pi.norm_single])

lemma slot_lip [Scale] [Fact Scale.Ok] {S : Hy Band} {s t : Hy ℝ} {x y k : Hy (V 3)}
    (h : ∀ v : Hy (V 3), ‖v-x‖ ≺[sub] 1 → Jet 2 0 0 S.all (s, t, v, k))
    (hy : ‖y-x‖ ≺[sub] 1) :
    ‖S.y s t y k - S.y s t x k‖ ≲[sub] ‖y-x‖ ∧
    ‖S.p s t y k - S.p s t x k‖ ≲[sub] ‖y-x‖ := by
  have d (v : Hy (V 3)) (hv : ‖v-x‖ ≺[sub] 1) :
      VJet sub 1 1 (fun w => fderiv ℝ S.all (s, t, w, k)) v := by
    have d := (h v hv).xJet.fderiv
    simp only [sub_self] at d
    exact XJet.zero_zero.mp <| d.comp_centered (f := fun w => (s, t, w, k))
      ((LocalJet.const s).pair
        ((LocalJet.const t).pair (LocalJet.id.pair (LocalJet.const k)))) (.const _)
  have l := halo_vlip d hy
  have e : Ev (max ‖S.y s t y k - S.y s t x k‖ ‖S.p s t y k - S.p s t x k‖ ≤
      ‖fderiv ℝ S.all (s, t, y, k) - fderiv ℝ S.all (s, t, x, k)‖) := by
    have hx : ‖x-x‖ ≺[sub] 1 := Budget.Bound.trans_strict .norm_gap_self hy
    filter_upwards [(h x hx).xJet.cd, (h y hy).xJet.cd] with _ hx hy
    exact endpoint_le (hy.differentiableAt (by decide)) (hx.differentiableAt (by decide))
  exact ⟨.norm_of_le (e.mono fun e => (max_le_iff.mp e).1) l,
    .norm_of_le (e.mono fun e => (max_le_iff.mp e).2) l⟩

end Negative

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
