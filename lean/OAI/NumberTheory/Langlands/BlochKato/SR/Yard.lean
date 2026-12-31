module

public import OAI.Probability.Langlands.Cov.Smooth
public import OAI.Probability.Langlands.Cov.Hot
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Preparing auxiliary covariance

Paper 9 §42. Work in an auxiliary pair of blocks each of size ι.
Admissible recipes for a varying auxiliary covariance use constants,
cooling pulses in just the first of the pair with varying time, and
midpoints. We work locally in a parameter space. We'll show this can
make any C¹ family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Filter
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (ι) in
def finCol : Matrix (ι ⊕ ι) ι ℂ :=
  Matrix.fromRows 1 0

inductive Yard (x : E) : (E → Cov.Point (ι ⊕ ι)) → Prop
  | const (C) : Yard x (fun _ => C)
  /-- Time can be signed: later we realize by nonnegative
  pulses by changing the constant start point. -/
  | pulse (C) {t : E → ℝ} (ht : ContDiffAt ℝ 1 t x) :
    Yard x (fun y => Cov.cold C (finCol ι) (t y))
  | mid {f g} (h : Yard x f) (k : Yard x g) :
    Yard x (fun y => Cov.mid (f y) (g y))
  | congr {f g} (h : Yard x f) (e : f =ᶠ[𝓝 x] g) : Yard x g

namespace Yard

lemma rank_finCol : (finCol ι).rank = Fintype.card ι := by
  apply le_antisymm (Matrix.rank_le_card_width _)
  have e : (finCol ι)ᴴ * finCol ι = 1 := by
    simp [finCol, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
       Matrix.fromCols_mul_fromRows]
  rw [← Matrix.rank_one (R := ℂ), ← e]
  exact Matrix.rank_mul_le_right _ _

variable {x : E} {f : E → Cov.Point (ι ⊕ ι)}

theorem smooth (h : Yard x f) : ContDiffAt ℝ 1 (fun y => (f y).val) x := by
  induction h with
  | const => exact contDiffAt_const
  | pulse C ht =>
    simp_rw [Cov.cold_formula _ _ rank_finCol]
    fun_prop
  | mid _ _ i j => exact Cov.contDiffAt_mid i j
  | congr _ e i => exact i.congr_of_eventuallyEq (e.symm.fun_comp _)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem comp (h : Yard x f) {p : F → E} {y : F} (hp : ContDiffAt ℝ 1 p y)
    (e : p y = x) :
    Yard y (fun z => f (p z)) := by
  subst x
  induction h with
  | const => exact const _
  | pulse C ht => exact pulse _ (ht.comp _ hp)
  | mid _ _ i j => exact mid i j
  | congr _ e i => exact congr i (e.comp_tendsto hp.continuousAt)

section
variable {p q : ℝ → Cov.Point ι}

/-- Differentiate midpoint equation at a midpoint equal to 1. -/
lemma mid_equation {A B D}
    (e : Cov.mid (p 0) (q 0) = 1)
    (hin : HasDerivAt (fun t => (p t)⁻¹.val) A 0)
    (hout : HasDerivAt (fun t => (q t).val) B 0)
    (hd : HasDerivAt (fun t => (Cov.mid (p t) (q t)).val) D 0) :
    D * (p 0)⁻¹.val + A + (p 0)⁻¹.val * D = B := by
  have k := (hd.mul hin).mul hd
  have eqn (t) := (Cov.eq_mid_iff (p t) (q t) _).mp rfl
  simpa only [Pi.mul_apply, e, Cov.Point.val_one, one_mul, mul_one] using
    (k.congr_of_eventuallyEq (.of_forall fun t => (eqn t).symm)).unique hout

lemma dmid {A B} (ep : p 0 = 1) (eq : q 0 = 1)
    (hp : ContDiffAt ℝ 1 (fun t => (p t).val) 0)
    (hq : ContDiffAt ℝ 1 (fun t => (q t).val) 0)
    (da : HasDerivAt (fun t => (p t).val) A 0)
    (db : HasDerivAt (fun t => (q t).val) B 0)
    : HasDerivAt (fun t => (Cov.mid (p t) (q t)).val) ((2⁻¹ : ℝ) • (A+B)) 0 := by
  let C := deriv (fun t => (p t)⁻¹.val) 0
  let D := deriv (fun t => (Cov.mid (p t) (q t)).val) 0
  have k : HasDerivAt _ C (0:ℝ) :=
    ((Cov.contDiffAt_inv hp).differentiableAt one_ne_zero).hasDerivAt
  have d : HasDerivAt _ D (0:ℝ) :=
    ((Cov.contDiffAt_mid hp hq).differentiableAt one_ne_zero).hasDerivAt
  have e1 : A + C = 0 := by
    have inv t : (p t).val * (p t)⁻¹.val = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (p t).isUnit)
    simpa [ep] using ((da.mul k).congr_of_eventuallyEq (.of_forall fun t => (inv t).symm)).unique
      (hasDerivAt_const _ _)
  have e2 : D + C + D = B := by
    simpa [ep] using mid_equation (by simp [ep, eq]) k db d
  have e3 : (2:ℝ) • D = A+B := by
    rw [two_smul, ← e2, ← add_assoc, add_left_comm A D C, e1, add_zero]
  rwa [← e3, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end

abbrev YardMat (ι : Type) := Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

def Jet (v : E → YardMat ι) : Prop :=
  ∃ f, Yard 0 f ∧ f 0 = 1 ∧
    ∀ x, HasDerivAt (fun t : ℝ => (f (t • x)).val) (v x) 0

variable {v w : E → YardMat ι}

lemma Jet.zero : Jet (0 : E → YardMat ι) :=
  ⟨_, const 1, rfl, fun _ => hasDerivAt_const _ _⟩

lemma Jet.smul (h : Jet v) (c : ℝ) : Jet (c • v) := by
  obtain ⟨f,hf,e,d⟩ := h
  refine ⟨fun x => f (c • x), hf.comp (by fun_prop) (by simp), by simpa, fun x => ?_⟩
  have hp : HasDerivAt (fun t => c * t) c 0 := by
    simpa using (hasDerivAt_id' 0).const_mul c
  simpa only [Function.comp_def, mul_smul] using! (d x).scomp_of_eq _ hp (by simp)

lemma Jet.add (h : Jet v) (k : Jet w) : Jet (v+w) := by
  suffices u : Jet ((2⁻¹ : ℝ) • (v+w)) by
    simpa only [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] using u.smul 2
  obtain ⟨f,hf,a,d⟩ := h
  obtain ⟨g,hg,b,e⟩ := k
  refine ⟨_, hf.mid hg, by simp [a,b], fun x => ?_⟩
  let p (t : ℝ) := t • x
  have hp : ContDiffAt ℝ 1 p 0 := by unfold p; fun_prop
  have hx : p 0 = 0 := zero_smul ..
  exact dmid (by simp [a]) (by simp [b])
    (hf.comp hp hx).smooth (hg.comp hp hx).smooth (d x) (e x)

lemma Jet.sum {α : Type*} (s : Finset α) {v : α → E → YardMat ι}
    (h : ∀ i, Jet (v i)) : Jet (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => Jet.add) Jet.zero (fun i _ => h i)

variable (ι) in
/-- Space of accessible auxiliary tangent vectors. -/
def touch : Submodule ℝ (YardMat ι) where
  carrier := {A | Jet (fun t : ℝ => t • A)}
  zero_mem' := by simp only [Set.mem_ofPred, smul_zero]; exact Jet.zero
  add_mem' := by
    intro X Y h k
    simp only [Set.mem_ofPred, smul_add]
    exact Jet.add (v := fun t : ℝ => t • X) (w := fun t : ℝ => t • Y) h k
  smul_mem' := by
    intro r X h
    change Jet (fun t : ℝ => t • r • X)
    simp_rw [smul_comm _ r]
    exact Jet.smul (v := fun t : ℝ => t • X) h _

lemma single {A} {f : ℝ → Cov.Point (ι ⊕ ι)}
    (h : Yard 0 f) (e : f 0 = 1)
    (d : HasDerivAt (fun t => (f t).val) A 0) :
    A ∈ touch ι := by
  refine ⟨_, h, e, fun z => ?_⟩
  simpa using! d.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).smul_const z) (by simp)

lemma rankOne {A} (h : A ∈ touch ι) (q : E →L[ℝ] ℝ) :
    Jet (fun x => q x • A) := by
  obtain ⟨f,hf,e,d⟩ := h
  refine ⟨_, hf.comp q.contDiff.contDiffAt (map_zero q), by simp [e], fun x => ?_⟩
  simp only [map_smul]
  exact d _

variable (span : ∀ A : Herm (ι ⊕ ι), A.val ∈ touch ι)
include span

private lemma full : Jet (Herm.val (ι := ι ⊕ ι)) := by
  let b := Module.finBasis ℝ (Herm (ι ⊕ ι))
  have e : Herm.val = ∑ i, (fun x => b.coord i x • (b i).val) := by
    funext x
    simpa only [Finset.sum_apply, Herm.val_sum, Herm.val_smul] using!
      congrArg Herm.val (b.sum_repr x).symm
  rw [e]
  exact Jet.sum _ fun i => rankOne (span _) (b.coord i).toContinuousLinearMap

private lemma at_one (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) (ex : f x = 1) :
    Yard x f := by
  obtain ⟨g,hg,e,d⟩ := full span
  let p z := (g z).herm
  let q y := (f y).herm
  have hp : ContDiffAt ℝ 1 p 0 := Cov.contDiffAt_herm_iff.mpr hg.smooth
  have hq : ContDiffAt ℝ 1 q x := Cov.contDiffAt_herm_iff.mpr hf
  have hdp := (hp.differentiableAt one_ne_zero).hasFDerivAt
  have dh (z) : fderiv ℝ p 0 z = z := by
    have l : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
    have dp := hdp.comp_hasDerivAt_of_eq _ l (by simp)
    have a := (Herm.valL (ι := ι ⊕ ι)).hasFDerivAt.comp_hasDerivAt _ dp
    exact Herm.ext (a.unique (d z))
  rw [show fderiv ℝ p 0 = (ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap
      from ContinuousLinearMap.ext dh] at hdp
  let l := hp.toOpenPartialHomeomorph p hdp one_ne_zero
  have h0 : 0 ∈ l.source := hp.mem_toOpenPartialHomeomorph_source hdp one_ne_zero
  have eq : q x = l 0 := by change q x = p 0; simp [p,q,e,ex]
  have hl : ContDiffAt ℝ 1 l.symm (q x) := by
    rw [eq]
    exact hp.to_localInverse hdp one_ne_zero
  have h : q x ∈ l.target := eq.symm ▸ l.map_source h0
  refine (hg.comp (hl.comp x hq) (by rw [Function.comp_apply, eq, l.left_inv h0])).congr ?_
  filter_upwards [hq.continuousAt.eventually (l.open_target.eventually_mem h)] with y hy
  exact Cov.Point.ext (congrArg Herm.val (l.right_inv hy))

theorem reach (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) : Yard x f := by
  let C := Cov.line 1 (f x) 2
  let g y := Cov.line C (f y) 2
  have e : g x = 1 := by
    have h := Cov.line_line 1 (f x) 2 1 2
    norm_num only [Cov.line_zero, Cov.line_one] at h
    exact h
  have k : Yard x g :=
    at_one span (Cov.contDiffAt_line contDiffAt_const hf contDiffAt_const) e
  refine ((const C).mid k).congr (Eventually.of_forall fun y => ?_)
  have h := Cov.line_line C (f y) 0 2 (1/2)
  norm_num at h
  exact h

end Yard
end OAI.NumberTheory.Langlands.BlochKato.SR
