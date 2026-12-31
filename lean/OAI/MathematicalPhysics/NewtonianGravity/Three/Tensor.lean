module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.GermBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Poisson
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.SharpDefs
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Sharp

/-!
# Poisson tensors of analytic germs

Including complexification of the Poisson bracket.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology Symp
open scoped FastNormed

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ADom ι E}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Tensor (d : ADom ι E) where
  tensor : AGerm d (Bivec E)
  poiss : ∀ᶠ z in d.filter, Sharp.IsPoissonAt (tensor.rep z.1) z.2

namespace Tensor

/-- Hamiltonian vector field. -/
def ham (p : Tensor d) : AGerm d ℝ →ₗ[ℝ] AGerm d E :=
  (AGerm.appL p.tensor).comp AGerm.derL

/-- Action on an observable (in the same order as Poisson bracket). -/
def act (p : Tensor d) [CompleteSpace F] :
    AGerm d F →ₗ[ℝ] AGerm d ℝ →ₗ[ℝ] AGerm d F :=
  (AGerm.dirL.flip.comp p.ham).flip

/-- Poisson bracket. -/
def pb (p : Tensor d) : AGerm d ℝ →ₗ[ℝ] AGerm d ℝ →ₗ[ℝ] AGerm d ℝ :=
  p.act

end Tensor

namespace AGerm.Rep

variable {p : Tensor d} {P : ι → E → Bivec E} {a b : AGerm d ℝ} {f g : ι → E → ℝ}

theorem ham (hp : p.tensor.Rep P) (ha : a.Rep f) :
    (p.ham a).Rep (fun i ↦ Sharp.ham (P i) (f i)) :=
  hp.app ha.der

theorem act [CompleteSpace F] {c : AGerm d F} {h}
    (hp : p.tensor.Rep P) (hc : c.Rep h) (ha : a.Rep f) :
    (p.act c a).Rep (fun i x ↦ fderiv ℝ (h i) x (Sharp.ham (P i) (f i) x)) :=
  hc.dir (hp.ham ha)

theorem pb (hp : p.tensor.Rep P) (ha : a.Rep f) (hb : b.Rep g) :
    (p.pb a b).Rep (fun i ↦ Sharp.poisson (P i) (f i) (g i)) :=
  hp.act ha hb

end AGerm.Rep

def Tensor.mkOf (a : AGerm d (Bivec E)) (P) (h : a.Rep P)
    (h' : ∀ᶠ z in d.filter, Sharp.IsPoissonAt (P z.1) z.2) : Tensor d :=
  ⟨a, by
    filter_upwards [h', h.rep_nhds] with _ hp he
    exact hp.congr he.symm⟩

theorem AGerm.Rep.poiss {p : Tensor d} {P} (h : p.tensor.Rep P) :
    ∀ᶠ z in d.filter, Sharp.IsPoissonAt (P z.1) z.2 := by
  filter_upwards [p.poiss, h.rep_nhds] with _ hp he
  exact hp.congr he

@[ext]
theorem Tensor.ext {p p' : Tensor d} (h : p.tensor = p'.tensor) : p = p' := by
  cases p; cases p'; cases h; rfl

namespace Tensor
variable (p : Tensor d)

theorem pb_skew (a b : AGerm d ℝ) : p.pb a b = -p.pb b a :=
  (p.tensor.rep_ok.pb a.rep_ok b.rep_ok).eq (p.tensor.rep_ok.pb b.rep_ok a.rep_ok).neg
    (p.poiss.mono fun _ h ↦ h.eventually_skew.self_of_nhds ..)

theorem pb_self (a : AGerm d ℝ) : p.pb a a = 0 :=
  (p.tensor.rep_ok.pb a.rep_ok a.rep_ok).eq AGerm.zero_rep
    (p.poiss.mono fun _ h ↦ neg_eq_self.mp (h.eventually_skew.self_of_nhds ..).symm)

theorem mul_act {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (a b : AGerm d R) (c : AGerm d ℝ) :
    p.act (a * b) c = a * p.act b c + b * p.act a c := by
  apply (p.tensor.rep_ok.act (a.rep_ok.mul b.rep_ok) c.rep_ok).eq
    ((a.rep_ok.mul (p.tensor.rep_ok.act b.rep_ok c.rep_ok)).add
     (b.rep_ok.mul (p.tensor.rep_ok.act a.rep_ok c.rep_ok)))
  filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
  change fderiv ℝ (a.rep z.1 * b.rep z.1) z.2 _ = _
  rw [fderiv_mul ha.differentiableAt hb.differentiableAt]
  rfl

theorem mul_pb (a b c : AGerm d ℝ) :
    p.pb (a * b) c = a * p.pb b c + b * p.pb a c :=
  p.mul_act a b c

theorem pb_mul (a b c : AGerm d ℝ) :
    p.pb a (b * c) = p.pb a b * c + b * p.pb a c := by
  rw [p.pb_skew, mul_pb, neg_add_rev, ← mul_neg, ← mul_neg, ← p.pb_skew, ← p.pb_skew,
    mul_comm c]

theorem jacobi (a b c : AGerm d ℝ) :
    p.pb a (p.pb b c) = p.pb (p.pb a b) c + p.pb b (p.pb a c) := by
  have hp := p.tensor.rep_ok
  apply (hp.pb a.rep_ok (hp.pb b.rep_ok c.rep_ok)).eq
    ((hp.pb (hp.pb a.rep_ok b.rep_ok) c.rep_ok).add (hp.pb b.rep_ok (hp.pb a.rep_ok c.rep_ok)))
  filter_upwards [p.poiss, a.analytic_rep, b.analytic_rep, c.analytic_rep] with z h ha hb hc
  rw [h.jacobi' ha.contDiffAt hb.contDiffAt hc.contDiffAt, sub_eq_add_neg,
    ← Sharp.poisson_skew h.skew]

/-- Install locally for `pb` typeclass notation. -/
abbrev poisson : Poisson (AGerm d ℝ) where
  pb a b := p.pb a b
  pb_add _ := map_add _
  add_pb _ _ _ := by rw [map_add]; rfl
  pb_self := p.pb_self
  pb_mul := p.pb_mul
  jacobi := p.jacobi

end Tensor

/-! ## Safe construction (as for `AGerm.safe`) -/

instance : Zero (Tensor d) where
  zero := Tensor.mkOf 0 (fun _ _ ↦ 0) AGerm.zero_rep (.of_forall fun _ ↦
    { diff := differentiableAt_const _
      eventually_skew := .of_forall fun _ a b ↦ by simp
      cyclic := by simp })

open Classical in
def Tensor.safe (P : ι → E → Bivec E) : Tensor d :=
  if h : d.Analytic P ∧ (∀ᶠ z in d.filter, Sharp.IsPoissonAt (P z.1) z.2) then
    mkOf _ _ (AGerm.ofFun_rep _ h.1) h.2
  else 0

theorem Tensor.safe_rep {P : ι → E → Bivec E} (h : d.Analytic P)
    (h' : ∀ᶠ z in d.filter, Sharp.IsPoissonAt (P z.1) z.2) :
    (safe (d := d) P).tensor.Rep P := by
  rw [safe, dite_eq_left ⟨h, h'⟩]
  rfl

/-! ## Rules and complexification -/

def Tensor.cpb (p : Tensor d) (a b : AGerm d ℂ) : AGerm d ℂ :=
  p.act a (AGerm.re b) + Complex.I • p.act a (AGerm.im b)

namespace Tensor
open AGerm
variable (p : Tensor d)

theorem act_eq [CompleteSpace F] (a : AGerm d F) (b : AGerm d ℝ) :
    p.act a b = a.dir (p.ham b) := rfl

theorem pb_eq (a b : AGerm d ℝ) : p.pb a b = p.act a b := rfl

theorem ham_const (c : ι → ℝ) : p.ham (const c) = 0 :=
  (p.tensor.rep_ok.ham (const_rep c)).eq zero_rep (.of_forall fun _ ↦ by
    unfold Symp.Sharp.ham
    rw [fderiv_fun_const, Pi.zero_apply, map_zero])

theorem ham_mul (a b : AGerm d ℝ) : p.ham (a * b) = a • p.ham b + b • p.ham a := by
  have hp := p.tensor.rep_ok
  apply (hp.ham (a.rep_ok.mul b.rep_ok)).eq
    ((a.rep_ok.smul (hp.ham b.rep_ok)).add (b.rep_ok.smul (hp.ham a.rep_ok)))
  filter_upwards [a.analytic_rep, b.analytic_rep] with z ha hb
  unfold Symp.Sharp.ham
  change p.tensor.rep _ _ (fderiv ℝ (a.rep z.1 * b.rep z.1) z.2) = _
  rw [fderiv_mul ha.differentiableAt hb.differentiableAt, map_add, map_smul, map_smul]

open Complex (I)

theorem cpb_ofReal (z : AGerm d ℂ) (a : AGerm d ℝ) :
    p.cpb z (ofReal a) = p.act z a := by
  rw [cpb, re_ofReal, im_ofReal, map_zero, smul_zero, add_zero]

theorem cpb_real (a b : AGerm d ℝ) : p.cpb (ofReal a) (ofReal b) = ofReal (p.pb a b) := by
  rw [cpb_ofReal, act_eq, ofReal_dir]; rfl

variable (a b c : AGerm d ℂ)

theorem cpb_add : p.cpb a (b + c) = p.cpb a b + p.cpb a c := by
  unfold cpb
  rw [map_add, map_add, map_add, map_add, smul_add, add_add_add_comm]

theorem add_cpb : p.cpb (a + b) c = p.cpb a c + p.cpb b c := by
  simp only [cpb, map_add, LinearMap.add_apply, smul_add]
  exact add_add_add_comm ..

theorem smul_cpb (z : ℂ) : p.cpb (z • a) b = z • p.cpb a b := by
  simp only [cpb, act_eq, complex_smul_dir, smul_add]
  rw [smul_comm I z]

private theorem cpb_I : p.cpb a (I • b) = I • p.cpb a b := by
  unfold cpb
  rw [re_I_smul, im_I_smul, map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm]

theorem cpb_skew : p.cpb a b = -p.cpb b a := by
  induction a using complex_induction with
  | real =>
    induction b using complex_induction with
    | real => rw [cpb_real, cpb_real, p.pb_skew, map_neg]
    | add _ _ h k => rw [cpb_add, add_cpb, h, k, neg_add]
    | imag _ h => rw [cpb_I, smul_cpb, h, smul_neg]
  | add _ _ h k => rw [add_cpb, cpb_add, h, k, neg_add]
  | imag _ h => rw [smul_cpb, cpb_I, h, smul_neg]

theorem cpb_smul (z : ℂ) : p.cpb a (z • b) = z • p.cpb a b := by
  rw [cpb_skew, smul_cpb, ← smul_neg, ← cpb_skew]

def cpbL : AGerm d ℂ →ₗ[ℂ] AGerm d ℂ →ₗ[ℂ] AGerm d ℂ :=
  LinearMap.mk₂ ℂ p.cpb p.add_cpb (fun _ _ _ ↦ p.smul_cpb ..) p.cpb_add
    (fun _ _ _ ↦ p.cpb_smul ..)

theorem mul_cpb : p.cpb (a * b) c = a * p.cpb b c + b * p.cpb a c := by
  simp only [cpb, mul_act, smul_add, mul_add, mul_smul_comm]
  exact add_add_add_comm ..

theorem cpb_mul : p.cpb a (b * c) = p.cpb a b * c + b * p.cpb a c := by
  rw [cpb_skew, mul_cpb, neg_add_rev, ← mul_neg, ← mul_neg, ← cpb_skew, ← cpb_skew, mul_comm c]

theorem cpb_jacobi : p.cpb a (p.cpb b c) = p.cpb (p.cpb a b) c + p.cpb b (p.cpb a c) := by
  induction a using complex_induction with
  | add _ _ h k => rw [add_cpb, add_cpb, add_cpb, add_cpb, cpb_add, h, k, add_add_add_comm]
  | imag _ h => rw [smul_cpb, smul_cpb, smul_cpb, smul_cpb, cpb_smul, h, smul_add]
  | real =>
    induction b using complex_induction with
    | add _ _ h k => rw [add_cpb, cpb_add, cpb_add, add_cpb, add_cpb, h, k, add_add_add_comm]
    | imag _ h => rw [smul_cpb, cpb_smul, cpb_smul, smul_cpb, smul_cpb, h, smul_add]
    | real =>
      induction c using complex_induction with
      | add _ _ h k => simp only [cpb_add, h, k]; exact add_add_add_comm ..
      | imag _ h => simp only [cpb_smul, h, smul_add]
      | real => simp only [cpb_real, ← map_add]; rw [jacobi]

theorem cpb_self : p.cpb a a = 0 := by
  have : IsAddTorsionFree (AGerm d ℂ) := .of_module_rat _
  exact neg_eq_self.mp (p.cpb_skew a a).symm

abbrev cpoisson : Poisson (AGerm d ℂ) where
  pb := p.cpb
  pb_add := p.cpb_add
  add_pb := p.add_cpb
  pb_self := p.cpb_self
  pb_mul := p.cpb_mul
  jacobi := p.cpb_jacobi

end Tensor

end OAI.MathematicalPhysics.NewtonianGravity.Three
