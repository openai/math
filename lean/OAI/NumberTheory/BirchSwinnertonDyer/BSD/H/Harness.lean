module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Runner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Matrix connections

Factoring the testing apparatus for world comparison. The principle is
algebraic: summing labels, we can make a dual column matrix act as part
of the left factor in a spread. Cheap matrix composition can be absorbed
by the `CapBlock`. Thus our only interface to arithmetic comparison is
`Plays` and a raw factor identity specified below and in `Certificate`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Factor

variable {P K Λ R Λ' R' C C' I : Type} [Field K]
  [Fintype Λ] [Fintype R] [Fintype Λ'] [Fintype R']

/-- Hook a scored matrix into a factor, by contracting the label. -/
def hook (X : Factor P K Λ) (a : P) (f : C → ℝ) (g : R → Λ → C → K) : Factor P K R :=
  push Prod.fst (pull Prod.snd X * of (.leg a f) (fun p => g p.1 p.2))

lemma hook_of (L : Layout P I) (x : Λ → I → K) (a : P) (f : C → ℝ)
    (g : R → Λ → C → K) :
    hook (of L x) a f g =
      of (L.prod (.leg a f)) (fun r p => ∑ i, x i p.1 * g r i p.2) := by
  classical
  rw [hook,pull_of,of_mul,push_of]
  refine of_congr rfl fun r p => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single r] <;> simp_all

lemma price_hook (p : Flat.TF P K) (X : Factor P K Λ) (a : P) (f : C → ℝ)
    (g : R → Λ → C → K) (L : Layout P I) (m : R → I → K) :
    (hook X a f g * of L m).price p =
      (X * of ((Layout.leg a f).prod L)
        (fun i z => ∑ r, m r z.2 * g r i z.1)).price p := by
  classical
  rw [hook, ← push_mul,price_push,mul_assoc,mul_comm (pull _ X),
    ← price_push p Prod.snd,push_mul,mul_comm _ X,pull_of,of_mul,push_of]
  refine congrArg (fun H => (X * H).price p) (of_congr rfl fun i z => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single i] <;> simp_all [mul_comm]

lemma act_hook (X : Factor P K Λ) (a : P) (f : C → ℝ) (g : R → Λ → C → K)
    (m : Matrix R' R K) :
    matmul m (hook X a f g) = hook X a f (fun r i c => ∑ j, m r j * g j i c) := by
  cases X
  rw [hook_of,matmul_of, hook_of]
  refine of_congr rfl fun r z => ?_
  simp only [Matrix.mul_apply,Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma pair_hook (X : Factor P K Λ) (Y : Factor P K Λ') (a : P)
    (f : C → ℝ) (g : R → Λ → C → K) (f' : C' → ℝ) (g' : R' → Λ' → C' → K) :
    pull Prod.fst (hook X a f g) * pull Prod.snd (hook Y a f' g') =
      hook (pull Prod.fst X * pull Prod.snd Y) a (fun c : C × C' => f c.1 + f' c.2)
        (fun r i c => g r.1 i.1 c.1 * g' r.2 i.2 c.2) := by
  cases X; cases Y
  simp only [hook_of,pull_of,of_mul]
  apply of_equiv (Equiv.prodProdProdComm ..)
  · intro p i j
    simp; tauto
  · intro i; exact add_add_add_comm ..
  · intro r i
    rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma hook_one [Unique Λ] (a : P) (f : C → ℝ) (g : R → Λ → C → K) :
    hook 1 a f g = of (.leg a f) (fun r => g r default) := by
  rw [one_def,hook_of]
  exact of_equiv (Equiv.punitProd _) (by simp) (by simp) (by simp)

lemma hook_wire [DecidableEq Λ] [Unique C] (X : Factor P K Λ) (a : P) (e : R → Λ) :
    hook X a (fun _ : C => 0) (fun r i _ => if i = e r then 1 else 0) =
      pull e X := by
  cases X
  rw [hook_of,pull_of]
  exact of_equiv (Equiv.prodUnique ..) (by simp; intros; exact Subsingleton.elim ..) (by simp) (by simp)

end Factor

open Approx Row
open scoped NumberField NNReal

namespace CapBlock

variable {F : Type} [Field F] [NumberField F] [Places F]
  {u j : ℝ} {Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] {R R' : Shape Temp}

variable (G : CapBlock F u j Λ R)
  (H : CapBlock F u j Λ' R')
  (v : FPlace F) (a : Base) (d : ℝ≥0) (t : Temp)
  (X : Factor Point (CPlus v.p) Λ)

/-- Connect a cap block into a factor, giving a left row. -/
def wrap : Factor Point (CPlus v.p) (R t) :=
  Factor.hook X (Base.place ((d:ℝ) • a))
    (fun c => (d:ℝ) * (u*j^3*G.p t c))
    (fun r i c => coeff v (G.g t r (i,c)))

lemma wrap_pair (Y : Factor Point (CPlus v.p) Λ') :
    (G.tensor H).wrap v a d t (Factor.pull Prod.fst X * Factor.pull Prod.snd Y) =
      Factor.pull Prod.fst (G.wrap v a d t X) * Factor.pull Prod.snd (H.wrap v a d t Y) := by
  rw [wrap,wrap,wrap, Factor.pair_hook]
  congr 1
  · funext c; simp [tensor,mul_add]
  · funext r i c
    rw [G.tensor_g H, map_mul]

lemma wrap_one [Unique Λ] :
    G.wrap v a d t 1 =
      Factor.of (.leg (Base.place ((d:ℝ) • a)) (fun c => (d:ℝ) * (u*j^3*G.p t c)))
        (fun r c => coeff v (G.g t r (default,c))) :=
  Factor.hook_one ..

lemma wrap_wire (e : Reindex (Shape.const Λ) R) :
    (wire F u j e).wrap v a d t X = Factor.pull (e t).symm X := by
  classical
  rw [wrap,← Factor.hook_wire (C:=Unit) X (Base.place ((d:ℝ) • a))]
  congr 1
  · funext; change (d:ℝ)*(_*0) = 0; rw [mul_zero,mul_zero]
  · funext r i c
    simp only [wire,cheap]
    rw [Reindex.mat_apply]
    change (coeff v) (if e t i = r then 1 else 0) = _
    simp [← Equiv.eq_symm_apply, apply_ite (coeff v)]

lemma wrap_post (f : Mat R' R (𝓞 F)) (hs hb) :
    (G.post f hs hb).wrap v a d t X =
      Factor.matmul (Mat.map (coeff v) f t) (G.wrap v a d t X) := by
  rw [wrap,wrap,Factor.act_hook]
  congr 1
  funext r i c
  simp [post,Matrix.mul_apply]

/-- Pricing against a matrix target leg is equivalent, up to an additive
constant (independent of row scores!), to running the testing device. -/
lemma price_wrap (tf : Flat.TF Point (CPlus v.p))
    (f : Mat R' R (𝓞 F)) (hs hb) (m : ∀ t, R' t → ℝ) :
    let D := (G.post f hs hb).device m t
    ∃ p : ℝ, ∀ w : ℝ,
      let score : R' t → ℝ := fun r => w * m t r
      (G.wrap v a d t X *
        Factor.of (.leg 0 score) (fun r i => coeff v (f t i r))).price tf =
      (X * Factor.mapCoeff (CPlus.embed v)
        (D.atTest a id 0 d score)).price tf + p := by
  intro D
  refine ⟨d * D.base a, fun w => ?_⟩
  intro score
  rw [wrap,Factor.price_hook,Table.Device.atTest,map_mul,Factor.mapCoeff_of,
    Factor.mapCoeff_cash, ← mul_assoc, Factor.price_mul_cash]
  have e : Pose.atBase ⟨0,d⟩ a = Base.place ((d:ℝ) • a) := by
    change Base.place (0 + (d:ℝ) • a) = _
    rw [zero_add]
  rw [e, add_assoc, ← EReal.coe_add, neg_add_cancel,EReal.coe_zero,add_zero]
  refine congrArg (fun H => (X * H).price tf) (Factor.of_congr rfl fun i z => ?_)
  change _ = coeff v ((f ◆ G.g) t z.2 (i,z.1))
  simp [Matrix.mul_apply]

end CapBlock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
