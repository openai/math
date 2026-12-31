module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Boundary
public import OAI.CategoryTheory.Langlands.Prolongation.Limit
public import OAI.NumberTheory.Langlands.ATQuot
import OAI.CategoryTheory.Langlands.SeqA.ExactLimit.DenseLimit

/-!
# Two-chart Čech complex for the pencil
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac Topology ENNReal
open Arrow Prolongation Filter

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}

open SeqA

variable (c)

/-- System to localize at one variable. -/
def chart (p : Nat.Primes) (w : ℝ) (u : ℕ → ℝ) : AF V (SeqA (Prolongation H)) :=
  shape.lift (fun n => c.H0 (w+u n)) (fun _ => c.rad0 p _ _)

/-- System for overlap: localize at the product of two variables. -/
def overlap (p q : Nat.Primes) (w : ℝ) (u : ℕ → ℝ) : AF V (SeqA (Prolongation H)) :=
  shape.lift (fun n => c.H0 (w+2*u n)) fun n =>
    (c.rad0 p _ (w+u n+u (n+1))).seq (c.rad0 q _ _)

variable {c}

/-- Exactness on any localization. -/
theorem SheafExact.sweep (h : c.SheafExact) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (s : ∀ n, AT (c.H0 (r n)) (c.H0 (r (n+1)))) :
    ((shape.lift (fun n => c.H0 (r n)) s).seq (limit H).F).Exact := by
  intro X Y Z f g he
  have l n := h.1 (r n) he.exact he.monic
  refine ⟨(limit H).exact.map_monic (shape.monic_iff.mpr fun n => (l n).2),
    (limit H).exact.map_exact (shape.exact_iff.mpr fun n => (l n).1),
    (limit H).epic_of_dense (faithful H) _ (fun i ε hε => ?_)⟩
  exact ((eventually_ge_atTop i).and
    (((h.2 g he.epic).comp hr).eventually (gt_mem_nhds hε))).exists


theorem SheafExact.chart (h : c.SheafExact) (p w) (u) (hu : Tendsto u atTop atTop) :
    ((c.chart p w u).seq (limit H).F).Exact :=
  h.sweep _ (tendsto_atTop_add_const_left _ w hu) _

theorem SheafExact.overlap (h : c.SheafExact) (p q w) (u) (hu : Tendsto u atTop atTop) :
    ((c.overlap p q w u).seq (limit H).F).Exact :=
  h.sweep _ (tendsto_atTop_add_const_left _ w (hu.const_mul_atTop zero_lt_two)) _

namespace PencilCertificate

variable (hc : c.PencilCertificate) (p q : Nat.Primes) (w : ℝ) {u : ℕ → ℝ}
  (hu : ∀ n, 0 ≤ u n) (hm : Monotone u)

include hc hu hm

set_option backward.isDefEq.respectTransparency.types false in
def toCharts :
    AT ((c.H0 w).seq (SeqA.const _))
      ((c.chart p w u).bipTwo (c.chart q w u)) where
  app X := shape.hom (fun n => bip.lift ((c.rad0 p w (w+u n)).app X)
      ((c.rad0 q w (w+u n)).app X)) fun n => by
    change bip.lift _ _ ≫ₐ bip.map _ _ = aid _ ≫ₐ bip.lift _ _
    have h₁ := le_add_of_nonneg_right (a := w) (hu n)
    have h₂ := add_le_add_right (hm (Nat.le_succ n)) w
    apply bip.ext_in <;> simp
    all_goals exact hc.good.rad0_trans trivial h₁ h₂ X
  natural {X Y} f := shape.ext fun n => by
    change (c.H0 w).map f ≫ₐ bip.lift _ _ = bip.lift _ _ ≫ₐ bip.map _ _
    apply bip.ext_in <;> simp
    · exact (c.rad0 p w (w+u n)).natural f
    · exact (c.rad0 q w (w+u n)).natural f

set_option backward.isDefEq.respectTransparency.types false in
def difference :
    AT ((c.chart p w u).bipTwo (c.chart q w u)) (c.overlap p q w u) where
  app X := shape.hom (fun n => bip.desc ((c.rad0 q (w+u n) (w+2*u n)).app X)
      (-((c.rad0 p (w+u n) (w+2*u n)).app X))) fun n =>
    hc.good.rad0_switch p q X w (hu n) (hm (Nat.le_succ n))
  natural {X Y} f := shape.ext fun n => by
    change bip.map _ _ ≫ₐ bip.desc _ _ = bip.desc _ _ ≫ₐ (c.H0 _).map f
    apply bip.ext_out <;> simp
    · exact (c.rad0 q (w+u n) (w+2*u n)).natural f
    · erw [Mor.seq_neg,Mor.neg_seq]
      apply congrArg Neg.neg
      exact (c.rad0 p (w+u n) (w+2*u n)).natural f

def connector (hne : p ≠ q) :
    AT (c.overlap p q w u) ((c.H1 w).seq (SeqA.const _)) where
  app X := shape.hom (fun n => boundary (hc.koszul hne) w X (hu n)) fun n => by
    have := (hc.computes hne).trans w X (hu n) (hm (Nat.le_succ n))
    rw [← Mor.seq_assoc] at this
    exact (Mor.seq_aid _).trans this.symm
  natural f := shape.ext fun n => (hc.computes hne).natural w f (hu n)

/-- Čech cohomology: after taking direct limits, the four-term sequence
with outer terms H⁰ and H¹ (constant systems) is exact. For the pencil
at step h, use u n = n*h. -/
theorem cech (hne : p ≠ q) (ht : Tendsto u atTop atTop) (X) :
    let L := (limit H).F
    let a := L.map ((hc.toCharts p q w hu hm).app X)
    let b := L.map ((hc.difference p q w hu hm).app X)
    let d := L.map ((hc.connector p q w hu hm hne).app X)
    a.Monic ∧ ExactA a b ∧ ExactA b d ∧ d.Epic := by
  have h n := (hc.koszul hne).rad0 (z := w + 2*u n)
    (le_add_of_nonneg_right (a := w) (hu n)) (le_add_of_nonneg_right (hu n)) (by ring) X
  have l := (limit H).exact
  refine ⟨l.map_monic (shape.monic_iff.mpr fun n => (h n).2),
    l.map_exact (shape.exact_iff.mpr fun n => (h n).1),
    l.map_exact (shape.exact_iff.mpr fun n => (hc.computes hne).exact w X (hu n)),
    (limit H).epic_of_dense (Prolongation.faithful H) _ ?_⟩
  intro i ε hε
  obtain ⟨n,hn,hlt⟩ := ((eventually_ge_atTop i).and
    (ht.eventually ((hc.computes hne).dense w X ε hε))).exists
  exact ⟨n,hn,hlt (hu n)⟩

end PencilCertificate
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
