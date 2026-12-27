module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Decays.Decays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace Decays

variable {I : Type*} {u g : I → ℝ} {J : I → Type*} {cost : Sigma J → ℝ}

/-- A grading adaptable to gain `cost`: its degree is moderate relative
to the base parameter and `cost`. -/
def Pays (G : Grading u J) (cost : Sigma J → ℝ) : Prop :=
  (∀ x, 0 ≤ cost x) ∧
    Moderate (fun x => |u x.1| + ell (cost x)) (fun x => G.deg x.1 x.2)

lemma pays_deg (G : Grading u J) : Pays G (fun x => G.deg x.1 x.2) :=
  ⟨fun _ => Nat.cast_nonneg _, G.moderate_deg⟩

lemma Pays.regrade {G : Grading u J} (h : Pays G cost) {c : ℝ} (hc : 0 < c) :
    ∃ G' : Grading u J, Poly G'.param G.param ∧
      ∀ x : Sigma J, (G'.deg x.1 x.2 : ℝ) ≤ c * cost x := by
  let d (x : Sigma J) := ⌊c * cost x⌋₊
  let v (x : Sigma J) := |u x.1| + ell (d x)
  have hd : Moderate v cost := by
    have hh : Moderate v (fun x => (d x + 1 : ℝ) / c) := by
      unfold v
      growth_bound
    apply hh.of_le'
    intro x
    rw [abs_of_nonneg (h.1 x)]
    exact (le_div_iff₀' hc).mpr (Nat.lt_floor_add_one _).le
  have hdeg := h.2.mono (u := v) (by unfold v at *; growth_bound)
  let G' := G.regrade (fun i j => d ⟨i, j⟩) hdeg
  refine ⟨G', ?_, fun x => Nat.floor_le (mul_nonneg hc.le (h.1 x))⟩
  exact G'.poly_base.abs.add hdeg.ell

variable [CostLinear ℝ C] {G : Grading u J}
  {f : ∀ i, J i → End (Formal.of W)} {a : ℝ}

/-- Inner summation preserving any gain already uniform over
the outer indices. The other hypothesis gives gain paying for a
grading of the summation fiber. -/
lemma grade (hp : Pays G cost)
    (hc : Decays G.param a cost (fun x => f x.1 x.2))
    (hg : Decays G.param a (fun x => g x.1) (fun x => f x.1 x.2)) :
    (∀ i, Summable (f i)) ∧ Decays u a g (fun i => ∑' j, f i j) := by
  obtain ⟨b, c, _, hc', hw⟩ := (hg.gain_nonneg.gain_add hc).pm
  obtain ⟨G', hu, hd⟩ := hp.regrade hc'
  let w (i : I) := -c * max (g i) 0
  have hw' := (hw.mono hu).of_le (v := G'.decay w) fun x => by
    rw [mul_add, Grading.decay, sub_eq_add_neg]
    exact add_le_add le_rfl ((neg_mul ..).le.trans (neg_le_neg (hd x)))
  refine ⟨PMWeight.summable (F := f) (a := fun _ => a) (b := fun _ => b) (w := w) G' hw', ?_⟩
  have H := PMWeight.tsum (F := f) (a := fun _ => a) (b := fun _ => b) (w := w) G' hw'
  exact (of_pm (fun _ => le_max_right ..) hc' H).of_le fun _ => le_max_left ..

lemma summable (hp : Pays G cost)
    (hc : Decays G.param a cost (fun x => f x.1 x.2)) :
    ∀ i, Summable (f i) :=
  (grade (g := fun _ => 0) hp hc hc.gain_zero).1

lemma tsum (hp : Pays G cost)
    (hc : Decays G.param a cost (fun x => f x.1 x.2))
    (hg : Decays G.param a (fun x => g x.1) (fun x => f x.1 x.2)) :
    Decays u a g (fun i => ∑' j, f i j) :=
  (grade hp hc hg).2

end Decays

namespace RList

/-- Grade by square-root depth. -/
def grading (X : RList) {I : Type*} (u : I → ℝ) : Grading u (fun _ => X) where
  deg _ := X.r
  finite _ m := (X.count_r.fin m).to_subtype
  moderate := by
    have h : Poly (fun n : ℕ => n)
        (fun n => (Nat.card {j // X.r j ≤ n} : ℝ)) :=
      X.count_r.poly.congr fun n => congrArg _ (Nat.card_coe_set_eq _).symm
    growth_bound

end RList

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
