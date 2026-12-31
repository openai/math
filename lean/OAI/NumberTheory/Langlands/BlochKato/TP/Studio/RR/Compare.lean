module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Lenspot

/-!
# Quantitative comparison on a lattice expression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

theorem Term.charge_add {ι : Type*} (p : Term ι) (f g : ι → ℝ) :
    p.charge (fun i => f i + g i) = p.charge f + p.charge g := by
  induction p with
  | gen => rfl
  | cup p q hp hq | cap p q hp hq =>
    simp only [charge,hp,hq]; ring

theorem Term.charge_cont {ι : Type*} (p : Term ι) {f : ℝ → ι → ℝ}
    (h : ∀ i, Continuous fun x => f x i) :
    Continuous (fun x => p.charge (f x)) := by
  induction p with
  | gen => exact h _
  | cup p q hp hq | cap p q hp hq => exact hp.add hq

def err₁ (e r s k : ℝ) := ((s+e) * slope e r - r*s)*k
def err₂ (e r k : ℝ) := r*e*k

def err (e r s k : ℝ) := err₁ e r s k + err₂ e r k

theorem err_zero (r s k) : err 0 r s k = 0 := by
  unfold err err₁ err₂ slope
  ring

theorem err_cont (r s k) : Continuous (fun e => err e r s k) := by
  unfold err err₁ err₂ slope
  fun_prop

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
namespace Booth
variable {R : Rates K} {t : Weight} {W : Box (Pole K) → L}
  {p : Seam K} {e m : ℝ} {A S : Pole K} {F : Profile K} {x y z : ℕ}
  (b : Booth R t W x y z p e m A S F)
variable [Fine K] [HaveEdgeGeometry]

theorem compare {D G I : Pole K} (c : Token p e m D G I) {ι : Type*}
    (q : Term ι) {C : Box (Pole K)} (w : (t.atBox C).w z = p.mass + m)
    {B : ι → Box (Pole K)} {r s k : ι → ℝ}
    (h : ∀ i ∈ q.vars, b.Height (B i) (r i) (s i) ∧ Receipt R p e (s i) S F ∧
      (t.atBox (B i)).coeff {y,z,x} = k i ∧ B i ≤ C) :
    |rk (q.eval (fun i => b.U (B i))) - rk (q.eval (fun i => b.N D G (B i)))| ≤
      m * q.charge (fun i => err e (r i) (s i) (k i)) := by
  have le i hi := (h i hi).2.2.2
  unfold err
  rw [q.charge_add, mul_add, ← q.charge_mul, ← q.charge_mul]
  refine (abs_sub_le _ (rk (q.eval (fun i => b.V (B i)))) _).trans (add_le_add ?_ ?_)
  · apply q.compare_abs (b.inj_u w) (b.inj_v w)
      (fun i hi => b.mono_u (le i hi)) (fun i hi => b.mono_v (le i hi))
    intro i hi
    obtain ⟨ht,rc,eq,lt⟩ := h i hi
    rw [b.rank_u ht,b.rank_v ht]
    refine ⟨rfl,(gap_anti_right (b.mono_bell lt) _).trans ((b.joint ht rc).trans ?_)⟩
    rw [eq]
    unfold err₁
    exact le_of_eq (by ring)
  · apply q.compare_abs (b.spot_v w c) (b.inj_n w c)
      (fun i hi => b.mono_v (le i hi)) (fun i hi => b.mono_n D G (le i hi))
    intro i hi
    obtain ⟨ht,_,eq,lt⟩ := h i hi
    rw [b.rank_v ht,b.rank_n ht c]
    refine ⟨rfl,(gap_anti_right (b.mono_den I lt) _).trans ((b.one_cost ht c).trans ?_)⟩
    rw [eq]
    unfold err₂
    exact le_of_eq (by ring)

end Booth
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
