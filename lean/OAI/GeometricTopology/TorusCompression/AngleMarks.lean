module

public import OAI.GeometricTopology.TorusCompression.Composition
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusSubdivision TorusEmbedding InvarianceOfDomain _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section

abbrev AngleCircle := AddCircle (1 : ℝ)

def angleEquiv : AngleCircle ≃ₜ UnitCircle := AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)
def circleAt (x : ℝ) : SquareBoundary := circleEquiv.symm (angleEquiv x)
def coreAt (x : ℝ) : OpenSolidTorus := (0, circleAt x)
@[fun_prop] theorem continuous_circleAt : Continuous circleAt := circleEquiv.symm.continuous.comp (angleEquiv.continuous.comp (AddCircle.continuous_mk' _))
@[fun_prop] theorem aim_up : Continuous coreAt := continuous_const.prodMk continuous_circleAt
@[simp] lemma sky_solid (x : ℝ) : coreAt x ∈ solid := by simp [coreAt]
lemma periodic_coreAt : Periodic coreAt 1 := fun x => Prod.ext rfl (congrArg (circleEquiv.symm ∘ angleEquiv) (show ((↑(x+1)) : AngleCircle) = x from by rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]))
lemma exists_parameter (x : SquareBoundary) : ∃ r ∈ Icc 0 1, circleAt r = x := by
 let y := angleEquiv.symm (circleEquiv x)
 obtain ⟨r, v, u⟩ := (show y ∈ ((fun x : ℝ => (↑x : AngleCircle)) '' Icc 0 1) from by rw [show Icc (0 : ℝ) 1 = Icc 0 (0+1) from by simp]; exact (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ (mem_univ y))
 refine ⟨r, v,?_⟩; unfold circleAt; dsimp only at u; rw [u]; simp [y]

variable {M : Type*} [PseudoMetricSpace M] {h k : ℝ → M}

abbrev SmallOscillation (h : ℝ → M) (ε a b : ℝ) := ∀ x ∈ Icc a b,∀ y ∈ Icc a b, dist (h x) (h y) ≤ ε
inductive SmallPartition (h : ℝ → M) (ε : ℝ) : ℕ → ℝ → ℝ → Prop
 | nil x : SmallPartition h ε 0 x x
 | put {x y z n} : x<y → SmallOscillation h ε x y → SmallPartition h ε n y z → SmallPartition h ε (n+1) x z
namespace SmallPartition
variable {x y a b c ε δ : ℝ} {m n : ℕ}
lemma le (p : SmallPartition h ε n x y) : x ≤ y := by induction p with
| nil => exact le_rfl
| put h _ _ k => exact le_trans h.le k
lemma lt (p : SmallPartition h ε (n+1) x y) :
    x<y := by cases p with | put h _ k => exact lt_of_lt_of_le h k.le
lemma smallOscillation_of_one (p : SmallPartition h ε 1 x y) :
    SmallOscillation h ε x y := by cases p with | put h t k => cases k; exact t
lemma append (p : SmallPartition h ε m a b) (q : SmallPartition h ε n b c) : SmallPartition h ε
    (m+n) a c := by
 induction p with
 | nil => rw [Nat.zero_add]; exact q
 | put h s r IH => rw [Nat.succ_add]; exact .put h s (IH q)
lemma split (p : SmallPartition h ε (m+n) a b) :
    ∃ c, SmallPartition h ε m a c ∧ SmallPartition h ε n c b := by
 induction m generalizing a
 · exact ⟨a, nil _, by simpa using p⟩
 rename_i k IH; rw [Nat.succ_add] at p; cases p with | put t s r => obtain ⟨q, d, u⟩ := IH r; exact ⟨q, put t s d, u⟩

lemma monotone_reparam {μ : ℝ → ℝ} (u : StrictMono μ) (p : SmallPartition h ε n a b)
  (t : ∀ x y, a ≤ x → x<y → y ≤ b → SmallOscillation h ε x y → SmallOscillation k δ (μ x) (μ y)) : SmallPartition k δ n (μ a) (μ b) := by
 induction p with
 | nil => exact nil _
 | put x h p R => exact put (u x) (t _ _ le_rfl x p.le h) (R (fun _ _ l => t _ _ (le_trans x.le l)))
lemma antitone_reparam {μ : ℝ → ℝ} (u : StrictAnti μ) (p : SmallPartition h ε n a b)
  (t : ∀ x y, a ≤ x → x<y → y ≤ b → SmallOscillation h ε x y → SmallOscillation k δ (μ y) (μ x)) : SmallPartition k δ n (μ b) (μ a) := by
 induction p with
 | nil => exact nil _
 | put x h p R => exact (R (fun _ _ l => t _ _ (le_trans x.le l))).append (put (u x) (t _ _ le_rfl x p.le h) (nil _))

end SmallPartition
end
end GeometricTopology.TorusCompression

end

end OAI
