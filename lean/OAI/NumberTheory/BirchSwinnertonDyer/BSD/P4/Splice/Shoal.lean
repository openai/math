module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# The slot of a tower

The tower is the integral local object presented as its reductions;
at each reduction are given a family of depths at each cutoff.
`Roll` is the additional data of x.
Here cutoff r is in log units; a depth d is absolute, and will be
`β + t log p` at excess depth t with baseline β.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject Opposite SharedCat Adic

variable {C : Type*} [Category* C] [Abelian C]

open Local

variable {X Y : ℕᵒᵖ ⥤ C}

/-- A two-parameter family of depths with completeness properties. -/
structure Shoal (p : Nat.Primes) (U : ℝ → ℝ → Levels X) : Prop where
  flat : FlatTower p X
  paved (r d : ℝ) : Paved p (U r d)
  mono {r s : ℝ} (rs : r ≤ s) (d : ℝ) : U r d ≤ U s d
  anti (r : ℝ) : Antitone (U r)
  fill (r : ℝ) (m) : Fill (fun n => U r (n : ℝ) m)

def depth (p : Nat.Primes) (β t : ℝ) : ℝ := β + t * Real.log (p : ℕ)

@[simp] lemma depth_zero (p : Nat.Primes) (β : ℝ) : depth p β 0 = β := by simp [depth]

lemma depth_add (p : Nat.Primes) (β t u : ℝ) :
    depth p β (t+u) = depth p β t + u * Real.log (p : ℕ) := by
  rw [depth, depth, add_mul, add_assoc]

lemma depth_mono (p : Nat.Primes) (β : ℝ) : Monotone (depth p β) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Local.log_pos p).le)

lemma depth_tail (p : Nat.Primes) (β d : ℝ) : ∃ n : ℕ, d ≤ depth p β n := by
  obtain ⟨n,h⟩ := exists_nat_gt ((d - β) / Real.log (p : ℕ))
  exact ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ (Local.log_pos p)).mp h.le)⟩

/-- The formal local shift. -/
structure Roll (p : Nat.Primes) (U : ℝ → ℝ → Levels X) where
  x (n : ℕ) : X ⟶ X
  x_zero (m) : (x 0).app m = 𝟙 _
  x_add (a b : ℕ) (m) : (x (a+b)).app m = (x a).app m ≫ (x b).app m
  x_iso (n : ℕ) (m) : IsIso ((x n).app m)
  push_x_le (n : ℕ) (m) (r d : ℝ) :
    (U r d m).push ((x n).app m) ≤
      U r (d + (n : ℝ) / (p : ℕ) * Real.log (p : ℕ)) m
  le_push_x (n : ℕ) (m) (r d : ℝ) :
    U r (d + n * Real.log (p : ℕ)) m ≤ (U r d m).push ((x n).app m)
  height : ℕ
  step (n : ℕ) (m) (d : ℝ) :
    MapsTo (iter ((x ((p : ℕ) ^ (n+1))).app m - (p : ℕ) • 𝟙 _) height)
      (U (grid p (n+1)) d m) (U (grid p n) d m)

variable {p : Nat.Primes} {U : ℝ → ℝ → Levels X}

attribute [instance] Roll.x_iso

instance (z : Roll p U) (n : ℕ) : IsIso (z.x n) :=
  NatIso.isIso_of_isIso_app _

variable [HasLimitsOfShape ℕᵒᵖ C] [SubobjectComplete C]

namespace Shoal

variable (h : Shoal p U)
include h

lemma bed_fill (r : ℝ) : Fill (fun n => bed (U r (n : ℝ))) :=
  Paved.fill (fun _ => h.paved _ _) (h.fill r)

lemma bed_fill_depth (r β : ℝ) : Fill (fun n => bed (U r (depth p β n))) := by
  refine (h.bed_fill r).cofinal (fun _ _ e => bed.mono (h.anti r (depth_mono p β
    (by exact_mod_cast e)))) ?_ ?_
  · intro j
    obtain ⟨i,e⟩ := depth_tail p β j
    exact ⟨i, bed.mono (h.anti r e)⟩
  · intro i
    obtain ⟨j,e⟩ := exists_nat_gt (depth p β i)
    exact ⟨j, bed.mono (h.anti r e.le)⟩

variable [Replete C] [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]

def slot (z : Roll p U) (β : ℝ) : Slot p (limit X) where
  U r t := bed (U r (depth p β t))
  mono rs _ := bed.mono (h.mono rs _)
  anti r := fun _ _ e => bed.mono (h.anti r (depth_mono p β e))
  x n := limMap (z.x n)
  x_zero := by
    have : z.x 0 = 𝟙 _ := NatTrans.ext (by ext; exact z.x_zero _)
    rw [this]
    exact lim.map_id _
  x_add a b := by
    have : z.x (a+b) = z.x a ≫ z.x b := NatTrans.ext (by ext; exact z.x_add ..)
    rw [this]
    exact lim.map_comp _ _
  x_iso n := inferInstanceAs (IsIso (lim.map (z.x n)))
  push_x_le n r t := by
    rw [depth_add]
    exact bed.map_lim _ (fun _ => z.push_x_le ..)
  le_push_x n r t := by
    let : Epi (limMap (z.x n)) := inferInstanceAs (Epi (lim.map (z.x n)))
    rw [depth_add, ← push_pull_of_epi (limMap (z.x n)) (bed _), bed.pull_lim]
    refine push_mono _ (bed.mono fun m => ?_)
    rw [← pull_push_of_mono ((z.x n).app m) (U r (depth p β t) m)]
    exact pull_mono _ (z.le_push_x ..)
  height := z.height
  step n t := by
    let : (lim (J := ℕᵒᵖ) (C := C)).Additive :=
      Functor.additive_of_preserves_binary_products _
    change MapsTo (X := lim.obj X) (Y := lim.obj X)
      (iter (lim.map _ - (p : ℕ) • 𝟙 (lim.obj X)) z.height) _ _
    erw [← lim.map_id X, ← lim.map_nsmul, ← lim.map_sub, ← map_iter]
    refine bed.map_lim _ (fun m => ?_)
    rw [iter_app]
    exact z.step ..
  tf := h.flat.tf
  complete := h.flat.complete
  quot_tf _ _ := (h.paved _ _).quot_tf h.flat
  quot_complete _ _ :=
    by exact Adic.Complete.of_epi h.flat.complete (bed.quot_separated h.flat _) (bed _).proj
  fill r := h.bed_fill_depth r β

lemma slot_height (z : Roll p U) (β : ℝ) :
    (h.slot z β).height = z.height := rfl

lemma slot_U (z : Roll p U) (β r t : ℝ) :
    (h.slot z β).U r t = bed (U r (depth p β t)) := rfl

lemma slot_base (z : Roll p U) (β r : ℝ) :
    (h.slot z β).U r 0 = bed (U r β) := by rw [slot_U, depth_zero]

end Shoal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
