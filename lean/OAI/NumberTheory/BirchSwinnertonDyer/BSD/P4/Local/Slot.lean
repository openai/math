module

public import OAI.NumberTheory.BirchSwinnertonDyer.Iter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Lag
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject
open SharedCat Adic Filter

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]

/-- Log cutoff at p^n. -/
def grid (p : Nat.Primes) (n : ℕ) : ℝ := n * Real.log (p : ℕ)

/-- Stage data. x n is multiplication by x^n, where x is the fundamental
shift on the chosen phase lift. -/
structure Slot (p : Nat.Primes) (H : C) where
  U (r t : ℝ) : Subobject H
  mono {r s : ℝ} (rs : r ≤ s) (t : ℝ) : U r t ≤ U s t
  anti (r : ℝ) : Antitone (U r)
  x (n : ℕ) : H ⟶ H
  x_zero : x 0 = 𝟙 _
  x_add (n m : ℕ) : x (n + m) = x n ≫ x m
  x_iso (n : ℕ) : IsIso (x n)
  push_x_le (n : ℕ) (r t : ℝ) : (U r t).push (x n) ≤ U r (t + (n : ℝ) / (p : ℕ))
  le_push_x (n : ℕ) (r t : ℝ) : U r (t + n) ≤ (U r t).push (x n)
  height : ℕ
  step (n : ℕ) (t : ℝ) : MapsTo (iter (x ((p : ℕ) ^ (n+1)) - (p : ℕ) • 𝟙 H) height)
    (U (grid p (n+1)) t) (U (grid p n) t)
  tf : TF p H
  complete : Adic.Complete p H
  quot_tf (r t : ℝ) : TF p (U r t).quot
  quot_complete (r t : ℝ) : Adic.Complete p (U r t).quot
  fill (r : ℝ) : Fill (fun n => U r (n : ℝ))

attribute [instance] Slot.x_iso
attribute [simp] Slot.x_zero

lemma log_pos (p : Nat.Primes) : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

@[simp] lemma grid_zero (p : Nat.Primes) : grid p 0 = 0 := by simp [grid]

lemma grid_strictMono (p : Nat.Primes) : StrictMono (grid p) :=
  fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (log_pos p)

lemma grid_nonneg (p : Nat.Primes) (n : ℕ) : 0 ≤ grid p n := by
  simpa using (grid_strictMono p).monotone (Nat.zero_le n)

lemma grid_cofinal (p : Nat.Primes) (r : ℝ) : ∃ n, r ≤ grid p n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r / Real.log (p : ℕ))
  exact ⟨n, (div_le_iff₀ (log_pos p)).mp hn.le⟩

variable {p : Nat.Primes} {G H : C}

/-- Mayer excision against the slot. X r is an explicit model of the
preimage of the base stage at log cutoff r. -/
structure Patch (A : Slot p H) (g : G ⟶ H) where
  X (r : ℝ) : C
  emb (r : ℝ) : X r ⟶ G
  mono (r : ℝ) : Mono (emb r)
  range (r : ℝ) : imageSubobject (emb r) = (A.U r 0).pull g
  epi (r t : ℝ) : Epi (g ≫ (A.U r t).proj)

attribute [instance] Patch.mono

namespace Slot

variable (A : Slot p H)

lemma le {r s t u : ℝ} (rs : r ≤ s) (ut : u ≤ t) :
    A.U r t ≤ A.U s u :=
  (A.mono rs t).trans (A.anti _ ut)

lemma maps_x (n : ℕ) (r t : ℝ) : MapsTo (A.x n) (A.U r t) (A.U r t) :=
  (A.push_x_le n r t).trans (A.anti _ (le_add_of_nonneg_right (by positivity)))

lemma step_of_le (n : ℕ) (t : ℝ) {h : ℕ} (le : A.height ≤ h) :
    MapsTo (iter (A.x ((p : ℕ) ^ (n+1)) - (p : ℕ) • 𝟙 H) h)
      (A.U (grid p (n+1)) t) (A.U (grid p n) t) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [iter_add]
  exact (A.step n t).comp (((A.maps_x ..).sub ((MapsTo.id _).nsmul _)).iter _)

lemma fill_of_tendsto (r : ℝ) {t : ℕ → ℝ} (m : Monotone t) (h : Tendsto t atTop atTop) :
    Fill (fun i => A.U r (t i)) := by
  refine (A.fill r).cofinal (fun _ _ le => A.anti _ (m le)) ?_ ?_
  · intro j
    obtain ⟨i, hi⟩ := (h.eventually (eventually_ge_atTop (j : ℝ))).exists
    exact ⟨i, A.anti _ hi⟩
  · intro i
    obtain ⟨j, hj⟩ := exists_nat_gt (t i)
    exact ⟨j, A.anti _ hj.le⟩

end Slot

namespace Patch

variable {A : Slot p H} {g : G ⟶ H} (P : Patch A g)

lemma emb_factors (r : ℝ) : (A.U r 0).Factors (P.emb r ≫ g) := by
  rw [← image_le_iff, image_comp, push_le_iff_le_pull, P.range]

def loc (r : ℝ) : P.X r ⟶ (A.U r 0 : C) := (A.U r 0).factorThru _ (P.emb_factors r)

@[reassoc (attr := simp)]
lemma loc_arrow (r : ℝ) : P.loc r ≫ (A.U r 0).arrow = P.emb r ≫ g := factorThru_arrow ..

variable {Y : C} {r s : ℝ}

lemma vanishes (f : Y ⟶ G) (h : (A.U r 0).Factors (f ≫ g)) :
    f ≫ cokernel.π (P.emb r) = 0 := by
  rw [← image_le_kernel_iff]
  have : imageSubobject f ≤ imageSubobject (P.emb r) := by
    rw [P.range, ← push_le_iff_le_pull, ← image_comp, image_le_iff]
    exact h
  exact this.trans (image_le_kernel_iff.mpr (cokernel.condition _))

def lift (f : Y ⟶ G) (h : (A.U r 0).Factors (f ≫ g)) : Y ⟶ P.X r :=
  Abelian.monoLift _ _ (P.vanishes _ h)

@[reassoc (attr := simp)]
lemma lift_emb (f : Y ⟶ G) (h : (A.U r 0).Factors (f ≫ g)) : P.lift _ h ≫ P.emb r = f :=
  Abelian.monoLift_comp ..

lemma factors_inc (rs : r ≤ s) : (A.U s 0).Factors (P.emb r ≫ g) :=
  image_le_iff.mp ((image_le_iff.mpr (P.emb_factors r)).trans (A.mono rs 0))

def inc (rs : r ≤ s) : P.X r ⟶ P.X s := P.lift _ (P.factors_inc rs)

@[reassoc (attr := simp)]
lemma inc_emb (rs : r ≤ s) : P.inc rs ≫ P.emb s = P.emb r := P.lift_emb ..

@[reassoc]
lemma inc_loc (rs : r ≤ s) :
    P.inc rs ≫ P.loc s = P.loc r ≫ ofLE _ _ (A.mono rs 0) := by
  rw [← cancel_mono (A.U s 0).arrow]
  simp

include P

lemma top (r t : ℝ) : imageSubobject g ⊔ A.U r t = ⊤ := by
  have e := congrArg (pull (A.U r t).proj) (image_eq_top_iff.mpr (P.epi r t))
  rw [image_comp, pull_push, ← pull_bot, pull_proj_bot, pull_top, sup_comm] at e
  exact e

lemma range_loc (r : ℝ) :
    imageSubobject (P.emb r ≫ g) = imageSubobject g ⊓ A.U r 0 := by
  rw [image_comp, P.range, push_pull]

lemma dense (r s t : ℝ) (le : A.U s t ≤ A.U r 0) :
    imageSubobject (P.emb r ≫ g) ⊔ A.U s t = A.U r 0 := by
  rw [P.range_loc, inf_comm, inf_sup_assoc_of_le _ le, P.top, inf_top_eq]

lemma dense_loc (r s t : ℝ) (le : A.U s t ≤ A.U r 0) :
    imageSubobject (P.loc r) ⊔ (A.U s t).pull (A.U r 0).arrow = ⊤ := by
  apply push_injective (A.U r 0).arrow
  rw [push_sup, push_pull, imageSubobject_mono (A.U r 0).arrow, mk_arrow, inf_eq_right.mpr le,
    ← image_comp, loc_arrow, P.dense _ _ _ le, push_arrow_top]

end Patch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local
