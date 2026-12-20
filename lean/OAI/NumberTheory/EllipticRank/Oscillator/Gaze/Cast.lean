module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Tick
public import OAI.NumberTheory.RankCircuits.Ramp.Boil
public import OAI.NumberTheory.RankCircuits.Ramp.Glacier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {B C D : Obj.{0}}

theorem boil_keyed [Testable D] [f : HFinite D] [ne : Nonempty D]
    {x : Packet E ⟶ᵢ B}
    (c : Packet E → D → ℝˢ) (l : Legal c) (h : ∀ p q, x p = x q → c p = c q) :
    Keyed x (boil c) := by
  obtain ⟨a,rfl⟩ := getArray l
  have hh (p q : Packet E) (e : x p = x q) : a p = a q := arr_ext (congrFun (h p q e))
  standardize with f ne hh
  intro p q e
  exact congrArg gibbs (hh p q e)

open HChannel

theorem delta_tuneful [HFinite B] {x : Packet E ⟶ᵢ B} (h : Named x)
    (m : songS.Mod (info B)) :
    Tuneful (delta x) :=
  ⟨by brief,by rwa [Gentle, show out (delta x) = B by standardize; rfl]⟩

theorem delta_keyed [HFinite B] (x : Packet E ⟶ᵢ B) :
    Keyed x (delta x) := by
  standardize; exact fun _ _ h => congrArg Prob.point h

variable {n : ℕˢ} [NeZero n]

theorem salt_boil (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    salt x σ = boil (fun p => saltCost σ (x p)) := rfl

theorem salt_out (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    out (salt x σ) = HZMod n := boil_out _

theorem salt_keyed (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    Keyed x (salt x σ) := by
  standardize
  intro _ _ e; simp [heat,e]

theorem salt_tuneful (b : Briefly n) (h : hlog n ≤ Q 600)
    {x : Packet E ⟶ᵢ HZMod n} (v : Briefly x) {σ : ℝˢ} (t : Briefly σ) :
    Tuneful (salt x σ) := by
  refine ⟨by brief,?_⟩
  rw [Gentle,salt_out]
  rw [← info_zmod] at h
  trop [info_nonneg (HZMod n)]
