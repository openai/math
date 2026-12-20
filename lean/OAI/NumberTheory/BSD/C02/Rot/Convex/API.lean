module
public import OAI.NumberTheory.BSD.C02.Rot.Convex.Leg
public import OAI.NumberTheory.BSD.C02.Rot.Prices

/-! # Warm joint convexity, asymptotically -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open RankCircuits Transcendence.Tensor Filter
open scoped Classical

/-- Allowed growth scale for log dimensions. -/
def bandwidth (a b : Site) (n : ℕ+) : ℝ :=
  if a ∈ Set.range loc ∧ b ∈ Set.range loc then √(n : ℝ) else 1

lemma one_le_bandwidth (a b : Site) (n : ℕ+) : 1 ≤ bandwidth a b n := by
  unfold bandwidth
  split
  · exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n.val from n.2))
  · exact le_rfl

lemma bandwidth_loc (a b : Base) (n : ℕ+) :
    bandwidth (loc a) (loc b) n = √(n : ℝ) := by simp [bandwidth]

/-- Warm joint convexity, up to an error uniform over tensors. -/
def Banded {I : Type} (t : ℝ) (a b m : I → Site) {n : ℕ+}
    (P : Warm n) (err : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout I X) (T : X → ℂ)
    (B : ℝ), 0 ≤ B →
    (∀ i, Real.log (Nat.card (L.Leg i)) ≤ B * bandwidth (a i) (b i) n) →
    P.real (L.map m) T ≤
      (1 - t) * P.real (L.map a) T + t * P.real (L.map b) T + err * B

class WarmConvexAPI : Prop where
  estimate {F : NF} (p : PF F) (σ : Arch F) {I : Type} [Finite I]
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (a b m : I → Site)
    (h : ∀ i, Scene.Mix t (a i) (b i) (m i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ err : Warm n → ℝ,
        (∀ P, 0 ≤ err P) ∧ Mean.Bounded err ∧
        (p.arch n σ).avg (fun j => err (p.warm n σ j)) ≤ ε ∧
        ∀ P, Banded t a b m P (err P)

end OAI.NumberTheory.BSD.C02.Rot
