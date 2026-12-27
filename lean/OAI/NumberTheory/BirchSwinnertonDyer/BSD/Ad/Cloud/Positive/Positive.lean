module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.PositiveProofs

/-!
# Positivity API
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row H2 _root_.Filter Filter

variable {A B : Slot} {e : Env}
variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {test : (ℂ → K) → Prop} {other : (ℂ → L) → Prop}

namespace Cloud

variable [Live A] [Live B]

namespace Positive
variable {X : (ℕ → K) → Cloud e A} {Y : (ℕ → K) → Cloud e B}

theorem const (X : Cloud e A) : Positive test (fun _ => X) := by exact PositiveProofs.const X

theorem approx (h : ∀ ε : ℝ, 0 < ε → ∃ X', Positive test X' ∧
    ∀ x, gap (X x) (X' x) ≤ ε ∧ gap (X' x) (X x) ≤ ε) :
    Positive test X := by exact PositiveProofs.approx h

theorem approx_dist (h : ∀ ε : ℝ, 0 < ε → ∃ X', Positive test X' ∧
    ∀ x, dist (X x) (X' x) ≤ ε) :
    Positive test X := by exact PositiveProofs.approx_dist h

theorem pull (h : Positive test X) (f : ℕ → L → K)
    (hc : ∀ i, Continuous (f i))
    (hk : ∀ i d, other d → test (f i ∘ d)) :
    Positive other (fun y => X (fun i => f i (y i))) := by exact PositiveProofs.pull h f hc hk

theorem ten (h : Positive test X) (k : Positive test Y) :
    Positive test (fun x => (X x).ten (Y x)) := by exact PositiveProofs.ten h k

theorem sum (h : Positive test X) (k : Positive test Y) (hp : e.Peers A B) :
    Positive test (fun x => (X x).sum (Y x)) := by exact PositiveProofs.sum h k hp

theorem extend (h : Positive test X) (k : Positive test Y)
    {F : (ℕ → K) → Op B A} (hf : OpHol test F) (ha : ∀ x, e.Admits (F x)) :
    Positive test (fun x => (X x).extend (F x) (Y x)) := by exact PositiveProofs.extend h k hf ha

theorem act (h : Positive test X) {g : (ℕ → K) → BasisChange B A}
    (hg : OpHol test fun x => (g x).mat) (hr : ∀ x, e.Ready (g x)) :
    Positive test (fun x => act (g x) (X x)) := by exact PositiveProofs.act h hg hr

theorem volume (h : Positive test X) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ℕ → K → ℝ, (∀ i, DiskUpper test (v i)) ∧
      ∀ x : ℕ → K, ∀ᶠ i in e.u, |vol (X x) - v i (x i)| ≤ ε := by exact PositiveProofs.volume h ε hε

theorem sup {X'} (h : Positive test X) (k : Positive test X') :
    Positive test (fun x => X x ⊔ X' x) := by
  simpa using h.extend k (.const 1) (fun _ => .one)

theorem amp (h : Positive test X) (B : Slot) [Live B] :
    Positive test (fun x => (X x).amp B) := h.ten (const 0)

theorem act_const (h : Positive test X) {g : BasisChange B A} (hr : e.Ready g) :
    Positive test (fun x => Cloud.act g (X x)) :=
  h.act (.const _) (fun _ => hr)

theorem perm (h : Positive test X) (s : Reindex A B) :
    Positive test (fun x => perm s (X x)) :=
  h.act_const (.perm s)

theorem shift (h : Positive test X) (s : ℝ) :
    Positive test (fun x => shift s (X x)) := by
  simpa using h.act_const (.lift s)

end Positive
end Cloud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
