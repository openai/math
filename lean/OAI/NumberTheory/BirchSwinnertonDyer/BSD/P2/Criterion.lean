module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CriterionProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat Filter

namespace Rx

/-- Uniform threshold: control the residual widths by one seminorm. -/
theorem clear_of_decayNorm (F : Level) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ (P : Rx) (D : Pole × Pole), P.seam.Smooth → P.seam.AtLevel F →
        P.mu + M * P.seam.decayNorm (1/4) k < D.1.width →
        P.nu + M * P.seam.decayNorm (1/4) k < D.2.width →
        P.Clear D := by
  exact clear_of_decayNorm_proof F

/-- In particular thresholds for bounded linear combinations of
a fixed finite list and pins of bounded width. -/
theorem clear_list {ι : Type*} [Fintype ι] (p : ι → Profile)
    (hp : ∀ i, (p i).Smooth) (C : ℝ) :
    ∀ᶠ D in wideRects, ∀ (P : Rx) (c : ι → ℝ),
      (∀ i, |c i| ≤ C) →
      P.seam = ∑ i, (c i) • p i →
      P.x.width ≤ C → P.y.width ≤ C →
      P.Clear D := by
  exact clear_list_proof p hp C

theorem eventually_clear (P : Rx) (hp : P.seam.Smooth) :
    ∀ᶠ D in wideRects, P.Clear D := by
  exact eventually_clear_proof P hp

end Rx


namespace PairSheet
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] [Length.Complete C]
variable {W : PairSheet C} {r : ℝ}
attribute [local instance 2000] Preorder.smallCategory
variable {D E : Pole × Pole} {P Q : Rx}

theorem pCrit_iff_isSharp (W : PairSheet C) (r : ℝ) :
    W.PCrit r ↔ W.IsSharp r := by
  exact pCrit_iff_isSharp_proof W r

theorem PCrit.isSharp (h : W.PCrit r) : W.IsSharp r :=
  (W.pCrit_iff_isSharp r).mp h

theorem IsSharp.pCrit (h : W.IsSharp r) : W.PCrit r :=
  (W.pCrit_iff_isSharp r).mpr h

/-- The inner approximation for a compact seam must be the whole kernel,
even at narrow rectangles. -/
theorem PCrit.pocket_eq (h : W.PCrit r) {p : Profile}
    (hp0 : 0 ≤ p) (hp : p.Smooth) (hc : p.Compact)
    {J} (hj : W.Pocket r p J) (D) :
    J D = W.vanish D p := by
  exact PCrit.pocket_eq_proof h hp0 hp hc hj D

namespace IsTight

theorem pocket (h : W.IsTight r) {p : Profile}
    (hp0 : 0 ≤ p) (hp : p.Smooth) :
    W.Pocket r p (fun D => W.vanish D p) := by
  exact pocket_proof h hp0 hp

theorem kernel_pull (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (rise : AnchorRise D E) :
    (W.kernel E P).pull (W.incl rise.le) = W.kernel D P := by
  exact kernel_pull_proof h hp0 hpp hp rise

theorem kernel_lower (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (hw : P.Wide D) :
    r * P.B D ≤ size (W.kernel D P) := by
  exact kernel_lower_proof h hp0 hpp hp hw

/-- The exact section length. Sufficient width thresholds are
independent of the pair. -/
theorem kernel_length (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) (hw : P.Clear D) :
    size (W.kernel D P) = r * P.B D := by
  exact kernel_length_proof h hp0 hpp hp hw


theorem kernel_length_good (h : W.IsTight r) (hp : P.Good) (hw : P.Clear D) :
    size (W.kernel D P) = r * P.B D :=
  h.kernel_length hp.nonneg hp.pinned hp.smooth hw

theorem kernel_length_eventually (h : W.IsTight r)
    (hp0 : 0 ≤ P) (hpp : P.Pinned) (hp : P.seam.Smooth) :
    ∀ᶠ D in wideRects, size (W.kernel D P) = r * P.B D :=
  (P.eventually_clear hp).mono fun _ hw => h.kernel_length hp0 hpp hp hw

/-- Injection on contacts after any anchor increase. -/
theorem pull_kernel_sup (h : W.IsTight r)
    (hp : P.Good) (hq : Q.Good) (hd : P ⊓ Q = 0)
    (hw : (P+Q).Wide D) (he : size (W.kernel D (P+Q)) = r * (P+Q).B D)
    (rise : AnchorRise D E) :
    (W.kernel E P ⊔ W.kernel E Q).pull (W.incl rise.le) =
    W.kernel D P ⊔ W.kernel D Q := by
  exact pull_kernel_sup_proof h hp hq hd hw he rise

end IsTight

/-- Decomposition in the wide range with the threshold for lengths. -/
theorem IsSharp.guard_of_length (h : W.IsSharp r) {V} (hs : P.Split Q V)
    (hw : (P+Q).Wide D) (he : size (W.kernel D (P+Q)) = r * (P+Q).B D) :
    W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q := by
  exact IsSharp.guard_of_length_proof h hs hw he


/-- Decomposition with no threshold dependence on the guard. -/
theorem IsSharp.guard_of_clear (h : W.IsSharp r) {V} (hs : P.Split Q V)
    (hw : (P+Q).Clear D) :
    W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q :=
  h.guard_of_length hs hw.wide (h.toIsTight.kernel_length_good hs.sum hw)

end PairSheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
