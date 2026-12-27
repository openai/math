module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.AgreementEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalProbe

/-!
# Image theorem for the output system

The refined green sections inside an ordinary envelope have
image K, under evaluation and the focus identification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track

open P2 Refinement Log SharedCat
open scoped RootOrder

attribute [-instance] hasImage_comp_iso

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
variable {D : Fine p I} {U : Plain I}

/-- Finite entropy evaluation at this level. -/
abbrev fee (_ : Refinement R z c p) (n : ℕ) : Raw (Wheel R c n) ⥤ LengthCat R :=
  ObjectProperty.lift _ (R.evalMod _) (fun _ => R.probe_evalMod.finite _)

variable (d : D.Green) (u : U.Green) (l : D ≤ zoom p U)

omit [R.World] [LinearOrder I] in
theorem freshW (R) (d : D.Green) :
    (WideLayout _ Seam (ink_nn R p)).Good (sprHi R B D) :=
  (wideNull_le_wide _).good (fresh R B d)

omit [R.World] [LinearOrder I] in
theorem oldW (R) (u : U.Green) :
    (WideLayout _ Seam R.ref_nn).Good (sprLo R B U) :=
  (wideNull_le_wide _).good (old R B u)

variable {σ : SeatMode p}

def ascend {X : M.Chain} (e : (M.ordinarySide n).Eqv (M.slice X n)) :
    (X n).raw (freshW B R d) ⟶ (M.ordinarySide n).raw (oldW B R u) :=
  (X n).rawMap _ ((renameOrd _ R.ref_nn).good (oldW B R u)) (Weft.up B R l) ≫
    e.symm.rawApp (oldW B R u)

omit [LinearOrder I] in
private theorem cloth_up (T : Cloth M σ) :
    ascend M n B d u l (X := T.level) (T.pass n) =
    (pick R c n).map (T.thin.join B d u l) := by
  rw [ascend]
  erw [T.back_app n (oldW B R u)]
  exact ((pick R c n).map_comp
    (T.X.rawMap (freshW B R d) ((renameOrd _ R.ref_nn).good (oldW B R u)) (Weft.up B R l))
    (T.link.rawApp (oldW B R u))).symm

theorem mark_cloth (X : M.Chain) (h : X = (clothAt M σ).level) :
    imageSubobject ((fee M n).map (ascend M n B d u l (M.forward h n)) ≫
      (focus M σ n B u).hom) = (panel M n B σ).K (hang R.ref U) (gap l) := by
  subst X
  rw [show M.forward (σ := σ) rfl n = (clothAt M σ).pass n from rfl,cloth_up]
  exact (clothAt M σ).thin.J_image n B d u l

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
