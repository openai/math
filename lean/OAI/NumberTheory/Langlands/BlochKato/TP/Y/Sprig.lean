module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.GraftCost
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carillon
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch

/-!
# Comparison between scalar and elliptic rectangles

Owns the construction of the finite linear maps and their
estimates, to be used by a separate abstract theory en route
to the Archimedean reconstruction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {m n : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

open Studio

variable (W)

def forkEquiv (D) (G : Coef) :
    (clef W).X G D ≃ₗ[W.E.R] W.B.slot W.E G (bench D) where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.val, W.B.slot_le_generated W.E _ y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev branchOut (D m) [NeZero m] :
    leaf W (bench D) m ≃ₗ[W.E.R] ((clef W).tower D).V m :=
  (forkEquiv W D (.pair m)).symm

abbrev fanIn (D m) [NeZero m] :
    (((clef W).piano D).V m × ((clef W).piano D).V m) ≃ₗ[W.E.R] twins W (bench D) m :=
  (forkEquiv W D (.of (ZMod m))).prodCongr (forkEquiv W D (.of (ZMod m)))

def sprig (z : ℕ) (p : d → GaussRat) (n : ℕ) [NeZero n] (D m) [NeZero m] :
    ((clef W).piano D).V m × ((clef W).piano D).V m →ₗ[W.E.R] ((clef W).tower D).V m :=
  (branchOut W D m).toLinearMap.comp ((graft W (bench D) z (whisper (2*m) p)
    ((dvd_mul_left m 2).trans (dvd_mul_left _ n))).comp (fanIn W D m).toLinearMap)

variable {W} [RadAPI]

omit [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [RadAPI]
    [TopologicalSpace K] [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K] in
private theorem painted (m) [NeZero m] {p} (hp : χ.weight p = 1) :
    Paint χ.weight (2*m) (whisper (2*m) p) :=
  whispered (by have := NeZero.pos m; omega) p hp

namespace Scene

variable (h : Scene R W) {p} (hp : χ.weight p = 1) (hz : w.b z = 1)
  {D : ℕ →₀ Pole K} (hd : D z = 0) (n : ℕ) [NeZero n]
include h hp hz hd

theorem sprig_basis : Function.Bijective (sprig W z p n D n) :=
  (branchOut W D n).bijective.comp
    ((h.yard.graft_bijective (dew_zero hz hd) (painted n hp)).comp (fanIn W D n).bijective)

variable [NeZero m]

theorem sprig_red (over : Overtone W) {k} [NeZero k] (e : k ∣ m) (x) :
    ((clef W).tower D).red e (sprig W z p n D m x) =
      sprig W z p n D k (((clef W).piano D).red e x.1, ((clef W).piano D).red e x.2) := by
  have mul := mul_dvd_mul_left 2 e
  apply Subtype.ext; apply Subtype.ext
  apply h.yard.graft_red (dew_zero hz hd) (painted k hp) over (painted m hp)
    (whisper_up mul p) mul <;> rfl

theorem sprig_wider {D' : ℕ →₀ Pole K} (hd' : D' z = 0) (le : D ≤ D')
    {x y} (same : x.1.val = y.1.val) (also : x.2.val = y.2.val) :
    (sprig W z p n D m x).val = (sprig W z p n D' m y).val := by
  apply Subtype.ext
  have fw : bench D ≤ bench D' := ⟨le, le_rfl⟩
  apply h.yard.graft_widen (dew_zero hz hd) (painted m hp) (dew_zero hz hd') fw
  · exact congrArg Subtype.val same
  · exact congrArg Subtype.val also

theorem sprig_cost [ActorLaws] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]
    (cur : Current W) (over : Overtone W)
    {H r : ℝ} (hH : 2 ≤ H) (hr : 1 ≤ r)
    {x} (hx : W.B.Bounded (bench D) r x.1.val.val) (hy : W.B.Bounded (bench D) r x.2.val.val) :
    (clef W).E.Force (320*boxVol (clef W).b D / H) fun a =>
      a • sprig W z p n D m x ∈ (chalk W).banks D m ((H*n)^320*r) :=
  h.graft_cost cur over (dew_zero hz hd) (painted m hp) _ hH hr (fanIn W D m x) hx hy

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
