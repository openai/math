module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.FleetlineAPI.Fleetline
public import OAI.NumberTheory.Langlands.BlochKato.TP.BuoySlices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Print
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SpotCover

/-!
# Pixel: fleetline

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}


open TimeGroup

lemma eligible_tile {i j} (ij : i ≠ j) {p : Seam K} {F} (g : Print p F)
    {x y : Anchor K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {l : LieQuotient K} {a b : ℝ} (h : Bound l a a 1 F) (u : ClearBox a x)
    (ab : 2 * (a * a) ≤ b) (v : tile K b ≤ y) :
    Eligible (seam i j p) (mark i (Pole.anchor x)) (mark j (Pole.anchor y)) := by
  refine ⟨_,_,ij,_,_,_,g.ticket,.left (by simpa),.right (by simpa),
    covered_anchor g.gentle hx hy ?_⟩
  intro z w hz hw
  apply le_trans _ (v _)
  have e : exp |(z⁻¹ * w).1.toAdd| ≤ b := calc
    _ ≤ exp (|z.1.toAdd| + |w.1.toAdd|) := by
      exact exp_le_exp.mpr ((abs_add_le (-z.1.toAdd) _).trans (by rw [abs_neg]))
    _ ≤ a * a := by
      rw [exp_add]
      exact mul_le_mul (h.region z hz) (u w hw).2 (exp_pos _).le h.height_nonneg
    _ ≤ b := by linarith [sq_nonneg a]

  rw [tile_hit e]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul ((exp_le_exp.mpr (le_abs_self _)).trans (h.region z hz))
      (max_le (h.height z) (u w hw).1)
      (hz.le.trans (le_max_left ..)) h.height_nonneg) (by simp)).trans ab

lemma allow_upper {x : Buoy I K} (h : x.Floats) :
    ∀ᶠ A in atTop, x.pole ≤ (raft A).pole := by
  filter_upwards [allow_clear h] with A u
  ultra [u] with n u i
  exact ⟨le_rfl,(u i).le_tile (A.one_le n)⟩

variable (K) in
theorem fleetlineAPI : FleetlineAPI K where
  wide w := by
    obtain ⟨A,u⟩ := (allow w.qp).exists
    refine ⟨_,raft_floats A,fun _ _ _ => rfl,?_⟩
    ultra [u] with n u i
    rw [Pole.width_anchor]
    exact (u i).trans (tile_bounds (A.one_le n)).1
  upper h g := by
    obtain ⟨A,u,v⟩ := ((allow_upper h).and (allow_upper g)).exists
    exact ⟨_,raft_floats A,fun _ _ _ => rfl,u,v⟩
  propagate {I x E} h p s := by
    obtain ⟨_,q⟩ := (allow_print p s).exists
    obtain ⟨A,u,t⟩ := ((allow_clear h).and q).exists
    obtain ⟨B,v⟩ := (allow ((RowQP.const (I:=I) 2).mul (A.rows.mul A.rows))).exists
    refine ⟨_,raft_floats B,fun _ _ _ => rfl,?_⟩
    intro z i j le ij
    ultra [u,t,v,le] with n u t v le k

    obtain ⟨_,g,f⟩ := t k
    exact eligible_tile ij g (x.nonneg n k) (z.nonneg n k) f (u k) (v k) (le k).2

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
