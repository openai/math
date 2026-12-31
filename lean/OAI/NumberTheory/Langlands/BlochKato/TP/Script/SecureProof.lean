module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Secure
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.TwistAlmost
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Verify
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CompareSol
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardHarvest
import OAI.NumberTheory.Langlands.Shape.ShapeBoxBasic

/-!
# Securing all Script layouts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open CategoryTheory.Langlands

open Filter Poles Compulsory
open ArithmeticGeometry.Langlands.Script ED
open scoped Ac

variable {P V α : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable {I : Type} (U : UFrame I) {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Scalar (C i)] [∀ i, Tensor (C i)]
variable [Serre.Available.{0}]

variable [IsOrderedAddMonoid P] [∀ i, TensorMeasured (C i)] [∀ i, TensorScalar (C i)]

private def δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private def pad (n : ℕ) (_ : α) : P := strip (δ n)

section
omit [Division] [TorsionData] [Serre.Available]

private theorem δ_pos (n) : 0 < δ n := by unfold δ; positivity

omit [IsOrderedAddMonoid P] in
private theorem pad_limit [Fintype α] (u p : α → P) :
    Tendsto (fun n => vol (u + pad n + p)) atTop (nhds (vol (u + p))) := by
  simp only [vol_eq_prod, Pi.add_apply, map_add, pad, width_strip]
  refine tendsto_finsetProd _ fun i _ => Tendsto.max ?_ tendsto_const_nhds
  refine Tendsto.add ?_ tendsto_const_nhds
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [δ] using (tendsto_const_nhds (x := width (u i))).add h

private theorem pad_le (p q : α → P) {n m : ℕ} (h : n ≤ m) :
    p + pad m + q ≤ p + pad n + q := by
  have e : δ m ≤ δ n := one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact add_le_add (add_le_add le_rfl fun _ => strip_mono e) le_rfl

private theorem pad_up (u p : α → P) (n) :
    u + p ≤ u + pad n + p :=
  add_le_add (le_add_of_nonneg_right fun _ => (strip_nonneg _).mpr (δ_pos n).le) le_rfl

end

private theorem secure_of_ready [Fintype α]
    (a : ∀ i, Raw (C i) (α → P)) (γ : ∀ i, α → Pigment V (a i).Y)
    (hr : ∃ m, Ready U Board.valid a (fun i => Board.pal (γ i)) pad m) :
    Secure U a γ := by
  obtain ⟨m,hr⟩ := hr
  let Z := (U.ranked C).obj (fun i => (m i).Z)
    ⟨1, Eventually.of_forall fun i => (m i).len.le⟩
  have hz : len _ Z = 1 := tendsto_nhds_unique (U.ranked_transfers C Z)
    (tendsto_const_nhds.congr (fun i => (m i).len.symm))
  refine ⟨Z,hz,?_⟩
  intro b h hb c hc
  let g (i) : Pal (Board.Ar V α) ((a i).twist (Z.rep i)).Y :=
    fun l => (tLeft (Z.rep i)).columns (Board.pal (γ i) l)
  refine b.witnessed_of_harvest δ_pos hb (verify (g := g) c b.color
    (fun p l => hc p l.1 l.2) ?_ ?_)
  · exact c.trim pad vol pad_up pad_limit hb.rect.length
  · refine twist_almost hr g (fun i j u => ?_)
    exact (columns_sol _ (tLeft_exact _) (Scalar.pres_tLeft (m i).Z) j.R
      (Board.pal (γ i)) ((a i).w ∘ shift j u)).symm

/-- After compulsory reindexing, all layouts are secure. -/
theorem secure_all (A : ∀ i, Raw (C i) P) (γ : ∀ i, ℕ → Pigment V (A i).Y)
    (mono : ∀ {p q : P}, p ≤ q → ∀ᶠ i in U.f, (A i).w p ≤ (A i).w q)
    (dom : GD U A γ) :
    ∃ (J : Type) (U' : UFrame J) (_ : U'.CI) (r : U'.Reindex U),
      GS U' (C := fun j => C (r j)) (fun j => A (r j)) (fun j => γ (r j)) := by
  obtain ⟨J,U',ci,r,room⟩ := refine_many U
    (fun m : Menu => DemandSet (Board.Ar V m.α) (m.α → P))
  refine ⟨J,U',ci,r, fun m ℓ => ?_⟩
  refine secure_of_ready _ _ _ (dominated_ready _ _ _ _ _ (dom m ℓ)
    pad_le ?_ (room m))
  intro p q hpq
  filter_upwards [eventually_all.mpr (fun k => mono (hpq k))] with i hi
  exact m.s.box_mono (fun k => hi (m.e k))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
