module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Compare
import OAI.CategoryTheory.Langlands.Arrow.KerMap

/-! Comparison on H⁰. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Comparison

open CategoryTheory.Langlands

open scoped Ac
open Arrow Prolongation

variable [Serre.Available.{0}]
  {H K : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
    [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
  {V W : Ac.{0}} [Tensor V] [Tensor W]
  {i : TFun H V} {j : TFun K W} {t : CohomTape H} {r : CohomTape K}
  {c : Cohom i t} {b : Cohom j r}
  {F : TFun H K} {h : F.toAF.Scales 1} {G : TFun V W}
  {e : TI (i.seq G) (F.seq j)} {τ : ∀ {w} (hw : 0 < w), IsoA (F (t.T hw)) (r.T hw)}
  {used : Set Nat.Primes}
  (C : c.Comparison b F h G e τ used)

/-- H⁰ comparison. -/
def η0 (w) : AI ((c.H0 w).seq (mapT F h).toAF) (G.toAF.seq (b.H0 w)) :=
  ((kerMap (map_exact F.toAF h)).pre (c.Γ w)).trans ((C.η w).post ker)

theorem η0_inc (w X) :
    ((C.η0 w).app X).hom ≫ₐ Arrow.inc _ =
      (mapT F h).map (Arrow.inc (c.Γ w X)) ≫ₐ src.map ((C.η w).app X).hom := by
  simp [η0,Mor.seq_assoc]
  rw [← Mor.seq_assoc]
  erw [kerMap_inc]
  rfl

theorem rad0 {p u v} (hp : p ∈ used) (hu : u ≤ v) (X) :
    (mapT F h).map ((c.rad0 p u v).app X) ≫ₐ ((C.η0 v).app X).hom =
      ((C.η0 u).app X).hom ≫ₐ (b.rad0 p u v).app (G X) := by
  apply (inc_monic _).cancel.mp
  simp only [Mor.seq_assoc, η0_inc, Cohom.rad0, AT.post_app, ker_map_inc]
  rw [← Mor.seq_assoc, ← AF.map_seq, ker_map_inc, AF.map_seq,
    ← Mor.seq_assoc _ (Arrow.inc _), η0_inc, Mor.seq_assoc, Mor.seq_assoc]
  congr 1
  have q := congrArg src.map (C.rad hp hu X)
  rw [AF.map_seq, AF.map_seq] at q
  exact q

theorem read [Abel V] [Abel W] (hc : c.Good used) (hb : b.Good used)
    {w : ℝ} (hw : 0 < w) (A) :
    (mapT F h).map (hc.read hw A).hom ≫ₐ ((C.η0 w).app (i A)).hom ≫ₐ
      (b.H0 w).map (e.app A).hom =
    ((incTIso F h).app (t.T hw ⊗ₒ A)).hom ≫ₐ (inc K).map
      ((F.mul _ _).inv ≫ₐ (τ hw).hom ▷ₐ F A) ≫ₐ (hb.read hw (F A)).hom := by
  apply (inc_monic _).cancel.mp
  simp only [Mor.seq_assoc,H0,AF.seq_map,ker_map_inc]
  rw [← Mor.seq_assoc _ (Arrow.inc _), η0_inc, Mor.seq_assoc,
    ← Mor.seq_assoc, ← AF.map_seq, Good.read_inc]
  erw [hb.read_inc]
  exact C.lift hw A

theorem pf0 (w) : (c.pf0 w).CompatibleBase (b.pf0 w) e (incTIso F h) (C.η0 w).hom := by
  intro X a
  apply (inc_monic _).cancel.mp
  simp only [AI.hom_app, Mor.seq_assoc, H0, AF.seq_map, ker_map_inc]
  rw [← Mor.seq_assoc _ (Arrow.inc _), η0_inc, Mor.seq_assoc,
    ← Mor.seq_assoc _ ((mapT _ _).map (Arrow.inc _)), ← AF.map_seq, pf0_move_inc, AF.map_seq]
  erw [b.pf0_move_inc]
  rw [Mor.seq_assoc, ← Mor.seq_assoc]
  erw [← (mapT F h).mul_nat (Arrow.inc _) _]
  rw [Mor.seq_assoc]
  erw [(mapT F h).map_aid (inc H a)]
  have q := congrArg src.map (C.pf w X a)
  rw [AF.map_seq src, AF.map_seq src, AF.map_seq src, AF.map_seq src, Ac.Quiver.eval_map_tensor,
    baseIso_eval_hom] at q
  erw [q]
  simp only [← Mor.seq_assoc, tMap_seq_tMap, η0_inc]
  erw [Mor.aid_seq ((incTIso F h).app a).hom, Mor.seq_aid ((incTIso F h).app a).hom]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Comparison
