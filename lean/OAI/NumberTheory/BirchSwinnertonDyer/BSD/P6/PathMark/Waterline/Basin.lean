module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.DryDock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PourCord

/-!
# The K-extension carried down by a feed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology


namespace Waterline
open scoped Common.Analytic
variable {X Y Z : QP ℚ} {E : EC ℚ}

abbrev Feed (t : ℕ) (f : X ⟶ E.qp) : Prop :=
  (X.scene archQ).Feeds (E.qp.scene archQ) t (0 : E.pt archQ) (f.pt archQ)

def stage (m : ℤ) : ℕ → ℤ
  | 0 => m
  | t+1 => m + (t+1:ℕ)

theorem stage_eq (m : ℤ) (t : ℕ) : stage m t = m+t := by
  cases t <;> simp [stage]

variable {t : ℕ} {f : X ⟶ E.qp}

theorem flow (h : Feed t f) (m : ℤ) :
    (Hull X (stage m t)).HomQ (E.qp.cordOne.twist m) (h.pourOne ℚ) :=
  h.cordQ_pourOne E.qp_proj (0 : E.pt _)
    (map_zero (E.map archQ (show archQ.comp (RingHom.id ℚ) = archQ from rfl))) (stage_eq ..)

abbrev charge (n : ℕ) : ℤ := (2*n:ℕ)
abbrev mass (n : ℕ) : ℤ := (n+1:ℕ)

theorem stage_degree (n t : ℕ) :
    2 * stage (mass n) t - charge n - 1 = 2*t+1 := by
  rw [stage_eq]; unfold mass charge; omega

theorem stage_thin (b : X.BQ.LE (2*t+1)) (n : ℕ) :
    Thin X (charge n) (stage (mass n) t) :=
  thin_of b (stage_degree ..).symm

/-- K to extension for a feed of relative dimension $t$. -/
def stream (h : Feed t f) (n : ℕ) :
    VB.K X (charge n) →ₗ[ℚ] Hold (E.qp.cordOne.twist (mass n)) :=
  out (charge n) (flow h (mass n))

/-- K to extension on punctured elliptic curve,
by restriction identification on $H^1$. -/
def basin (E : EC ℚ) (n : ℕ) :
    VB.K E.sap.obj (charge n) →ₗ[ℚ] Hold (E.qp.cordOne.twist (mass n)) :=
  out (charge n) ((sapHom E).twist (mass n))

variable {g : Y ⟶ E.qp}

open Fabric

/-- The weight-one value for O(1). -/
def pole : Plane.BQ :=
  (part 1 (VB.K.obj hyper.line)).eval

lemma pole_deg : Plane.BQ.Deg 2 pole :=
  (pure_part 1 (VB.K.obj hyper.line)).eval_deg

theorem stream_step
    {q : X ⟶ Y} {ℓ : X ⟶ Plane} {j : X ⟶ X}
    (h : Feed (t+1) f) (h' : Feed t g) (n : ℕ)
    (tx : X.BQ.LE (2*((t+1:ℕ):ℤ)+1)) (ty : Y.BQ.LE (2*t+1))
    (hinv : ∀ y, h.pour ℚ (j.BQ y) = h.pour ℚ y)
    (dis : ∀ b, Y.BQ.Deg (2*t+1) b →
      h.pour ℚ (X.bqCup (ℓ.BQ pole) (q.BQ b)) = (2:ℚ) • h'.pour ℚ b)
    {z y} (hz : Drop q ℓ j z y) :
    stream h n z = stream h' n y := by
  obtain ⟨v,r⟩ := hz
  have hw : 1+stage (mass n) t=stage (mass n) (t+1) := by rw [stage_eq,stage_eq]; omega
  apply smul_right_injective _ (show (2 : ℚ) ≠ 0 by norm_num)
  dsimp only [stream]
  rw [two_smul ℚ,←map_add,←koszul ℓ, map_add,
    ← invariant (stage_thin tx n) _ j (fun y _ => Subtype.ext (hinv y))
      (VB.K.twist ((twistLine ℓ)⁻¹).line z),
    ← map_add,r,map_add,out_over q (stage_thin ty n) _ (by omega),zero_add,
    raised_mul,zpow_one]
  refine out_step q ℓ (stage_thin ty n) VB.ps_bool_bq hw _ _ _ _ ?_ y
  rw [stage_degree]
  exact fun b hb => Subtype.ext (dis b hb)

theorem stream_gate
    (h : Feed 0 f) (low : X.BQ.LE 1) (n : ℕ)
    (o : Z ⟶ E.sap.obj)
    (inj : Function.Injective
      (Cord.Hom.push (X := Cord.unit meshQ) ((see_hom o).twist (mass n))))
    {I : Type} [Fintype I]
    (i : Y ⟶ X) (s : I → (Z ⟶ Y))
    (read : ∀ a, X.BQ.Deg 1 a →
      o.BQ (E.sap.ι.BQ (h.pour ℚ a)) = ∑ j, (s j).BQ (i.BQ a))
    {x z}
    (hz : VB.K.pull o z = ∑ j, VB.K.pull (s j) (VB.K.pull i x)) :
    stream h n x = basin E n z := by
  have top : (1:ℤ) = 2*mass n-charge n-1 := by unfold mass charge; omega
  refine transfer_test (thin_of low top) (thin_of (sap_le E) top)
    (flow h (mass n)) ((sapHom E).twist (mass n)) _ inj x z (fun j => s j ≫ i) o ?_ ?_ ?_
  · rw [←top]
    intro a ha
    simp only [QP.Hom.BQ_comp]
    exact read a ha
  · rw [←top]
    exact see_back o
  · rw [hz]; simp_rw [VB.K.pull_pull]

theorem basin_read {n : ℕ} (y : VB.K E.sap.obj (charge n)) :
    ((sapOver E).twist (mass n)).push (basin E n y) =
      ((VB.ch y).wt (mass n)).spark 1 (mass n) :=
  push_sap E _

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
