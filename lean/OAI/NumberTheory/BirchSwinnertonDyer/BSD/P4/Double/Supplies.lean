module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Run.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Ops

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
open P2 CoverM Log SharedCat

section

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

private lemma high (r : P.Run b B)
    (F : N.toModelPlan.Forest) (h : ∀ i, (F.plan N.toModelPlan).Allows (B i))
    (p : Germ.Boot N.catalog b B r.Y) :
    Germ.High p r.c (2 - P.η) (2 + P.η) P.T := by
  have g := r.goal F h
  refine ⟨r.c.times P.T, r.mark P.short, r.mark P.mid, r.mark P.long,
    fun _ => le_rfl, fun _ => (add_mul ..).ge, fun _ => (add_mul ..).le,
    fun i => ?_, r.dirY.cert p (N.bleachHas ..) (lin_cb r.c.lin) ?_
      (r.c.span_le P.short_le_mid) (r.c.span_le P.mid_le_long) ?_ g.short g.mid⟩
  · change P.T * Real.exp (r.c i) + _ ≤ (2 * P.T) * Real.exp (r.c i)
    rw [two_mul,add_mul]
  · intro i
    simp [Stage.Run.Y,Y,WW.Bleaching]
    exact ((cb_lt _).trans (lt_cd _)).le
  · refine ⟨P.long.val / 0.9, fun i => ?_⟩
    change P.long.val * Real.exp (r.c i) ≤ _
    rw [exp_cb]
    exact le_of_eq (by ring)

end

public theorem supplies {R : Realization} [R.World] (N : Model R)
    (ht : plus ∈ N.alphabet) (F : N.toModelPlan.Forest)
    (η : ℝ) (hη : 0 < η) :
    Germ.Supplies R (F.plan N.toModelPlan).Allows (Y ()) (fun _ => 0)
      (2 - η) (2 + η) := by
  apply Germ.Supplies.of_high
  intro α b B hb h c hc
  have hw : Germ.Fixed (fun i => Y () (c i)) := ⟨(Y () 0).ι,fun _ => rfl⟩
  let p := hw.boot N.catalog b (fun i => F.allows (h i))
  refine ⟨_, _, N.catalog, p, fun A _ => ?_⟩
  obtain ⟨P, rfl, e⟩ := Stage.encloses ht hη (le_max_left _ A)
  let r : P.Run b B := ⟨⟨hb, fun i => F.allows (h i)⟩, ⟨c,hc⟩⟩
  exact (high r F h p).mono (e.ge.trans' (le_max_right ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
