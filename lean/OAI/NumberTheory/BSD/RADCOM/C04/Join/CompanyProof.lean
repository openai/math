module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Company
public import OAI.NumberTheory.BSD.RADCOM.C02.Approximation
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Create
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Factory
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldOK
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Link
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Plan
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LiftMapsHN

/-! Engine supply via simultaneous approximation. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join

open Tape OAI.NumberTheory.HeckeWeil AR Ent G

variable [IntegralAPI] [RecognitionAPI.{1}]
  [StrikeAPI] [ScoreAPI.{1}] [DisplAPI.{1}] [CutAPI.{1}]

/-- The factory output supports the joint trial. -/
lemma joint {F K : NF} {M : WeightPlan}
    {S : Sys M.scale (weight F)} {T : Stage (weight F)} (k : First.Kit S K)
    (g : C02.GaussianLift S T) (w : ℝ) :
    Cart.Joint ⟨k.born,T⟩ w := by
  intro d one
  let D := First.reg K d w
  exact ⟨g.r D, (fun x => g.gen x.val), g.isLink D one, g.mapsHN D⟩

public theorem company [Approximation] [First.Factory] [BookData.Creation] :
    Company where
  group := by
    obtain ⟨C,hC,D₀,sys⟩ := Approximation.exists_system
    refine ⟨C,D₀,hC,?_⟩
    intro s hs g R W hR hW
    let K (n : ℕ) (E : s) := E.val.packetField (Find.torStage g n)
    obtain ⟨F,hF,gal,sub⟩ := fields K
    have good (n) : FieldOK (F n) := by
      obtain ⟨E,hE⟩ := hs
      exact NF.fieldOK ((E.imag_le_packetField _).trans (sub n ⟨E,hE⟩))
    choose M copies using fun n => plan (K n) g R W hR hW
    choose S T full refined prod link emit using fun n => sys (F n) (good n) (M n)
    let e (n) : Engine := ⟨F n,T n⟩
    refine ⟨e, ?_, hF, ?_⟩
    · intro n
      refine ⟨good n,refined n,prod n,?_⟩
      apply BookData.Creation.paged (fun i => Tape.n i * (M n).val i) _ (link n).some
      intro i
      dsimp only [WeightPlan.scale]
      rw [Nat.cast_mul, inv_mul_cancel₀]
      exact (mul_pos (n_pos_real _) ((M n).pos_real _)).ne'
    intro E hE
    let j : s := ⟨E,hE⟩
    have goodK (n) : FieldOK (K n j) := NF.fieldOK (E.imag_le_packetField _)
    choose k valid price using fun n =>
      First.Factory.get hC (good n) (full n) (emit n).some (goodK n) (sub n j)
    refine ⟨fun n => ⟨(k n).born,T n⟩, rfl, fun n => ?_⟩
    exact ⟨valid n, price n, joint (k n) (link n).some _, copies n j, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Join
