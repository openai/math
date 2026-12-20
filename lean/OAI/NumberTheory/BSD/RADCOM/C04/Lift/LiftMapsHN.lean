module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.MapsHN
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.G.Refraction

/-!
# The Gaussian lift transports minimizers from emitter arithmetic
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift
open OAI.NumberTheory.HeckeWeil AR Ent G

variable [SysAPI] [RecognitionAPI.{1}]
variable {s : Scale} {P : Type} {ν : P → ℝ} {S : Sys s ν} {T : Stage ν}

theorem mapsHN (g : GaussianLift S T) (A : Reg s) :
    (S.arith A).MapsHN (T.arch (g.r A)) (fun f => g.gen f.val) := by
  intro V f z
  change g.gen (S.emHN V (fun v => S.emR v z) f).val = _
  rw [S.val_emHN]
  change g.gen (AR.hn (aug ν S.R S.h V (fun v => S.R v z.val) f.val)) = _
  rw [g.hn ν (fun v => (T.pos v).le) le_rfl]
  simp_rw [g.solar]
  rfl

end OAI.NumberTheory.BSD.RADCOM.C02.GaussianLift
