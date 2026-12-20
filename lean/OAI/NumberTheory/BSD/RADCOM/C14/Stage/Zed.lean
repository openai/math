module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Grid
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-! # Stage horizontal register with sectors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open OAI.NumberTheory.ShaFiniteness Finset

variable {T : Tower} {W : Coh} {a : ℕ}

/-- Host on actual shifted marker posts, sectors from horizontal packets. -/
def stageZ (M : Mix T W a) (p : Param) (k : Fin p.d → Post a) (t : Fin p.d → ℚ) :
    C14.Sector W (p.Labels (T.E.grid p.D)) where
  E := univ.ten (fun j => M.host (t j) (k j) p.A0)
  part r := univ.ten (fun j => M.bpacket (k j).fr ((p.A0 : ℚ) • (k j).ray (t j))
    (k j).z (T.E.stageLabel p (r j)) (p.A0 / (p.D : ℝ) ^ 2))

end OAI.NumberTheory.BSD.RADCOM.Mix
