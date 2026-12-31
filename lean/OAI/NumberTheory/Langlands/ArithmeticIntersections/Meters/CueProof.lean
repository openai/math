module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.CueAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintAtom

/-!
# Joint cues from banked harps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith Measurements Reel Patchwork VerticalSystem Glint Digit
open scoped Ac PF.PrimeCentral

theorem cueAPI [VerticalSystem] [TestableAPI] [AtomAPI] [PaintAPI] [Harp.HarpAtomAPI]
    [PacketAPI] [PeriodAPI] [Digit.RowAPI] [Literal.Helpers] [ObserveAPI] :
    CueAPI := by
  constructor
  intro _ _ B _ _ _ _ d hd T a host p S V hv n i
  let h := d.c.harp i
  choose cash compat using fun s => exists_compatible (h.r.c s)
  have ok := h.good_camera _ (fun s => (compat s).law) (hd.lawful n i) (hd.results n i)
  have jo := AtomAPI.joint ok (d.k n i) hv.adm hv.isOpen hv.sub
  refine ⟨_, jo, h.renders ok compat (h.valid _) (hd.scans n i) hv.isOpen hv.sub jo, ?_⟩
  intro A y hy
  simp only [Harp.spread_pt]
  have m : h.Mounted (a p) := fun s => host.install p s
  exact (Harp.HarpAtomAPI.mounted_atom ok (hd.voice n i).lens hv.isOpen m (host.valid p)
    (A := A) hy).mem hv.isOpen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

