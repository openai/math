module
public import OAI.NumberTheory.EllipticRank.Oscillator.Canal
public import OAI.NumberTheory.EllipticRank.Oscillator.Skip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Station.Scope Butterfly HX.Obj

variable (z : Archive)

@[internal] def fittings :
    HEquiv z.lanes (Addr z.E ×ᵢ Scratch ×ᵢ z.Spect ×ᵢ Radix) :=
  ★(⟨fun (v,u,((b,w,s),d)) => ((u,b,w),s,v,d),
    fun ((u,b,w),s,v,d) => (v,u,((b,w,s),d)),
    fun _ => rfl,fun _ => rfl⟩)

@[internal] def mast (k : ℕˢ) : IPred z.lanes :=
  ★[b := z.marina.back, g := z.fittings, n := addrBits]
    (fun x => ∀ i : Fin n, i.val = k → b (g x).1 i = false)

@[internal] def sway (x : Dice addrBits) : HPerm z.lanes :=
  ★[α := z.marina.extendBits (Dice.tumbler x), g := z.fittings]
    (g.symm.permCongr (α.prodCongr (Equiv.refl _)))

variable {s : Slot} (a : s.Good z.main.u)

abbrev rigAt := (z.marina.wing (z.main.windowScope a)).rig

theorem rig_mask (k) :
    (z.rigAt a).mask k = (z.main.windowScope a).shade (z.main.role (z.mast k)) := by
  change (z.main.windowScope a).shade ((z.marina.wing _).tag k) = _
  congr 1
  simp only [Wing.tag,Pier.wing,Pier.code,marina,mast]
  standardize; rfl

theorem rig_lane (x) :
    (z.rigAt a).xorLane x = (z.main.windowScope a).tint (pprod (z.sway x) 1) := by
  change (z.main.windowScope a).tint (z.marina.board _) = _

  congr 1
  rw [Pier.board_eq]
  simp only [Pier.boost,sway,marina]
  standardize
  exact Equiv.ext fun _ => rfl

theorem mask_is_ver (k) :
    (z.rigAt a).mask k = z.main.ver s (z.k.panelMask (z.mast k)) :=
  (z.rig_mask ..).trans (z.main.play_panel ..).symm

theorem lane_is_ver (x) :
    ((z.rigAt a).xorLane x).hom = z.main.ver s (z.k.pm (z.sway x)) := by
  rw [z.rig_lane]
  exact (z.main.play_pm ..).symm

abbrev craft := z.Ferry (z.main.windowScope a)

/-- Butterfly input for this ferry. -/
abbrev wake (F : z.craft a) := (z.marina.castOff (z.fleet _ F)).val

theorem win [z.main.C.FullStock] (F : z.craft a) :
    (z.rigAt a).Impression (z.wake a F) (z.armada _ F) :=
  (z.loom _).win _

end OAI.NumberTheory.RankCircuits.Archive
