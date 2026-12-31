module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Torch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEquations

/-!
# Pen and crown symmetry: putting it together

For matching snapshots we have the geometry for pixel and emission
identities; Fourier criteria then give pilot matching. Here we do the
final steps of the pen-local proof via calibration. We also give the
solve-level proof via score symmetry and approvals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

public section

noncomputable section

section

open ZoomCalc Pen Axis Stave

section

variable [Zoom] {φ : Map} {U : Set K4} {flip full : Bool} {k : Key}
  {s : Staff} {p p' : Snap s K}
  {Y Ω Ω' : Avg.Port} {c ct ct' : K}

/-! ### Pointwise equations for motion at aperture spots -/

namespace Torch

open Pen.Armor

theorem rule (h : Plating k p) : Rule k p where
  hard {ct cm e q i j} z := by
    have fit : p.fit e (p.hit e q) ct cm q := ⟨rfl, z.tile, z.mask⟩
    exact .of_button rfl
      (h.h_law _ _ j.whole_band) (h.h_on ct cm e z.active z.takes)
      (h_allows fit z.live)
      (h.h_pulse z.active z.takes fit z.live)
  mask {ct e q c} z a :=
    .of_button rfl
      (h.m_law _ ((mPlan_has k p ct c).mpr a).1)
      (h.m_on ct e a) (m_allows z.tile z.face)
      (h.m_pulse a z.tile z.face)
  hard_light z := h.h_light z.active z.takes ⟨rfl, z.tile, z.mask⟩ z.live
  mask_light z a := h.m_light a z.tile z.face

theorem pageRule (h : Loom k p) (ct cm ch x) :
    PageRule p x ct cm ch (page p ct cm ch x) where
  zero _ _ bad := of_not_not fun h => bad (page_foot h)
  here _ hn _ u v := ⟨h.inscription ch hn u v, h.record ch hn u v⟩

end Torch

/-! ### Pilot symmetry by Fourier criteria -/

namespace Heater

variable [IntegrationTheory] [ClockTheory] [FocusTheory] [Axis.Theory]

/-- Between primed hornets: pilot symmetry from kernel and multiplier symmetry. -/
theorem pilot {i : Type} [Finite i] {f f' : Hornet i} {kind} {rev : Bool}
    (h : SnapMatch φ U flip full k p p')
    (g : GlassMatch φ Y c flip p.glass p'.glass)
    (dom : Domains φ U Y c Ω Ω')
    (l : f.Primed k p kind ct) (r : f'.Primed k p' kind ct')
    (hc : KernelMatch φ U rev f.plan f'.plan f.horn.C f'.horn.C)
    (ht : KernelMatch φ U rev f.plan f'.plan f.horn.T f'.horn.T)
    (hs : Faces φ U kind flip rev f.toFocus f'.toFocus) :
    PilotMatch φ U Y c rev Ω Ω'
      (f.pilot k p kind) (f'.pilot k p' kind) where
  ops :=
    let w := OpsMatch.of_horn l.cal r.cal hc ht
    ⟨w.C, w.T⟩
  device := device g dom hs l.align r.align h.nom

variable [Chief] [Equations]
  (h : SnapMatch φ U flip full k p p')
  (g : GlassMatch φ Y c flip p.glass p'.glass)
  (dom : Domains φ U Y c Ω Ω')

include h g dom

theorem tile [Kiln.Theory] :
    PilotMatch φ U Y c flip Ω Ω' (p.device k).tile (p'.device k).tile := by
  rw [Equations.tile, Equations.tile]
  exact pilot h g dom (Kiln.Theory.primed h.left) (Kiln.Theory.primed h.right)
    (tile_C h) (tile_T h) (fun _ _ _ _ _ => tile_mu ..)

variable [ArcTheory] [SpotTheory] [RingTheory] [ShadeTheory] [Armor.Theory]

theorem hard (ht : Shift flip ct ct') (cm) :
    PilotMatch φ U Y c false Ω Ω'
      ((p.device k).hard ct cm) ((p'.device k).hard ct' cm) := by
  rw [Equations.hard, Equations.hard]
  have l := Armor.Theory.jacket h.left
  have r := Armor.Theory.jacket h.right
  have L := Torch.rule l.toPlating
  have R := Torch.rule r.toPlating
  refine pilot h g dom (l.h_primed _ _) (r.h_primed _ _)
    (Torch.hard_kernel h L R ht cm .C)
    (Torch.hard_kernel h L R ht cm .T) ?_
  intro x hx a ha e
  rw [show orientation .hard flip = 1 from rfl, one_mul]
  exact Torch.hard_light h L R ht cm hx (.inl ha) e

theorem mask (ht : Shift flip ct ct') :
    PilotMatch φ U Y c false Ω Ω'
      ((p.device k).mask ct) ((p'.device k).mask ct') := by
  rw [Equations.mask, Equations.mask]
  have l := Armor.Theory.jacket h.left
  have r := Armor.Theory.jacket h.right
  have L := Torch.rule l.toPlating
  have R := Torch.rule r.toPlating
  refine pilot h g dom (l.m_primed _) (r.m_primed _)
    (Torch.mask_kernel h L R ht .C)
    (Torch.mask_kernel h L R ht .T) ?_
  intro x hx a ha e
  rw [show orientation .mask flip = 1 from rfl, one_mul]
  exact Torch.mask_light h L R ht hx (.inl ha) e

end Heater

end

theorem providePen [Chief] [Equations]
    [IntegrationTheory] [ClockTheory] [FocusTheory] [Axis.Theory]
    [ArcTheory] [SpotTheory] [RingTheory] [ShadeTheory] [Armor.Theory] [Kiln.Theory] :
    PenTheory where
  pilots h g dom := ⟨Heater.hard h g dom, Heater.mask h g dom, Heater.tile h g dom⟩
  emit h ht hs hd hf hf' hi _ _ _ _ hm _ hx := by
    rw [mirror_false.mp hm]
    simp only [Device.emit, Equations.page]
    exact Torch.emission h hx ht
      (Torch.pageRule (Armor.Theory.jacket h.left).toLoom ..)
      (Torch.pageRule (Armor.Theory.jacket h.right).toLoom ..)
      hf hf' hi hs hd _

theorem provideCrown [Request] [Design] [Forecast] [Press] [Chief]
    [Rotate.Theory] [PenTheory] [Crown.Theory] : CrownTheory where
  forScore := inferInstance
  forPen := inferInstance
  ready ha := ha.approved.ready
  played ha hu hv hk := by
    obtain ⟨G, h⟩ := hu.build ha hv
    exact ⟨_, h.played hk⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Rotate.providePen SmoothBranching.ADS.Ext.Rotate.provideCrown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
