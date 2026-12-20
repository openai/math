module

public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.A.Reverse
public import OAI.NumberTheory.BSD.C04.G.A.Width
public import OAI.NumberTheory.BSD.C04.G.B.Low
public import OAI.NumberTheory.BSD.C04.RLim.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G

open C02 HeckeWeil.AR ShaFiniteness RankCircuits.EC Filter

structure RecoveryRun (E : Geo) (b : GRW) (c : ℝ) (N I : Type) where
  u : Ultrafilter I
  π : I → N
  g : N → Game E b c
  H : ∀ i, F (g (π i)).A.L → F (g (π i)).B.L
  C : ℝ → ∀ i, (g (π i)).B.L
  r : I → ℝ
  free : UFree u
  exhaust (K : NF) : ∀ᶠ i in u, K ≤ (g (π i)).K
  low (z : ℝ) : LowData (L := fun n => (g n).A.L) u π H (C z) r z
  reverse (a : ProbeGen E b) :
    Nonempty (Reverse b.D a.w fun z t =>
      limUnder u fun i => len (C z i ⊓ cut (H i ((g (π i)).probes.eval a)) t) / r i)

class RecoveryGap : Prop where
  OK {E b c N I} (d : RecoveryRun E b c N I) (z : ℝ) :
    RestrictionOK (L := fun n => (d.g n).A.L) d.u d.π d.H (d.C z)
      (Specified (Filter.map d.π d.u) (fun n (a : ProbeGen E b) => (d.g n).probes.eval a))

end OAI.NumberTheory.BSD.C04.G
