module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Bank
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns

/-!
# Thin cones from translated loom
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

def Mix.wing {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    (c : ℚ) (x : Mix.Post a) (b : ℚ) : Compare.Wing W T.E.dyadic where
  obj := M.host c x b
  pkt g t := M.bpacket x.fr (b • x.ray c) x.z g (t * b)

namespace Compare
open Mix Translation

/-- Existence of thin cones, costing at most C*b per ambient rank at mass. -/
class BeamService : Prop where
  beam {T : Tower} {W : Coh} [W.Zonal] {a : ℕ} {M : Mix T W a}
    {Ps : GoodSet} {p q : Nat.Primes} {k : Bank W T.E}
    {C : ℝ} {c : ℚ} {i : Fin a} {x : Post a} {b : ℚ} {B : Box} :
    k.Output M Ps C i 1 (fun _ : Fin 1 => c) →
    (k.packets Ps p q 1).Good 1 →
    x.lane.1 = i → 0 < b → W.Register (M.host c x b) → Thin B b →
    Nonempty (Beam (k.packets Ps p q 1) B (M.wing c x b) (C * b))

end Compare
end OAI.NumberTheory.BSD.RADCOM
