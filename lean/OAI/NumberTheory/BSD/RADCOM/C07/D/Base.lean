module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.TapeDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet Set

/-- Restriction family enhanced with phase masks on the slots (generic projectors). -/
@[ext (iff := false)]
structure PhaseRF (W : Coh) (P : GoodSet) (G : QGroup) where
  fam : W.C.RF
  proj : Box → ℝ → Set (Z G) → W.G.Arr
  intensity : Intensity G
  proj_on (B w m) :
    proj B w m :ₒ W.η.ob (fam.S B w) ⟶ W.η.ob (fam.S B w)

namespace PhaseRF
variable {W : Coh} {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

@[simp]
theorem src_proj (B w m) : (F.proj B w m).src = W.η.ob (F.fam.S B w) := (F.proj_on ..).1

@[simp]
theorem tgt_proj (B w m) : (F.proj B w m).tgt = W.η.ob (F.fam.S B w) := (F.proj_on ..).2

structure Base : Prop where
  ρ_pos : 0 < F.fam.ρ
  proj_univ (B w) : F.proj B w univ = (W.η.ob (F.fam.S B w)).id
  proj_compl (B w) {m} (hm : MeasurableSet m) :
    F.proj B w mᶜ = (W.η.ob (F.fam.S B w)).id - F.proj B w m
  proj_inter (B w) {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    F.proj B w (m ∩ n) = F.proj B w m ⊚ F.proj B w n
  len_proj (B w) {m} (hm : MeasurableSet m) :
    len (F.proj B w m) = F.fam.ρ * F.intensity.m (B.profile.piece m)
  proj_res (B A w) {m} (hm : MeasurableSet m) :
    F.proj A w m ⊚ W.η.arr (F.fam.res B A w) =
      W.η.arr (F.fam.res B A w) ⊚ F.proj B w m
  proj_rad (B p u v) {m} (hm : MeasurableSet m) :
    F.proj B v m ⊚ W.η.arr ((F.fam.slot B).rad p u v) =
      W.η.arr ((F.fam.slot B).rad p u v) ⊚ F.proj B u m

/-- RF morphism respecting phase masks. -/
structure IsHom (H : PhaseRF W P G) (f : SlotV → W.C.Arr) : Prop where
  fam : F.fam.IsHom H.fam f
  proj (B w) {m} (hm : MeasurableSet m) :
    H.proj B w m ⊚ W.η.arr (f (.slot B w)) = W.η.arr (f (.slot B w)) ⊚ F.proj B w m

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
