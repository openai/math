module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Ops
public import OAI.NumberTheory.BSD.RADCOM.ST.CosetGauge

/-!
# Coset adjustment data for coset splitting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {G H : QGroup} {W : Coh} {P : GoodSet}

namespace CosetGauge

def relabel (s : CosetGauge G H) : Relabel G H :=
  ⟨s.map, s.measurable_map, fun _ => rfl⟩

@[simp] theorem relabel_apply (s : CosetGauge G H) (z : Z G) :
    s.relabel z = s.map z := rfl

def event (s : CosetGauge G H) (m : Set G) : Set (Z G) :=
  Z.g ⁻¹' (s.r ⁻¹' m)

theorem measurableSet_event (s : CosetGauge G H) {m : Set G} (hm : MeasurableSet m) :
    MeasurableSet (s.event m) :=
  Z.measurable_g (s.measurable hm)

end CosetGauge

namespace PhaseRF

/-- Each mask about the adjusting element acts integrally on the whole restriction family. -/
def HasTurns (F : PhaseRF W P G) (s : CosetGauge G H) : Prop :=
  ∀ m : Set G, MeasurableSet m → ∃ f, F.fam.IsHom F.fam f ∧
    ∀ B w, W.η.arr (f (.slot B w)) = F.proj B w (s.event m)

end PhaseRF

end OAI.NumberTheory.BSD.RADCOM
