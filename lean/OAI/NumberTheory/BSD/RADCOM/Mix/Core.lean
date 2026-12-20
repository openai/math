module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker

/-!
# Core mixed system

`Mix.Core` includes Laws, Linear and Action,
plus horizontal realization on marker-only frames.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

variable [T.CoreBridge] [W.Coords]

/-- Core laws for mixed systems (before Energy and Transfer). -/
class Core : Prop extends M.Laws, M.Linear, M.Action where
  pen_marker {b} :
    Frame.Valid b → b.slots = ∅ → M.pen b = W.marker T b.mark
  mult_marker {b Q d m} :
    Frame.Fits b Q d → b.slots = ∅ → Adm d m →
    M.mult b Q d m = W.act T.E (Q-d) Q m
  mult_baseMult {b Q d x} :
    Frame.Fits b Q d → x ∈ T.H d →
    M.mult b Q d (T.baseMult d x) = W.η.arr ((M.pen b).map (Q-d) Q x)

variable [M.Core]

lemma mult_baseMult {b Q d x} :
    Frame.Fits b Q d → x ∈ T.H d →
    M.mult b Q d (T.baseMult d x) = W.η.arr ((M.pen b).map (Q-d) Q x) :=
  Core.mult_baseMult (M := M)

lemma pen_marker {b} :
    Frame.Valid b → b.slots = ∅ → M.pen b = W.marker T b.mark :=
  Core.pen_marker (M := M)

lemma obj_marker {b} (hb : Frame.Valid b) (he : b.slots = ∅) (Q) :
    M.obj b Q = W.horiz T.E Q := by
  rw [obj, M.pen_marker hb he]; rfl

lemma mult_marker {b Q d m} :
    Frame.Fits b Q d → b.slots = ∅ → Adm d m →
    M.mult b Q d m = W.act T.E (Q-d) Q m :=
  Core.mult_marker (M := M)


/-- Construction service: extend a seed to a core mixed system,
unchanged on auxiliary singletons. -/
class Construction : Prop where
  extend {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] {a : ℕ} (A : Lane a → Pen T W.C) :
    Seed A → ∃ M : Mix T W a, M.Core ∧ ∀ l, M.pen ⟨∅,{l}⟩ = A l

end OAI.NumberTheory.BSD.RADCOM.Mix
