module

public import OAI.NumberTheory.BSD.C02.Fence.Code
public import OAI.NumberTheory.BSD.C02.Fence.Slots
public import OAI.NumberTheory.BSD.C02.Win.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil G AR

namespace OAI.NumberTheory.BSD

open C02 BSD.Sep

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]
variable {A : F} {D : Slot}

namespace Sep.Gate

/-- The general linear action input corresponding to a gate. -/
def glq (g : Gate D) : (g.k.slots.prod D.slots).GLQ :=
  LinearEquiv.ofBijective g.mat.mulVecLin g.bij

lemma mat_glq (g : Gate D) : Win.mat (g.k.slots.prod D.slots) g.glq = g.mat := by
  suffices h : ∀ (I : Slots) (M : Matrix I I ℚ) (hb : Function.Bijective M.mulVec),
      Win.mat I (LinearEquiv.ofBijective M.mulVecLin hb) = M from
    h (g.k.slots.prod D.slots) g.mat g.bij
  intro I M hb
  classical
  exact LinearMap.toMatrix'_toLin' M

/-- Repeat the flag. -/
def mReps (g : Gate D) (x : W (F.copy D.slots ▣ A)) :
    W (F.copy (g.k.slots.prod D.slots) ▣ A) :=
  Win.fuse g.k.slots D.slots A ▷ᵍ stack g.k.slots (fun _ => x)

/-- Displacement of repeated flag under the requested copy change. -/
def mDisp (g : Gate D) (x : W (F.copy D.slots ▣ A)) : ℝ :=
  dist (g.mReps x) (mix _ g.glq (g.mReps x))

end Sep.Gate
namespace C02

/-- The score bounds and displacement tests. -/
structure MPieces (s : Schedule) (r : Sep.Request) (x : W (F.copy r.D.slots ▣ A)) : Prop where
  lower : shift 0 (-s.K) ≤ x
  upper : x ≤ shift 0 s.K
  swap : 1 / s.K ≤ (Gate.swap r.D).mDisp x
  gate (i : Fin 3) : (r.gate i).mDisp x ≤ s.K * (r.ε + (r.gate i).err)

variable {P : Type} {ν : P → ℝ}

/-- Supply of separating flags in a metric system. -/
def MSeparates (s : Schedule) (S : Stage ν) : Prop :=
  ∀ r : Sep.Request, s.Allows r →
    ∃ (A : S.F) (x : S.X (S.F.copy r.D.slots ▣ A)), S.h x ≤ 0 ∧ MPieces s r x

end C02
end OAI.NumberTheory.BSD
