module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.StageA
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Arena
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Statement
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Spectates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet C10 C11 Variation

variable {C N : Sheet} {Φ : N.Map C} {J Λ : Type}

def C10.Arena.laneMatch [C.Length] [Finite Λ] {R : Type} (A : Arena Φ J R Λ) : Match R Λ where
  π := A.τ
  wt l := (A.lane.part l).rk

namespace C11.StageA

variable [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear KB]
variable [N.Tensor]
variable {β : Beta} {r : ℕ}

abbrev Slots (r : ℕ) := Fin r × Bool

/-- Certificate for the Raw supplied on a given arena. -/
structure Response [Φ.PP] [Φ.Sym] [Fintype J] [Fintype Λ] [Nonempty (Fin r)]
    (P : PairData β.val) (D δ : ℝ) (B : Backdrop C)
    (A : Arena Φ J (Fin r) Λ) (w : Raw A.lane.total (Slots r)) : Prop where
  valid : w.Valid β
  lane_degree (l) :
    w.letter.row.deg (A.lane.inc l).im =
      A.laneMatch.wt l • P.centered A.laneMatch l
  local_reg {U} : A.Local B U → w.letter.row.Reg U
  lower :
    ∃ f, A.Payoff B D f ∧
      ∀ U, A.Local B U → f U ≤ (w.letter.row.deg U).tr
  display : ∃ (d : w.toQuat.Display) (T : Twin r →ₗ[ℝ] QCol (Slots r)),
    d.Good β P A.laneMatch ∧
    Certified β P A.laneMatch d w.e T ∧
    ∀ (x : QCol (Unit × Slots r)) (b : Bool),
      (∀ i, ‖x ((), i, b) ()‖ = 1) →
      (∀ i, x ((), i, !b) () = 0) →
      (∫ z, z^2 ∂((d.one Unit).h x).slope.μ) ≤ δ * r
  integral (x l) :
    (w.words.letter x).Integral A.lane.total.oneCol A.lane.total.oneCol
      (A.lane.inc l ⊚ A.lane.pr l)
  spectator (y₀ z : Φ.Link) (s₀ : C.Slice) :
    A.y = y₀ * z → s₀.Valid → s₀.host = B.slots J * y₀.tgt →
    A.s = s₀ * z.tgt.whole → w.words.Spectates s₀.obj z

variable [N.Length] [N.Rectangle] [N.Linear KB]

variable (C N) in
def Request (β : Beta) (ε : ℝ) (G : Guard C) : Prop :=
  ∃ (Φ : N.Map C) (_ : Φ.Total) (_ : Φ.PP) (_ : Φ.Sym)
    (_ : Φ.Rect) (_ : Φ.LengthPreserving) (_ : Φ.Linear KB)
    (B : Backdrop C) (P : PairData β.val) (D δ : ℝ),
    B.Good ∧ 0 < P.off ∧ 2 ^ 18 * P.err / P.off ^ 2 ≤ ε ∧
    0 ≤ D ∧ 0 ≤ δ ∧ Real.sqrt δ / P.off ≤ ε ∧
    ∀ {J Λ : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      {r : ℕ} [Nonempty (Fin r)] {A : Arena Φ J (Fin r) Λ},
      A.Valid B → ∃ w, Response P D δ B A w ∧ G.Holds w

class GoodStep : Prop where
  exists_stage (C N : Sheet)
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
      [C.ProductLength] [C.Linear KB] [C.Compatible KB]
      [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact] [N.Length] [N.Complete]
      [N.ProductLength] [N.Linear KB] [N.Compatible KB]
      [C.Catalytic]
      (hp : HasPerm N) (hg : GridRich N) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧
      ∀ {β : Beta} {ε : ℝ} {G : Guard C},
      0 < ε → Request C N β ε G → ∀ n₀ : ℕ,
      ∃ A : StageA C, n₀ ≤ A.n ∧ A.Valid β K γ ε ∧ G.Holds A.raw

end C11.StageA
end OAI.NumberTheory.BSD.RADCOM
