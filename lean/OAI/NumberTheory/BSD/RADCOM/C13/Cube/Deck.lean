module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Panel
public import OAI.NumberTheory.BSD.RADCOM.C13.Axis
public import OAI.NumberTheory.BSD.RADCOM.C13.MatchDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube
open Sheet Translation Mix

abbrev yCenter {d : ℕ} (a t : Fin d → ℚ) :=
  centerWidth y (fun _ => va) a t

section
variable {T : Tower} {D : Coh}

/-- Rank, put-zero at diagonals and existence of integral isos
for vertical centering. -/
structure Balance (d : ℕ) (B : Box) (V : Pen T D.C) : Prop where
  rank {a : Fin d → ℚ} : (∀ i, 0 < a i) →
    D.r (V.obj (yWidth a)) = B.mass * ∏ i, (a i : ℝ)
  put {a : Fin d → ℚ} : (∀ i, 0 < a i) →
    (D.slope (V.obj (yWidth a))).put 0 = 0
  iso {a : Fin d → ℚ} : (∀ i, 0 < a i) → ∀ t,
    ∃ f, (f :ₒ V.obj (yWidth a) ⟶ V.obj (yCenter a t)) ∧ f.Iso

variable {n d : ℕ}

abbrev restricted (p : Fin d → Post n) (ta tw : ℚ) (F : Pen T D.C) :=
  F.over ((marks p).dom ta tw)

/-- The unrestricted cube, as needed for matching the cone through centering.
`F` joint with vertical and horizontal. -/
structure Deck [D.Coords] (M : Mix T D n) (B : Box) (V : Pen T D.C)
    (p : Fin d → Post n) (F : Pen T D.C) : Prop where
  input : Match.Input (marks p).markers (marks p).free F
  linear : F.Linear
  product : F.Product V (M.pen (frames p))
  rank {a w : Fin d → ℚ} : (∀ i, 0 < a i) → (∀ i, 0 < w i) → ∀ t,
    D.r (F.obj ((marks p).center a w t)) =
      B.mass * (∏ i, (a i : ℝ)) * ∏ i, (w i : ℝ)

end

class Deal : Prop where
  exists_deck
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy]
    (j : Fin n) (o : Renew.Output W D Ps G T)
    {d : ℕ} (v : PhaseV T W Ps G) (V : Vertical T D)
    (Q' : Tests T D.N) (s : PhaseV T D Ps G)
    (p : Fin d → Post n) (B : Box) (ta tw : ℚ) :
    Axis i Q R K M j o (d := d) v V Q' s →
    (s.vertical B B.mass).gen = (v.vertical B B.mass).gen.push i.g →
    Spread p → 0 < B.h → Balance d B (V.pen B B.mass) →
    0 < ta → 0 < tw →
    ∃ A F g,
      Deck M B (V.pen B B.mass) p F ∧
      Panel M (V.pen B B.mass) p ta tw A (restricted p ta tw F) ∧
      Relay s M o.J p B ta tw A g

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
