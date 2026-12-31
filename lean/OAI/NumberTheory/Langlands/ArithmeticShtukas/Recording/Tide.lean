module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Solo
public import OAI.NumberTheory.Langlands.Junction

/-!
# Crossing to the coast

Relations for the disk missions. Definitional agreements on lifts
(even after changing angle frames).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} [L.CanFold]
  {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  (r : Recording L D p)
  {I J H : Type} [Finite H]

/-- Junction through disk sampling. -/
def tide (V : UFrame J) (y : H) (k : J → H → ℤ) (z : J → Cyc.Pt p) :
    (L.prod (Option H)).Junction (fun _ : J => D) where
  rel x a := Tendsto (fun j => dist (r.demo y (k j) x (z j)) (a j)) V.f (𝓝 0)

lemma tide_rel (V : UFrame J) (y : H) (k : J → H → ℤ) (z : J → Cyc.Pt p) {X}
    (x : (L.prod (Option H)).pred X) :
    (r.tide V y k z).rel x (fun j => r.demo y (k j) x (z j)) := by
  simp [tide]

/-- Crossings after each old year. -/
abbrev tides {U : UFrame I} {V : UFrame J} (b : U.Branch V)
    (y : H) (k : J → H → ℤ) (z : J → Cyc.Pt p) (i : I) :=
  r.tide (b.over i) y k z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
