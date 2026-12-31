module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowFlat

/-!
# Further diagonal formulas, and flat approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter
open scoped Ac Topology

namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
variable {J : Type} [Finite J]

/-- The reading agrees with a diagonal reading at active axis y. -/
def AtDiag (y : J) (p : WinRead (T.prod J)) : Prop :=
  ∃ i z s, i ≠ y ∧ p.Good s ∧ p.Same (T.diagRead y i z s)

/-- A merge is flat in the diagonal readings and residues at active axis y. -/
def DiagFlat (y : J) {X} (m : Merge (T.const y) (T.axis y).range X) : Prop :=
  (∀ p, T.AtDiag y p → m.Flat p.sp) ∧
  ∀ i, i ≠ y → ∀ z, m.Flat (T.residue y i z)

/-- A family of flat merges respecting passive actions and with the
right (vertical-only) input invariant by H on axis y. -/
structure Ladder (y : J) (H : Subgroup T.K) where
  Q : B.R.N
  pos : 0 < (T.prod J).mass Q
  W : B.R.N
  rad : Mor Q W
  split : ∃ g, rad ≫ₐ g = aid _
  K : (T.prod J).pred W
  comp : IsCompl ((T.prod J).map rad ⊤) K
  comp_sp (p) : T.AtDiag y p → IsCompl (p.map rad ⊤) (p.sp K)
  comp_residue (i) : i ≠ y → ∀ z, IsCompl ((T.prod J).map rad ⊤) (T.residue y i z K)
  left {X} : (T.prod J).pred X → (T.prod J).pred (X ⊗ₒ W)
  left_mem {X} (x) : (T.const y).mem (left (X := X) x)
  K_mem : (T.axis y).range.mem K
  mono (X) : Monotone (left (X := X))
  passive {v : J → T.Z} (hv : v y = 1) {X} (x : (T.prod J).pred X) :
    T.act v (left x) = left (T.act v x)
  invariance {h} (hh : h ∈ H) : T.actAt y (1,h) K = K
  diagFlat {X} (x : (T.prod J).pred X) :
    T.DiagFlat y ⟨_, X ◁ₐ rad, left x, (T.prod J).ten.lcyl X K,
      left_mem x, (T.axis y).range.lcyl X K_mem⟩

section
variable {T} {y : J} {H : Subgroup T.K}
    (l : T.Ladder y H) {X} (x : (T.prod J).pred X)

@[instance_reducible]
def Ladder.merge : Merge (T.const y) (T.axis y).range (X ⊗ₒ l.Q) :=
  ⟨_, X ◁ₐ l.rad, l.left x, (T.prod J).ten.lcyl X l.K,
    l.left_mem x, (T.axis y).range.lcyl X l.K_mem⟩

theorem Ladder.flat : T.DiagFlat y (l.merge x) := l.diagFlat x
end

def Ladders (y : J) (H : Subgroup T.K) : Prop :=
  ∃ l : ℕ → T.Ladder y H, ∀ {X} (x : (T.prod J).pred X),
    (∀ h ∈ H, T.actAt y (1,h) x = x) → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      dist ((T.prod J).ten.cyl (l n).Q x) ((l n).merge x).out ≤
        ε * (T.prod J).mass (l n).Q

namespace Atlas

variable {T} (A : T.Atlas) [A.Valid]

/-- Formulas for jets after specialization. Here all arcs have active
axis y, and so does the reading p. The second axis `i` (or `i'`) may be

* y (vertical arc),
* the same diagonal used in the reading p, or
* another diagonal.

`cross` is the counterpart of the packet-inside formula.
-/
structure DiagFormulas (y : J) (p : WinRead (T.prod J)) : Prop where
  horiz : p.Lights (T.const y)
  vert : p.Lights (T.axis y).range
  pre (i) {w u : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      (hu : w ≤ u) (q) {X} (x : (T.prod J).pred X) :
    p.pre (X ◁ₐ A.rad q w.property u.property)
      (p.sp ((A.arc y i).wCut u f x)) =
    p.sp ((A.arc y i).wCut w f x)
  fills (i) {w u : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      (hu : w ≤ u) (q) (X) :
    p.map (X ◁ₐ A.rad q w.property u.property) ⊤ ⊔
      p.sp ((A.arc y i).den u f X) = ⊤
  generated (i) {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} {x : (T.prod J).pred X} {k} (hx : T.SlopeLower y x k) (hw : f.mass ≤ w + k) :
    p.sp ((A.arc y i).wCut w f x) =
      p.sp (A.sections y w.property x) ⊔ p.sp ((A.arc y i).den w f X)
  grade (i) {w : NNReal} {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    p.sp ((A.arc y i).gCut w a b x) =
      p.sp ((A.arc y i).wCut w b x) ⊓ p.sp ((A.arc y i).den w a X)
  cross (i i') {w : NNReal} {f g : Profile T.K} (hf : f.mass ≤ w) (hg : g.mass ≤ w)
      (h : ∃ᶠ u : NNReal in atTop,
        p.sp (A.kernel i u.property f) ≤ p.sp (A.kernel i' u.property g))
      {X} (x : (T.prod J).pred X) :
    p.sp ((A.arc y i').wCut w g x) =
      p.sp ((A.arc y i).wCut w f x) ⊔ p.sp ((A.arc y i').den w g X)

end Atlas
end Tower

class HaveDiagFlat : Prop extends HaveDiagLength where
  diagFormulas {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (A : T.Atlas) [A.Valid]
    {y : J} {p} (hp : T.AtDiag y p) : A.DiagFormulas y p
  diagFlatDense {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) :
    FlatDense (T.const y) (T.axis y).range (T.DiagFlat y)
  diagLadders {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) (H : Subgroup T.K) :
    T.Ladders y H

namespace Tower
export HaveDiagFlat (diagFlatDense diagLadders)
namespace Atlas
export HaveDiagFlat (diagFormulas)
end Atlas
end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
