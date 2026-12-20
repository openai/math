module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Arena
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Spectates
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Choose
open C10 Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C N : Sheet} {J Λ : Type} [Fintype J] [Fintype Λ] {r : ℕ}
  [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]
  {Φ : N.Map C} [Φ.PP] (B : Backdrop C) (A : Arena Φ J (Fin r) Λ)

def Decoy (F : A.lane.total.Flag) (w d : ℝ) : Prop :=
  ∃ R Z : A.lane.total.Flag, dist R Z ^ 2 ≤ d ∧
    InCap (-w) w R ∧ InCap (-w) w Z ∧
    (∀ t, A.Local B (R.atCut t)) ∧ (∀ t, A.Local B (Z.atCut t)) ∧
    ∀ D f, A.Payoff B D f →
      (∀ t, f (R.atCut t) = f (F.atCut t)) ∧ ∀ t, f (Z.atCut t) = 0

structure Quality (K γ η : ℝ) (n : ℕ) (F : A.lane.total.Flag) : Prop where
  valid : A.Valid B
  width : (PermObj.mk A.lane A.τ F).GoodWidth K γ n
  flag (t) : A.Local B (F.atCut t)
  lane (l) : A.Local B (A.lane.inc l).im
  decoy : Decoy B A F (K * Real.sqrt n) (η ^ 2 * n)

variable [N.Tensor] [N.Linear KB] [Φ.Sym]

def Spectator (F : A.lane.total.Flag) : Prop :=
  ∃ (y₀ z : Φ.Link) (s₀ : C.Slice)
    (g : WordGrid z.src ((Fin r × Bool) ⊕ Unit) Unit) (m : C.Stack Λ),
    A.y = y₀ * z ∧ s₀.Valid ∧ s₀.host = B.slots J * y₀.tgt ∧
    A.s = s₀ * z.tgt.whole ∧ s₀.obj = m.total ∧ A.lane.total = m.total * z.tgt ∧
    g.Valid ∧
    (∀ l, A.lane.inc l ⊚ A.lane.pr l = (m.inc l ⊚ m.pr l) * z.tgt.id) ∧
    ∀ (a : z.tgt.End) (t), (m.total.id * a.arr).map (F.atCut t) ≤ F.atCut t

def Chosen (Φ : N.Map C) [Φ.PP] [Φ.Sym] (B : Backdrop C) (K γ η : ℝ) (n : ℕ) : Prop :=
  ∃ (J Λ : Type) (_ : Fintype J) (_ : Nonempty J) (_ : Fintype Λ) (_ : Nonempty Λ)
    (r : ℕ) (_ : Nonempty (Fin r)) (A : Arena Φ J (Fin r) Λ)
    (F : A.lane.total.Flag),
    Quality B A K γ η n F ∧ Spectator B A F

class Selection : Prop where
  choose (C N : Sheet)
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Length] [C.Complete]
      [C.ProductLength] [C.Linear KB] [C.Compatible KB]
      [N.Ab] [N.Tensor] [N.Rectangle] [N.Biexact] [N.Length] [N.Complete]
      [N.ProductLength] [N.Linear KB] [N.Compatible KB]
      [C.Catalytic]
      (hp : HasPerm N) (hg : GridRich N) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧
      ∀ (Φ : N.Map C) [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.Rect] [Φ.LengthPreserving]
        [Φ.Linear KB] (B : Backdrop C), B.Good → ∀ η : ℝ, 0 < η →
        ∀ n₀ : ℕ, ∃ n ≥ n₀, Chosen Φ B K γ η n

end OAI.NumberTheory.BSD.RADCOM.C11.Choose
