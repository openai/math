module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec

/-!
Two-axis shear stencil. Flatness after dropping the moving axis is recorded via
ranks, level-by-level; hence any specialization onto the same axes reads the
same join and sheared preimage. No coherence of choices needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open FundamentalCurve

def Pipe {D : Type*} [CompleteLattice D] (lo hi : ℝ) (s : Score D) : Prop :=
  lo < hi ∧ ∃ k, ∀ u, s.ge u = if u ≤ lo then ⊤ else if u ≤ hi then k else ⊥

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable {X Q Y : B.R.N}

def jingle (a b : L.unary.Flag Y) : (L.prod Bool).Flag Y :=
  (L.axis false).flag a ⊔ (L.axis true).flag b

structure StillFlat (f : Mor (X ⊗ₒ Q) Y) (hi : ℝ)
    (a b : L.unary.Flag Y) (g : (L.prod Bool).Flag (X ⊗ₒ Q)) : Prop where
  joint (d : T.Z) (u : ℝ) :
    rk (a.ge u ⊔ L.shift d (b.ge u)) = rk ((jingle L a b).ge u)
  pull (d : T.Z) (u : ℝ) : u ≤ hi →
    rk (L.unary.pre f (a.ge u ⊔ L.shift d (b.ge u))) = rk (g.ge u)


structure Sprig (f : Mor (X ⊗ₒ Q) Y) (lo hi v ε : ℝ) (a b : L.unary.Flag Y)
    (g : (L.prod Bool).Flag (X ⊗ₒ Q)) (x : (L.prod Bool).Flag X) : Prop where
  twig : Twig (L.prod Bool) f lo hi v ε (jingle L a b) g x
  flat : StillFlat L f hi a b g
  pipe : Pipe lo hi b.toScore

def HasSprigs : Prop :=
  ∀ {X}, 0 < (L.prod Bool).mass X → ∀ (x : (L.prod Bool).Flag X) (ε : ℝ), 0 < ε →
    ∃ Q Y, 0 < (L.prod Bool).mass Q ∧ 0 < (L.prod Bool).mass Y ∧
      ∃ (f : Mor (X ⊗ₒ Q) Y), ∃ lo hi v a b g, Sprig L f lo hi v ε a b g x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
