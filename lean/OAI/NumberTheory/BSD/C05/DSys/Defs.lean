module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift
public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift
public import OAI.NumberTheory.BSD.Cat.Tensor

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05

variable {ι κ σ : Bool → Type}
  [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]

/-- The vertex belongs to a split pair. -/
def DEquiv.VSplit (e : DEquiv (DSum ι κ) σ)
    (x : FVtx ι (fun _ => True)) (y : FVtx κ (fun _ => True)) (z : FVtx σ (fun _ => True)) :
    Prop :=
  z.face.val = e.toIso.joinFace x.face.val y.face.val ∧
  z.width = e.toIso.joinWidth x.width y.width

/-- Two-color system. -/
structure DSys (M : MarkAlg) (C : Stage) [C.Tensor] (k : C.Scalars Kalg) where
  d (ι : Bool → Type) [∀ b, Finite (ι b)] : FDiag M ι C
  reg (ι : Bool → Type) [∀ b, Finite (ι b)] : (d ι).Reg k
  vol (ι : Bool → Type) [∀ b, Finite (ι b)] (f) (W) :
    ((d ι).cell f W).vol = f.val.cap W
  split {ι κ σ : Bool → Type}
      [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
      (e : DEquiv (DSum ι κ) σ) {x y z} (s : e.VSplit x y z) :
    (d σ).obj z ≅ₒ (d ι).obj x ⊗ₒ (d κ).obj y
  split_nat {ι κ σ : Bool → Type}
      [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
      (e : DEquiv (DSum ι κ) σ) {x y z} (s : e.VSplit x y z)
      {x' y' z'} (s' : e.VSplit x' y' z')
      {a b c} (hj : c = e.toIso.joinLbl a b) (ha hb hc) :
    (split e s').hom ∘ₒ (d σ).map c hc =
      (d ι).map a ha ⊗ₕ (d κ).map b hb ∘ₒ (split e s).hom
  unit {ι : Bool → Type} [∀ b, IsEmpty (ι b)] (z) :
    (d ι).obj z ≅ₒ C.unit

namespace DSys

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg} (S : DSys M C k)

theorem grid (ι : Bool → Type) [∀ b, Finite (ι b)] : (S.d ι).Grid k 1 where
  toReg := S.reg ι
  nonneg := zero_le_one
  vol f W := (S.vol ι f W).trans (one_mul _).symm

def TriangleEstimate : Prop :=
  ∀ (ι : Bool → Type) [∀ b, Finite (ι b)] (b : Bool) (y z : ι b),
    y ≠ z → Nat.card (ι b) = 2 → IsEmpty (ι (!b)) →
    ∀ (W : DWidth ι), W = .diag (fun _ _ => 4) →
    let X := (S.d ι).cell ⟨⊥, trivial⟩ W
    let image (w : Wall (ι b)) (t : ℝ) : X.Cut :=
      ((S.d ι).op ⟨⊥, trivial⟩ (.wall ⟨b,w⟩ t)).range W
    let D := image ((Col.pair y z).wall 0) 1
    len D = X.vol / 2 ∧
    ∀ (s : ℚ), 0 < s → s < 1/250 →
    ∀ (J : Finset ℤ), 8 ≤ J.card * s →
      let U := J.inf fun j =>
        image ((Col.axis y).wall j) s ⊔ image ((Col.axis z).wall (-j)) (1 - s)
      D ≤ U ∧ len U - len D ≤ s * X.vol

end DSys
end OAI.NumberTheory.BSD.C05
