module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassDirect
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warp

/-!
# Motion of a word along a push

A warp indexes a product of inputs, each operated on by either identity
or pull by Q. There is at least one identity-operated position, called
the spindle here.

In a motion along f, compatible charges are fixed to make a balanced
product, and one compares

* product on the original inputs,
* product on the inputs pushed along f.

We encode it so that a terminal extra factor (itself not pushed) can be
absorbed into the spindle input by projection formula.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Surf.Warp

variable {J : Type} {q : ℕ} (G : Warp J q)

def spindle : J := G.pivot.choose

lemma twist_spindle : G.twist G.spindle = false := G.pivot.choose_spec

variable [Fintype J]

def rest : Finset J := by
  classical
  exact Finset.univ.erase G.spindle

lemma card_rest_add_one : G.rest.card + 1 = Fintype.card J := by
  classical
  exact Finset.card_erase_add_one (Finset.mem_univ G.spindle)

lemma prod_eq {M : Type*} [CommMonoid M] (f : J → M) :
    (∏ j, f j) = f G.spindle * ∏ j ∈ G.rest, f j := by
  classical
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm

lemma card_le_weight : Fintype.card J ≤ G.weight := by
  unfold weight
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => G.scale_ge j))

lemma weight_pos : 0 < G.weight := by
  have := G.card_rest_add_one
  have := G.card_le_weight
  omega

end Surf.Warp

namespace Board

open Surf

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

def swing (b : Bool) : B.X ⟶ B.X := if b then B.Q.hom else 𝟙 _

def Sync (f : B.X ⟶ B.X) : Prop := f ≫ B.Q.hom = B.Q.hom ≫ f

lemma Sync.swing {B : Board k d q} {f} (h : B.Sync f) (b : Bool) :
    B.swing b ≫ f = f ≫ B.swing b := by
  cases b
  · simp [Board.swing]
  · exact h.symm

variable {J : Type} [Fintype J] (G : Warp J q)

def residual (E : J → B.X.TC) : B.X.TC :=
  ∏ j ∈ G.rest, (B.swing (G.twist j)).tcMap (E j)

def balance (g : J → B.X.Gerb) : B.X.Gerb :=
  ∏ j ∈ G.rest, (B.swing (G.twist j)).gerbMap (g j)

/-- E at the spindle is simply ignored in favor of H. -/
def Motion (f : B.X ⟶ B.X) (A D : B.X.TC) : Prop :=
  ∃ (g : J → B.X.Gerb) (E : J → B.X.TC) (H : B.X.TC),
    (∀ j, (E j).Charge (f.gerbMap (g j))) ∧
    H.Charge (f.gerbMap (B.balance G g))⁻¹ ∧
    A = H * B.residual G E ∧
    D = f.tcPush H * B.residual G (fun j => f.tcPush (E j))

def bonus (f : B.X ⟶ B.X) : B.X.TC :=
  f.tcMap (B.residual G (fun _ => f.tcPush 1))

/-- Motion concentrating the original class at the spindle. -/
def anchored (f : B.X ⟶ B.X) (A : B.X.TC) : B.X.TC :=
  f.tcPush (A * B.bonus G f)

/-- Uniform compression of all balanced products, with cost proportional
to the length. -/
def Compress {r : ℕ} (T : B.Tilt r) (c : ℤ) : Prop :=
  ∀ {J : Type} [Fintype J] {G : Warp J q} {A D : B.X.TC},
    B.Motion G T.hom A D →
    ∀ {b : ℤ}, A.Bound B.F.H (r*b) → D.Bound B.F.H (b + Fintype.card J*c)

end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
