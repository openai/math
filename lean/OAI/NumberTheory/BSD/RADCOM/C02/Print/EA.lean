module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Printer

/-!
# EA on record rows

For equal-height records, at zero and one other near site, control by value
has displacement at most sixteen times that of translation by value. The
controller space can be the whole local space, with any layout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print

open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Stamp Layout
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {I : Type 1}

/-- Controlled bijection as a gate. -/
def ctrl {A B : Rows I} (p : ∀ i, A i → (B i ≃ B i)) : (A.prod B).Gate (A.prod B) :=
  fun i => {
    toFun := fun (a, b) => (a, p i a b)
    invFun := fun (a, b) => (a, (p i a).symm b)
    left_inv := fun _ => Prod.ext rfl ((p i _).symm_apply_apply _)
    right_inv := fun _ => Prod.ext rfl ((p i _).apply_symm_apply _)
  }

/-- Sparse full record at zero and `v`, with score `s`. -/
@[instance_reducible] def record (K R : Type) [Field K] [Finite R] (v : Plane) (s : ℝ) : Gen K R :=
  ((Gen.wire K R 0).append (OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom v _)).shift s

/-- Ordinary leg at zero records the row index wherever coefficient nonzero. -/
def Shows {K R : Type} [Field K] (g : Gen K R) : Prop :=
  ∀ a b x y, g.T a x ≠ 0 → g.T b y ≠ 0 → g.view.rel 0 x y → a = b

namespace Printer

open Filter Topology

variable [Nonempty I] {K τ : Type} [Field K] [CharZero K] {S : Setup K I} {D : Decor τ}
variable (F : Printer S D)

/-- Gates agreeing on an ultrafilter set act identically. -/
class Congruent (F : Printer S D) : Prop where
  act_eq {A B : Rows I} {L M} (g g' : A.Gate B) (e : Hom L M)
      (h : ∀ᶠ i in S.u, g i = g' i) (x : F.W (shelf A L)) :
    F.W.act (A := shelf A L) (B := shelf B M) (g, e) x =
      F.W.act (A := shelf A L) (B := shelf B M) (g', e) x

/-- Record deck with site `v`. -/
def tape (A : Rows I) (v : I → Plane) (s : I → ℝ) : F.X A :=
  F.deck A (fun i => record K _ (v i) (s i))

abbrev Lit {A : Rows I} (x : F.X A) := (F.bare A).rev.Gen x

def delta {A B : Rows I} {L} (x : F.W (shelf A L)) (b : F.X B) (p : ∀ i, A i → (B i ≃ B i)) :
    ℝ :=
  let z := F.W.ten x (show F.W (shelf B empty) from F.point b)
  dist z (F.W.act (A := shelf (A.prod B) (Layout.append L empty))
    (B := shelf (A.prod B) (Layout.append L empty)) (ctrl (A := A) (B := B) p, .refl _) z)

/-- Displacement law for equal-height records. -/
class EA (F : Printer S D) : Prop where
  control {A B C : Rows I} [∀ i, AddCommGroup (B i)] {L}
      (x : F.W (shelf A L))
      (f : ∀ i, A i → B i)
      (p : ∀ i, B i → (C i ≃ C i))
      {v : I → Plane} (hv : Tendsto v S.u (𝓝 0)) {s t : I → ℝ}
      (hb : F.Lit (F.tape B v s)) (hc : F.Lit (F.tape C v t)) :
    F.delta x (F.tape C v t) (fun i a => p i (f i a)) ≤
      16 * F.delta x (F.tape B v s) (fun i a => Equiv.addRight (f i a))

end Printer
end OAI.NumberTheory.BSD.RADCOM.Print
