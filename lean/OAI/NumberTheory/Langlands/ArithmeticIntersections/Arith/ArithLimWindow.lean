module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Places through a passage

`PlaceBridge` denotes pairing of places. It includes line bridges with a
coherence constraint on the identification with the unit generically.

Also define passage of window cuts. This will not depend on choices
of how to extend to a wider category. We just go by lifting the subobject
to a bundle subobject. Properties elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

structure PlaceBridge (p : Passage U R S) (v : ∀ i, (R i).Place) (w : S.Place) where
  weight : Tendsto (fun i => (v i).weight) U.f (𝓝 w.weight)
  line (a : ℝ) : Bridge p (fun i => (v i).lineBundle a) (w.lineBundle a)
  unit (a : ℝ) : p.unit.GenMor (line a) (fun _ => aid _) (aid _)

namespace Bridge

/-- Subobject as a bundle (local API here). -/
@[instance_reducible]
def subBundle (B : S.Bundle) (X : Sb B.obj) : S.Bundle :=
  ⟨X.obj, S.η X.obj, IsoA.refl _, ⟨fun _ f h => by
    have : f ≫ₐ X.incl = 0 := IsBundle.detect (by rw [S.η.map_seq, h, Mor.zero_seq])
    exact Mor.ext fun x => X.incl_monic (by rw [← Mor.seq_apply, this]; simp)⟩⟩

/-- Pass subobjects given that they are themselves UI; fallback bottom. -/
def sub (q : Bridge p A B) (X : ∀ i, Sb (A i).obj) : Sb B.obj :=
  open Classical in
  if h : UI U (fun i => subBundle (A i) (X i)) then
    ((p.bridge h).mor q (fun i => (X i).incl)).range
  else ⊥

end Bridge

variable {v : ∀ i, (R i).Place} {w : S.Place}

namespace PlaceBridge

variable (br : PlaceBridge p v w)

/-- Pass a family of window cuts. -/
def win (q : Bridge p A B) (a b : ℝ)
    (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    Sb (w.reduce a b B.obj) :=
  (w.proj a b B.obj).push <|
    (q.tensor (br.line b)).sub (fun i => ((v i).proj a b _).pull (X i))

/-- Compatibility of specialization with passage (for prescribed specialization data). -/
def Spec (s : ∀ i, Specialization (v i)) (t : Specialization w) : Prop :=
  ∀ {A : ∀ i, (R i).Bundle} {B : S.Bundle} (q : Bridge p A B)
    {X : ∀ i, (A i).Cut} {Y : B.Cut} (_ : q.Cut X Y) (a b),
    br.win q a b (fun i => (s i).sp a b (A i) (X i)) = t.sp a b B Y

/-- For the canonical specializations. -/
def CanSpec : Prop := br.Spec (fun i => (v i).canSpec) w.canSpec

end PlaceBridge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
