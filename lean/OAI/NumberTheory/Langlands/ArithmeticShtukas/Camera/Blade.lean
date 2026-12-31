module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Tint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar

/-!
# Kit bridge (blade)

The bridge receives the readings making up an abstract invoice.
For each right request a:A it prescribes an output
`right a : F.B → D a`. It maps a *pair* of inputs (arbitrary
active wire arrow on the left; right request with a reading
at u) to a corner value on the slot evaluated there.
The left output is independent of u. This compatibility holds
in the same frame as all the cash arrows β_m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} {x : K} {M A : Type}


/-- If the output on the right is in the heart the two arrows pair. -/
def relay {A C} (l : Mor (C := P.Left) A C) {B : Heart Y f} {D : Y.Act}
    (r : B.1 ⟶ D) (heart : (Y.P I).Ioc f (f+1) D) :
    (P.op A B).1 ⟶ (P.op C ⟨D, heart⟩).1 :=
  (P.op.map l (.heart r)).unheart

def Blade (R : Receiver Y) (tap : M → (E.S ⟶ E.S))
    (F : Film E P h) {V : X.Act} (pos : Cooled G X V)
    (Iva : Invoice G W x M A) : Prop :=
  ∃ (d : ℝ) (D : A → Y.Act) (right : ∀ a, F.B.1 ⟶ D a),
    0 < d ∧
    (∀ u a Z r, Iva.tag u a (Z := Z) r →
      R.q.Icc 0 0 ((R.see u).obj (D a)) ∧ R.q.mass ((R.see u).obj (D a)) ≤ d * W.rank Z) ∧
    ∀ σ,
      ∃ (p : Stock.Tandem S) (C : K → P.Left)
        (left : ∀ Z, W.arr x Z → Mor (F.A σ ⟨_, pos⟩) (C Z)),
        (∀ Z, P.rank (C Z) ≤ d * W.rank Z) ∧
        ∀ u : Pixel G, ∃ (T : Tint W R.C) (i : T.obj (x ⊗ₒ (Iva.page u).y) ≅
          (R.see u).obj (P.op (F.A σ ⟨_, pos⟩) F.B).1),
          T.Rates R.q d ∧
          T.Shows i (Iva.page u).cash (fun m => (R.see u).map (clause F pos σ (tap m))) ∧
          ∀ a heart (Z' : K) (r : W.arr (Iva.page u).y Z'), Iva.tag u a r →
            ∀ Z (g : W.arr x Z),
            T.Reads i (W.join p g r) ((R.see u).map (relay (left _ g) (right a) heart))
