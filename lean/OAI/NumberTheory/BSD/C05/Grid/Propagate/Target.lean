module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Half

public section

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness ShaFiniteness.Stage

class SplitCompatible : Prop where
  /-- Split at widths admitting critical points.
  A compatible tuple on split faces (both point or curve)
  comes from a global section (agreement at pairs of points). -/
  extend {M : MarkAlg} {ι κ σ : Bool → Type}
    [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
    {C : Stage} [C.Full] {k : C.Scalars Kalg} {m : ℝ} {P : DPairing σ}
    {d : GDiag M σ C} (hd : d.Good k m P)
    (s : DSplit ι κ σ) {U : DWidth ι} {V : DWidth κ} {W : DWidth σ}
    (left : ∀ y : DFace κ, y.Point → ∃ m', (d.splitLeft s y V).Grid k m')
    (right : ∀ x : DFace ι, x.Point → ∃ m', (d.splitRight s x U).Grid k m')
    {p : DFace ι} {q : DFace κ} (hp : p.Point) (hq : q.Point)
    (ep : p.cost = U) (eq : q.cost = V) (e : s.joinWidth U V = W)
    {Z : C.Obj}
    (t : ∀ (x : PCFace ι) (y : PCFace κ),
      Z ⟶ₒ d.sect (s.joinFace x.val y.val) W)
    (ht : ∀ ⦃x x' : PCFace ι⦄ ⦃y y' : PCFace κ⦄ (hx : x ≤ x') (hy : y ≤ y'),
      d.sres (s.joinFace_mono hx hy) W ∘ₒ t x y = t x' y') :
    ∃ z : Z ⟶ₒ d.sect ⊥ W,
      ∀ (x : PCFace ι) (y : PCFace κ), x.val.Point → y.val.Point →
        d.sres bot_le W ∘ₒ z = t x y

end OAI.NumberTheory.BSD.C05
