module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Reading
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

structure Slots {N G : Sheet} (Φ : N.Map G) where
  M : G.Ob
  Vis (C : Type) [Fintype C] : Φ.Link → G.Cut → Prop
  h (C : Type) [Fintype C] : Φ.Link → QCol C → Deg G.Cut ℝ

namespace Slots
variable {N G : Sheet} {Φ : N.Map G}
variable (S : Slots Φ)

def read {C D : Type} [Fintype C] [Finite D] (a : D ↪ C)
    (y : Φ.Link) : Reading D G.Cut where
  Visible := S.Vis C y
  h x := S.h C y ((QMat.select a).adj * x)

variable [G.Tensor]

/-- Ambient object for `Vis` and `h`. -/
abbrev host (C : Type) [Fintype C] (y : Φ.Link) : G.Ob := S.M.letter C y.tgt

variable [G.Rectangle]

/-- Cylinder of a cut. -/
def cylinder {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
    (e : C ⊕ C' ≃ J) (y z : Φ.Link) (U : G.Cut) : G.Cut :=
  (S.M.peel e y.tgt z.tgt).comap (U * (S.host C' z).full)

variable [G.Length] [N.Tensor] [Φ.Sym] [Φ.PP]

/-- Slot laws. -/
structure Law : Prop where
  rk : S.M.rk = 1
  read {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (y : Φ.Link) :
    (S.read a y).Law (S.host C y).full
  continuous_P {C : Type} [Fintype C] [Nonempty C]
      {y : Φ.Link} {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    p.Nonneg → (∀ i, S.Vis C y (p.tgt i)) →
      Continuous (fun r : QCol C × ℝ => (S.h C y r.1).P p r.2)
  scale_P {C : Type} [Fintype C] [Nonempty C]
      {y : Φ.Link} {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    p.Nonneg → (∀ i, S.Vis C y (p.tgt i)) → ∀ x t, ∀ c : ℝ, 0 < c →
      (S.h C y (c • x)).P (p.scale (c^2)) (c^2 * t) = c^2 * (S.h C y x).P p t
  vis_coeff (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link) {U : N.Cut} :
    U ≤ y.src.full → S.Vis C y ((Finset.univ.ten fun _ : C => S.M).full * y.cut U)
  vis_map {C : Type} [Fintype C] [Nonempty C] {y z : Φ.Link} {U} {f : N.Arr} :
    (f :ₒ y.src ⟶ z.src) → S.Vis C y U →
      S.Vis C z ((S.M.withCoeff C (y.arr z f)).map U)
  vis_comap {C : Type} [Fintype C] [Nonempty C] {y z : Φ.Link} {V} {f : N.Arr} :
    (f :ₒ y.src ⟶ z.src) → S.Vis C z V →
      S.Vis C y ((S.M.withCoeff C (y.arr z f)).comap V)
  vis_rename {C J : Type} [Fintype C] [Fintype J] [Nonempty C] [Nonempty J]
      (e : C ≃ J) {y : Φ.Link} {U} :
    S.Vis C y U → S.Vis J y ((S.M.rename e y.tgt).comap U)
  vis_amp {C : Type} [Fintype C] [Nonempty C] {y : Φ.Link} (z : Φ.Link) {U} :
    S.Vis C y U → S.Vis C (y * z) (U * z.tgt.full)
  vis_peel {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
      [Nonempty C] [Nonempty C'] [Nonempty J] (e : C ⊕ C' ≃ J) {y z : Φ.Link} {U V} :
    S.Vis C y U → S.Vis C' z V →
      S.Vis J (y * z) ((S.M.peel e y.tgt z.tgt).comap (U * V))
  /-- Spectator stability for vertical pressure on whole words. -/
  stable {C C' J D E : Type} [Fintype C] [Fintype C'] [Fintype J]
      [Fintype D] [Fintype E] [Nonempty C] [Nonempty C'] [Nonempty J]
      [Nonempty D] [Nonempty E] {y : Φ.Link} (z : Φ.Link)
      (e : C ⊕ C' ≃ J) (a : D ↪ C) (b : E ↪ J) (j : D ↪ E)
      {Y : HMat D} {ι : Type} [Fintype ι] {p : Pens ι G.Cut} :
    (∀ d, b (j d) = e (.inl (a d))) → 0 ≤ Y →
    p.Nonneg → (∀ i, S.Vis C y (p.tgt i)) → ∀ t,
      ((S.read b (y * z)).v (Y.push (QMat.select j).adj)).P
        (p.map (S.cylinder e y z)) t =
      ((S.read a y).v Y).P p t * (S.host C' z).rk

end Slots
end OAI.NumberTheory.BSD.RADCOM.C10
