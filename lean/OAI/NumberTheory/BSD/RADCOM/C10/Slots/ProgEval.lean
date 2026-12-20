module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Prog
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Evaluation of programs on slots. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Prog
open Sheet
variable {s : Kit} {Ω : Samples} {G : Sheet}

structure Eval (g : Prog s Ω) (Φ : s.N.Map G) where
  atWord (C : Type) [Fintype C] (y : Φ.Link) : g.Tpl C y.src → G.Cut

namespace Eval
variable {Φ : s.N.Map G} {g : Prog s Ω} (e : g.Eval Φ)
variable [G.Tensor] [G.Rectangle] [Φ.Sym] [Φ.PP]

structure Natural (M : G.Ob) : Prop where
  bot (C : Type) [Fintype C] [Nonempty C] (y) : e.atWord C y ⊥ = ⊥
  top (C : Type) [Fintype C] [Nonempty C] (y) :
    e.atWord C y ⊤ = (M.letter C y.tgt).full
  sup {C : Type} [Fintype C] [Nonempty C] (y) (T U) :
    e.atWord C y (T ⊔ U) = e.atWord C y T ⊔ e.atWord C y U
  inf {C : Type} [Fintype C] [Nonempty C] (y) (T U) :
    e.atWord C y (T ⊓ U) = e.atWord C y T ⊓ e.atWord C y U
  exterior (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link) {U} :
    U ≤ y.src.full →
      e.atWord C y (g.exterior C y.src U) =
        (Finset.univ.ten fun _ : C => M).full * y.cut U
  image {C : Type} [Fintype C] [Nonempty C] (y z : Φ.Link) {f : s.N.Arr} :
    (f :ₒ y.src ⟶ z.src) → ∀ T,
      e.atWord C z (g.image z.src f T) =
        (M.withCoeff C (y.arr z f)).map (e.atWord C y T)
  preimage {C : Type} [Fintype C] [Nonempty C] (y z : Φ.Link) {f : s.N.Arr} :
    (f :ₒ y.src ⟶ z.src) → ∀ T,
      e.atWord C y (g.preimage y.src f T) =
        (M.withCoeff C (y.arr z f)).comap (e.atWord C z T)
  amp {C : Type} [Fintype C] [Nonempty C] (y z : Φ.Link) (T) :
    e.atWord C (y*z) (g.amp z.src T) = e.atWord C y T * z.tgt.full
  rename {C J : Type} [Fintype C] [Fintype J] [Nonempty C] [Nonempty J]
      (r : C ≃ J) (y) (T) :
    e.atWord J y (g.rename r T) = (M.rename r y.tgt).comap (e.atWord C y T)
  peel {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
      [Nonempty C] [Nonempty J] (r : C ⊕ C' ≃ J) (y z : Φ.Link) (T) :
    e.atWord J (y*z) (g.peel r z.src T) =
      (M.peel r y.tgt z.tgt).comap (e.atWord C y T * (M.letter C' z.tgt).full)

end Eval
end OAI.NumberTheory.BSD.RADCOM.C10.Prog
