module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Fog

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Mask

variable (μ : P.Mask) {α β K I : Shape P.g} {R : Ports}

theorem map_prod (a : Bundle P.C.tokens α) (b : Bundle P.C.tokens β)
    {X : Type} (f : (α.prod β).Label → X) :
    (((a.prod b).read (P := R) 1 f).map μ.play).Same
      (((μ.portfolio a).prod (μ.portfolio b)).read 1 f) :=
  Block.Same.of_eq
    ⟨Equiv.refl (a.l.I ⊕ b.l.I),Equiv.refl (α.prod β).Label,
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (fun _ => rfl) (Test.pull_id (Test.exact 1 f)).symm

theorem map_diff (a b : Bundle P.C.tokens α) :
    ((a.diff (P := R) b).map μ.play).Same ((μ.portfolio a).diff (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_minusK (a : Bundle P.C.tokens (K.prod I)) (b : Bundle P.C.tokens K) :
    ((a.minusK (P := R) b).map μ.play).Same ((μ.portfolio a).minusK (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_minusI (a : Bundle P.C.tokens I) (b : Bundle P.C.tokens (K.prod I)) :
    ((a.minusI (P := R) b).map μ.play).Same ((μ.portfolio a).minusI (μ.portfolio b)) :=
  μ.map_prod a b _

theorem map_proj (a : Bundle P.C.tokens (K.prod I)) (s t) :
    (a.proj (P := R) s t).map μ.play = (μ.portfolio a).proj s t := rfl

theorem offer (u : P.C.Slot) :
    μ.play.slot (P.C.offer.slot u) = P.supply.slot u := by
  cases u with
  | key k =>
    change (.key (μ.port (.seed k)) : P.W.Slot) = _
    unfold port; rw [μ.seed]; rfl
  | aux _ => rfl

private theorem cell (u : P.C.Slot) (x : P.C.Sym u) :
    (⟨_,μ.play.alphabet (P.C.offer.slot u) (P.C.offer.alphabet u x)⟩ : Sigma P.W.Sym) =
      ⟨_,P.supply.alphabet u x⟩ := by
  cases u with
  | key k =>
    change (⟨.key (μ.port (.seed k)),x⟩ : Sigma P.W.Sym) = _
    unfold port; rw [μ.seed]; rfl
  | aux _ => rfl

/-- Coupon block compatible with masking, including fresh noise slots. -/
theorem map_saw (d : Coupon P.C P.roll) (a : Bundle P.C.tokens d.src) (t) :
    ((d.saw P.C.offer a t).map μ.play).Same (d.saw P.supply (μ.portfolio a) t) :=
  Block.Same.of_eq
    (.ofCell (Equiv.refl (a.l.I ⊕ d.noise.l.I)) (Equiv.refl (d.src.Label × d.fog.Label))
      (by rintro (i|i); rfl; exact μ.offer (.key (d.noise.l.slot i)))
      (by rintro (i|i) x; rfl; exact μ.cell _ (d.noise.ctx.sym i x.2)))
    (fun _ => rfl) (Test.pull_id (d.saw P.supply (μ.portfolio a) t).t).symm

end Mask
end OAI.NumberTheory.EllipticRank.Inv.Palette
