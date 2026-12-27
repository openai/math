module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Slant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# The slant sequence in Cords

When pullback by the slant vanishes on total cohomology we
get the short exact sequence involving cohomology of its cone.

`Casts` describes construction of an extension class by
pull-push of that sequence, in a Tate twist. This predicate
will help identify precisely the extension used for an archimedean
regulator with one coming from K.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing Function

namespace Lantern

variable {X : QP ℚ} (l : Lantern X)

private lemma les :
    DG.LES (show ((X ×ᶜ X).B here ℚ).Hom (X.B here ℚ) from (l.slant.pt here).B ℚ)
      (l.inC ℚ) (l.outC ℚ) :=
  l.slant.les ((Sing ℚ).pre (QP.ptFunctor here))

variable {l} (hd : l.Dark)

theorem exact : Exact (l.inC ℚ) (l.outC ℚ) :=
  l.les.right

include hd in
theorem injective : Injective (l.inC ℚ) :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨z,rfl⟩ := (l.les.middle x).mp hx
    exact hd z

include hd in
theorem surjective : Surjective (l.outC ℚ) :=
  fun z ↦ (l.les.left z).mp (hd z)

variable (l)

abbrev CC (n : ℤ) : Cord meshQ := l.slant.cone.cordQ.twist n

lemma CC_in (n : ℤ) :
    (X.cordQ.twist n).HomQ (l.CC n) (l.inC ℚ).overQ :=
  (l.slant.π.cord_B placeQ).twist n

lemma CC_out (n : ℤ) :
    (l.CC n).HomQ ((X ×ᶜ X).cordQ.twist n) (l.outC ℚ).overQ :=
  (l.slant.ι.cord_B placeQ).twist n

variable {l}

/-- The slant cone as an extension. -/
theorem Dark.slantSeq (hd : l.Dark) (n : ℤ) :
    (X.cordQ.twist n).SeqQ (l.CC n) ((X ×ᶜ X).cordQ.twist n)
      (l.inC ℚ).overQ (l.outC ℚ).overQ :=
  ⟨l.CC_in n, l.CC_out n, fun _ ↦ injective hd, fun _ ↦ exact, fun _ ↦ surjective hd⟩

variable (l) {V : Cord meshQ}

/-- Pull along the normalized product, then push along `d`. -/
def Casts (n : ℤ) (d : X.B here ℚ →ₗ[ℚ] V.space)
    (x y : X.B here ℚ) (ξ : (Cord.unit meshQ).Ext V) : Prop :=
  ∃ (hd : l.Dark)
    (ha : (Cord.unit meshQ).HomQ ((X ×ᶜ X).cordQ.twist n)
      (LinearMap.toSpanSingleton ℚ _ (l.spark x y)))
    (hu : (X.cordQ.twist n).HomQ V d),
      ξ = hu.push (ha.pull (hd.slantSeq n).cls)

variable {l}

theorem Casts.unique {n d x y} {ξ ξ' : (Cord.unit meshQ).Ext V}
    (h : l.Casts n d x y ξ) (h' : l.Casts n d x y ξ') :
    ξ = ξ' := by
  obtain ⟨_,_,_,rfl⟩ := h
  obtain ⟨_,_,_,rfl⟩ := h'
  rfl

/-- Decompose a cast along a sum of arrows. -/
theorem Casts.decompose {n d x y} {ξ : (Cord.unit meshQ).Ext V}
    (h : l.Casts n d x y ξ)
    {ι : Type*} [Fintype ι] {u : ι → (X.B here ℚ →ₗ[ℚ] V.space)} {c : ι → ℚ}
    (hu : ∀ i, (X.cordQ.twist n).HomQ V (u i))
    (he : d = ∑ i, c i • u i) :
    ∃ ζ : ι → (Cord.unit meshQ).Ext V,
      (∀ i, l.Casts n (u i) x y (ζ i)) ∧ ξ = ∑ i, c i • ζ i := by
  subst d
  obtain ⟨hd, ha, _, rfl⟩ := h
  let t := ha.pull (hd.slantSeq n).cls
  refine ⟨fun i ↦ (hu i).push t, fun i ↦ ⟨hd, ha, hu i, rfl⟩, ?_⟩
  refine (Cord.Hom.push_sum_apply (fun i ↦ (hu i).smul (c i)) Finset.univ t).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ (hu i).push_smul _ _

end Lantern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
