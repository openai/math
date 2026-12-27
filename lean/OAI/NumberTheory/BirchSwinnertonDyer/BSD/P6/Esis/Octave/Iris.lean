module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.K.Transfer

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Shade

/-!
# Transfer of the print

Suppose a lifted class on the covering level is invariant.
We transfer the K lift itself. We know the effect after pulling
again, and this detects all we need on the Betti side. Thus we
have K provenance and can use the Store downstairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Edge Garden PathMark Waterline Common CategoryTheory
open scoped Common.Analytic

namespace Octave

variable {D t : ℕ} [Tall D]

section
variable {L : ℕ} [Tall L] (d : D ∣ L)

lemma covering (t) : (down d t).hom.IsEtCover :=
  down_cover d t

lemma pull_injective :
    Function.Injective ((down d t).B here ℚ) :=
  ((covering d t).top here).bPull_injective (down_surjective d here t) _

lemma sheets :
    QP.TestSheets here (down d t) (down d t)
      (fun g : (redLabel d).ker ↦ deck g.val t) where
  comm g := by
    rw [deck_down, show redLabel d g.val = 1 from g.prop, deck_one, Category.comp_id]
  inj w := by
    obtain ⟨M,z,x,hz,rfl⟩ := onto_ch here w
    intro g h e
    change (deck g.val t).hom.app here _ = (deck h.val t).hom.app here _ at e
    rw [deck_ch _ _ _ hz, deck_ch _ _ _ hz] at e
    have red (g : (redLabel d).ker) : redLabel d (g.val*M) = redLabel d M := by
      rw [map_mul, show redLabel d g.val = 1 from g.prop, one_mul]
    exact Subtype.ext (mul_right_cancel (down_inj d here ((red g).trans (red h).symm) hz e).1)
  surj w y eq := by
    obtain ⟨M,z,x,hz,rfl⟩ := onto_ch here w
    have e : (down d t).hom.app here y = ch here (redLabel d M) z x := eq.trans (down_ch _ _ _ hz _)
    obtain ⟨N,hN,rfl⟩ := (down_fiber d here _ hz x y).mp e
    have hg : redLabel d (N*M⁻¹) = 1 := by simp [hN]
    exact ⟨⟨N*M⁻¹,hg⟩, (deck_ch _ _ _ hz _).trans (by simp)⟩
  etale := (covering d t).etale
  tangent _ x _ := by
    have := (covering d t).etale
    exact (down d t).hom.bijective_tangent x
  detects _ h := pull_injective d (h.trans (map_zero _).symm)

/-- Transfer divided by sheet count. -/
def lower {n : ℤ} : VB.K (vine L t) n →ₗ[ℚ] VB.K (vine D t) n :=
  have := (covering d t).finite
  have := (covering d t).etale
  ((Fintype.card (redLabel d).ker : ℚ)⁻¹) • VB.K.transfer (down d t)

lemma value_lower {n : ℤ} {β : VB.K (vine L t) n}
    (hi : ∀ g : (redLabel d).ker, (deck g.val t).B here ℚ (valueB β) = valueB β) :
    (down d t).B here ℚ (valueB (lower d β)) = valueB β := by
  have := (covering d t).finite
  have := (covering d t).etale
  unfold lower
  rw [← valueB_pull, LinearMap.smul_apply, map_smul, map_smul, VB.K.pull_transfer _ (sheets d), map_sum]
  simp only [valueB_pull, hi, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

lemma descend_precious {x}
    (hx : Precious _ (t+1) ((down d t).B here ℚ x)) :
    Precious _ (t+1) x := by
  refine .detect (χ := (1 : Unit →* ℤˣ)) (p := fun _ ↦ 𝟙 _) ?_ ?_ hx
  · intro y _ hy
    exact pull_injective d (hy.trans (map_zero _).symm)
  · simp [tiltB_eq, tiltCoeff]

lemma descend_signed {x} (g : Signed t)
    (hx : ((family L t).turn g).B here ℚ ((down d t).B here ℚ x) =
      Signed.sign g • (down d t).B here ℚ x) :
    ((family D t).turn g).B here ℚ x = Signed.sign g • x := by
  have w : down d t ≫ (family D t).turn g = (family L t).turn g ≫ down d t :=
    ext_ch here fun M z hz y ↦ by
      rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
        down_ch _ _ _ hz, turn_ch _ _ _ hz, turn_ch _ _ _ hz, down_ch _ _ _ hz]
  apply pull_injective d
  change _ = (down d t).B here ℚ ((Signed.sign g : ℤ) • x)
  rw [← DG.Hom.comp_apply, ← QP.Hom.B_comp, w, QP.Hom.B_comp, DG.Hom.comp_apply, hx, map_zsmul]
  rfl

lemma value_of_upstairs {x} {n : ℤ} {β : VB.K (vine L t) n}
    (hb : valueB β = (down d t).B here ℚ x) :
    valueB (lower d β) = x := by
  apply pull_injective d
  rw [value_lower d, hb]
  intro g
  rw [hb, ← DG.Hom.comp_apply, ← QP.Hom.B_comp, (sheets d).comm g]

end

local instance tall_double : Tall (D*2) := ⟨by have h : 4 ≤ D := Tall.tall; omega⟩

def Twice (x : (vine D t).B here ℚ) : Prop :=
  (family (D*2) t).Minted ((down (dvd_mul_right D 2) t).B here ℚ x)

variable {x : (vine D t).B here ℚ}

theorem Twice.precious (h : Twice x) : Precious _ (t+1) x :=
  descend_precious (dvd_mul_right D 2) (Edge.Family.Minted.precious h)

theorem Twice.signed (h : Twice x) (g : Signed t) :
    ((family D t).turn g).B here ℚ x = Signed.sign g • x :=
  descend_signed (dvd_mul_right D 2) g (Edge.Family.Minted.turn h g)

theorem Twice.lifts (h : Twice x) :
    ∃ α : VB.K (vine D t) ((t+1:ℕ):ℤ), valueB α = x := by
  obtain ⟨_,a⟩ := Waterline.lifts h
  exact ⟨_,value_of_upstairs (dvd_mul_right D 2) a⟩

lemma Twice.sum {ι : Type*} [Fintype ι] {f : ι → (vine D t).B here ℚ}
    (h : ∀ i, Twice (f i)) : Twice (∑ i, f i) := by
  rw [Twice, map_sum]
  exact (family (D*2) t).mintedB.sum_mem fun i _ ↦ h i

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
