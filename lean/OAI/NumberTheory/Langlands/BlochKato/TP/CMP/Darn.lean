module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Weld

/-!
# Stitching a color partition

One coupon suffices even after other leaf cuts.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

namespace Test

private lemma sand_inf (x) (U V : Sand) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
private lemma sand_compl (x) (U : Sand) : x ∈ Uᶜ ↔ x ∉ U := Iff.rfl
private lemma sand_bot (x) : x ∉ (⊥ : Sand) := id

variable (K) (X : Test) {i : ℕ}

def chip (i) (U : Sand) := (X.stripe i U).edge K i

section
omit [MeasurableSpace K] [BorelSpace K]
lemma chip_bud (i U) : Bud (X.chip K i U) := (X.stripe i U).bud K i

lemma chip_val (i U z) : X.chip K i U z =
    if TimeGroup.gal K z ∈ U then X.edge K i z else 0 := by
  simp [chip,edge,stripe, Seam.tint_apply,sand_inf]
  split_ifs <;> grind

lemma chip_add (i U) : X.chip K i U + X.chip K i Uᶜ = X.edge K i := by
  ext z
  simp [chip_val,sand_compl]
  split_ifs <;> simp

lemma chip_apart (i U z) :
    X.chip K i U z = 0 ∨ X.chip K i Uᶜ z = 0 := by
  simp [chip_val,sand_compl]
  grind

lemma chip_bot (i) : X.chip K i ⊥ = 0 := by
  ext z
  simp [chip_val,sand_bot]

end

def otherCuts (i : ℕ) : Set (Paint K) :=
  (fun j => seam j X.root (X.edge K j)) '' (X.leaves.erase i)


lemma cut_insert (hi : i ∈ X.leaves) :
    X.cut K = insert (seam i X.root (X.edge K i)) (X.otherCuts K i) := by
  unfold cut otherCuts
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.coe_insert,Set.image_insert_eq]

lemma stripe_cut (hi : i ∈ X.leaves) (U) :
    (X.stripe i U).cut K = insert (seam i X.root (X.chip K i U)) (X.otherCuts K i) := by
  have : (X.stripe i U).otherCuts K i = X.otherCuts K i :=
    Set.EqOn.image_eq (fun j m => by simp [edge,stripe,(Finset.mem_erase.mp m).1])
  rw [cut_insert K (X.stripe i U) (i:=i) hi, this]
  rfl

omit [MeasurableSpace K] [BorelSpace K] in
lemma stripe_eclipsed (hi : i ∈ X.leaves) : ¬ (X.stripe i ⊥).Heard K := by
  intro h
  obtain ⟨z,p⟩ := h i hi
  change 0 < X.chip K i ⊥ z at p
  simp [chip_bot] at p

lemma stripe_under (hi : i ∈ X.leaves) (U) : X.stripe i ⊥ ≤ X.stripe i U :=
  ⟨le_refl X.toFan, fun _ m => (sand_bot _ (((stripe_mem hi).mp m).2)).elim⟩

variable {R : Type} [Ring R] {F : Fabric R (Paint K)}

def duo (i : ℕ) (U : Sand) : Paint K := seam i X.root (X.chip K i U)


lemma duo_nonneg (i U) : 0 ≤ X.duo K i U := seam_nonneg (X.chip_bud K i U).1

lemma stripe_coupon (hi : i ∈ X.leaves) (U) {a}
    (g : F.Guard {X.duo K i U, X.duo K i Uᶜ} a)
    (m : F.Monic {X.duo K i U} (X.duo K i Uᶜ)) :
    Coupon F (X.cut K) ((X.stripe i U).cut K) ((X.stripe i Uᶜ).cut K)
      ((X.stripe i ⊥).cut K) a := by
  rw [X.cut_insert K hi, stripe_cut K X hi, stripe_cut K X hi,
    stripe_cut K X hi, chip_bot, map_zero]
  refine Coupon.blend ?_ (X.duo_nonneg K i U) (X.duo_nonneg K i Uᶜ) ?_ (by simpa) (by simpa)
  · rw [F.monic_iff le_rfl]
    simp
  · simp [← map_add,chip_add]

end Test

namespace Spine

variable {S : Stage K} (J : Spine S) (M : Coef) (X : Test) {i : ℕ}

theorem stitch_guard (hi : i ∈ X.leaves) (U) {a} (fee : Pegs K X.face a)
    (g : (S.F M).Guard {X.duo K i U, X.duo K i Uᶜ} a)
    (m : (S.F M).Monic {X.duo K i U} (X.duo K i Uᶜ)) :
    J.Stitch M X i U a := by
  let l := (X.stripe_patch i U).le
  let r := (X.stripe_patch i Uᶜ).le
  have w : (J.port M X).Weld (J.port M (X.stripe i U)) (J.port M (X.stripe i Uᶜ))
      (J.port M (X.stripe i ⊥)) (J.plain M l) (J.plain M r)
      (J.plain M (X.stripe_under hi U)) (J.plain M (X.stripe_under hi Uᶜ)) a :=
    ⟨X.stripe_coupon K hi U g m,fee,
      fun h => ⟨_, J.fits_plain M l h⟩, fun h => ⟨_, J.fits_plain M r h⟩,
      fun h => ⟨_, J.fits_plain M (X.stripe_under hi U) h⟩,
      fun h => ⟨_, J.fits_plain M (X.stripe_under hi Uᶜ) h⟩⟩
  have nil (x y : J.Z M (X.stripe i ⊥)) : x = y :=
    sub_eq_zero.mp (J.z_nil (X.stripe_eclipsed K hi) _)
  have d : J.Double M l r := w.detect
  have e : J.Double M r l := fun _ b c => d _ c b
  refine ⟨d, d.side rfl fee ?_, e.side rfl fee ?_⟩
  · exact fun _ p _ hx => w.glue p hx (Submodule.zero_mem _) (nil ..)
  · intro _ p _ hx
    obtain ⟨_,z,l,r⟩ := w.glue p (Submodule.zero_mem _) hx (nil ..)
    exact ⟨_,z,r,l⟩

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
