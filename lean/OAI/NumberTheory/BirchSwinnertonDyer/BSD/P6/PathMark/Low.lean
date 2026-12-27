module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Stratum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Cover
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Projective dimension bookkeeping
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology


namespace Fabric

variable {X : QP ℚ}

/-- Coherent with a projective dimension bound on affine sections. -/
@[no_expose] def Low (F : Fabric X) (n : ℕ) : Prop :=
  F.Co ∧ ∀ c : X.space.AffChart, HasProjectiveDimensionLE (ModuleCat.of c.S (F.Sect c)) n

variable {F G H : Fabric X} {n m : ℕ}

theorem Low.co (h : F.Low n) : F.Co := h.1

theorem low_zero : F.Low 0 ↔ F.Pack := by
  simp only [Low,←projective_iff_hasProjectiveDimensionLE_zero, ←IsProjective.iff_projective]
  exact ⟨fun ⟨a,b⟩ => a.pack_all b, fun h => ⟨h.co,h.projective⟩⟩

theorem Low.mono (h : F.Low n) (e : n ≤ m) : F.Low m := by
  refine ⟨h.co, fun c => ?_⟩
  have := h.2 c
  exact hasProjectiveDimensionLT_of_ge _ (n+1) (m+1) (by omega)

theorem Pack.low (h : F.Pack) (n : ℕ) : F.Low n :=
  (low_zero.mpr h).mono (Nat.zero_le _)

private theorem SES.complex {R A B C : Type} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (s : SES f g) :
    (ModuleCat.shortComplexOfCompEqZero f g s.exact.linearMap_comp_eq_zero).ShortExact :=
  ModuleCat.shortComplex_shortExact _ s.exact s.inj s.surj

variable {f : F ⟶ G} {g : G ⟶ H}

theorem Short.low_left (s : Short f g) (h : G.Low n) (k : H.Low (n+1)) :
    F.Low n :=
  ⟨s.co h.co, fun c =>
    (s.sect h.co.quasi c).complex.hasProjectiveDimensionLT_X₁ (n+1) (h.2 c) (k.2 c)⟩

theorem Short.low_right (s : Short f g) (k : F.Low n) (h : G.Low (n+1)) :
    H.Low (n+1) :=
  ⟨h.co.map s.thick, fun c =>
    (s.sect h.co.quasi c).complex.hasProjectiveDimensionLT_X₃ (n+1) (k.2 c) (h.2 c)⟩

end Fabric

namespace Coupon

variable {X Y : QP ℚ} (g : Y ⟶ X) [IsIso g]

theorem low_shroud {I : Type} [Finite I] {C : I → Cut X.space} (h : Cross C)
    (s : Set I) (u : Scale Y) :
    (Tint.shade u (points g ⁻¹' shroud C s)).fabric.Low s.ncard := by
  induction s, s.toFinite using Set.Finite.induction_on generalizing u with
  | empty =>
    rw [shroud_empty,Set.preimage_univ]
    exact (Tint.shade_pack u).low _
  | @insert i s hi hs ih =>
    rw [Set.ncard_insert_of_notMem hi]
    let v := slide g (gauge (C i))
    have t := sears_re g (sears h hi)
    rw [show slide g (gauge (C i)) = u / (u / v) by simp [v]] at t
    obtain ⟨_,_,a⟩ := t.short_exists ((closed_shroud _ _).preimage (points_cont g))
    exact a.low_right (ih _) ((ih _).mono (Nat.le_succ _))

theorem low_shroud_fin {n : ℕ} {C : Fin n → Cut X.space} (h : Cross C)
    (s : Set (Fin n)) (u : Scale Y) :
    (Tint.shade u (points g ⁻¹' shroud C s)).fabric.Low n :=
  (low_shroud g h s u).mono (by simpa using s.ncard_le_card)

end Coupon



namespace Coupon
open Fabric

variable {X Y : QP ℚ}

/-- Input condition on a fabric for the bounded resolution. -/
structure Adequate (p : X ⟶ Y) (c : Y.space.AffChart) (n : ℕ) (F : Fabric X) : Prop where
  ready : F.Ready p c
  low : F.Low n

/-- A subset visible off each vertical restriction. -/
def Mobile (p : X ⟶ Y) (c : Y.space.AffChart) (D : Set X.space.All) : Prop :=
  ∀ a : c.S, a ≠ 0 → ∀ x ∈ D, ∃ᶠ y in 𝓝 x, y ∈ D ∧ y ∈ locus p c a

variable {n : ℕ} {p : X ⟶ Y} {c : Y.space.AffChart} {D : Set X.space.All}

theorem Mobile.ready (h : Mobile p c D) (s : Scale X) :
    (Tint.shade s D).fabric.Ready p c where
  co := Tint.shade_co s D
  det a ha := by
    rintro x v ⟨f,hf,e⟩ hv
    rw [e.self_of_nhds, Pi.mul_apply]
    by_cases hx : x ∈ D
    swap
    · rw [mask_out hx,zero_mul]
    rw [mask_in hx,one_mul]
    by_contra fx
    obtain ⟨y,⟨hy,hya⟩,fy,ey,h0⟩ :=
      ((h a ha x hx).and_eventually ((hf.eventually_ne fx).and (e.and hv))).exists
    apply fy
    have z := h0 hya
    rwa [ey,Pi.mul_apply,mask_in hy,one_mul] at z

theorem shroud_adequate (g : X ⟶ X) [IsIso g] {cuts : Fin n → Cut X.space}
    (hc : Cross cuts) (s : Set (Fin n)) (h : Mobile p c (points g ⁻¹' shroud cuts s))
    (u : Scale X) :
    Adequate p c n (Tint.shade u (points g ⁻¹' shroud cuts s)).fabric :=
  ⟨h.ready u, low_shroud_fin g hc s u⟩

end Coupon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
