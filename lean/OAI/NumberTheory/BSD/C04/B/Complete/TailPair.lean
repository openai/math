module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailRed
import OAI.NumberTheory.BSD.C03.Interval

/-!
# The two-prime equation in the abstract
-/

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

namespace Pair

variable {A : AC} {X Y Z : A.Bundle} (f : Bool → (X ⟶ᵦ Y))

private def eqn : X ×ᵦ X ⟶ᵦ Y :=
  (f true ∘ᵦ X.fst X) - (f false ∘ᵦ X.snd X)

def bundle := (X ×ᵦ X).sub _ (eqn f).good_ker

private def incl : bundle f ⟶ᵦ X ×ᵦ X :=
  (X ×ᵦ X).incl _ (eqn f).good_ker

def π : Bool → (bundle f ⟶ᵦ X)
  | false => X.fst X ∘ᵦ incl f
  | true => X.snd X ∘ᵦ incl f

theorem ext {a b : Z ⟶ᵦ bundle f}
    (h : ∀ i, π f i ∘ᵦ a = π f i ∘ᵦ b) : a = b := by
  apply ((incl f).cancel_left (Cut.incl_injective _)).mp
  exact Bundle.prod_ext (h false) (h true)

private theorem incl_zero : eqn f ∘ᵦ incl f = 0 := by
  apply Bundle.Hom.ext_fiber
  exact Hom.ext fun x => Hom.mem_ker.mp x.2

theorem rel : f true ∘ᵦ π f false = f false ∘ᵦ π f true := by
  have h := incl_zero f
  rw [eqn, Bundle.Hom.sub_comp, sub_eq_zero] at h
  exact h

theorem comm (i : Bool) : f i ∘ᵦ π f (!i) = f (!i) ∘ᵦ π f i := by
  cases i
  · exact (rel f).symm
  · exact rel f

section

private theorem exists_lift (g : Bool → (Z ⟶ᵦ X))
    (e : f true ∘ᵦ g false = f false ∘ᵦ g true) :
    ∃ h, ∀ i, π f i ∘ᵦ h = g i := by
  let a := (g false).prod (g true)
  have z : eqn f ∘ᵦ a = 0 := by
    dsimp only [a]
    rw [eqn, Bundle.Hom.sub_comp, sub_eq_zero, comp_assoc, comp_assoc,
        Bundle.fst_prod, Bundle.snd_prod]
    exact e
  have m : a.fiber.range ≤ (eqn f).fiber.ker := by
    intro y hy
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    exact Hom.mem_ker.mpr (congrArg (fun h => h.fiber x) z)
  let h : Z ⟶ᵦ bundle f := a.restrict (eqn f).good_ker m
  have hh : incl f ∘ᵦ h = (g false).prod (g true) := a.incl_restrict _ m
  use h
  intro i
  cases i
  · rw [π, comp_assoc, hh, Bundle.fst_prod]
  · rw [π, comp_assoc, hh, Bundle.snd_prod]

def lift (g : Bool → (Z ⟶ᵦ X)) : Z ⟶ᵦ bundle f :=
  Classical.epsilon fun h => ∀ i, π f i ∘ᵦ h = g i

theorem π_lift (g : Bool → (Z ⟶ᵦ X))
    (e : f true ∘ᵦ g false = f false ∘ᵦ g true) (i) :
    π f i ∘ᵦ lift f g = g i :=
  Classical.epsilon_spec (exists_lift f g e) i

end

/-- Used in-range with `f true` (and also `f false`) isogenies. -/
theorem size (hf : Bijective (f true).fiber) :
    (bundle f).rank = X.rank ∧ X.mass + X.mass - Y.mass ≤ (bundle f).mass := by
  have hr := (Hom.rk_of_injective hf.1).symm.trans (Hom.rk_of_surjective hf.2)
  have hs : Surjective (eqn f).fiber := by
    have e : eqn f ∘ᵦ X.inl X = f true := by
      rw [eqn, Bundle.Hom.sub_comp, comp_assoc, comp_assoc,
          Bundle.fst_inl, Bundle.snd_inl, comp_id, Bundle.Hom.comp_zero, sub_zero]
    intro y
    obtain ⟨x,rfl⟩ := hf.2 y
    exact ⟨_, congrArg (fun h => h.fiber x) e⟩
  constructor
  · rw [bundle, Bundle.rank_sub, Hom.len_ker_eq_sub, Hom.rk_of_surjective hs, ← hr]
    change (X ×ᵦ X).rank - X.rank = _
    rw [Bundle.rank_prod, add_sub_cancel_right]
  · have h := (eqn f).mass_le_price
    rw [Hom.range_eq_top.mpr hs, Bundle.price_top, Bundle.mass_prod] at h
    rw [bundle, Bundle.mass_sub]
    exact sub_le_iff_le_add.mpr h

variable [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr) (p : pr) (t : ℝ)

private theorem red_ext {x y : H.R p t (bundle f)}
    (h : ∀ i, H.r p t (π f i) x = H.r p t (π f i) y) : x = y := by
  have hi : Injective (H.r p t (incl f)) :=
    (H.v p).red_injective_of_strict t (Bundle.isStrict_incl _ _) (Cut.incl_injective _)
  apply hi
  have h₁ := h false
  have h₂ := h true
  rw [π, H.r_comp] at h₁
  rw [π, H.r_comp] at h₂
  exact (((H.v p).redL t).prodIso X.obj X.obj).injective (Prod.ext h₁ h₂)

theorem red_bij (hf : Bijective (f true).fiber)
    (i) (hi : Bijective (H.r p t (f i))) : Bijective (H.r p t (π f i)) := by
  apply bij_of_inj _ (by rw [vol_R, vol_R, (size f hf).1])
  intro x y h
  have h' : H.r p t (π f (!i)) x = H.r p t (π f (!i)) y := by
    apply hi.1
    rw [← Hom.comp_apply, ← Hom.comp_apply, H.r_sq _ _ (comm f i), Hom.comp_apply,
        Hom.comp_apply, h]
  apply red_ext
  intro j
  cases i <;> cases j <;> assumption

end Pair

end OAI.NumberTheory.BSD.C04.TailData
