module

public import OAI.NumberTheory.Langlands.FRep.SimpleBase
public import OAI.NumberTheory.Langlands.FRep.ScalarClass
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.InductionScalar
import OAI.NumberTheory.Langlands.FRep.Brauer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharZero.Infinite

/-!
# Splitting fields

As a consequence of Brauer induction, adjoining roots of unity (order the
exponent of the group) in characteristic zero gives a splitting field for
representations of a finite group.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands

variable {k l : Type} [Field k] [CharZero k] [Field l]
  {G : Type*} [Group G] [Finite G]

omit [CharZero k] [Finite G] in
private theorem lift_char (σ : k →+* l)
    {n : ℕ} [NeZero n] (hn : ∀ g : G, g ^ n = 1) {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (H : Subgroup G) (χ : H →* l) : ∃ θ : H →* k, σ.toMonoidHom.comp θ = χ := by
  have hp (g : H) : χ g ^ n = 1 := by
    rw [← map_pow, show g ^ n = 1 from Subtype.ext (hn g), map_one]
  have hl (g : H) : ∃ x, σ x = χ g := by
    obtain ⟨i, _, hi⟩ := (hζ.map_of_injective σ.injective).eq_pow_of_pow_eq_one (hp g)
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  choose f hf using hl
  exact ⟨⟨⟨f, σ.injective (by rw [hf, map_one, map_one])⟩,
    fun x y => show f (x*y) = _ from σ.injective (by change _ = σ (f x * f y); rw [hf, map_mul, map_mul, hf, hf])⟩,
    MonoidHom.ext hf⟩

private theorem surj [IsAlgClosed l] [CharZero l] (σ : k →+* l)
    {n : ℕ} [NeZero n] (hn : ∀ g : G, g ^ n = 1) {ζ : k} (hζ : IsPrimitiveRoot ζ n) :
    Function.Surjective (fun x : Class k G => x.map σ) := by
  refine Class.brauer_induction (fun y => ∃ x : Class k G, x.map σ = y) ⟨0, by simp⟩ ?_ ?_
  · rintro x _ ⟨w, rfl⟩
    constructor
    · rintro ⟨y, hy⟩
      have e : w.out.Embeds y.out := by
        rw [← embeds_map_iff (σ := σ)]
        apply (ses_prod _ x.out).embeds.trans
        apply Iso.embeds
        rw [← cl_eq_iff, cl_prod]
        simpa [hy] using add_comm (w.map σ) x
      obtain ⟨Z, he⟩ := e.exists_ses
      have h : y = w + Z.cl := by simpa using (he.split y.out.semisimple_of_finite).cl
      refine ⟨Z.cl, Class.Kcl_injective ?_⟩
      rw [h, Class.map_add_eq] at hy
      apply add_left_cancel (a := (w.map σ).Kcl)
      rw [← map_add, hy, map_add, add_comm]
    · rintro ⟨y, rfl⟩
      exact ⟨y + w, by simp⟩
  · intro H _ χ
    obtain ⟨θ, rfl⟩ := lift_char σ hn hζ H χ
    refine ⟨((line θ).ind H.subtype).cl, ?_⟩
    rw [← cl_map, cl_eq_iff]
    exact (map_ind _ σ H.subtype_injective).trans (Iso.ind _ (map_line_iso ..))

variable (σ : k →+* l) {n : ℕ} [NeZero n] (hn : ∀ g : G, g ^ n = 1)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)

include hn hζ

theorem Class.bijective_map_of_root : Function.Bijective (fun x : Class k G => x.map σ) := by
  have : CharZero l := charZero_of_injective_ringHom σ.injective
  refine ⟨injective_map σ, fun x => ?_⟩
  let τ := algebraMap l (AlgebraicClosure l)
  obtain ⟨y, hy⟩ := surj (τ.comp σ) hn hζ (x.map τ)
  exact ⟨y, injective_map τ ((map_map ..).trans hy)⟩

theorem exists_map_of_root (X : FRep l G) : ∃ Y : FRep k G, (Y.map σ).Iso X := by
  obtain ⟨y, hy⟩ := (Class.bijective_map_of_root σ hn hζ).2 X.cl
  exact ⟨y.out, by rwa [← cl_eq_iff, cl_map, Class.cl_out]⟩

theorem Simple.map_of_root {X : FRep k G} (hx : X.Simple) : (X.map σ).Simple := by
  refine (simple_iff_ses _).mpr ⟨by simpa using hx.dim_pos, fun Y Z e => ?_⟩
  obtain ⟨A, ha⟩ := exists_map_of_root σ hn hζ Y
  have he : A.Embeds X := by
    rw [← embeds_map_iff (σ := σ)]
    exact ha.embeds.trans e.embeds
  obtain ⟨B, he⟩ := he.exists_ses
  have hd := e.dim
  rw [dim_map, ← ha.dim, dim_map, he.dim] at hd
  rw [← ha.dim, dim_map, ← add_left_cancel hd]
  exact hx.ses he

theorem Simple.homDim_self_of_root {X : FRep k G} (hx : X.Simple) : X.homDim X = 1 := by
  rw [← homDim_map X X (algebraMap k (AlgebraicClosure k))]
  exact (hx.map_of_root _ hn hζ).homDim_self

end OAI.NumberTheory.Langlands.FRep
