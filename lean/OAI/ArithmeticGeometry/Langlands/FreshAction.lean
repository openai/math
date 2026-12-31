module

public import OAI.NumberTheory.Langlands.FreshArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.FreshParam
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Strict fresh parameters in algebras of operators
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands FundamentalCurve

variable {k L : Type} [Field k] [Ring L] [Algebra k L]

public theorem encloses_set (k : Type) [Field k] {L : Type} [Ring L] [Algebra k L]
    {s : Set L} (hc : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ (C : CommAlgCat.{0} k) (f : C →ₐ[k] L),
      s ⊆ f.range ∧ Function.Injective f ∧ (∀ x, IsUnit (f x) → IsUnit x) := by
  let A := Subalgebra.centralizer k (Subalgebra.centralizer k s : Set L)
  let : CommRing A :=
    { (inferInstance : Ring A) with
      mul_comm := fun x y => Subtype.ext
        (Set.centralizer_centralizer_comm_of_comm (fun a ha b hb _ => hc a ha b hb) _ x.property _ y.property) }
  refine ⟨.of k A,A.val,fun x hx => ⟨⟨x, Set.subset_centralizer_centralizer hx⟩,rfl⟩,
    fun _ _ => Subtype.ext,?_⟩
  change ∀ x : A, IsUnit (x : L) → _
  intro x
  rintro ⟨u,hu⟩
  have hmem : (u⁻¹:Lˣ).val ∈ A := by
    intro b hb
    have h : Commute b (u:L) := hu.symm ▸ x.property b hb
    exact h.units_inv_right
  exact isUnit_iff_exists_inv.mpr
    ⟨(⟨_,hmem⟩:A),Subtype.ext (show (x:L) * _ = 1 by rw [← hu]; exact u.mul_inv)⟩

variable {B : Type} [CommRing B] [Algebra k B]

lemma enclose_fresh (f : B →ₐ[k] L) (z : L) (hc : ∀ b, Commute z (f b))
    (hu : ∀ (n) (a : Fin n → B), Ideal.span (Set.range a) = ⊤ →
      IsUnit (∑ j, z ^ j.val * f (a j))) :
    ∃ (C : CommAlgCat.{0} k) (g : C →ₐ[k] L) (i : B →ₐ[k] C) (c : C),
      (∀ b, g (i b) = f b) ∧ g c = z ∧ Trop.FreshParam i.toRingHom c := by
  let s := insert z (Set.range f)
  have hs : ∀ x ∈ s, ∀ y ∈ s, Commute x y := by
    rintro _ (rfl|⟨x,rfl⟩) _ (rfl|⟨y,rfl⟩)
    · exact Commute.refl _
    · exact hc _
    · exact (hc _).symm
    · exact (Commute.all ..).map _
  obtain ⟨C,g,hg,hgi,hgu⟩ := encloses_set k hs
  let i := (AlgEquiv.ofInjective g hgi).symm.toAlgHom.comp
    (f.codRestrict g.range (fun b => hg (Or.inr ⟨b,rfl⟩)))
  have e (b) : g (i b) = f b :=
    congrArg Subtype.val ((AlgEquiv.ofInjective g hgi).apply_symm_apply
      (⟨f b,hg (Or.inr ⟨b,rfl⟩)⟩ : g.range))
  obtain ⟨c,ec⟩ := hg (Set.mem_insert z _)
  have ec' : g c = z := ec
  refine ⟨C,g,i,c,e,ec, fun n a ha => hgu _ ?_⟩
  simpa [ec',e] using hu _ _ ha

open scoped Ac
open ArithmeticIntersections

variable [HaveDiffuse] {R : Arith} {ι : Type}
variable {X : R.Bundle} {Z : R.B} {t : Mor Z Z}

/-- Families on X padded at right by a diffuse spectator.
If the background algebra L contains the padded actions plus the
parameter, and detects units via reversible strictness, there is an
extended commutative action where the parameter is fresh. -/
public theorem strict_enclose_fresh (ht : t.Diffuse)
    (ρ : ι → B →+* Mor X.gen X.gen) (hρ : ∀ j b, X.Strict X (ρ j b))
    (ev : ι → L →+* Mor (X.tensor Z).gen (X.tensor Z).gen)
    (he : ∀ {a b}, (∀ j, ev j a = ev j b) → a = b)
    (hu : ∀ a : L, (∀ j, ∃ i, (X.tensor Z).StrictIso (X.tensor Z) i ∧ i.hom = ev j a) → IsUnit a)
    (f : B →ₐ[k] L) (hf : ∀ j b, ev j (f b) = ρ j b ▷ₐ (R.gen Z))
    (z : L) (hz : ∀ j, ev j z = X.gen ◁ₐ R.gen.map t) :
    ∃ (C : CommAlgCat.{0} k) (g : C →ₐ[k] L) (i : B →ₐ[k] C) (c : C),
      (∀ b, g (i b) = f b) ∧ g c = z ∧ Trop.FreshParam i.toRingHom c := by
  apply enclose_fresh
  · intro b
    apply he
    intro j
    rw [map_mul,map_mul,hz,hf]
    exact (wr_seq_wl ..).trans (wl_seq_wr ..).symm
  · intro n a ha
    apply hu
    intro j
    have ep (m : ℕ) : ev j (z ^ m) = X.gen ◁ₐ (R.gen.map t ^ m) := by
      rw [map_pow,hz]
      exact (map_pow ((tLeft X.gen).endHom _) _ _).symm
    obtain ⟨i,h,hi⟩ := Arith.Bundle.primitive_strict ht _ (hρ j) ha
    refine ⟨i,h,hi.trans ?_⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul,ep,hf]
    exact (wr_seq_wl ..).symm

end OAI.ArithmeticGeometry.Langlands
