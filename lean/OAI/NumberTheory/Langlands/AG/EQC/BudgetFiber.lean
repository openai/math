module

public import OAI.NumberTheory.Langlands.AG.EQC.Grass
import OAI.NumberTheory.Langlands.Nested

/-! # The pointwise graph for a budget diagram -/

@[expose] public section

noncomputable section
open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.AG.EQC.BudgetFiber

section

variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {r : ℕ}

def Sharp (m : M →ₗ[A] N) (p : Submodule A M) (q : Submodule A N) : Prop :=
  p = LinearMap.ker m ∧ LinearMap.range m = q

def Dull (m : M →ₗ[A] N) (p : Submodule A M) (q : Submodule A N) : Prop :=
  p ≤ LinearMap.ker m ∧ LinearMap.range m ≤ q

variable {m : M →ₗ[A] N} {p : Submodule A M} {q : Submodule A N}
  (t : (M ⧸ p) →ₗ[A] q)
  (e : ∀ v, (t (p.mkQ v)).val = m v)

include t e

lemma dull : Dull m p q := by
  constructor
  · intro v hv
    rw [LinearMap.mem_ker, ← e, show p.mkQ v = 0 by simpa, map_zero]
    rfl
  · rintro _ ⟨v,rfl⟩
    rw [← e]
    exact Subtype.prop _


lemma bij_iff : Bijective t ↔ Sharp m p q := by
  have hd := dull t e
  constructor
  · rintro ⟨inj,surj⟩
    refine ⟨hd.1.antisymm ?_, hd.2.antisymm ?_⟩
    · intro v hv
      rw [LinearMap.mem_ker, ← e] at hv
      have : p.mkQ v = 0 := inj (by rw [map_zero]; exact Subtype.ext hv)
      simpa using this
    · intro v hv
      obtain ⟨w,hw⟩ := surj ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := p.mkQ_surjective w
      exact ⟨w,by rw [← e,hw]⟩
  · rintro ⟨hp,hq⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨v,rfl⟩ := p.mkQ_surjective v
      have : v ∈ p := hp.ge (LinearMap.mem_ker.mpr (by rw [← e,hv]; rfl))
      simpa
    · intro v
      obtain ⟨w,hw⟩ := hq.ge v.prop
      exact ⟨_,Subtype.ext ((e w).trans hw)⟩

omit t e in
lemma eq_of_nested {u v : QuotientPoint A M r} (h : u.kernel ≤ v.kernel) : u = v := by
  have hz := u.hasRank.subquot v.hasRank h
  rw [tsub_self] at hz
  have := hz.subsingleton
  apply QuotientPoint.ext
  apply h.antisymm
  intro w hw
  let p := u.kernel.comap v.kernel.subtype
  have : p.mkQ ⟨w,hw⟩ = 0 := Subsingleton.elim ..
  have : (⟨w,hw⟩ : v.kernel) ∈ p := by simpa using this
  exact this

end

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {r s : ℕ}
  (M N : EQC G)

abbrev over (r) := (pull (M.grassMap r)).obj N
abbrev space (r s) := Grass (over M N r).val s

variable {M N} (m : M ⟶ N)
variable {A : CommAlgCat.{0} k}

def sharpAt (y : space M N r s A) : Prop :=
  Sharp (m.hom.appL y.base.base) y.base.pt.kernel y.pt.kernel
def dullAt (y : space M N r s A) : Prop :=
  Dull (m.hom.appL y.base.base) y.base.pt.kernel y.pt.kernel

lemma unique {y y' : space M N r s A}
    (hy : sharpAt m y) (hy' : dullAt m y') (eq : y.base.base = y'.base.base) : y = y' := by
  rcases y with ⟨⟨x,p⟩,q⟩
  rcases y' with ⟨⟨x',p'⟩,q'⟩
  obtain rfl : x = x' := eq
  obtain rfl : p' = p := eq_of_nested (hy'.1.trans hy.1.ge)
  obtain rfl : q = q' := eq_of_nested (hy.2.ge.trans hy'.2)
  rfl


lemma field_sharp {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : f ≠ 0)
    {b} (hw : HasRank K W b) :
    ∃ (r s : ℕ) (p : QuotientPoint K V r) (q : QuotientPoint K W s),
      Sharp f p.kernel q.kernel ∧ 0 < r ∧ r+s = b := by
  have := hw.finite
  let I := LinearMap.range f
  have hr : HasRank K I (Module.finrank K I) := by
    simpa using HasRank.of_basis (Module.finBasis K I)
  have hs : HasRank K (W ⧸ I) (Module.finrank K (W ⧸ I)) := by
    simpa using HasRank.of_basis (Module.finBasis K (W ⧸ I))
  refine ⟨_, _, ⟨_, hr.equiv f.quotKerEquivRange.symm⟩, ⟨_, hs⟩, ⟨rfl,rfl⟩, ?_, ?_⟩
  · by_contra! h
    rw [Nat.le_zero.mp h] at hr
    have := hr.subsingleton
    apply hf
    exact LinearMap.ext fun v => congrArg Subtype.val (show
      (⟨f v, v,rfl⟩ : I) = 0 from Subsingleton.elim ..)
  · rw [add_comm,I.finrank_quotient_add_finrank,hw.finrank]

lemma exists_sharp {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K))
    (hm : m.hom.appL x ≠ 0) {b} (h : N.val.HasRank b) :
    ∃ (r s : ℕ) (y : space M N r s (CommAlgCat.of k K)),
      y.base.base = x ∧ sharpAt m y ∧ 0 < r ∧ r+s = b := by
  obtain ⟨r,s,p,q,hy⟩ := field_sharp (K := K) hm (h x)
  exact ⟨_,_,⟨⟨_,p⟩,q⟩,rfl,hy⟩

end OAI.NumberTheory.Langlands.AG.EQC.BudgetFiber
