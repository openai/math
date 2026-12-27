module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.Generic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Similarity.Similarity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl

/-!
# Assembling the classical AV calculation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Polynomial
open scoped ComplexConjugate

namespace BSD.Common.GS

open Intersection

variable {k : Type} [Field k] [Finite k]

attribute [local instance] Intersection.avIntegral

/-- Isogeny and Lang input from the geometry of group schemes. -/
structure AVCalculation (A : GS k) [A.IsAV] : Prop where
  dominant (f : End A) : f.IsIsogeny → IsDominant f.space.scheme.left
  degree (f : End A) (h : f.IsIsogeny) :
    letI := dominant f h
    f.space.genericDegree = Module.finrank k (ker f).Func
  dvd (f : End A) (h : f.IsIsogeny) :
    Nat.card (f.app (algebraMap k (AlgebraicClosure k))).ker ∣ Module.finrank k (ker f).Func
  lang : A.lang.IsIsogeny
  langCount : Module.finrank k (ker A.lang).Func = Nat.card (A.pts k)

namespace AVCalculation


variable (A : GS k) [A.IsAV]

lemma purity :
    ∃ P : ℤ[X], P.Monic ∧ (P.map (algebraMap ℤ ℚ)).Separable ∧
      aeval A.arith P = 0 ∧
      ∀ z : ℂ, aeval z P = 0 → z * conj z = Nat.card k := by
  have : Module.Finite ℤ (End A) := hom_finite A A
  have : IsAddTorsionFree (End A) := hom_isAddTorsionFree A A
  have : Module.Free ℤ (End A) := Module.free_of_finite_type_torsion_free'
  obtain ⟨q,para,pos,sim⟩ := Embedding.exists_height_frob A
  obtain ⟨P,m,s,h,p⟩ := Similarity.annihilator (Algebra.lmul ℤ _ A.arith)
    (Nat.card k) Nat.card_pos.ne' q para pos sim
  rw [aeval_algHom_apply, map_eq_zero_iff _ Algebra.lmul_injective] at h
  exact ⟨P,m,s,h,p⟩

variable {A}

lemma result (c : AVCalculation A) : Nonempty (AVWeil A) := by
  obtain ⟨e⟩ := Embedding.nonempty A
  choose P m n val using e.exists_poly
  obtain ⟨a,mon,sep,h,p⟩ := purity A
  have deg_iso (f : End A) (hf : f.IsIsogeny) :
      e.deg f = Module.finrank k (ker f).Func := by
    have := c.dominant f hf
    exact (e.deg_eq f).trans (congrArg Nat.cast (c.degree f hf))
  exact ⟨{
    deg := e.deg
    poly := P
    monic := m
    natDegree := n
    eval := val
    cast := e.deg_intCast
    mul := fun x => by
      filter_upwards [eventually_isIsogeny x] with t ht y
      have := c.dominant _ ht
      exact e.deg_mul _ _
    deg_isogeny := deg_iso
    dvd_isogeny := c.dvd
    ann := a
    monic_ann := mon
    sep := sep
    pure := p
    annihilate := h
    deg_arith := e.degree_frob
    deg_lang := (deg_iso A.lang c.lang).trans (congrArg Nat.cast c.langCount)
  }⟩

end AVCalculation


variable (G : GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected]

lemma isFiniteIsogeny_lang : G.lang.IsFiniteIsogeny := by
  apply NatHom.IsFiniteIsogeny.of_ker_pt (algebraMap k (AlgebraicClosure k)) _ le_rfl
  have : Finite (G.pts k) := G.finite_pt _
  change Finite ((G.frob - 𝟙 G).onPts (AlgebraicClosure k)).ker
  rw [G.ker_lang]
  exact Set.finite_range _ |>.to_subtype

lemma isIsogeny_lang_impl : G.lang.IsIsogeny := G.isFiniteIsogeny_lang.isIsogeny

lemma surjective_lang_impl {L : Type} [Field L] [IsAlgClosed L] (u : k →+* L) :
    Function.Surjective (G.lang.app u) :=
  G.isFiniteIsogeny_lang.surjective_app u

lemma avCalculation_of (A : GS k) [A.IsAV]
    (fin : ∀ f : End A, f.IsIsogeny → f.IsFiniteIsogeny) : AVCalculation A where
  dominant f h := (fin _ h).dominant
  degree f h := by
    have := (fin _ h).dominant
    exact (fin _ h).genericDegree
  dvd f h := by
    obtain ⟨_,e⟩ := (fin _ h).card_ker_mul (algebraMap k (AlgebraicClosure k)) (ringExpChar k)
    exact ⟨_, e.symm⟩
  lang := A.isIsogeny_lang_impl
  langCount := by
    have := A.isFiniteIsogeny_lang.finiteFree
    exact A.finrank_ker_lang

lemma avCalculation (A : GS k) [A.IsAV] : AVCalculation A := by
  exact avCalculation_of A (fun _ hf => hf.isFiniteIsogeny)

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
