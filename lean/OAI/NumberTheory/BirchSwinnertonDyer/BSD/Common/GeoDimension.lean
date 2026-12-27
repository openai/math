module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericFiber
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension by chains of specializations and by transcendence degree
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Dimension

open Order

variable {A B : Scheme.{0}}

lemma points (A : Scheme) : topologicalKrullDim A = krullDim A :=
  krullDim_eq_of_orderIso irreducibleSetEquivPoints

lemma mono (w : A ⟶ B) : Monotone w := by
  intro p q hp
  exact Specializes.map (show q ⤳ p from hp) w.continuous

lemma lt {p q : A} (h : p ≤ q) (ne : p ≠ q) : p < q := by
  refine lt_of_le_not_ge h (fun he => ne ?_)
  exact ((show p ⤳ q from he).antisymm h).eq

lemma strictMono (w : A ⟶ B) [LocallyQuasiFinite w] : StrictMono w := by
  intro p q hp
  exact lt (mono w hp.le) fun e =>
    hp.ne' (Sch.lqf_incomparable w hp.le e.symm)

lemma le_lqf (w : A ⟶ B) [LocallyQuasiFinite w] :
    topologicalKrullDim A ≤ topologicalKrullDim B := by
  rw [points, points]
  exact krullDim_le_of_strictMono _ (strictMono w)

lemma height_finite (w : A ⟶ B) [IsFinite w] (p : A) :
    height p = height (w p) := by
  apply height_eq_of_strictMono _ (strictMono w)
  intro a b h
  obtain ⟨a',ha,rfl⟩ := w.isClosedMap.specializingMap (show w a ⤳ b from h.le)
  exact ⟨_, lt ha (fun e => h.ne (congrArg w e)), rfl⟩

lemma eq_finite (w : A ⟶ B) [IsFinite w] [Surjective w] :
    topologicalKrullDim A = topologicalKrullDim B := by
  refine le_antisymm (le_lqf w) ?_
  rw [points, points, krullDim_eq_iSup_height]
  apply iSup_le
  intro b
  obtain ⟨a,rfl⟩ := w.surjective b
  rw [← height_finite]
  exact height_le_krullDim _

lemma coheight_flat (w : A ⟶ B) [LocallyQuasiFinite w] [Flat w] (p : A) :
    coheight p = coheight (w p) := by
  apply coheight_eq_of_strictMono _ (strictMono w)
  intro a b h
  obtain ⟨a',ha,rfl⟩ := Flat.generalizingMap w (show b ⤳ w a from h.le)
  exact ⟨_, lt ha (fun e => h.ne (congrArg w e)), rfl⟩

lemma le_of_cov {d : WithBot ℕ∞}
    (h : ∀ p : A, ∃ (B : Scheme.{0}) (w : B ⟶ A),
      IsOpenImmersion w ∧ p ∈ Set.range w ∧ topologicalKrullDim B ≤ d) :
    topologicalKrullDim A ≤ d := by
  rw [points, krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  obtain ⟨B,w,_,⟨q,rfl⟩,e⟩ := h p
  rw [← coheight_flat]
  rw [points] at e
  exact le_trans (coheight_le_krullDim q) e

lemma lt_of_not_dom (w : A ⟶ B) [LocallyQuasiFinite w] [IrreducibleSpace B]
    (hw : ¬ IsDominant w) {n : ℕ} (hn : topologicalKrullDim B ≤ n) :
    topologicalKrullDim A < n := by
  rw [points, krullDim_lt_coe_iff]
  intro l
  have e : w l.last < genericPoint B := by
    refine lt (genericPoint_specializes _) (fun eq => hw ⟨?_⟩)
    have : Dense {genericPoint B} := dense_iff_closure_eq.mpr (genericPoint_closure B)
    exact this.mono (Set.singleton_subset_iff.mpr ⟨_,eq⟩)
  rw [points, ← WithBot.coe_natCast] at hn
  have : (l.length : ℕ∞) + 1 ≤ n :=
    calc
      _ ≤ height (w l.last) + 1 := by
        gcongr
        exact length_le_height_last.trans (height_le_height_apply_of_strictMono _ (strictMono w) _)
      _ ≤ _ := (height_add_one_le e).trans (WithBot.coe_le_coe.mp ((height_le_krullDim _).trans hn))
  exact Nat.lt_of_succ_le (by exact_mod_cast this)

lemma spec (S : Type) [CommRing S] :
    topologicalKrullDim (Spec (.of S)) = ringKrullDim S :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S

lemma ring_eq_finite (i : R →+* S) (hi : i.Finite) (inj : Function.Injective i) :
    ringKrullDim S = ringKrullDim R := by
  have : IsFinite (spMap i) := (IsFinite.SpecMap_iff _).mpr hi
  have : Surjective (spMap i) := ⟨hi.to_isIntegral.comap_surjective inj⟩
  rw [← spec, ← spec]
  exact eq_finite (spMap i)

variable (k : Type) [Field k]

lemma trdeg_invariant (S T : Type) [CommRing S] [CommRing T] [Nontrivial S] [IsDomain T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    [FaithfulSMul S T] [Algebra.IsAlgebraic S T] :
    Algebra.trdeg k T = Algebra.trdeg k S := by
  rw [← trdeg_add_eq k S, trdeg_eq_zero (R := S), add_zero]

lemma field : ringKrullDim k = 0 := Order.krullDim_eq_zero (α := PrimeSpectrum k)

lemma normalization (d : ℕ) (i : MvPolynomial (Fin d) k →+* S)
    (inj : Function.Injective i) (fin : i.Finite) : ringKrullDim S = d := by
  rw [ring_eq_finite i fin inj]
  simp [field]

lemma nat_exists (S : Type) [CommRing S] [Nontrivial S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ∃ d : ℕ, ringKrullDim S = d := by
  obtain ⟨d,i,inj,fin⟩ := exists_finite_inj_algHom_of_fg k S
  exact ⟨d, normalization k d i.toRingHom inj fin⟩

lemma trdeg_dim_exists (S : Type) [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] :
    ∃ d : ℕ, Algebra.trdeg k S = d ∧ ringKrullDim S = d := by
  obtain ⟨d,i,inj,fin⟩ := exists_finite_inj_algHom_of_fg k S
  let := i.toRingHom.toAlgebra
  let P := MvPolynomial (Fin d) k
  have : IsScalarTower k P S := .of_algebraMap_eq' i.comp_algebraMap.symm
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have : Module.Finite P S := fin
  refine ⟨d, ?_, ?_⟩
  · rw [trdeg_invariant k P]
    simp [P, MvPolynomial.trdeg_of_isDomain]
  · exact normalization k d i.toRingHom inj fin

end Dimension

namespace Sch

variable {k : Type} [Field k] {X Y : Sch k}

section

variable [AlgebraicGeometry.IsIntegral X.scheme.left] [LocallyOfFiniteType X.scheme.hom]

lemma AffChart.trdeg_dim (c : X.AffChart) [Nontrivial c.S] :
    ∃ d : ℕ, Algebra.trdeg k X.ff = d ∧ ringKrullDim c.S = d := by
  let := c.a.toAlgebra
  have : Algebra.FiniteType k c.S := c.finiteType
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  have : IsScalarTower k c.S X.ff := .of_algebraMap_eq' c.toFF_a.symm
  have : Algebra.IsAlgebraic c.S X.ff :=
    (IsFractionRing.comap_isAlgebraic_iff (K := X.ff)).mpr inferInstance
  rw [Dimension.trdeg_invariant k c.S]
  exact Dimension.trdeg_dim_exists k c.S

lemma dim_eq_trdeg (X : Sch k) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [LocallyOfFiniteType X.scheme.hom] :
    topologicalKrullDim X.scheme.left = X.dim ∧ Algebra.trdeg k X.ff = X.dim := by
  obtain ⟨c,_⟩ := X.exists_affChart_nontrivial
  obtain ⟨d,e,h⟩ := c.trdeg_dim
  have eq : topologicalKrullDim X.scheme.left = d := by
    apply le_antisymm
    · apply Dimension.le_of_cov
      intro p
      obtain ⟨b,hb⟩ := X.exists_affChart p
      have := b.nontrivial hb
      obtain ⟨n,en,hn⟩ := b.trdeg_dim
      have nd : n = d := by exact_mod_cast en.symm.trans e
      refine ⟨_, X.probe b.pt, inferInstance, hb, ?_⟩
      rw [Dimension.spec, hn, nd]
    · rw [← h, ← Dimension.spec]
      exact Dimension.le_lqf (X.probe c.pt)
  have : X.dim = d := by simp [dim, eq]
  exact this.symm ▸ ⟨eq,e⟩

lemma AffChart.dim (c : X.AffChart) [Nontrivial c.S] :
    ringKrullDim c.S = X.dim := by
  obtain ⟨d,e,h⟩ := c.trdeg_dim
  have eq : d = X.dim := by exact_mod_cast e.symm.trans (X.dim_eq_trdeg.2)
  rw [h,eq]

instance essFiniteType_ff : Algebra.EssFiniteType k X.ff := by
  obtain ⟨c,_⟩ := X.exists_affChart_nontrivial
  let := c.a.toAlgebra
  have : Algebra.FiniteType k c.S := c.finiteType
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  have : IsScalarTower k c.S X.ff := .of_algebraMap_eq' c.toFF_a.symm
  have := Algebra.EssFiniteType.of_isLocalization X.ff (nonZeroDivisors c.S)
  exact Algebra.EssFiniteType.comp k c.S X.ff

variable [AlgebraicGeometry.IsIntegral Y.scheme.left] [LocallyOfFiniteType Y.scheme.hom]

namespace NatHom

variable (u : X ⟶ Y)

lemma dim_le_lqf [LocallyQuasiFinite u.scheme.left] : X.dim ≤ Y.dim := by
  have := Dimension.le_lqf u.scheme.left
  rw [X.dim_eq_trdeg.1, Y.dim_eq_trdeg.1] at this
  exact_mod_cast this

lemma dominant_of_dim [LocallyQuasiFinite u.scheme.left] (h : Y.dim ≤ X.dim) :
    IsDominant u.scheme.left := by
  by_contra hn
  have := Dimension.lt_of_not_dom u.scheme.left hn Y.dim_eq_trdeg.1.le
  rw [X.dim_eq_trdeg.1] at this
  exact (not_lt_of_ge h) (by exact_mod_cast this)

lemma ffMap_trdeg [IsDominant u.scheme.left] :
    letI := u.ffMap.toRingHom.toAlgebra
    Y.dim + Algebra.trdeg Y.ff X.ff = (X.dim : Cardinal) := by
  let := u.ffMap.toRingHom.toAlgebra
  have : IsScalarTower k Y.ff X.ff := .of_algebraMap_eq' u.ffMap.comp_algebraMap.symm
  rw [← X.dim_eq_trdeg.2, ← Y.dim_eq_trdeg.2]
  exact trdeg_add_eq _ _

lemma dim_le_dom [IsDominant u.scheme.left] : Y.dim ≤ X.dim := by
  let := u.ffMap.toRingHom.toAlgebra
  have : (Y.dim : Cardinal.{0}) ≤ X.dim := by
    rw [← u.ffMap_trdeg]
    exact le_self_add
  exact_mod_cast this

lemma dim_eq_iff_dom [LocallyQuasiFinite u.scheme.left] :
    X.dim = Y.dim ↔ IsDominant u.scheme.left :=
  ⟨fun e => u.dominant_of_dim e.ge, fun _ => u.dim_le_lqf.antisymm u.dim_le_dom⟩

lemma ffMap_finite_of_dim [IsDominant u.scheme.left] (h : X.dim ≤ Y.dim) :
    letI := u.ffMap.toRingHom.toAlgebra
    Module.Finite Y.ff X.ff := by
  let := u.ffMap.toRingHom.toAlgebra
  have : IsScalarTower k Y.ff X.ff := .of_algebraMap_eq' u.ffMap.comp_algebraMap.symm
  have := Algebra.EssFiniteType.of_comp k Y.ff X.ff
  have : Algebra.IsAlgebraic Y.ff X.ff := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have : 1 ≤ Algebra.trdeg Y.ff X.ff := Cardinal.one_le_iff_ne_zero.mpr hn
    have : (Y.dim : Cardinal.{0}) + 1 ≤ X.dim := by
      rw [← u.ffMap_trdeg]; gcongr
    exact (Nat.not_succ_le_self _) ((show Y.dim + 1 ≤ X.dim by exact_mod_cast this).trans h)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end NatHom

end

lemma AffChart.le_tdim {X : Sch R} (c : X.AffChart) :
    ringKrullDim c.S ≤ topologicalKrullDim X.scheme.left :=
  (Dimension.spec c.S).ge.trans (Dimension.le_lqf (X.probe c.pt))

lemma IsAtlas.tdim_le {ι : Type*} {X : Sch R} {c : ι → X.AffChart}
    (h : IsAtlas c) {d : WithBot ℕ∞}
    (le : ∀ i, Nontrivial (c i).S → ringKrullDim (c i).S ≤ d) :
    topologicalKrullDim X.scheme.left ≤ d := by
  apply Dimension.le_of_cov
  intro p
  obtain ⟨i,hi⟩ := h p
  exact ⟨_, X.probe (c i).pt, inferInstance, hi,
    (Dimension.spec _).le.trans (le i ((c i).nontrivial hi))⟩

lemma exists_chart_tdim (X : Sch R) [QuasiCompact X.scheme.hom] [Nonempty X.scheme.left] :
    ∃ c : X.AffChart, Nontrivial c.S ∧ ringKrullDim c.S = topologicalKrullDim X.scheme.left := by
  obtain ⟨ι,_,c,h⟩ := X.exists_finite_atlas
  obtain ⟨i,hi⟩ := h Classical.ofNonempty
  have : Nonempty {i : ι // Nontrivial (c i).S} := ⟨⟨i,(c i).nontrivial hi⟩⟩
  obtain ⟨⟨j,hj⟩,max⟩ := Finite.exists_max (fun i : {i : ι // Nontrivial (c i).S} =>
    ringKrullDim (c i).S)
  exact ⟨c j,hj,(c j).le_tdim.antisymm (h.tdim_le (fun i h => max ⟨i,h⟩))⟩

variable (X) [QuasiCompact X.scheme.hom] [LocallyOfFiniteType X.scheme.hom]

lemma tdim_eq [Nonempty X.scheme.left] :
    topologicalKrullDim X.scheme.left = X.dim := by
  obtain ⟨c,_,e⟩ := X.exists_chart_tdim
  let := c.a.toAlgebra
  have : Algebra.FiniteType k c.S := c.finiteType
  obtain ⟨d,h⟩ := Dimension.nat_exists k c.S
  simp [dim, ← e, h]

lemma tdim_le_iff (d : ℕ) :
    topologicalKrullDim X.scheme.left ≤ d ↔ X.dim ≤ d := by
  cases isEmpty_or_nonempty X.scheme.left
  · simp [dim, Dimension.points, Order.krullDim_eq_bot]
  · rw [X.tdim_eq]
    exact_mod_cast Iff.rfl

lemma dim_zero_iff :
    X.dim = 0 ↔ IsFinite X.scheme.hom := by
  rw [← Nat.le_zero, ← X.tdim_le_iff, Nat.cast_zero]
  constructor
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
    have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
    have : LocallyQuasiFinite X.scheme.hom :=
      locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
        (fun _ => isDiscrete_iff_discreteTopology.mpr inferInstance)
    exact IsFinite.of_locallyQuasiFinite _
  · intro h
    exact (Dimension.le_lqf X.scheme.hom).trans ((Dimension.spec k).trans (Dimension.field k)).le

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
