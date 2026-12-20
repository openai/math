module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.Perfect
public import OAI.Analysis.Nonarchimedean.Unramified.Basic
public import OAI.LinearAlgebra.Unitriangular.Norm
public import OAI.RingTheory.Frobenius.Perturbation
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import OAI.RingTheory.Frobenius.Completion

/-!
# Marked embeddings and automorphisms

A marked embedding of a valued field has operator distance less than one from
the inclusion, fixes specified elements and lands in a finite unramified
extension. Close automorphisms fixing the marks form a subgroup. A common
orthogonal p-basis allows us to extend a close embedding to a close
automorphism of a larger field.

If the marks contain a finite p-basis of bounded distortion, the subgroup is
locally finite. Over a finite unramified extension we can adjoin the Galois
conjugates of finitely many marked automorphisms and still obtain a finite
group, preserving integrality of their ratios for any given frame over the base.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified

section

variable {Z : Type*} [NormedField Z] {D : Subfield Z}

/-- Strictly less than one away from the inclusion, in operator norm. -/
def MarkedEmbedding.IsClose (σ : D →+* Z) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x : D, ‖σ x - (x : Z)‖ ≤ c * ‖x‖

/-- An embedding close to the inclusion that fixes the marks in `Y`
and takes values in a finite unramified extension of `D`. -/
structure MarkedEmbedding (Y : Set Z) (σ : D →+* Z) : Prop where
  close : MarkedEmbedding.IsClose σ
  fixed : ∀ x : D, (x : Z) ∈ Y → σ x = x
  level : InLevel D σ

end

namespace MarkedEmbedding

section Closeness

variable {Z : Type*} [NormedField Z] {C D M : Subfield Z}

namespace IsClose

variable {σ τ : D →+* Z}

theorem subtype (D : Subfield Z) : IsClose D.subtype :=
  ⟨_, ⟨one_half_pos, one_half_lt_one⟩, fun x => by
    rw [Subfield.coe_subtype, sub_self, norm_zero]
    exact mul_nonneg one_half_pos.le (norm_nonneg x)⟩

theorem restrict (h : IsClose σ) (hle : C ≤ D) :
    IsClose (σ.comp (Subfield.inclusion hle)) :=
  let ⟨c, hc, hb⟩ := h
  ⟨c, hc, fun x => hb (Subfield.inclusion hle x)⟩

variable [IsUltrametricDist Z]

theorem norm (h : IsClose σ) (x : D) : ‖σ x‖ = ‖x‖ :=
  let ⟨_, hc, hb⟩ := h
  Ultrametric.norm_eq_of_le (hb x) hc.2

theorem isometry (h : IsClose σ) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ h.norm

theorem exists_uniform_bound_sub (hσ : IsClose σ) (hτ : IsClose τ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - τ x‖ ≤ c * ‖x‖ := by
  obtain ⟨a, ha, ha'⟩ := hσ
  obtain ⟨b, hb, hb'⟩ := hτ
  refine ⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
    Ultrametric.trans ((ha' x).trans ?_) ?_⟩
  · gcongr; exact le_max_left ..
  · rw [norm_sub_rev]
    apply (hb' x).trans
    gcongr; exact le_max_right ..

omit [IsUltrametricDist Z] in
theorem exists_uniform_bound {ι : Type*} [Finite ι] {f : ι → D →+* Z}
    (h : ∀ i, IsClose (f i)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ i x, ‖f i x - (x : Z)‖ ≤ c * ‖x‖ := by
  choose r hr hb using h
  let s : ι → Set.Ioo (0 : ℝ) 1 := fun i => ⟨r i, hr i⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨_, one_half_pos, one_half_lt_one⟩
  obtain ⟨c, hc⟩ := (Set.finite_range s).bddAbove
  exact ⟨c, c.prop, fun i x => (hb i x).trans
    (mul_le_mul_of_nonneg_right (show s i ≤ c from hc ⟨i, rfl⟩) (norm_nonneg _))⟩

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

/-- Close embeddings agreeing on a common orthogonal p-basis are equal. -/
theorem ext {ι : Type*} [Finite ι] {x : ι → D}
    (hσ : IsClose σ) (hτ : IsClose τ)
    (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (h : ∀ i, σ (x i) = τ (x i)) :
    σ = τ := by
  obtain ⟨_, hc, H⟩ := hτ.exists_uniform_bound_sub hσ
  exact hx.perturb_unique hb ((one_mul _).trans_lt hc.2) (fun t => (hσ.norm t).le) H h

omit [IsUltrametricDist Z] in
theorem eq_of_perfect (h : IsClose σ) (hC : C ≤ D) [PerfectRing C p] (x : D)
    (hx : (x : Z) ∈ C) :
    σ x = (x : Z) := by
  obtain ⟨_, hc, e⟩ := h
  refine eq_of_iterated_roots (f := D.subtype) (p := p) hc.2 e (fun n => ?_)
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv C p n).surjective ⟨x, hx⟩
  refine ⟨Subfield.inclusion hC y, ?_⟩
  rw [← map_pow, ← iterateFrobeniusEquiv_def, hy]
  rfl

end IsClose

/-- For this extension, an embedding close on the smaller field
is automatically close on the larger one. -/
def ReflectsCloseness (h : C ≤ D) : Prop :=
  ∀ σ : D →+* Z, IsClose (σ.comp (Subfield.inclusion h)) → IsClose σ

theorem ReflectsCloseness.refl (D : Subfield Z) : ReflectsCloseness (le_refl D) := fun _ h => h

theorem ReflectsCloseness.trans {h : C ≤ D} {i : D ≤ M} (hh : ReflectsCloseness h)
    (hi : ReflectsCloseness i) :
    ReflectsCloseness (h.trans i) := fun _ h => hi _ (hh _ h)

theorem ReflectsCloseness.of_fixed {h : C ≤ D} (hh : ReflectsCloseness h)
    {σ : D →+* Z} (hσ : ∀ x : C, σ (Subfield.inclusion h x) = x) : IsClose σ := by
  apply hh
  rw [show σ.comp (Subfield.inclusion h) = C.subtype from RingHom.ext hσ]
  exact IsClose.subtype _

variable [IsUltrametricDist Z]

/-- Close automorphisms fixing marked elements `Y`. -/
def automorphisms (Y : Set Z) (M : Subfield Z) : Subgroup (M ≃+* M) where
  carrier := {σ | (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
    ∀ x : M, (x : Z) ∈ Y → σ x = x}
  one_mem' := ⟨IsClose.subtype M, fun _ _ => rfl⟩
  mul_mem' {σ τ} := by
    rintro ⟨⟨a, ha, e⟩, he⟩ ⟨⟨b, hb, f⟩, hf⟩
    refine ⟨⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
      Ultrametric.trans ((e (τ x)).trans ?_) ((f x).trans ?_)⟩, ?_⟩
    · rw [Ultrametric.norm_eq_of_le (f x) hb.2]
      gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
    · intro x hx
      rw [RingAut.mul_apply, hf x hx, he x hx]
  inv_mem' {σ} := by
    rintro ⟨⟨c, hc, e⟩, he⟩
    refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => σ.symm_apply_eq.mpr (he x hx).symm⟩
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [RingAut.inv_apply, σ.symm_apply_apply, norm_sub_rev, Ultrametric.norm_eq_of_le (e y) hc.2]
    exact e y

variable {Y : Set Z} {σ : M ≃+* M}

theorem mem_automorphisms :
    σ ∈ automorphisms Y M ↔
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
      ∀ x : M, (x : Z) ∈ Y → σ x = x :=
  Iff.rfl

theorem automorphisms.close (h : σ ∈ automorphisms Y M) :
    IsClose (M.subtype.comp σ.toRingHom) := h.1

theorem automorphisms.norm (h : σ ∈ automorphisms Y M) (x : M) : ‖σ x‖ = ‖x‖ :=
  (automorphisms.close h).norm x

theorem automorphisms.isometry (h : σ ∈ automorphisms Y M) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ (automorphisms.norm h)

/-- The marked automorphism group is stable under conjugation by isometries fixing markings. -/
theorem automorphisms.conj (h : σ ∈ automorphisms Y M) (g : M ≃+* M)
    (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hfix : ∀ x : M, (x : Z) ∈ Y → g x = x) :
    g * σ * g⁻¹ ∈ automorphisms Y M := by
  obtain ⟨⟨c, hc, e⟩, he⟩ := h
  refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective x
    simpa [← map_sub, hg] using e y
  · simp [g.symm_apply_eq.mpr (hfix x hx).symm, he x hx, hfix x hx]

variable {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι]

/-- Extend a close map as a close automorphism, given a common orthogonal p-basis. -/
theorem IsClose.extend [CompleteSpace M] (h : D ≤ M)
    {τ : D →+* Z} (hτ : IsClose τ) (hM : ∀ x, τ x ∈ M)
    {x : ι → D} (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
    (hx' : IsPBasis p (Subfield.inclusion h ∘ x))
    (hb' : PMonomialBound p (Subfield.inclusion h ∘ x) 1) :
    ∃ σ : M ≃+* M, IsClose (M.subtype.comp σ.toRingHom) ∧
      ∀ z, (σ (Subfield.inclusion h z) : Z) = τ z := by
  obtain ⟨c, hc, e⟩ := id hτ
  obtain ⟨σ, -, hσ, y⟩ := hx'.exists_isometricEquiv_of_close hb' hc.1.le (by simpa using hc.2)
    (Y := fun i => ⟨τ (x i), hM _⟩) (fun i => e (x i))
  rw [one_mul] at hσ
  have q : IsClose (M.subtype.comp σ.toRingHom) := ⟨c, hc, hσ⟩
  exact ⟨σ, q, DFunLike.congr_fun ((q.restrict h).ext hτ hx hb
    (fun i => congrArg Subtype.val (y i)))⟩

end Closeness

/-! ## Restriction from an unramified extension -/

section Restriction

variable {Z : Type*} [NormedField Z] {D M : Subfield Z}

/-- The inclusion is the only close embedding into an unramified level fixing `Y`. -/
def IsRigid (Y : Set Z) (D : Subfield Z) : Prop :=
  ∀ σ : D →+* Z, MarkedEmbedding Y σ → σ = D.subtype

/-- Stability under conjugation by Galois. -/
def IsGaloisStable (D : Subfield Z) [Fact (D ≤ M)] (H : Subgroup (M ≃+* M)) : Prop :=
  ∀ γ : Gal(M/D), ∀ σ ∈ H, γ.toRingEquiv * σ * γ.toRingEquiv⁻¹ ∈ H

/-- Restriction of an automorphism at a level. -/
def restrictAutomorphism (D : Subfield Z) [Fact (D ≤ M)] (f : M ≃+* M) : D →+* Z :=
  (M.subtype.comp f.toRingHom).comp (algebraMap D M)

variable [Fact (D ≤ M)]

theorem restrictAutomorphism_apply (f : M ≃+* M) (x : D) :
    restrictAutomorphism D f x = (f (algebraMap D M x) : Z) := rfl

variable [IsUltrametricDist Z] {Y : Set Z} {f : M ≃+* M}

theorem automorphisms.restrict (h : f ∈ automorphisms Y M)
    (hL : IsLevel D M) :
    MarkedEmbedding Y (restrictAutomorphism D f) where
  close := (automorphisms.close h).restrict Fact.out
  fixed _ hx := congrArg Subtype.val (h.2 _ hx)
  level := ⟨M, inferInstance, hL, fun _ => (f _).prop⟩

theorem automorphisms.eq_one (h : f ∈ automorphisms Y M) (hL : IsLevel D M)
    (he : restrictAutomorphism D f = D.subtype) : f = 1 := by
  let g : Gal(M/D) := { f with commutes' := fun x => Subtype.ext (DFunLike.congr_fun he x) }
  suffices g = 1 from congrArg AlgEquiv.toRingEquiv this
  by_contra hn
  obtain ⟨x, hx, e⟩ := hL.faithful_on_residue g hn
  obtain ⟨c, hc, hf⟩ := h.1
  exact (hf x).not_gt ((mul_le_of_le_one_right hc.1.le hx).trans_lt (hc.2.trans_eq e.symm))

end Restriction

/-!
## Finite groups stable under Galois conjugation

Local finiteness follows by approximating the subgroup generated by any finite
family to successively smaller relative errors. The marked p-basis makes the
subgroup discrete, so distinct automorphisms must have distinct approximants.
-/

section

variable {p : ℕ} [Fact p.Prime] {Z : Type*} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p] {M : Subfield Z}

variable {Y : Set Z} {S : Set (M ≃+* M)}

include p in
private theorem exists_finite_approximants (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ∃ T : Set (M → M), T.Finite ∧
        ∀ w ∈ Subgroup.closure S, ∃ f ∈ T, ∀ x, ‖w x - f x‖ ≤ c^n * ‖x‖ := by
  let A := S ∪ (fun g => g⁻¹) '' S
  have hA : A.Finite := hS.union (hS.image _)
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  have := hA.to_subtype
  obtain ⟨c, hc, e⟩ := IsClose.exists_uniform_bound fun g : A => automorphisms.close <|
    le (show g.val ∈ Subgroup.closure S from g.prop.elim (fun hs => Subgroup.subset_closure hs)
      (by rintro ⟨_, hg, eq⟩; rw [← eq]; exact inv_mem (Subgroup.subset_closure hg)))
  refine ⟨c, hc, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, fun w hw => ⟨0, rfl, fun x => ?_⟩⟩
    simp [automorphisms.norm (le hw)]
  | succ n ih =>
    obtain ⟨T, hT, ih⟩ := ih
    let δ (g : M ≃+* M) (f : M → M) := fun x => g (f x) - f x
    let : Algebra (ZMod p) M := (ZMod.castHom dvd_rfl M).toAlgebra
    let T' := Submodule.span (ZMod p) (insert id (Set.image2 δ A T))
    refine ⟨T', ((hA.image2 δ hT).insert id).submoduleSpan _, fun w hw => ?_⟩
    let P (w : M ≃+* M) := ∃ f ∈ T', ∀ x, ‖w x - f x‖ ≤ c^(n+1) * ‖x‖
    have step (g) (hg : g ∈ A) (v) (hv : v ∈ Subgroup.closure S) :
        P v → P (g * v) := by
      rintro ⟨f, hf, ef⟩
      obtain ⟨u, hu, eu⟩ := ih v hv
      refine ⟨δ g u + f, T'.add_mem (Submodule.subset_span
        (.inr ⟨_, hg, _, hu, rfl⟩)) hf, fun x => ?_⟩
      rw [show (g * v) x - (δ g u + f) x = (g (v x - u x) - (v x - u x)) + (v x - f x) by
        simp [δ]; abel]
      refine Ultrametric.add ((e ⟨g, hg⟩ (v x - u x)).trans ?_) (ef x)
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (eu x) hc.1.le
    refine Subgroup.closure_induction_left (p := fun w _ => P w) ?_
      (fun g hg => step g (.inl hg)) (fun _ hg => step _ (.inr ⟨_, hg, rfl⟩)) hw
    exact ⟨id, Submodule.subset_span (.inl rfl), fun x => by have := hc.1; simp; positivity⟩

/-- Local finiteness if a finite p-basis of finite distortion is marked. -/
theorem automorphisms.finite_closure {ι : Type*} [Finite ι] {x : ι → M} {a : ℝ}
    (hx : IsPBasis p x) (hb : PMonomialBound p x a) (hY : ∀ i, (x i : Z) ∈ Y)
    (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    Finite (Subgroup.closure S) := by
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  obtain ⟨c, hc, ap⟩ := exists_finite_approximants (p := p) hS h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).const_mul a
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by simp : a * 0 < 1)).exists
  obtain ⟨T, hT, ap⟩ := ap n
  have := hT.to_subtype
  choose f hf ef using fun w : Subgroup.closure S => ap w.1 w.2
  refine Finite.of_injective (fun w => (⟨f w, hf w⟩ : T)) (fun u v huv => Subtype.ext ?_)
  have hu := le u.prop
  have hv := le v.prop
  apply RingEquiv.toRingHom_injective
  refine hx.perturb_unique hb hn (fun y => (automorphisms.norm hu y).le) (fun y => ?_)
    (fun i => (hu.2 _ (hY i)).trans (hv.2 _ (hY i)).symm)
  refine Ultrametric.trans (ef v y) ?_
  rw [norm_sub_rev, ← show f u = f v from congrArg Subtype.val huv]
  exact ef u y

end

variable {Z : Type*} [NormedField Z] {n : ℕ}

theorem norm_map_ratio {W : Type*} [NormedField W]
    (f : W →+* Z) (hf : Isometry f) (a b : Unitriangular n W) :
    ‖Unitriangular.map f a / Unitriangular.map f b‖ = ‖a / b‖ := by
  rw [← map_div]
  exact Unitriangular.norm_map (ContractiveHom.ofIsometry f hf) hf _

variable {D M : Subfield Z}

theorem norm_restrict_ratio [Fact (D ≤ M)] (σ : M ≃+* M) (g : Unitriangular n D) :
    let g' := Unitriangular.map (algebraMap D M) g
    ‖Unitriangular.map (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ =
      ‖Unitriangular.map σ.toRingHom g' / g'‖ := by
  intro g'
  exact norm_map_ratio M.subtype (fun _ _ => rfl) (Unitriangular.map σ.toRingHom g') g'

variable [IsUltrametricDist Z]

/-- Isometries compatible with a frame form a subgroup. -/
private def frameAutomorphisms (g : Unitriangular n M) : Subgroup (M ≃+* M) where
  carrier := {σ | Isometry σ ∧ ‖Unitriangular.map σ.toRingHom g / g‖ ≤ 1}
  one_mem' := ⟨isometry_id, show ‖g / g‖ ≤ 1 by rw [div_self', norm_one]⟩
  mul_mem' {σ τ} := by
    rintro ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.comp ht, Unitriangular.norm_div_le_trans
      ((norm_map_ratio σ.toRingHom hs (Unitriangular.map τ.toRingHom g) g).trans_le ht') hs'⟩
  inv_mem' {σ} := by
    rintro ⟨hs, hs'⟩
    refine ⟨fun x y => ?_, ?_⟩
    · rw [← hs.edist_eq]
      simp
    · rw [← norm_map_ratio σ.toRingHom hs, Unitriangular.norm_div_symm]
      rw [← Unitriangular.map_comp, show σ.toRingHom.comp (σ⁻¹).toRingHom = RingHom.id _ from
        RingHom.ext σ.apply_symm_apply]
      exact hs'

variable [Fact (D ≤ M)] {Y : Set Z}

/-- Generate a finite compatible Galois-stable group from finitely many marked embeddings. -/
theorem automorphisms.exists_finite_galoisStable [FiniteDimensional D M] [CompleteSpace M]
    (hY : Y ⊆ D) (iso : ∀ γ : Gal(M/D), Isometry γ)
    {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι] {x : ι → M}
    (hx : IsPBasis p x) (hxY : ∀ i, (x i : Z) ∈ Y)
    {S : Set (M ≃+* M)} (hS : S.Finite) (hd : ∀ σ ∈ S, σ ∈ automorphisms Y M)
    (g : Unitriangular n D)
    (hc : ∀ σ ∈ S, ‖Unitriangular.map
      (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1) :
    ∃ H : Subgroup (M ≃+* M), S ⊆ H ∧ Finite H ∧ IsGaloisStable D H ∧ H ≤ automorphisms Y M ∧
      ∀ σ ∈ H, ‖Unitriangular.map
        (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1 := by
  let i : Gal(M/D) →* (M ≃+* M) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  let act := MulAut.conj.comp i
  let T := ⋃ γ, (act γ) '' S
  have hm (γ) (σ) (h : σ ∈ S) : act γ σ ∈ T := Set.mem_iUnion.mpr ⟨γ, _, h, rfl⟩
  let K := frameAutomorphisms (Unitriangular.map (algebraMap D M) g)
  have hK (γ : Gal(M/D)) : γ.toRingEquiv ∈ K := by
    refine ⟨iso γ, ?_⟩
    rw [← Unitriangular.map_comp, show γ.toRingEquiv.toRingHom.comp (algebraMap D M) =
      algebraMap D M from
      RingHom.ext γ.commutes, div_self', norm_one]
  have incl : Subgroup.closure T ≤ automorphisms Y M ⊓ K := by
    refine (Subgroup.closure_le _).mpr (fun τ ht => ?_)
    obtain ⟨γ, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    have hk : σ ∈ K := ⟨automorphisms.isometry (hd _ hs),
        (norm_restrict_ratio σ g).symm.trans_le (hc _ hs)⟩
    refine ⟨automorphisms.conj (hd _ hs) γ.toRingEquiv
      ((iso γ).norm_map_of_map_zero (map_zero γ)) (fun x hx => γ.commutes ⟨x, hY hx⟩),
      K.mul_mem (K.mul_mem (hK γ) hk) (K.inv_mem (hK γ))⟩
  obtain ⟨_, hb⟩ := hx.independent.exists_pMonomialBound
  refine ⟨Subgroup.closure T, ?_, automorphisms.finite_closure hx hb hxY
    (Set.finite_iUnion fun _ => hS.image _) (fun _ h => (incl (Subgroup.subset_closure h)).1),
    ?_, incl.trans inf_le_left, fun σ h => (norm_restrict_ratio σ g).trans_le (incl h).2.2⟩
  · intro σ h
    apply Subgroup.subset_closure
    simpa using hm 1 σ h
  · intro γ
    change Subgroup.closure T ≤ (Subgroup.closure T).comap (act γ).toMonoidHom
    refine (Subgroup.closure_le _).mpr (fun τ ht => Subgroup.subset_closure ?_)
    obtain ⟨u, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    change act γ (act u σ) ∈ T
    simpa [map_mul] using hm (γ * u) σ hs

end MarkedEmbedding

end OAI.AlgebraicGeometry.Resolution.Arcs
