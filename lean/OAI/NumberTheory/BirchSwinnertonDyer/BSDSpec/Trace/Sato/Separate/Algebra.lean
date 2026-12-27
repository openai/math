module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Recovering the group and irreducible projectors from tensor commutants

* `density`: density from homogeneous polynomials + bicommutant.
* `projector`: choosing an irreducible projector over a number field
  using rationality of the commutant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace Separate

open Matrix

/-! ## Density via homogeneous polynomials -/

section Density

variable {n S : Type}

@[irreducible]
def pos (x : S → Matrix n n ℂ) : Subalgebra ℂ (S → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun ij : n × n => fun s => x s ij.1 ij.2))

lemma pos_entry (x : S → Matrix n n ℂ) (i j : n) : (fun s => x s i j) ∈ pos x := by
  unfold pos
  exact Algebra.subset_adjoin ⟨(i, j), rfl⟩

lemma span_mpow {x : S → Matrix n n ℂ} {f : S → ℂ} (hf : f ∈ pos x) :
    f ∈ Submodule.span ℂ {w | ∃ d i j, w = fun s => mpow d (x s) i j} := by
  unfold pos at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hf
    exact Submodule.subset_span
      ⟨1, fun _ => i, fun _ => j, by simp [mpow_apply]⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨0, Fin.elim0, Fin.elim0, funext fun s => by simp [mpow_apply]⟩)
  | add _ _ _ _ ih ih' => exact Submodule.add_mem _ ih ih'
  | mul f g h₁ h₂ ih ih' =>
    clear h₁ h₂
    induction ih, ih' using Submodule.span_induction₂ with
    | mem_mem _ _ h h' =>
      obtain ⟨d, i, j, rfl⟩ := h
      obtain ⟨d', i', j', rfl⟩ := h'
      refine Submodule.subset_span ⟨d+d', Fin.append i i', Fin.append j j', ?_⟩
      simp [mpow_apply, Fin.prod_univ_add, ← Pi.mul_def]
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
    | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
    | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

variable [Fintype n] [DecidableEq n]

private lemma clear_denom {f : GL n ℂ → ℂ} (hf : f ∈ regGL n) :
    ∃ k : ℕ, f * (fun g => g.val.det) ^ k ∈ pos (fun g => g.val) := by
  let S := pos (fun g : GL n ℂ => g.val)
  let X : Matrix n n S := .of fun i j => ⟨_, pos_entry _ i j⟩
  let e (g : GL n ℂ) : S →+* ℂ := (Pi.evalRingHom _ g).comp S.val.toRingHom
  have hX (g : GL n ℂ) : (e g).mapMatrix X = g.val := rfl
  have hd : (fun g => g.val.det) ∈ S := by
    convert X.det.property using 1
    exact (funext fun g => (show e g _ = g.val.det by rw [RingHom.map_det, hX])).symm
  unfold regGL regAlong at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact pos_entry _ i j⟩
    · refine ⟨1, ?_⟩
      rw [pow_one]
      convert (X.adjugate i j).property using 1
      funext g
      change g⁻¹.val i j * g.val.det = (e g).mapMatrix X.adjugate i j
      rw [RingHom.map_adjugate, hX, mul_comm]
      change (g.val.det • g⁻¹.val) i j = _
      apply congrArg (fun m : Matrix n n ℂ => m i j)
      simpa [← mul_assoc] using congrArg (g⁻¹.val * ·) (mul_adjugate g.val).symm
  | algebraMap _ => exact ⟨0, by rw [pow_zero, mul_one]; exact S.algebraMap_mem _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨k, hk⟩ := h
    obtain ⟨l, hl⟩ := h'
    refine ⟨k+l, ?_⟩
    rw [pow_add, add_mul, ← mul_assoc, ← mul_assoc]
    apply S.add_mem (S.mul_mem hk (S.pow_mem hd _))
    rw [mul_right_comm]
    exact S.mul_mem hl (S.pow_mem hd _)
  | mul _ _ _ _ h h' =>
    obtain ⟨k, hk⟩ := h
    obtain ⟨l, hl⟩ := h'
    exact ⟨k+l, by rw [pow_add, mul_mul_mul_comm]; exact S.mul_mem hk hl⟩

open Polynomial in
private lemma coeff {f : GL n ℂ → ℂ} (hf : f ∈ pos (fun g => g.val)) :
    ∃ p : GL n ℂ → ℂ[X],
      (∀ g h z, h.val = z • g.val → (p g).eval z = f h) ∧
      ∀ d, ∃ l : Matrix (Fin d → n) (Fin d → n) ℂ →ₗ[ℂ] ℂ,
        ∀ g, (p g).coeff d = l (mpow d g.val) := by
  have hf' := span_mpow hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨d, i, j, rfl⟩ := h
    refine ⟨fun g => monomial d (mpow d g.val i j), ?_, ?_⟩
    · intros; rw [eval_monomial, mul_comm]; simp [*, mpow_smul]
    · intro e
      by_cases h : d = e
      · subst e; exact ⟨entryLinearMap _ _ i j, fun _ => coeff_monomial.trans (_root_.ite_eq_left rfl)⟩
      · exact ⟨0, fun _ => coeff_monomial.trans (_root_.ite_eq_right h)⟩
  | zero => exact ⟨fun _ => 0, by simp, fun _ => ⟨0, by simp⟩⟩
  | add _ _ _ _ h h' =>
    obtain ⟨p, hp, kp⟩ := h
    obtain ⟨q, hq, kq⟩ := h'
    refine ⟨fun g => p g + q g, fun g h z e => ?_, ?_⟩
    · rw [eval_add, hp _ _ _ e, hq _ _ _ e]; rfl
    · intro d
      obtain ⟨l, hl⟩ := kp d
      obtain ⟨l', hl'⟩ := kq d
      exact ⟨l+l', fun _ => by rw [coeff_add, hl, hl']; rfl⟩
  | smul c _ _ h =>
    obtain ⟨p, hp, kp⟩ := h
    refine ⟨fun g => c • p g, fun g h z e => ?_, ?_⟩
    · rw [eval_smul, hp _ _ _ e]; rfl
    · intro d
      obtain ⟨l, hl⟩ := kp d
      exact ⟨c • l, fun _ => by rw [coeff_smul, hl]; rfl⟩

open Polynomial in
private lemma zclosure_of_span (s : Set (GL n ℂ))
    (hsmul : ∀ g ∈ s, ∀ z : ℂ, z ≠ 0 → ∃ h ∈ zclosure s, h.val = z • g.val)
    (g : GL n ℂ) (hg : ∀ d, mpow d g.val ∈
      Submodule.span ℂ ((fun h => mpow d h.val) '' s)) :
    g ∈ zclosure s := by
  intro f hf hzero
  obtain ⟨k, hk⟩ := clear_denom hf
  obtain ⟨p, hp, cp⟩ := coeff hk
  have h (x) (hx : x ∈ s) : p x = 0 := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => ?_
    obtain ⟨h, hh, e⟩ := hsmul x hx z hz
    simp only [_root_.Set.mem_ofPred_eq, hp _ _ _ e, Pi.mul_apply, hh f hf hzero, zero_mul, eval_zero]
  have z : p g = 0 := by
    ext d
    obtain ⟨l, hl⟩ := cp d
    rw [hl, coeff_zero]
    exact (show _ ≤ LinearMap.ker l from Submodule.span_le.mpr (by
      rintro _ ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [← hl, h x hx, coeff_zero]))) (hg d)
  have := hp g g 1 (one_smul _ _).symm
  rw [z, eval_zero, Pi.mul_apply, Pi.pow_apply] at this
  exact (mul_eq_zero.mp this.symm).resolve_right
    (pow_ne_zero _ (GeneralLinearGroup.det g).ne_zero)

variable {G : Type} [Group G]

open Module MonoidAlgebra

private lemma bicommutant (V : Rho G) (hs : V.Semisimple) (f : End ℂ V)
    (hf : ∀ t : End ℂ V, (∀ g, V.ρ g * t = t * V.ρ g) → f * t = t * f) :
    f ∈ Submodule.span ℂ (Set.range V.ρ) := by
  have := V.ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp hs
  let F : End (End ℂ[G] V.ρ.asModule) V.ρ.asModule := {
    toFun := f
    map_add' := map_add f
    map_smul' := fun t x => by
      let w := (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm t
      exact DFunLike.congr_fun (hf w.toLinearMap
        (fun g => (w.isIntertwining' g).symm)) x
  }
  have := Module.Finite.of_restrictScalars_finite ℂ (End ℂ[G] V.ρ.asModule) V.ρ.asModule
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective F
  rw [show f = V.ρ.asAlgebraHom a from LinearMap.ext fun x => DFunLike.congr_fun ha.symm x]
  clear ha
  induction a using MonoidAlgebra.induction_on with
  | of g => exact Submodule.subset_span ⟨g, (V.ρ.asAlgebraHom_of _).symm⟩
  | add _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- Density from homogeneity (assuming the closure contains scalings)
and tensor commutants (assuming semisimplicity). -/
lemma density (V : G →* GL n ℂ)
    (hsmul : ∀ g (z : ℂ), z ≠ 0 →
      ∃ h ∈ zclosure (Set.range V), h.val = z • (V g).val)
    (hs : ∀ d, (Rho.ofGL (tpow d V)).Semisimple)
    (g : GL n ℂ)
    (hg : ∀ d (t : Matrix (Fin d → n) (Fin d → n) ℂ),
      (∀ x, (tpow d V x).val * t = t * (tpow d V x).val) →
      mpow d g.val * t = t * mpow d g.val) :
    g ∈ zclosure (Set.range V) := by
  apply zclosure_of_span _ (by rintro _ ⟨x, rfl⟩; exact hsmul x)
  intro d
  let e := toLinAlgEquiv' (n := Fin d → n) (R := ℂ)
  have hh := bicommutant _ (hs d) (e (mpow d g.val)) (by
    intro t ht
    obtain ⟨t, rfl⟩ := e.surjective t
    rw [← map_mul, ← map_mul, hg d t (fun x =>
      e.injective (by rw [map_mul, map_mul]; exact ht x))])
  rw [← e.toLinearEquiv.symm_apply_apply (mpow _ _), ← Submodule.mem_map_equiv,
    Submodule.map_span, Set.image_image, ← Set.range_comp]
  exact hh

end Density

/-!
## Choosing a projector over a number field

We specialize over the algebraic numbers. The specialized projector stays
idempotent **and** does not annihilate the original summand.
-/

private lemma point (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A]
    [Algebra K A] [Algebra.FiniteType K A] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)⟩

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma persists {R : Type} [CommRing R] (i j : R →+* ℂ)
    (hi : Function.Injective i) (T T' : Matrix n n R)
    (e e' : Matrix n n ℂ) (he : i.mapMatrix T = e)
    (he' : j.mapMatrix T = e')
    (hi' : i.mapMatrix T' = e') (hj' : j.mapMatrix T' = e')
    (he2 : e * e = e) {d : ℕ} (hd : 0 < d) (htr : e.trace = d) :
    e' * e' = e' ∧ e'.trace = d ∧ e' * e ≠ 0 := by
  have tr (f : R →+* ℂ) : (f.mapMatrix T).trace = f T.trace := by
    simp [trace, RingHom.mapMatrix_apply]
  have inj : Function.Injective (i.mapMatrix (m := n)) := map_injective hi
  have h2 : T * T = T := inj (by rw [map_mul, he, he2])
  have ht : T.trace = d := hi (by rw [← tr, he, htr, map_natCast])
  have h2' : e' * e' = e' := by rw [← he', ← map_mul, h2]
  have ht' : e'.trace = d := by rw [← he', tr, ht, map_natCast]
  refine ⟨h2', ht', fun h => ?_⟩
  have z : T' * T = 0 := inj (by rw [map_mul, hi', he, h, map_zero])
  have : e' * e' = 0 := by nth_rw 1 [← hj']; rw [← he', ← map_mul, z, map_zero]
  rw [h2'] at this
  rw [this, trace_zero] at ht'
  exact hd.ne (by exact_mod_cast ht')

private lemma specialize {S : Set (Matrix n n ℂ)}
    (hS : ∀ J ∈ S, ∃ a : Matrix n n ℤ, J = a.map (Int.castRingHom ℂ))
    {e} (he : e ∈ Submodule.span ℂ S) (he2 : e * e = e) {d : ℕ}
    (hd : 0 < d) (htr : e.trace = d) :
    ∃ (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧
      ∃ e' ∈ Submodule.span E S, e' * e' = e' ∧ e'.trace = d ∧ e' * e ≠ 0 := by
  let K := algebraicClosure ℚ ℂ
  obtain ⟨f, s, hs, -, e_eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp he
  choose a ha using fun t : s => hS _ (hs t.2)
  let R := Algebra.adjoin K (Set.range (fun t : s => f t.1))
  have : Algebra.FiniteType K R := .adjoin_of_finite (Set.finite_range _)
  have : IsAlgClosed K :=
    @IsAlgClosure.isAlgClosed ℚ _ _ _ _ _ (algebraicClosure.isAlgClosure ℚ ℂ)
  obtain ⟨p⟩ := point K R
  let c (t : s) : R := ⟨f t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let b (t : s) := (p (c t) : ℂ)
  refine ⟨IntermediateField.adjoin ℚ (Set.range b), ?_, ∑ t : s, b t • t.1, ?_, ?_⟩
  · apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨t, rfl⟩
    exact (mem_algebraicClosure_iff.mp (p (c t)).property).isIntegral
  · refine Submodule.sum_mem _ fun t _ => ?_
    exact Submodule.smul_mem _ (⟨b t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range b))
      (Submodule.subset_span (hs t.2))
  · let T (c : s → R) := ∑ t : s, c t • (a t).map (Int.castRingHom R)
    have map_T (i : R →+* ℂ) (c) :
        i.mapMatrix (T c) = ∑ t : s, i (c t) • t.1 := by
      unfold T
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ha t]
      ext
      simp [RingHom.mapMatrix_apply]
    refine persists R.val.toRingHom (K.val.toRingHom.comp p.toRingHom)
      Subtype.val_injective (T c) (T (fun t => algebraMap K R (p (c t))))
      _ _ ?_ ?_ ?_ ?_ he2 hd htr
    · rw [map_T]
      exact (Finset.sum_attach s (fun x => f x • x)).trans e_eq
    · rw [map_T]; rfl
    · rw [map_T]; rfl
    · rw [map_T]
      simp [b]

open Function Module
open scoped RepNotation

variable {G H : Type} [Group G] [Group H]

structure Cut (W V : Rho G) where
  i : W →ₗ[ℂ] V
  p : V →ₗ[ℂ] W
  left : LeftInverse p i
  act (g) (x) : i (W.ρ g x) = V.ρ g (i x)

namespace Cut

variable {W V : Rho G}

abbrev proj (c : Cut W V) : End ℂ V := c.i ∘ₗ c.p

lemma pmul (c : Cut W V) : c.proj * c.proj = c.proj :=
  LinearMap.ext fun x => congrArg c.i (c.left (c.p x))

lemma trace (c : Cut W V) : LinearMap.trace ℂ _ c.proj = W.dim := by
  rw [LinearMap.trace_comp_comm',
    show c.p ∘ₗ c.i = LinearMap.id from LinearMap.ext c.left, LinearMap.trace_id]
  rfl

/-- Character equals trace after projecting. -/
lemma char (c : Cut W V) (g : G) :
    W.char g = LinearMap.trace ℂ _ (c.proj * V.ρ g) := by
  rw [show _ * _ = c.i ∘ₗ c.p ∘ₗ V.ρ g from rfl, LinearMap.trace_comp_comm']
  have : (c.p ∘ₗ V.ρ g) ∘ₗ c.i = W.ρ g := LinearMap.ext fun x =>
    (congrArg c.p (c.act g x).symm).trans (c.left _)
  rw [this]
  rfl

abbrev map (c : Cut W V) : W.ρ →ᵣ V.ρ := .ofLinearMap c.i c.act

lemma injective (c : Cut W V) : Injective c.map := c.left.injective

abbrev pull (c : Cut W V) (r : H →* G) : Cut (W.pull r) (V.pull r) :=
  ⟨c.i, c.p, c.left, fun g => c.act (r g)⟩

lemma regular {M : Subgroup (GL n ℂ)} {W V : Rho M} (c : Cut W V)
    (h : V.Regular) : W.Regular := by
  intro x e
  convert h (c.i x) (e.comp c.p) using 1
  funext g
  rw [LinearMap.comp_apply, ← c.act, c.left]

lemma extend {V : Rho H} (r : G →* H) (c : Cut W (V.pull r))
    (h : ∀ g, V.ρ g * c.proj = c.proj * V.ρ g) :
    ∃ (T : Rho H) (b : Cut T V), T.pull r = W ∧ b.proj = c.proj := by
  let a (g) := c.p ∘ₗ V.ρ g ∘ₗ c.i
  have ha (g) (x) : c.i (a g x) = V.ρ g (c.i x) := by
    calc c.i (a g x) = V.ρ g (c.i (c.p (c.i x))) :=
          DFunLike.congr_fun (h g).symm _
         _ = _ := by rw [c.left]
  let ρ : Representation ℂ H W := {
    toFun := a
    map_one' := LinearMap.ext fun x => c.left.injective (by rw [ha, map_one]; rfl)
    map_mul' g h := LinearMap.ext fun x => c.left.injective (by
      rw [End.mul_apply, ha, ha, ha, map_mul]; rfl)
  }
  refine ⟨.of ρ, ⟨c.i, c.p, c.left, ha⟩, congrArg Rho.of ?_, rfl⟩
  exact MonoidHom.ext fun g => LinearMap.ext fun x =>
    c.left.injective ((ha _ _).trans (c.act g x).symm)

/-- Specialize the summand: realize another idempotent of the same rank,
provided it meets the irreducible. -/
private lemma shift (c : Cut W V) (h : W.Irred)
    (t : End ℂ V) (hc : ∀ g, V.ρ g * t = t * V.ρ g)
    (h2 : t * t = t) (ht : LinearMap.trace ℂ _ t = W.dim) (hne : t * c.proj ≠ 0) :
    ∃ b : Cut W V, b.proj = t := by
  have : W.ρ.IsIrreducible := h
  let i : W.ρ →ᵣ V.ρ := .ofLinearMap (t ∘ₗ c.i) fun g x =>
    (congrArg t (c.act g x)).trans (DFunLike.congr_fun (hc g).symm _)
  have inj : Injective i :=
    (Representation.IsIrreducible.injective_or_eq_zero i).resolve_right
      fun e => hne (LinearMap.ext fun x => DFunLike.congr_fun e (c.p x))
  obtain ⟨r, hr⟩ := i.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  have hi (x) : t (i x) = i x := DFunLike.congr_fun h2 (c.i x)
  let b : Cut W V := ⟨i.toLinearMap, r ∘ₗ t,
    fun x => (congrArg r (hi x)).trans (DFunLike.congr_fun hr x), i.comm⟩
  have h₁ : t * b.proj = b.proj := LinearMap.ext fun _ => hi _
  have h₂ : b.proj * t = b.proj :=
    LinearMap.ext fun x => congrArg (i ∘ r) (DFunLike.congr_fun h2 x)
  refine ⟨b, (sub_eq_zero.mp (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero ?_ ?_)).symm⟩
  · rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, h2, h₁, h₂, b.pmul, sub_self, sub_zero]
  · rw [map_sub, ht, b.trace, sub_self]

end Cut

lemma projector {W : Rho G} (h : W.Irred) (V : G →* GL n ℂ)
    (hs : (Rho.ofGL V).Semisimple)
    (i : W.ρ →ᵣ (Rho.ofGL V).ρ) (hi : Injective i)
    (S : Set (Matrix n n ℂ))
    (hS : ∀ J ∈ S, ∃ a : Matrix n n ℤ, J = a.map (Int.castRingHom ℂ))
    (hspan : ∀ t, (∀ g, (V g).val * t = t * (V g).val) ↔
      t ∈ Submodule.span ℂ S) :
    ∃ (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧
      ∃ (c : Cut W (Rho.ofGL V)), ∃ t ∈ Submodule.span E S, toLin' t = c.proj := by
  obtain ⟨p, hp⟩ := Representation.IsSemisimpleRepresentation.leftInverse hs i hi
  let c : Cut W (Rho.ofGL V) := ⟨i.toLinearMap, p.toLinearMap, hp, i.comm⟩
  have cm (g) : (Rho.ofGL V).ρ g * c.proj = c.proj * (Rho.ofGL V).ρ g :=
    LinearMap.ext fun x => ((i.comp p).comm g x).symm
  let L := toLinAlgEquiv' (n := n) (R := ℂ)
  obtain ⟨e, he⟩ := L.surjective c.proj
  have := W.ρ.irreducible_iff_isSimpleModule_asModule.mp h
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) W.ρ.asModule
  have hdim : 0 < W.dim := finrank_pos
  have h0 : e ∈ Submodule.span ℂ S := (hspan _).mp fun g =>
    L.injective (by rw [map_mul, map_mul, he]; exact cm _)
  have tr (e) : LinearMap.trace ℂ _ (L e) = e.trace := trace_toLin'_eq e
  obtain ⟨E, hE, t, ht, h2, hd, hte⟩ := specialize hS h0
    (L.injective (by rw [map_mul, he, c.pmul])) hdim (by rw [← tr, he, c.trace])
  have h0' := (hspan t).mpr (Submodule.span_le_restrictScalars E ℂ S ht)
  obtain ⟨b, hb⟩ := c.shift h (L t) (fun g => by
    change L (V g).val * _ = _ * L (V g).val
    rw [← map_mul, ← map_mul, h0'])
    (by rw [← map_mul, h2]) ((tr t).trans hd)
    (by rw [← he, ← map_mul]; exact (map_ne_zero_iff L L.injective).mpr hte)
  exact ⟨E, hE, b, t, ht, hb.symm⟩

end Separate
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
