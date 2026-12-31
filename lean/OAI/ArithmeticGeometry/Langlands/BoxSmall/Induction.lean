module

public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs
import OAI.ArithmeticGeometry.Langlands.BoxSmallModules
import OAI.ArithmeticGeometry.Langlands.AinfMixedCompleteness
import OAI.NumberTheory.Langlands.NormCp
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Small module filtration and uniqueness of length

In particular P8 u-annuli Length, P1
measurements:W:col.
-/

universe u

namespace OAI.ArithmeticGeometry.Langlands.BoxSmall

open NumberTheory.Langlands

open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type u} [AddCommGroup M] [Module (AinfC p) M]

private theorem rect_ker (I : Ideal A) (hp : (p : A) ∈ I) (hf : I.FG)
    {s : ℚ} (s0 : 0 ≤ s) (hb : boxBracket p s ∈ I) :
    ∃ r, 0 ≤ r ∧ I = boxRect p 1 r := by
  obtain ⟨a, rfl⟩ := boxPrincipal I hp hf
  rw [mem_boxPair_p, boxVal_le, norm_boxBracket_coeff p s0] at hb
  have hn : (a.coeff 0).val ≠ 0 :=
    norm_pos_iff.mp ((pRad_pos ..).trans_le hb)
  obtain ⟨r, hr⟩ := Tilt.exists_depth_rat hn
  change ‖a.coeff 0‖ = pRad p r at hr
  have r0 : 0 ≤ r := by
    have : (0 : ℝ) ≤ r := pRad_le_pRad.mp (by
      rw [← hr, pRad_zero]; exact unitBall.norm_le_one _)
    exact_mod_cast this
  refine ⟨r, r0, ?_⟩
  rw [boxRect_one]
  ext x
  rw [mem_boxPair_p, boxVal_le, hr, mem_boxPair_p, boxVal_le, norm_boxBracket_coeff p r0]

private theorem cyclic (h : BoxSmall p M) (zero : ∀ x : M, (p : A) • x = 0)
    (f : A →ₗ[A] M) (sur : Surjective f) :
    ∃ r, 0 ≤ r ∧ Nonempty (M ≃ₗ[A] A ⧸ boxRect p 1 r) := by
  have := h.fp
  obtain ⟨_, _, _, s0, b⟩ := h.bound_pos
  have ker {x : A} (hx : ∀ m : M, x • m = 0) : x ∈ f.ker := by
    rw [LinearMap.mem_ker]
    simpa only [← map_smul, smul_eq_mul, mul_one] using hx (f 1)
  obtain ⟨r, r0, e⟩ := rect_ker _ (ker zero)
    (Module.FinitePresentation.fg_ker f sur) s0.le (ker b.bracket)
  refine ⟨r, r0, ?_⟩
  rw [← e]
  exact ⟨(f.quotKerEquivOfSurjective sur).symm⟩

/-- Induction along a finite filtration with quotients
`A/(p,Θᵣ)` (`r` nonnegative rational).

In particular there is no further choice in the length on box-small modules:
to check two isomorphism-invariant, additive functions there agree, one can
use equality of the two functions as `P`, with the `step` by additivity;
it suffices they agree on the indicated rectangles. -/
public theorem filtration
    (P : ∀ (M : Type u) [AddCommGroup M] [Module (AinfC p) M], BoxSmall p M → Prop)
    (atom : ∀ {M : Type u} [AddCommGroup M] [Module A M] (h : BoxSmall p M),
      ∀ r : ℚ, 0 ≤ r → (M ≃ₗ[A] A ⧸ boxRect p 1 r) → P M h)
    (step : ∀ {M : Type u} [AddCommGroup M] [Module A M]
      (h : BoxSmall p M) (X : Submodule A M)
      (hx : BoxSmall p X) (hq : BoxSmall p (M ⧸ X)),
      P X hx → P (M ⧸ X) hq → P M h)
    (h : BoxSmall p M) : P M h := by
  classical
  have cyc {M : Type u} [AddCommGroup M] [Module A M]
      (h : BoxSmall p M) (zero : ∀ x : M, (p : A) • x = 0)
      (f : A →ₗ[A] M) (sur : Surjective f) : P M h := by
    obtain ⟨r, hr, ⟨e⟩⟩ := cyclic h zero f sur
    exact atom h r hr e
  -- Induction on finitely many generators in the mod-p case.
  have gen {ι : Type u} (s : Finset ι)
      {M : Type u} [AddCommGroup M] [Module A M]
      (h : BoxSmall p M) (zero : ∀ x : M, (p : A) • x = 0)
      (g : ι → M) (top : span A (g '' s) = ⊤) : P M h := by
    induction s using Finset.induction_on generalizing M with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, span_empty] at top
      exact cyc h zero 0 fun x =>
        ⟨0, (top.ge (mem_top (x := x)) : x = 0).symm⟩
    | @insert i s _ ih =>
      let X := A ∙ g i
      have m : g i ∈ X := mem_span_singleton_self _
      have fg : X.FG := fg_span_singleton _
      refine step h X (h.submodule fg) (h.quotient fg) ?_ ?_
      · refine cyc _ (fun x => Subtype.ext (zero x.val))
          (LinearMap.toSpanSingleton A X ⟨g i, m⟩) fun x => ?_
        obtain ⟨a, rfl'⟩ := mem_span_singleton.mp x.property
        exact ⟨a, Subtype.ext rfl'⟩
      · refine ih _ ?_ (X.mkQ ∘ g) ?_
        · intro v
          obtain ⟨x, rfl⟩ := X.mkQ_surjective v
          rw [← map_smul, zero, map_zero]
        · have e := congrArg (map X.mkQ) top
          have z : X.mkQ (g i) = 0 := Submodule.Quotient.mk_eq_zero X |>.mpr m
          rw [Submodule.map_top, range_mkQ, map_span, ← Set.image_comp,
            Finset.coe_insert, Set.image_insert_eq,
            Function.comp_apply, z, span_insert_zero] at e
          exact e
  have modP {M : Type u} [AddCommGroup M] [Module A M]
      (h : BoxSmall p M) (zero : ∀ x : M, (p : A) • x = 0) : P M h := by
    obtain ⟨s, hs⟩ := h.finite.fg_top
    exact gen s h zero id (by rwa [Set.image_id])
  -- Induction on exponent by splitting off pM.
  obtain ⟨n, zero⟩ : ∃ n : ℕ, ∀ x : M, (p : A)^n • x = 0 :=
    let ⟨n, _, b⟩ := h.bound; ⟨n, b.pow⟩
  induction n generalizing M with
  | zero =>
    simp only [pow_zero, one_smul] at zero
    exact modP h fun _ => zero _
  | succ n ih =>
    let f : M →ₗ[A] M := (p : A) • LinearMap.id
    have := h.finite
    have hr := h.range f
    refine step h f.range hr (h.quotient hr.fg) (ih _ ?_) (modP _ ?_)
    · rintro ⟨_, x, rfl⟩
      refine Subtype.ext ?_
      change _ • ((p : A) • x) = 0
      rw [← mul_smul, ← pow_succ, zero]
    · intro v
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective v
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- Smallness in the rectangle-module convention. The module structure
over the rectangle quotient must induce the given Ainf action. -/
public theorem rectangle_iff :
    BoxSmall p M ↔
      ∃ (n : ℕ) (_ : 0 < n) (r : ℚ) (_ : 0 < r)
        (_ : Module (A ⧸ boxRect p n r) M),
        IsScalarTower A (A ⧸ boxRect p n r) M ∧ Module.FinitePresentation (A ⧸ boxRect p n r) M := by
  constructor
  · intro h
    obtain ⟨n, r, hn, hr, b⟩ := h.bound_pos
    let R := A ⧸ boxRect p n r
    have t : Module.IsTorsionBySet A M (boxRect p n r) := fun x a => b.smul a.2 x
    let : Module R M := t.module
    have tw : IsScalarTower A R M := t.isScalarTower
    refine ⟨n, hn, r, hr, inferInstanceAs (Module R M), tw, ?_⟩
    have := h.fp
    have := Module.Finite.of_restrictScalars_finite A R M
    obtain ⟨k, f, s⟩ := Module.Finite.exists_fin' R M
    apply Module.finitePresentation_of_surjective f s
    have g : (f.ker.restrictScalars A).FG :=
      Module.FinitePresentation.fg_ker (f.restrictScalars A) s
    have : Module.Finite A f.ker := Module.Finite.of_fg g
    exact Module.Finite.iff_fg.mp (Module.Finite.of_restrictScalars_finite A R _)
  · rintro ⟨n, _, r, _, _, tw, fp⟩
    have := (boxSmall_rect p n r).fp
    have zero {a : A} (ha : a ∈ boxRect p n r) (x : M) : a • x = 0 := by
      have z : algebraMap A (A ⧸ boxRect p n r) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ha
      simpa only [z, zero_smul] using (IsScalarTower.algebraMap_smul (A ⧸ boxRect p n r) a x).symm
    exact ⟨Module.FinitePresentation.trans A M (A ⧸ boxRect p n r),
      n, r, zero (boxPair_left _ _), zero (boxPair_right _ _)⟩

local notation "O" => unitBall (Tilt p (Cp p))

/-- Identifying the normalization module: it is the quotient
of the tilt valuation ring by the value-`≥r` ideal.
Ainf action through mod p, i.e. constant coefficient. -/
public theorem tilt_atom {r : ℚ} (hr : 0 ≤ r) :
    ∃ f : O →+* A ⧸ boxRect p 1 r,
      Surjective f ∧
      (∀ a, f a = 0 ↔ ‖a‖ ≤ pRad p r) ∧
      ∀ x, f (WittVector.constantCoeff x) = Ideal.Quotient.mk (boxRect p 1 r) x := by
  let g := Ideal.Quotient.mk (boxRect p 1 r)
  let c : A →+* O := WittVector.constantCoeff
  have s : Surjective c := WittVector.constantCoeff_surjective p
  have h (x) : g x = 0 ↔ ‖c x‖ ≤ pRad p r :=
    Ideal.Quotient.eq_zero_iff_mem.trans (mem_boxRect_one_iff p hr x)
  have k : RingHom.ker c ≤ RingHom.ker g := by
    intro x hx
    apply (h x).mpr
    rw [show c x = 0 from hx, norm_zero]
    exact (pRad_pos ..).le
  let f := c.liftOfSurjective s ⟨g, k⟩
  have e (x) : f (c x) = g x := c.liftOfSurjective_comp_apply s ⟨g, k⟩ x
  refine ⟨f, ?_, ?_, e⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨c x, e x⟩
  · intro a
    obtain ⟨x, rfl⟩ := s a
    rw [e, h]

end OAI.ArithmeticGeometry.Langlands.BoxSmall
