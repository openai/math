module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SlotTests
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Cling

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Blend
import OAI.NumberTheory.Langlands.Digit.Proof.Coherent
import OAI.NumberTheory.Langlands.NormCp
import Mathlib.RingTheory.WittVector.Complete

import OAI.ArithmeticGeometry.Langlands.BoxSmall.Induction
import OAI.ArithmeticGeometry.Langlands.BoxSmallModules
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Rectangle filtrations over extensions

Supporting the Gauss-extension length dictionary in §H1.7.
Shortcuts using valuation length exactness.

* `Clew`: filtered by valuation atoms. Coherent, cutting out an
  fg submodule preserves, no nonzero massless objects.
* Tensor extension of small modules gives such a filtration:
  proof by induction on their given filtration. In a short exact
  sequence, to glue after tensor, notice the extended map at
  left must remain injective: kernel massless by length additivity
  downstairs and length compatibility proved in Cling.
* `Nib.sheet_spun`: thus for value-group depths, row kernels are
  fg and the modules measured in the gap have such a filtration.
  Applies by `hazeGauge` and `skyGauge`.
* Hence length in the sense of [SP §4.5] exists and agrees with `mass`
  (`Gauge.atom_mass`, `Grav.mass_short`; also `Clew.rectangle`).
-/

open OAI.ArithmeticGeometry.Langlands

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Algebra.Langlands Combinatorics.Langlands

open Submodule Function TensorProduct
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {S : Type} [CommRing S] [Algebra (AinfC p) S]

local notation:max "Θ " r:arg => algebraMap A S (boxBracket p r)
local notation:max "I " r:arg => boxPair (p : S) (Θ r)

section
variable (p S)

/-- Finite filtration with factors given by the atom case.
Formulated via extension closure. -/
public inductive Clew : ∀ (M : Type) [AddCommGroup M] [Module S M], Prop
  | atom {M : Type} [AddCommGroup M] [Module S M]
      (r : ℚ) (hr : 0 ≤ r) (e : M ≃ₗ[S] S ⧸ I r) : Clew M
  | step {L M N : Type}
      [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
      [AddCommGroup N] [Module S N]
      (f : L →ₗ[S] M) (g : M →ₗ[S] N)
      (hf : Injective f) (ex : Exact f g) (hg : Surjective g)
      (l : Clew L) (r : Clew N) : Clew M

end

variable {L M N : Type}
  [AddCommGroup L] [Module S L]
  [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]
  {v : S → ℝ≥0∞}

/-- `Cling`, with unchanged value group. -/
public structure Gauge (p : ℕ) [Fact p.Prime] [Algebra (AinfC p) S]
    (v : S → ℝ≥0∞) : Prop extends Cling p v where
  measure (x : S) : v x ≠ ∞ → ∃ r : ℚ, 0 ≤ r ∧
    v x = v (algebraMap (AinfC p) S (boxBracket p r))

private theorem Clew.finite (c : Clew p S M) : Module.Finite S M := by
  induction c with
  | atom _ _ e => exact .equiv e.symm
  | step _ _ _ h g _ _ a b => exact .of_exact h g

variable (G : Gauge p v)
include G

private theorem Gauge.mem {b x : S} :
    x ∈ boxPair (p : S) b ↔ v b ≤ v x := by
  rw [mem_boxPair]
  constructor
  · rintro ⟨a, c, rfl⟩
    rw [G.compat (a := _ + _) (b := c * b) ?_, G.mul]
    · exact le_add_self
    · rw [add_sub_cancel_right]
      exact dvd_mul_left _ _
  · intro h
    obtain ⟨c, a, ha⟩ := G.dvd h
    exact ⟨a, c, by rw [mul_comm a, ← ha, sub_add_cancel]⟩

/-- A finitely generated subobject of an atom is an atom. -/
private theorem Gauge.subAtom {r : ℚ} [Module.Finite S M]
    (f : M →ₗ[S] S ⧸ I r) (hf : Injective f) :
    ∃ s : ℚ, 0 ≤ s ∧ Nonempty (M ≃ₗ[S] S ⧸ I s) := by
  classical
  let q := (I r).mkQ
  have ker (x : S) : q x = 0 ↔ v (Θ r) ≤ v x :=
    (Quotient.mk_eq_zero _).trans G.mem
  -- Choose generator with minimum-valued image; include the zero
  -- generator with lift Θ to handle trivial case as well.
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S) (M := M)
  have lift (x : M) : ∃ a, q a = f x ∧ (x = 0 → a = Θ r) := by
    by_cases h : x = 0
    · exact ⟨_, by rw [h, map_zero]; exact (ker _).2 le_rfl, fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := (I r).mkQ_surjective (f x)
      exact ⟨a, ha, fun e => False.elim (h e)⟩
  choose a qa a0 using lift
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image (insert 0 t)
    (fun x => v (a x)) (Finset.insert_nonempty _ _)
  let g := LinearMap.toSpanSingleton S M x
  have fg (b : S) : q (b * a x) = f (g b) := by
    rw [← smul_eq_mul, map_smul, qa, ← map_smul]; rfl
  have sur : Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, span_le]
    intro y hy
    obtain ⟨l, b, h⟩ := mem_boxPair.mp (G.mem.mpr (hmin y (Finset.mem_insert_of_mem hy)))
    refine ⟨b, hf ?_⟩
    have hp : q (l * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((I r).mul_mem_left _ (boxPair_left _ _))
    rw [← fg, ← qa y, ← h, map_add, hp, zero_add]
  have vx : v (a x) ≤ v (Θ r) := by
    rw [← a0 0 rfl]
    exact hmin _ (Finset.mem_insert_self ..)
  obtain ⟨c, hc⟩ := G.dvd vx
  have e : v (Θ r) = v c + v (a x) := (G.compat hc).trans (G.mul ..)
  have finite : v (Θ r) ≠ ∞ := by
    rw [G.base, boxVal_boxBracket]; exact ENNReal.ofReal_ne_top
  obtain ⟨cc, xx⟩ := ENNReal.add_ne_top.mp (e ▸ finite)
  obtain ⟨s, hs, cs⟩ := G.measure _ cc
  have k : g.ker = I s := by
    ext b
    rw [LinearMap.mem_ker, ← hf.eq_iff, map_zero, ← fg, ker, G.mul, e,
      ENNReal.add_le_add_iff_right xx, cs, ← G.mem]
  refine ⟨s, hs, ?_⟩
  rw [← k]
  exact ⟨(g.quotKerEquivOfSurjective sur).symm⟩

private theorem Clew.coherent (c : Clew p S M) : BoxCoherent S M := by
  induction c with
  | atom _ _ e =>
    intro X fg
    have := Module.Finite.of_fg fg
    obtain ⟨s, _, ⟨i⟩⟩ := G.subAtom (e.toLinearMap.comp X.subtype)
      (e.injective.comp X.subtype_injective)
    have := boxPair_fp (p : S) (Θ s)
    exact .of_equiv i.symm
  | step f g hf h _ _ _ a b => exact .of_exact f g hf h a b

private theorem Clew.sub (c : Clew p S N) [Module.Finite S M]
    (i : M →ₗ[S] N) (hi : Injective i) : Clew p S M := by
  induction c generalizing M with
  | atom _ _ e =>
    obtain ⟨s, hs, ⟨e⟩⟩ := G.subAtom (e.toLinearMap.comp i) (e.injective.comp hi)
    exact .atom s hs e
  | step f g hf h _ _ r a b =>
    let j := g.comp i
    have := Module.Finite.range j
    have := Module.Finite.of_fg ((r.coherent G).fg_ker j)
    let k := (i.domRestrict j.ker).codRestrict f.range fun x => (h _).mp x.property
    have inj : Injective k := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
    let e := (LinearEquiv.ofInjective f hf).symm
    refine .step j.ker.subtype j.rangeRestrict j.ker.subtype_injective ?_ ?_
      (a (e.toLinearMap.comp k) (e.injective.comp inj)) (b _ j.range.subtype_injective)
    · rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, range_subtype]
    · exact j.surjective_rangeRestrict

private theorem Clew.zero (c : Clew p S M) (z : mass v M = 0) : ∀ x : M, x = 0 := by
  induction c with
  | atom r _ e =>
    rw [mass_congr v e, G.toGrav.mass_pair] at z
    have : Subsingleton (S ⧸ I r) := Ideal.Quotient.subsingleton_iff.mpr
      (top_unique fun x _ => G.mem.mpr (z.trans_le bot_le))
    exact fun x => e.injective (Subsingleton.elim ..)
  | step f g hf h hg _ _ a b =>
    rw [G.toGrav.mass_short f g hf h hg, add_eq_zero] at z
    intro x
    obtain ⟨y, rfl⟩ := (h x).mp (b z.2 _)
    rw [a z.1 y, map_zero]

private theorem Clew.glue (l : Clew p S L) (r : Clew p S N)
    (f : L →ₗ[S] M) (g : M →ₗ[S] N)
    (ex : Exact f g) (sur : Surjective g) (finite : mass v M ≠ ∞)
    (eq : mass v M = mass v L + mass v N) :
    Clew p S M := by
  have z : valGap v f.ker ⊥ = 0 := by
    apply (ENNReal.add_right_inj finite).mp
    rw [add_zero]
    calc
      _ = valGap v ⊤ f.ker + valGap v f.ker ⊥ + mass v N := by
        rw [G.toGrav.mass_exact f g ex sur, add_right_comm]
      _ = _ := by rw [G.toGrav.add bot_le le_top]; exact eq.symm
  refine .step f g (injective_iff_map_eq_zero f |>.mpr ?_) ex sur l r
  intro x hx
  let X := S ∙ x
  have := Module.Finite.of_fg (fg_span_singleton x (R := S))
  have u := gap_range v X.subtype
  rw [range_subtype, ker_subtype] at u
  have e : mass v X = 0 := by
    rw [mass, ← u]
    exact nonpos_iff_eq_zero.mp
      ((valGap_mono ((span_singleton_le_iff_mem _ f.ker).mpr hx) le_rfl).trans_eq z)
  exact congrArg Subtype.val
    ((l.sub G _ X.subtype_injective).zero G e ⟨x, mem_span_singleton_self _⟩)

variable {U : Type} [AddCommGroup U] [Module (AinfC p) U]

private theorem Gauge.cost (h : BoxSmall p U) :
    mass v (S ⊗[A] U) = boxLen p U := by
  have := h.finite
  obtain ⟨_, _, b⟩ := h.bound
  exact G.toCling.tensor b

private theorem Gauge.tensor (h : BoxSmall p U) : Clew p S (S ⊗[A] U) := by
  refine BoxSmall.filtration (fun V _ _ _ => Clew p S (S ⊗[A] V)) ?_ ?_ h
  · intros V _ _ _ r hr e
    apply Clew.atom r hr
    have m : (boxRect p 1 r).map (algebraMap A S) = I r := by
      rw [boxRect, pow_one, boxPair, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
        map_natCast]; rfl
    rw [← m]
    exact (LinearEquiv.baseChange _ _ _ _ e).trans (Ideal.qoutMapEquivTensorQout S).symm
  · intros V _ _ hv X hx hq l r
    have ex := LinearMap.exact_subtype_mkQ X
    have s := X.mkQ_surjective
    refine l.glue G r (X.subtype.baseChange S) (X.mkQ.baseChange S)
      (lTensor_exact S ex s) (LinearMap.baseChange_surjective S s) ?_ ?_
    · rw [G.cost hv]; exact hv.len_ne_top
    · rw [G.cost hv, G.cost hx, G.cost hq]
      exact boxLen_exact _ _ X.subtype_injective ex s

-- As in BoxBound.of_exact
omit G in
private theorem Clew.bound (c : Clew p S M) :
    ∃ (n : ℕ) (_ : 0 < n) (r : ℚ) (_ : 0 ≤ r),
      (∀ x : M, (p : S)^n • x = 0) ∧ ∀ x : M, Θ r • x = 0 := by
  induction c with
  | @atom M _ _ r hr e =>
    have a {u : S} (hu : u ∈ I r) (x : M) : u • x = 0 := by
      have h : algebraMap S (S ⧸ I r) u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hu
      apply e.injective
      rw [map_smul, ← IsScalarTower.algebraMap_smul (S ⧸ I r), h, zero_smul, map_zero]
    exact ⟨1, by decide, r, hr, by rw [pow_one]; exact a (boxPair_left _ _),
      a (boxPair_right _ _)⟩
  | @step L M N _ _ _ _ _ _ f g _ ex _ _ _ i j =>
    obtain ⟨n, hn, r, hr, np, nr⟩ := i
    obtain ⟨m, hm, s, hs, mp, ms⟩ := j
    refine ⟨_, add_pos hn hm, _, add_nonneg hr hs, ?_⟩
    have step {a b : S} (ha : ∀ x : L, a • x = 0) (hb : ∀ x : N, b • x = 0)
        (x : M) : (a*b) • x = 0 := by
      obtain ⟨y, hy⟩ := (ex (b • x)).mp (by rw [map_smul, hb])
      rw [mul_smul, ← hy, ← map_smul, ha, map_zero]
    rw [pow_add, boxBracket_add _ hr hs, map_mul]
    exact ⟨step np mp, step nr ms⟩

/-- Such filtered modules are indeed rectangle modules in the [SP]
convention, fp over a rectangle quotient. -/
public theorem Clew.rectangle (c : Clew p S M) :
    ∃ (n : ℕ) (_ : 0 < n) (r : ℚ) (_ : 0 ≤ r),
      let R := S ⧸ boxPair ((p : S)^n) (Θ r)
      ∃ _ : Module R M, IsScalarTower S R M ∧ Module.FinitePresentation R M := by
  obtain ⟨n, hn, r, hr, hp, hu⟩ := c.bound
  refine ⟨n, hn, r, hr, ?_⟩
  -- As in BoxSmall.rectangle_iff
  intro R
  have t : Module.IsTorsionBySet S M (boxPair ((p : S)^n) (Θ r)) := by
    rintro x ⟨y, hy⟩
    change y • x = 0
    obtain ⟨a, b, rfl⟩ := mem_boxPair.mp hy
    rw [add_smul, mul_smul, mul_smul, hp, hu, smul_zero, smul_zero, add_zero]
  let : Module R M := t.module
  have tw : IsScalarTower S R M := t.isScalarTower
  refine ⟨_, tw, ?_⟩
  have := c.finite
  have := (c.coherent G).fp
  have := Module.Finite.of_restrictScalars_finite S R M
  obtain ⟨_, f, s⟩ := Module.Finite.exists_fin' R M
  apply Module.finitePresentation_of_surjective f s
  have k := Module.FinitePresentation.fg_ker (f.restrictScalars S) s
  have : Module.Finite S f.ker := Module.Finite.of_fg k
  exact Module.Finite.iff_fg.mp (Module.Finite.of_restrictScalars_finite S R _)

section
omit G
variable (p)

/-- A cut such that the kernel is fg and the gaps into it
are filtered as above. In particular applies to other such cuts
as the inputs `X`. -/
public structure Spun (Y : Submodule S M) : Prop where
  fg : Y.FG
  gap {X : Submodule S M} : X.FG → Clew p S (X.map Y.mkQ)

end

public theorem Gauge.spun [Module.Finite S M] (h : BoxSmall p U)
    (f : M →ₗ[S] S ⊗[A] U) :
    Spun p f.ker := by
  have c := G.tensor h
  refine ⟨(c.coherent G).fg_ker f, ?_⟩
  intro X fg
  have := Module.Finite.of_fg (fg.map f.ker.mkQ)
  refine c.sub G (f.range.subtype.comp (f.quotKerEquivRange.toLinearMap.domRestrict _)) ?_
  exact f.range.subtype_injective.comp
    (f.quotKerEquivRange.injective.comp (X.map f.ker.mkQ).subtype_injective)

omit G [Algebra (AinfC p) S] in
public theorem valGap_eq_mass (X Y : Submodule S M) :
    valGap v X Y = mass v (X.map Y.mkQ) := by
  simpa only [mass, range_subtype, ker_subtype, gapMap, comap_bot, ker_mkQ] using
    (gap_range v (X.map Y.mkQ).subtype)

public theorem Gauge.atom_mass (r : ℚ) :
    mass v (S ⧸ I r) = ENNReal.ofReal (r * Real.log p) := by
  rw [G.toGrav.mass_pair, G.base, boxVal_boxBracket]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

/-! ## Application -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist BLine TensorProduct
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]
variable [IsAlgClosed (Tilt p (Cp p))]
variable {R : Rack p} (a : Nib V D R)

private theorem Nib.boxLat : IsLat a.box := by
  have f := Set.finite_range a.depth
  obtain ⟨_, l⟩ := f.bddBelow
  obtain ⟨_, u⟩ := f.bddAbove
  exact (R.box_between _ (fun i => l ⟨i, rfl⟩) (fun i => u ⟨i, rfl⟩)).isLat

section
variable (h : ∀ i, ∃ q : ℚ, a.depth i = q * logP p)
include h

private theorem Nib.targetSmall : BoxSmall p a.Target := by
  let f := a.box.mkQ.comp (inc p _)
  have fg : f.range.FG := Submodule.fg_range _
  have k : f.ker = a.box.comap (inc p _) := by
    unfold f
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  exact (Proof.small a.boxLat (R.box_fg _ h) fg).equiv
    (f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ k))

public theorem Nib.cut_fg [Finite D] (z : K) :
    (a.cut z).FG :=
  Proof.fg_inf_comap a.boxLat (R.box_fg _ h) fg_std _

public theorem Nib.sheet_spun [Finite D]
    {S : Type} [CommRing S] [Algebra A S] {v : S → ℝ≥0∞}
    (G : Gauge p v) (σ : Paint V →ₐ[A] S) :
    Spun p (a.sheet σ) :=
  G.spun (a.targetSmall h) _

end

omit [IsAlgClosed K] in
private theorem gauge_of_same {L : Type} [NormedField L] [IsUltrametricDist L]
    [Algebra A (WittVector p (unitBall L))]
    (s : Same K L)
    (c : Cling p (tinVal p : WittVector p (unitBall L) → ℝ≥0∞)) :
    Gauge p (tinVal p : WittVector p (unitBall L) → ℝ≥0∞) := by
  refine ⟨c, fun x hx => ?_⟩
  have nz : ‖x.coeff 0‖ ≠ 0 := fun h => hx (ite_eq_left h)
  obtain ⟨a, ha⟩ := s.value (x.coeff 0)
  change ‖a‖ = ‖x.coeff 0‖ at ha
  obtain ⟨r, hr⟩ := Tilt.exists_depth_rat (norm_ne_zero_iff.mp (ha.trans_ne nz))
  rw [ha] at hr
  have r0 : 0 ≤ (r : ℝ) := pRad_le_pRad.mp
    (by rw [pRad_zero, ← hr]; exact unitBall.norm_le_one _)
  refine ⟨r, by exact_mod_cast r0, ?_⟩
  rw [c.base, boxVal_boxBracket, tinVal, ite_eq_right nz, hr, log_pRad, neg_mul, neg_neg]

variable {d : Disk (Tilt p (Cp p))}

public theorem skyGauge (b : Basin (Fog d)) :
    Gauge p (tinVal p : b.Sky → ℝ≥0∞) :=
  gauge_of_same b.field b.cling

public theorem hazeGauge (d : Disk K) :
    Gauge p (hazeVal d) := by
  have h : Adhere p (tinVal p : Haze d → ℝ≥0∞) := hazeAdhere d
  refine gauge_of_same (fogSame d) ⟨h, fun r => ?_⟩
  -- As in Basin.cling.
  apply BoxRegularMod.swap _ (IsRegular.of_ne_zero (WittVector.p_nonzero p _))
  intro x hx
  rw [tinP_dvd, WittVector.mul_coeff_zero] at hx
  rw [tinP_dvd]
  refine (mul_eq_zero.mp hx).resolve_left fun e => ?_
  have v := h.base (boxBracket p r)
  rw [tinVal, e, norm_zero, ite_eq_left rfl, boxVal_boxBracket] at v
  exact ENNReal.ofReal_ne_top v.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
