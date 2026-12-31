module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Brackets
public import OAI.NumberTheory.Langlands.OrdersMarks
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under
import OAI.NumberTheory.Langlands.OrdersTransport

/-!
# Bracketing profiles from markings

An ordinary equation between the ideal of a nonnegative profile and the ideal
of a suitable envelope satisfies the two multiplier tests. Choose the envelope
by adding an arbitrarily small multiple of a fixed profile.
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.HeckeLFunctions
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display PrimeSpectrum

variable {k : Type} [CommRing k] {D : Display k} {X : D.Test}

lemma Sites.Reg.inc_unit {R : CommAlgCat.{0} k} {x : R} {U : SpecOpen R}
    (h : U ≤ basicOpen x) : IsUnit (inc U x) := by
  have hb : IsUnit (inc (basicOpen x) x) :=
    show IsUnit (algebraMap _ (Reg (basicOpen x)) x) from IsLocalization.Away.algebraMap_isUnit x
  rw [← inc_resO h, ConcreteCategory.comp_apply]
  exact hb.map (resO h).hom

lemma inverse_multiplies {U : D.Patch} {x : X.base.unop}
    {v : U.sections X} (hv : v * algebraMap _ _ x = 1)
    {I : D.Eqn} (h : ∀ y ∈ I.on X, x ∣ y) :
    (I.frac U).Multiplies 1 X v := by
  have step {Y : D.Test} (f : Y ⟶ X) {y} (hy : y ∈ I.on Y) :
      U.pull f v * algebraMap _ _ y ∈ (1 : Frac U).on Y := by
    have hs : I.on X ≤ Ideal.span {x} :=
      fun _ hz => Ideal.mem_span_singleton.mpr (h _ hz)

    have hs' : I.on Y ≤ Ideal.span {coeff (baseMap f) x} := by
      rw [← I.map f, ← Set.image_singleton, ← Ideal.map_span]
      exact Ideal.map_mono hs
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hs' hy)
    rw [map_mul, ← mul_assoc, ← U.pull_algebraMap, ← map_mul, hv, map_one, one_mul]
    exact Frac.algebraMap_mem_one _
  intro Y f y hy
  apply Frac.of_locally
  refine (Eqn.mem_frac.mp hy).mono ?_
  rintro Z g ⟨z, hz, he⟩
  rw [map_mul, U.pull_pull, ← he]
  exact step _ hz

namespace Marks.Fracs

open TopologicalSpace Orders

variable {Y : Type} [TopologicalSpace Y] {M : Marks Y D} (h : M.Fracs)
variable {p q d : C_c(Y, ℝ)} {s t : Compacts Y} {x : X.base.unop}

include h

lemma lower_bound (hp : M.orders.Fits s p) (hp₀ : 0 ≤ p)
    (hx : x ∈ (M.ord (.bulge s p)).on X) :
    M.orders.Bound s p X (M.orders.inc s X x) := by
  let := h.orders_law
  apply Bound.of_mem hp
  change _ ∈ (M.frac s p).on _
  rw [h.frac_nonneg hp hp₀]
  exact Eqn.mem_frac_of_mem hx

lemma upper_bound (hp : M.orders.Fits s p) (hp₀ : 0 ≤ p)
    (hx : ∀ y ∈ (M.ord (.bulge s p)).on X, x ∣ y)
    {v : M.orders.O s X} (hv : v * M.orders.inc s X x = 1) :
    M.orders.Bound s (-p) X v := by
  let := h.orders_law
  refine ⟨hp.neg, ?_⟩
  have he : (M.orders.ideal s p).Multiplies 1 X (Reg.val v) := by
    change (M.frac s p).Multiplies ..
    rw [h.frac_nonneg hp hp₀]
    apply inverse_multiplies _ hx
    rw [← Reg.val_inc, ← map_mul]
    exact (congrArg Reg.val hv).trans (map_one _)
  simpa only [← hp.ideal_add hp.neg, add_neg_cancel, one_mul] using
    he.mul_right (M.orders.ideal s (-p))

lemma exists_test (hp : M.orders.Fits s p) (hp₀ : 0 ≤ p)
    (hd : M.orders.Fits t d) (hd₀ : 0 ≤ d)
    (hst : s ≤ t) (hen : (Pattern.bulge s p).Envelope (.bulge t (p + d)))
    (X : D.Test) :
    ∃ (x : X.base.unop) (u : (M.orders.O t X)ˣ),
      M.orders.inc t X x = u ∧ M.orders.Test t X 1 p d u := by
  let := h.orders_law
  obtain ⟨x, hx, hx'⟩ := h.sandwich X hen
  have hp' := hp.mono hst
  have ht := h.patch_le_basic hx'
  rw [Pattern.foot_bulge (hp'.add hd)] at ht
  obtain ⟨u, hu⟩ : IsUnit (M.orders.inc t X x) := Reg.inc_unit ht
  refine ⟨x, u, hu.symm, hp', hd, ?_, ?_⟩
  · rw [one_smul, hu, ← M.orders.inc_res hst, ConcreteCategory.comp_apply]
    exact ((h.lower_bound hp hp₀ hx).res hst).mono (hp'.sub hd) (sub_le_self _ hd₀)
  · rw [one_smul, sub_eq_add_neg, ← neg_add]
    exact h.upper_bound (hp'.add hd) (add_nonneg hp₀ hd₀) hx' (by rw [← hu]; simp)

lemma exists_tests (hp : M.orders.Fits s p) (hp₀ : 0 ≤ p)
    {e : C_c(Y, ℝ)} (he : ∀ y ∈ s, 0 < e y) (he₀ : 0 ≤ e)
    (X : D.Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : X.base.unop) (u : (M.orders.O (ccSupport e) X)ˣ),
      M.orders.inc (ccSupport e) X x = u ∧
      M.orders.Test (ccSupport e) X 1 p (ε • e) u := by
  let := h.orders_law
  have hd := (M.orders.fits_support e).smul ε
  have hd₀ := smul_nonneg hε.le he₀
  have hs : s ≤ ccSupport e := fun y hy => subset_closure (he _ hy).ne'
  have hq := add_nonneg hp₀ hd₀
  have hp' := Pattern.profile_bulge ((hp.mono hs).add hd)
  refine h.exists_test hp hp₀ hd hd₀ hs ⟨⟨hp'.continuous, ?_⟩, ?_⟩ X
  · rw [hp'.carrier, funext (Pattern.bulge_of_nonneg _ hq)]
    apply Set.Subset.antisymm ((hp.mono hs).add hd)
    refine closure_mono (fun y hy => ?_)
    exact (add_pos_of_nonneg_of_pos (hp₀ y)
      (mul_pos hε (lt_of_le_of_ne (he₀ y) (Ne.symm hy)))).ne'
  · intro y hy
    rw [Pattern.bulge_of_nonneg _ hp₀, Pattern.bulge_of_nonneg _ hq]
    rw [(Pattern.profile_bulge hp).carrier] at hy
    exact lt_add_of_pos_right _ (mul_pos hε (he y hy))

variable [LocallyCompactSpace Y] [T2Space Y]

lemma brackets_on {U : Set Y} (hU : IsOpen U) :
    (M.ordersOn U).Brackets := by
  intro p hp₀
  let s := ccSupport p.val
  obtain ⟨b,hb,hb'⟩ := (Pattern.baseOn s).exists_envelope_under
    (fun y _ => y ∈ U) (fun _ _ _ _ _ => id)
    (fun y hy => ⟨_, lt_add_one _, hU.mem_nhds (p.2 hy)⟩)
  let f : C_c(Y, ℝ) :=
    ⟨⟨_, hb.cutoff.continuous⟩, HasCompactSupport.of_support_subset_isCompact
      b.isCompact b.support_subset⟩
  let e : CcOn U := ⟨f, b.tsupport_subset.trans (fun y => hb' y)⟩
  have hf : ∀ y ∈ s, 0 < f y := fun _ hy => hb.margin.pos hy
  refine ⟨ccSupportOn e, e, b.nonneg,
    fun y hy => subset_closure (hf y hy).ne', le_rfl, fun X ε hε => ?_⟩
  obtain ⟨x, u, hx, hu⟩ := h.exists_tests (M.orders.fits_support p.val) hp₀ hf b.nonneg X hε
  exact ⟨x, u, hx, hu.fit, hu.fit_err, ⟨hu.pos.fit, hu.pos.mult⟩, hu.neg.fit, hu.neg.mult⟩

lemma brackets : M.orders.Brackets := by
  intro p hp
  obtain ⟨s,e,he,hp',he',h⟩ := h.brackets_on isOpen_univ (ccFull Y p) hp
  refine ⟨s.val,e.val,he,hp',he',fun X ε hε => ?_⟩

  obtain ⟨x, u, hx, hu⟩ := h X ε hε
  exact ⟨x, u, hx, hu.fit, hu.fit_err, ⟨hu.pos.fit, hu.pos.mult⟩, hu.neg.fit, hu.neg.mult⟩

end Marks.Fracs

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

open FundamentalCurve Sites

variable {k : Type} [CommRing k] {D : Display k} [IsSite D]
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
variable {P : Permission Z} (M : P.Marking Y D)

lemma comparable_incl (h : ∀ i, (M i).Fracs) (i) :
    (M.parts.orders i).Comparable M.orders (DisplayMap.id _) (i.incl Y) :=
  M.comparable_to_marker h i
    (((M i).transforms_id (U := i.region Y)).comparable (h i) (h i))

lemma brackets [LocallyCompactSpace Y] [LocallyCompactSpace Z] [T2Space Y] [T2Space Z]
    (h : ∀ i, (M i).Fracs) : M.orders.Brackets := by
  let := M.orders_law h
  let := M.ordLaws h
  intro p hp
  rw [← Marker.sum_incl_proj p]
  refine Orders.Bracketable.sum _ _ (fun i _ => (M.comparable_incl h i).bracketable ?_)
  exact (h i).brackets_on (i.open_region Y) _
    (by simpa only [map_zero] using i.proj_mono Y hp)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking
