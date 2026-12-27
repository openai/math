module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.OnePole.Untwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.ValPatch

/-!
# An arc returning to a single point

By an étale patch, take a nonconstant curve through a smooth point. Algebra
of function fields lets us isolate the point in its fiber and then untwist
the ramification. Main `exists_arc` is over a characteristic-zero field;
curve is presented just over an affine disk (`Disk K` = local ring at 0).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common CategoryTheory AlgebraicGeometry

namespace OnePole

open IsLocalRing

variable {K F : Type} [Field K] [Field F]

section

variable [Algebra K F] [Algebra (RatF K) F] [IsScalarTower K (RatF K) F]
variable {Y : Sch K}

private lemma exists_val : ∃ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) ∧ V ≠ ⊤ := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (integralClosure K F).toSubring := by
    by_contra! h
    have le := trdeg_le_of_injective (IsScalarTower.toAlgHom K (RatF K) F)
      (IsScalarTower.toAlgHom K (RatF K) F).injective
    rw [(FF.frac K _).trdeg, trdeg_eq_zero_iff.mpr ⟨fun x =>
      IsIntegral.isAlgebraic (h x)⟩] at le
    exact zero_lt_one.not_ge le
  obtain ⟨V, hV, hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  exact ⟨V, fun a => hV isIntegral_algebraMap, by rintro rfl; exact hx trivial⟩

private lemma descend [Algebra.IsAlgebraic (RatF K) F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (hv : ∀ a, algebraMap K F a ∈ V)
    [LocallyOfFiniteType Y.scheme.hom]
    (x : Y.pt ((algebraMap K F).codRestrict V hv)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (O : ValuationSubring L)
      (ho : ∀ a, algebraMap K L a ∈ O) (y : Y.pt ((algebraMap K L).codRestrict O ho))
      (i : O →+* V) (w : i.comp ((algebraMap K L).codRestrict O ho) =
        (algebraMap K F).codRestrict V hv),
      FF K L ∧ O ≠ ⊤ ∧ Function.Injective i ∧ IsLocalHom i ∧ Y.map i w y = x := by
  obtain ⟨c, hc⟩ := Y.exists_affChart_contains x
  let := c.a.toAlgebra
  have : Algebra.FiniteType K c.S := c.finiteType
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := c.S)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ V := by by_contra! h; exact hne (top_unique fun y _ => h y)
  let f := V.subtype.comp (c.lift hc)
  let a := insert z (f '' s)
  have : Finite a := (s.finite_toSet.image f).insert z
  let L := IntermediateField.adjoin (RatF K) a
  have : Module.Finite (RatF K) (↥L) := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => (Algebra.IsAlgebraic.isAlgebraic _).isIntegral)
  let j := algebraMap L F
  let O := V.comap j
  have : IsScalarTower K (↥L) F := .to₁₃₄ _ (RatF K) _ _
  have ho (r) : algebraMap K L r ∈ O :=
    V.mem_comap.mpr (by change algebraMap L F _ ∈ _; rw [← IsScalarTower.algebraMap_apply]; exact hv r)
  let i : O →+* V := (j.comp O.subtype).codRestrict V (fun y => y.property)
  have hi : Function.Injective i :=
    fun _ _ h => Subtype.ext (j.injective (congrArg (fun y : V => y.val) h))
  have w : i.comp ((algebraMap K L).codRestrict O ho) = (algebraMap K F).codRestrict V hv :=
    RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply K L F r).symm
  have hf (r) : f r ∈ L := by
    have hr : r ∈ Algebra.adjoin K (s : Set c.S) := hs.symm ▸ trivial
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ a (Or.inr ⟨x, hx, rfl⟩)
    | algebraMap r =>
      rw [show f (algebraMap K c.S r) = algebraMap K F r from
        congrArg (fun y : V => y.val) (RingHom.congr_fun (c.lift_a hc) r)]
      rw [IsScalarTower.algebraMap_apply K L]
      exact (algebraMap K L r).property
    | add => rw [map_add]; exact add_mem ‹_› ‹_›
    | mul => rw [map_mul]; exact mul_mem ‹_› ‹_›
  let g : c.S →+* O := (f.codRestrict L hf).codRestrict O fun r => (c.lift hc r).property
  have hg : g.comp c.a = (algebraMap K L).codRestrict O ho := RingHom.ext fun r => hi
    ((RingHom.congr_fun (c.lift_a hc) r).trans (RingHom.congr_fun w r).symm)
  refine ⟨L, _, _, O, ho, Y.map g hg c.pt, i, w, FF.of_finite K (RatF K) (.frac ..), ?_, hi, ?_,
    (Y.map_map_eq (hij := c.lift_a hc) rfl _).trans (c.map_lift hc)⟩
  · intro h
    have : (⟨z, IntermediateField.subset_adjoin _ a (Or.inl rfl)⟩ : L) ∈ O := by rw [h]; trivial
    exact hz this
  constructor
  intro y hy
  have ne : y.val ≠ 0 := fun h => hy.ne_zero (by rw [show y = 0 from Subtype.ext h, map_zero])
  refine .of_mul_eq_one ⟨y.val⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ ne))
  rw [V.mem_comap, map_inv₀, ← V.valuation_le_one_iff, map_inv₀,
    show V.valuation (j y.val) = 1 from (V.valuation_eq_one_iff (i y)).mp hy, inv_one]

end

variable {Y : Sch K} {ι : Type}

/-- A finite étale family over the germ of the affine line, moving off x, all sheets
through x over the origin. -/
structure Arc (x : Y.pt (.id K)) where
  S : Type
  [ring : CommRing S]
  g : Disk K →+* S
  finite : g.Finite
  etale : g.Etale
  y : Y.pt (g.comp (algebraMap K _))
  zero {B : Type} [CommRing B] (k : S →+* B) : k (g (t K)) = 0 →
    Y.map k rfl y = Y.map (k.comp (g.comp (algebraMap K _))) rfl x
  moving : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F)
    (V : ValuationSubring F) (k : S →+* V),
      k (g (t K)) ∈ maximalIdeal V ∧ Y.map k rfl y ≠
        Y.map (k.comp (g.comp (algebraMap K _))) rfl x

attribute [instance] Arc.ring

section

variable (q : Y ⟶ Sch.affineSpace K ι)
variable (hq : ∀ {T : Type} [CommRing T] (b : K →+* T), Function.Injective (q.app b))
variable (x : Y.pt (.id K))

private def x₀ {S : Type} [CommRing S] (a : K →+* S) : Y.pt a := Y.map a rfl x

private lemma base {S T : Type} [CommRing S] [CommRing T] {a : K →+* S} {b : K →+* T}
    (i : S →+* T) (w : i.comp a = b) :
    Y.map i w (x₀ x a) = x₀ x b :=
  Y.map_map_eq w _

include hq in
private lemma arc_of_descended [CharZero K] [IsAlgClosed F]
    {L : Type} [Field L] [Algebra K L]
    (hf : FF K L) (O : ValuationSubring L)
    (ho : ∀ a, algebraMap K L a ∈ O) (hne : O ≠ ⊤)
    (y : Y.pt ((algebraMap K L).codRestrict O ho))
    (V : ValuationSubring F) (v : K →+* V)
    (i : O →+* V) [IsLocalHom i] (hi : Function.Injective i)
    (w : i.comp ((algebraMap K L).codRestrict O ho) = v)
    (h : Y.map i w y ≠ x₀ x v)
    (e : Y.reduce (Y.map i w y) = Y.reduce (x₀ x v)) :
    Nonempty (Arc x) := by
  obtain ⟨_, f, c, fin, hn, hm⟩ := exists_finite K hf O ho hne
  obtain ⟨S, _, g, j, k, finite, etale, d, fact, m⟩ := untwist f fin hn hm V i hi
  rw [RingHom.comp_assoc, c] at d
  replace d := d.symm
  let z := x₀ x ((algebraMap K L).codRestrict O ho)
  rw [← base x i w] at h e
  refine ⟨⟨S, g, finite, etale, Y.map j d y, ?_, F, _, inferInstance, V, k, ?_, ?_⟩⟩
  · intro B _ p hp
    change _ = x₀ x _
    rw [← base x p rfl, ← base x j d]
    apply hq
    rw [q.naturality, q.naturality, q.naturality, q.naturality]
    funext r
    change p (j (q.app _ y r)) = p (j (q.app _ z r))
    have hr : q.app _ y r - q.app _ z r ∈ maximalIdeal O := by
      suffices hs : i (q.app _ y r - q.app _ z r) ∈ maximalIdeal V from fun hu => hs (hu.map i)
      rw [map_sub, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
      change residue V ((Sch.affineSpace K ι).map i w (q.app _ y) r) =
        residue V ((Sch.affineSpace K ι).map i w (q.app _ z) r)
      rw [← q.naturality, ← q.naturality, ← Sch.reduce_coords, ← Sch.reduce_coords, e]
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have := Ideal.mem_map_of_mem j hr
    rw [m, Ideal.mem_span_singleton] at this
    exact zero_dvd_iff.mp (hp ▸ map_dvd p this)
  · have hm' : (maximalIdeal O).map i ≤ maximalIdeal V :=
      ((local_hom_TFAE i).out 1 3).mp (inferInstance : IsLocalHom i)
    rw [← fact, ← Ideal.map_map, m] at hm'
    exact hm' (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  · change _ ≠ x₀ x _
    rw [← base x k rfl, ← base x j d]
    have we : k.comp (g.comp (algebraMap K _)) = v := by
      rw [← d, ← RingHom.comp_assoc, fact, w]
    cases we
    rwa [Y.map_map_eq (hij := w) fact, Y.map_map_eq (hij := w) fact]

include hq in
lemma exists_arc [CharZero K] (n : ℕ) [SmoothOfRelativeDimension n Y.scheme.hom]
    (hn : 0 < n) : Nonempty (Arc x) := by
  let F := AlgebraicClosure (RatF K)
  obtain ⟨V, hv, hne⟩ := exists_val (K := K) (F := F)
  let v := (algebraMap K F).codRestrict V hv
  obtain ⟨z, hz, hzm⟩ : ∃ z : V, z ≠ 0 ∧ residue V z = 0 := by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ V := by by_contra! h; exact hne (top_unique fun y _ => h y)
    have zz : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
    rw [← V.valuation_le_one_iff, not_le] at hz
    have hz' : V.valuation z⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hz
    exact ⟨⟨z⁻¹, (V.valuation_le_one_iff _).mp hz'.le⟩, fun h => inv_ne_zero zz (congrArg Subtype.val h),
      (residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff _).mpr hz')⟩
  obtain ⟨a, ha⟩ := Sch.exists_patch F q n hq (x₀ x v)
  let start := (q ≫ Sch.affineCoord a).app _ (x₀ x v)
  obtain ⟨y, e, he⟩ := ha.lift (fun r => start r + z) (fun r => by rw [map_add, hzm, add_zero])
  have h : y ≠ x₀ x v := by
    intro eq; rw [eq] at he
    exact hz ((add_left_cancel ((congrFun he ⟨0, hn⟩).symm.trans (add_zero _).symm)))
  have := SmoothOfRelativeDimension.smooth n Y.scheme.hom
  obtain ⟨L, _, _, O, ho, y, i, w, hf, on, hi, _, rfl⟩ := descend V hne hv y
  exact arc_of_descended q hq x hf O ho on y V v i hi w h e

end

end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
