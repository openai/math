module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossBase

/-!
# Bertini over characteristic zero
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Sch
variable {I J : Type}
variable {k K : Type} [Field k] [Field K]

open Cut LineBundle

lemma CrossAt.join_one {X : Sch R} {C : I → Cut X} {c : Cut X}
    {a : R →+* k} {x : X.pt a} (h : CrossAt C x)
    (s : ∀ hx : c.Zero x, ∃ v, hx.diff v ≠ 0 ∧ ∀ i (e : (C i).Zero x), e.diff v = 0) :
    CrossAt (join C c.single) x := by
  rw [CrossAt.join_iff]
  intro w z
  obtain ⟨v,hv⟩ := h w
  by_cases e : c.Zero x
  · obtain ⟨v',e',h'⟩ := s e
    obtain ⟨b,hb⟩ := LineMod.Generates.iff_ne_zero.mpr e' (z () - e.diff v)
    refine ⟨v + b • v',fun i he => ?_,fun _ _ => ?_⟩
    · rw [map_add,map_smul,hv,h',smul_zero,add_zero]
    · change e.diff _ = z ()
      rw [map_add,map_smul,hb]
      abel
  · exact ⟨v,hv,fun _ e' => (e e').elim⟩

namespace Bertini

variable [Fintype J]

section
variable {X : Sch R} {L : LineBundle X}

/-- Affine system of sections, strictly through base change. -/
@[instance_reducible]
def mix (t : L.Section) (s : J → L.Section) (b : J → R) : L.Section where
  app {_} _ {f} x := t.app x + ∑ j, f (b j) • (s j).app x
  naturality i h e := by
    simp only [map_add,map_sum,map_smulₛₗ,Section.naturality, ← RingHom.comp_apply, h]


lemma mix_eq (t : L.Section) (s : J → L.Section) (b : J → R) :
    mix t s b = t + ∑ j, b j • s j := by
  refine Section.ext fun x => ?_
  change _ = L.evalSection x (t + ∑ j, b j • s j)
  rw [map_add,map_sum]
  rfl

lemma mix_bc (t : L.Section) (s : J → L.Section) (b : J → R) (a : R →+* S) :
    (mix t s b).bc a = mix (t.bc a) (fun j => (s j).bc a) (a ∘ b) := rfl

/-- Add to existing cuts the cut by the affine system. -/
@[instance_reducible]
def adjoin (C : I → Cut X) (t : L.Section) (s : J → L.Section)
    (a : R →+* S) (b : J → S) : I ⊕ Unit → Cut (X.bc a) :=
  join (fun i => (C i).bc a) (Cut.mk _ (mix (t.bc a) (fun j => (s j).bc a) b)).single

lemma adjoin_bc (C : I → Cut X) (t : L.Section) (s : J → L.Section)
    (a : R →+* S) (b : J → S) (e : S →+* T) :
    (fun i => (adjoin C t s a b i).bc e) = adjoin C t s (e.comp a) (e ∘ b) := rfl

end

open SplitSq (incl proj)


lemma lift_dual [CharZero K] [IsDomain R] (q : R →+* D K)
    (h : Function.Injective ((proj K K).comp q)) :
    ∃ i : K →+* D K, (proj K K).comp i = .id K ∧ i.comp ((proj K K).comp q) = q := by
  have hu (y : nonZeroDivisors R) : IsUnit (q y) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ h).mpr (nonZeroDivisors.ne_zero y.property)))
  let f : FractionRing R →+* D K := IsLocalization.lift hu
  have hf : f.comp (algebraMap R (FractionRing R)) = q := RingHom.ext (IsLocalization.lift_eq hu)
  obtain ⟨i,hi,e⟩ := exists_splitting _ (SqZero.proj K K) f
  rw [← hf]
  exact ⟨i,e,RingHom.ext fun r => RingHom.congr_fun hi (algebraMap R (FractionRing R) r)⟩


variable [CharZero k]

open MvPolynomial (eval₂Hom)

omit [Fintype J] in
lemma coeff_lift (a : k →+* K) (b : J → K) (h : Function.Injective (eval₂Hom a b))
    (b' : J → D K) (hb : ∀ j, proj K K (b' j) = b j) :
    ∃ i : K →+* D K, i.comp a = (incl K K).comp a ∧ (proj K K).comp i = .id K ∧
      ∀ j, i (b j) = b' j := by
  let := a.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  have w : (proj K K).comp (eval₂Hom ((incl K K).comp a) b') = eval₂Hom a b := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
      rfl
    · simpa using hb j
  obtain ⟨i,e,hi⟩ := lift_dual _ (w.symm ▸ h :
    Function.Injective ((proj K K).comp (eval₂Hom ((incl K K).comp a) b')))
  rw [w] at hi
  exact ⟨i,RingHom.ext fun r => by
      simpa [RingHom.comp_apply] using RingHom.congr_fun hi (MvPolynomial.C r),
    e,fun j => by simpa [RingHom.comp_apply] using RingHom.congr_fun hi (MvPolynomial.X j)⟩


variable {X : Sch k} {L : LineBundle X}

lemma generic {C : I → Cut X} (t : L.Section) (s : J → L.Section)
    {a : k →+* K} (x : X.pt a) (h : CrossAt C x)
    (b : J → K) (hb : Function.Injective (eval₂Hom a b))
    (j : J) (hj : (s j).app x ≠ 0) :
    CrossAt (adjoin C t s a b) (a := .id K) x := by
  classical
  let y : (X.bc a).pt (.id K) := x
  let c : Cut (X.bc a) := ⟨_,mix (t.bc a) (fun l => (s l).bc a) b⟩
  have h' : CrossAt (fun i => (C i).bc a) y := h
  refine h'.join_one (c := c) (fun e => ?_)
  let b' (l : J) := incl K K (b l) - (if l = j then eps K else 0)
  obtain ⟨i,hi,he,hw⟩ := coeff_lift a b hb b' (by
    intro l
    change (b' l).fst = b l
    by_cases w : l = j <;> simp [b',w,eps])
  let v : X.Tangent x := ⟨X.map i hi x, by
    exact (X.map_map_eq he x).trans (X.map_id x)⟩
  let v' : (X.bc a).Tangent y := v
  refine ⟨v', ?_, fun k hk => (hk.diff_zero v').mpr ?_⟩
  swap; have hz : (C k).Zero x := hk; exact hz.map i hi
  have ht : t.app x + ∑ l, b l • (s l).app x = 0 := e
  have hz := congrArg (L.map i hi (show X.map i hi x = v.val from rfl) ·) ht
  simp only [map_add,map_sum,map_zero,map_smulₛₗ,Section.naturality,hw] at hz
  have sum : (∑ l, b' l • (s l).app v.val) =
      (∑ l, incl K K (b l) • (s l).app v.val) - eps K • (s j).app v.val := by
    simp only [b', sub_smul, Finset.sum_sub_distrib]
    apply congrArg (_ - ·)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), _root_.ite_eq_left rfl]
    intro l _ hl
    rw [_root_.ite_eq_right hl]
    exact zero_smul (D K) ((s l).app v.val)
  rw [sum, ← add_sub_assoc, sub_eq_zero] at hz
  have d := (e.diff_eq v' ((s j).app v.val)).mpr hz
  have w : Zero.project c.L v' ((s j).app v.val) = (s j).app x :=
    (s j).naturality _ _ v.reduce
  exact fun h0 => hj ((d.trans w).symm.trans h0)


open TopologicalSpace
variable [Smooth X.scheme.hom] [QuasiCompact X.scheme.hom] [Finite I]

/-- Bertini: adjoining the general member of an affine system of sections works for
normal crossings off the base locus (of the underlying linear system).
Characteristic zero. Gives a single nonzero polynomial in coefficients whose
nonvanishing suffices, over all field extensions. -/
theorem off_base (C : I → Cut X) (t : L.Section) (s : J → L.Section) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧
      ∀ {K : Type} [Field K] (a : k →+* K) (b : J → K), eval₂Hom a b P ≠ 0 →
      ∀ x : X.pt a, CrossAt C x → (∃ j, (s j).app x ≠ 0) →
        CrossAt (adjoin C t s a b) (a := .id K) x := by
  let r : k →+* MvPolynomial J k := MvPolynomial.C
  let y := X.bc r
  have : Smooth y.scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc r) inferInstance
  have : AlgebraicGeometry.IsNoetherian y.scheme.left := by
    have : QuasiCompact y.scheme.hom :=
      MorphismProperty.of_isPullback (X.isPullback_bc r) inferInstance
    have := LocallyOfFiniteType.isLocallyNoetherian y.scheme.hom
    have := QuasiCompact.compactSpace_of_compactSpace y.scheme.hom
    exact ⟨⟩
  let V : y.scheme.left.Opens :=
    crossLocus (fun i => (C i).bc r) ⊓ (⨆ j, ((s j).bc r).basicOpen.opens)
  let W : y.scheme.left.Opens := crossLocus (adjoin C t s r MvPolynomial.X)
  have v {K : Type} [Field K] {i : MvPolynomial J k →+* K} (x : y.pt i) :
      y.support x ∈ V ↔ CrossAt C (a := i.comp r) x ∧
        ∃ j, (s j).app (f := i.comp r) x ≠ 0 := by
    simp only [V, Opens.mem_inf, Opens.mem_iSup, mem_crossLocus]
    exact and_congr Iff.rfl (exists_congr fun j => (OpenSub.contains_local _ x).symm.trans
      (((s j).bc r).mem_basicOpen_field x))
  obtain ⟨P,hP,h⟩ := GeoOps.avoid_generic V W (by
    intro K _ i hi x hx
    obtain ⟨hx,j,hj⟩ := (v x).mp hx
    refine (mem_crossLocus x).mpr ?_
    refine generic t s x hx (i ∘ MvPolynomial.X) ?_ j hj
    have : eval₂Hom (i.comp r) (i ∘ MvPolynomial.X) = i :=
      MvPolynomial.ringHom_ext (fun _ => (MvPolynomial.eval₂Hom_C ..)) (by simp)
    rwa [this])
  refine ⟨P,hP,?_⟩
  intro K _ a b hp
  obtain ⟨i,hi,e,e'⟩ : ∃ i : MvPolynomial J k →+* K, i P ≠ 0 ∧
      i.comp r = a ∧ i ∘ MvPolynomial.X = b :=
    ⟨_,hp,MvPolynomial.eval₂Hom_comp_C ..,funext fun j => by simp⟩
  subst a b
  intro x hx hj
  exact (mem_crossLocus (X := y) (e := i) x).mp (h K i hi x ((v _).mpr ⟨hx,hj⟩))


theorem generated {C : I → Cut X} (hC : Cross C) (t : L.Section)
    {s : J → L.Section} (hs : Generated s) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧
      ∀ {R : Type} [CommRing R] (a : k →+* R) (b : J → R), IsUnit (eval₂Hom a b P) →
      Cross (adjoin C t s a b) := by
  obtain ⟨P,hP,h⟩ := off_base C t s
  refine ⟨P,hP,fun a b hp => ⟨?_⟩⟩
  intro K _ e x
  let y : X.pt (e.comp a) := x
  obtain ⟨j,hj⟩ := hs.exists_spansAt y
  refine h (e.comp a) (e ∘ b) ?_ y (hC.atPt y)
    ⟨j,((s j).mem_basicOpen_field y).mp hj⟩
  have w : eval₂Hom (e.comp a) (e ∘ b) = e.comp (eval₂Hom a b) :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  rw [w]
  exact (hp.map e).ne_zero


theorem regular (t : L.Section) {s : J → L.Section} (hs : Generated s) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧
      ∀ {R : Type} [CommRing R] (a : k →+* R) (b : J → R), IsUnit (eval₂Hom a b P) →
      (Cut.mk _ (mix (t.bc a) (fun j => (s j).bc a) b)).Regular := by
  obtain ⟨P,hP,h⟩ := generated (Cross.empty (Cut.none X)) t hs
  exact ⟨P,hP,fun a b hp => single_cross.mp (h a b hp).right⟩

theorem linear {C : I → Cut X} (hC : Cross C)
    {s : J → L.Section} (hs : Generated s) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧ ∀ b : J → k, MvPolynomial.eval b P ≠ 0 →
      Cross (join C (Cut.mk _ (∑ j, b j • s j)).single) := by
  obtain ⟨P,hP,h⟩ := generated hC 0 hs
  refine ⟨P,hP,fun b hb => ?_⟩
  have hc : Cross (join C (Cut.mk _ (mix 0 s b)).single) := h (.id k) b (isUnit_iff_ne_zero.mpr hb)
  rwa [mix_eq,zero_add] at hc

end Bertini
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
