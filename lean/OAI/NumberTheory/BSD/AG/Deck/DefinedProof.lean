module

public import OAI.NumberTheory.BSD.AG.Deck.Defined
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Stage.Geo
import OAI.NumberTheory.BSD.AG.Stage.Basic
import OAI.NumberTheory.BSD.AG.Coh.VB
import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.BSD.AG.Widths.Pull
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Proof of DefinedOrdAPI

We transport representing sections along extension of scalars, isomorphisms
of rigidified lines, resizing, substitution; for span and projection use
flat base change of sections.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

variable {E : Geo} {J : Scope} {t : Bool} {W : Width}
  {F K : ShaFiniteness.Amb} {s r : MarkVal}

namespace Line.Represents

variable {L M : Line (stage E F t J)} {h : F ≤ ShaFiniteness.alg}

theorem realized (hs : L.Represents h s) :
    s ∈ AG.realized (L.pull (stage.incl E h t J)) := by
  obtain ⟨_,hx,rfl⟩ := hs
  exact encode_mem (hx.pull _)

theorem zero : L.Represents h 0 :=
  ⟨0,L.section_zero,by rw [map_zero, map_zero]⟩

theorem one : (0 : Line (stage E F t J)).Represents h 1 :=
  ⟨1,.one,by rw [map_one, Line.zero_pull, encode_one]⟩

theorem add (hs : L.Represents h s) (hr : L.Represents h r) :
    L.Represents h (s+r) := by
  obtain ⟨_,hx,rfl⟩ := hs
  obtain ⟨_,hy,rfl⟩ := hr
  exact ⟨_,hx.add hy,by rw [map_add, map_add]⟩

theorem mul (hs : L.Represents h s) (hr : M.Represents h r) :
    (L+M).Represents h (s*r) := by
  obtain ⟨_,hx,rfl⟩ := hs
  obtain ⟨_,hy,rfl⟩ := hr
  exact ⟨_,hx.mul hy,by rw [map_mul, Line.add_pull, encode_mul]⟩

theorem smul (hs : L.Represents h s) {c : Kalg} (hc : (c : ℂ) ∈ F) :
    L.Represents h (c • s) := by
  obtain ⟨x,hx,rfl⟩ := hs
  refine ⟨_,hx.smul (⟨c,hc⟩ : F), ?_⟩
  rw [← map_smul]
  rfl

theorem mono (hs : L.Represents h s) (hFK : F ≤ K) (hK : K ≤ ShaFiniteness.alg) :
    (L.pull (stage.incl E hFK t J)).Represents hK s := by
  obtain ⟨_,hx,rfl⟩ := hs
  refine ⟨_,hx.pull _,?_⟩
  rw [← Line.pull_comp]
  rfl

theorem transport [EncodeAPI] (hs : L.Represents h s) (hm : stage.Rel L M) :
    M.Represents h s := by
  obtain ⟨x,hx,rfl⟩ := hs
  refine ⟨_,hm.transport hx,?_⟩
  rw [map_mul, ← hm.iso_val, ← Line.Iso.pull_val, encode_iso]
  have e : ((hm.iso.pull (stage.incl E h t J)).val (stage.kOrigin E t J) : Kalg) = 1 :=
    congrArg (fun y : Val (Spec F) => @Val.app _ y (LR.of Kalg)
      (IntermediateField.inclusion h).toRingHom) hm.origin_one
  rw [e, one_smul]

theorem pull (hs : L.Represents h s) {I : Scope} {A : Width}
    (f : Hom (stage E F t I) (stage E F t J))
    {g : Hom (stage E Kalg t I) (stage E Kalg t J)}
    (hg : EncodePull g A)
    (he : f.comp (stage.incl E h t I) = (stage.incl E h t J).comp g) :
    (L.pull f).Represents h (pullM A s) := by
  obtain ⟨x,hx,rfl⟩ := hs
  refine ⟨_,hx.pull _,?_⟩
  rw [← Line.pull_comp]
  change encode _ ((f.comp (stage.incl E h t I)).val x) = _
  rw [he, Line.pull_comp]
  exact hg (L.pull (stage.incl E h t J)) ((stage.incl E h t J).val x)

end Line.Represents

namespace DefinedProof

section

variable [stage.GradeAPI]

lemma incline (E : Geo) (h : F ≤ K) (t J)
    (ho : RealMatrix W ∨ Complex.I ∈ F) :
    (stage.line E (iu F) t J W).pull (stage.incl E h t J) = stage.line E (iu K) t J W := by
  rcases ho with hw|hi
  · exact stage.pull_line_change_real E _ t J _ _ hw
  · unfold stage.incl
    rw [stage.pull_line_change E _ _ t J (.inl (iu_sq hi))]
    exact congrArg (fun z => stage.line E z t J W) (inclusion_iu hi h)

lemma incline_alg (E : Geo) (h : F ≤ ShaFiniteness.alg) (t J)
    (ho : RealMatrix W ∨ Complex.I ∈ F) :
    (stage.line E (iu F) t J W).pull (stage.incl E h t J) = stage.line E Kalg.I t J W := by
  rw [incline E h t J ho, iu_alg]

end

variable [stage.GradeAPI] [EncodeAPI]

lemma represents (hs : DefinedOrd E W F s) (hJ : W.In J) :
    (stage.line E (iu F) false J W).Represents hs.le_alg s := by
  obtain ⟨I,hI,h⟩ := hs.descends
  have hsJ : s.In J := by
    obtain ⟨x,-,he⟩ := mem_realized.mp
      (show s ∈ realized (stage.line E Kalg.I false J W) from
        (realized_line E hs.raw hJ).symm ▸ hs.mem)
    rw [← he]
    exact encode_in _ _
  have h' := h.pull (stage.resize E F false J I) (EncodePull.resize E false J I) rfl
  rw [stage.pull_line_resize _ _ _ _ hI, hsJ.pullM_proj] at h'
  exact h'

lemma mk (hw : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
    (ho : RealMatrix W ∨ Complex.I ∈ F) (hJ : W.In J)
    (hs : (stage.line E (iu F) false J W).Represents hF s) :
    DefinedOrd E W F s :=
  ⟨hw,hF,ho,by
    have h := hs.realized
    rwa [incline_alg _ _ _ _ ho, realized_line E hw hJ] at h, ⟨J,hJ,hs⟩⟩

lemma iff_represents (hw : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
    (ho : RealMatrix W ∨ Complex.I ∈ F) (hJ : W.In J) :
    DefinedOrd E W F s ↔ (stage.line E (iu F) false J W).Represents hF s :=
  ⟨fun hs => represents hs hJ, mk hw hF ho hJ⟩

lemma iff_rel (hw : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
    (ho : RealMatrix W ∨ Complex.I ∈ F) (hJ : W.In J)
    {L} (h : stage.Rel L (stage.line E (iu F) false J W)) :
    DefinedOrd E W F s ↔ L.Represents hF s := by
  rw [iff_represents hw hF ho hJ]
  exact ⟨fun hs => hs.transport h.symm, fun hs => hs.transport h⟩

lemma mono (hs : DefinedOrd E W F s) (h : F ≤ K) (hK : K ≤ ShaFiniteness.alg) :
    DefinedOrd E W K s := by
  obtain ⟨J,hJ,hr⟩ := hs.descends
  refine mk hs.raw hK (hs.real_or.imp_right fun hi => h hi) hJ ?_
  rw [← incline E h _ _ hs.real_or]
  exact hr.mono h hK

lemma zero (hw : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
    (ho : RealMatrix W ∨ Complex.I ∈ F) :
    DefinedOrd E W F 0 := by
  obtain ⟨_,hJ⟩ := W.exists_in
  exact mk hw hF ho hJ .zero

lemma one (hF : F ≤ ShaFiniteness.alg) : DefinedOrd E 0 F 1 := by
  refine mk .zero hF (.inl .zero) (J := ∅) .zero ?_
  rw [stage.line_zero]
  exact .one

lemma add (hs : DefinedOrd E W F s) (hr : DefinedOrd E W F r) :
    DefinedOrd E W F (s+r) := by
  obtain ⟨J,hJ,h⟩ := hs.descends
  exact mk hs.raw hs.le_alg hs.real_or hJ (h.add (represents hr hJ))

lemma smul (hs : DefinedOrd E W F s) {c : Kalg} (hc : (c : ℂ) ∈ F) :
    DefinedOrd E W F (c • s) := by
  obtain ⟨J,hJ,h⟩ := hs.descends
  exact mk hs.raw hs.le_alg hs.real_or hJ (h.smul hc)

lemma mul {U} (hs : DefinedOrd E W F s) (hr : DefinedOrd E U F r) :
    DefinedOrd E (W+U) F (s*r) := by
  obtain ⟨I,hI⟩ := W.exists_in
  obtain ⟨J,hJ⟩ := U.exists_in
  have hW := hI.mono (Finset.subset_union_left (s₂ := J))
  have hU := hJ.mono (Finset.subset_union_right (s₁ := I))
  refine mk (hs.raw.add hr.raw) hs.le_alg ?_ (hW.add hU) ?_
  · by_cases hi : Complex.I ∈ F
    · exact .inr hi
    exact .inl ((hs.real_or.resolve_right hi).add (hr.real_or.resolve_right hi))
  · rw [stage.line_add_right _ _ _ _ _ hr.raw]
    exact (represents hs hW).mul (represents hr hU)

lemma pull (hs : DefinedOrd E W F s) {A} (ha : AGSubst false false A)
    (hp : PullOK false false A W) (ho : RealMatrix A ∨ Complex.I ∈ F) :
    DefinedOrd E (pullW A W) F (pullM A s) := by
  obtain ⟨J,hJ,hs'⟩ := hs.descends
  obtain ⟨I,hI⟩ := A.exists_in
  refine mk (hs.raw.pullW ha) hs.le_alg ?_ hI.2.pullW ?_
  · by_cases hi : Complex.I ∈ F
    · exact .inr hi
    exact .inl ((hs.real_or.resolve_right hi).pullW (ho.resolve_right hi))
  · have h : (iu F)^2 = -1 ∨ RealMatrix W ∧ RealMatrix A := by
      by_cases hi : Complex.I ∈ F
      · exact .inl (iu_sq hi)
      exact .inr ⟨hs.real_or.resolve_right hi, ho.resolve_right hi⟩
    exact (hs'.pull _ (EncodePull.sub E J ha hI.2)
      (stage.sub_comp_change _ ha (ho.elim Or.inr fun hi =>
        .inl ⟨iu_sq hi, (inclusion_iu hi hs.le_alg).trans iu_alg⟩))).transport
      (stage.rel_pull_line_sub _ _ _ ha hs.raw hJ h hp)

lemma mark {n : ℕ} {i : Axis}
    {x : Val (Curve (i.color.geo E))}
    (hx : (n • Curve.θ _).Section x)
    (he : encode (n • (Curve.θ _).pull (stage.coord E Kalg false {i} i))
      ((stage.coord E Kalg false {i} i).val x) = s) :
    DefinedOrd E (n • i.sq) ⊥ s := by
  have ho : RealMatrix i.sq := by
    intro j k
    rw [Axis.sq_apply]
    split <;> simp
  refine mk (i.rawWidth.nsmul n) bot_le (.inl (ho.nsmul n))
    (FMat.In.smul (.sq (Finset.mem_singleton_self i)) n) ?_
  rw [stage.line_axis_nsmul, ← Line.nsmul_pull]
  refine ⟨_, hx.pull _, ?_⟩
  rw [← Line.pull_comp, Line.nsmul_pull]
  exact he

section
variable [Curve.ThetaAPI]

lemma markZ (E : Geo) (i : Axis) : DefinedOrd E i.sq ⊥ (BSD.markZ E i) := by
  rw [← one_smul ℕ i.sq]
  refine mark (x := Curve.Z _) ?_ ?_
  · rw [one_smul]; exact Curve.section_Z _
  · rw [one_smul]; exact encode_markZ E false (Finset.mem_singleton_self i)

lemma markX (E : Geo) (i : Axis) : DefinedOrd E (2 • i.sq) ⊥ (BSD.markX E i) :=
  mark (Curve.section_X _) (encode_markX E false (Finset.mem_singleton_self i))

lemma markY (E : Geo) (i : Axis) : DefinedOrd E (3 • i.sq) ⊥ (BSD.markY E i) :=
  mark (Curve.section_Y _) (encode_markY E false (Finset.mem_singleton_self i))

end

/-! ### Scalar extension -/

open TensorProduct

omit [stage.GradeAPI] [EncodeAPI] in
lemma bc_equiv {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    {f : M →ₛₗ[algebraMap R S] N} (hf : BC f) :
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x := by
  let := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  refine ⟨hf.isBaseChange.equiv, fun x => ?_⟩
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

variable [stage.GeoAPI]

omit [stage.GradeAPI] [EncodeAPI] in
lemma extension (E : Geo) (F : ShaFiniteness.Amb) (h : F ≤ ShaFiniteness.alg) (J : Scope)
    (L : Line (stage E F false J)) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∃ e : Kalg ⊗[F] L.Γ ≃ₗ[Kalg] (L.pull (stage.incl E h false J)).Γ,
      ∀ x : L.Γ, (e (1 ⊗ₜ[F] x)).val = (stage.incl E h false J).val x.val := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := stage.qcs E F false J
  have c : (stage.incl E h false J).CartOver (algebraMap F Kalg) := stage.change_cart _
  obtain ⟨e,he⟩ := bc_equiv (L.bc_Γ_field c)
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

def Descends (F : ShaFiniteness.Amb) (S : Submodule Kalg MarkVal) (P : MarkVal → Prop) : Prop :=
  Submodule.span Kalg {x : S | P x} = ⊤ ∧
  ScalarDescent.Projection Kalg (fun c => (c : ℂ) ∈ F) (fun x : S => P x)

omit [stage.GradeAPI] in
lemma descends_realized (h : F ≤ ShaFiniteness.alg) (L : Line (stage E F false J)) :
    Descends F (realized (L.pull (stage.incl E h false J))) (L.Represents h) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let L' := L.pull (stage.incl E h false J)
  obtain ⟨e,he⟩ := extension E F h J L
  let f := e.trans (encodeEquiv L')
  have hf (x : realized L') : L.Represents h x ↔ ∃ y : L.Γ, f (1 ⊗ₜ[F] y) = x := by
    simp only [Subtype.ext_iff, f, LinearEquiv.trans_apply, encodeEquiv_apply, he]
    exact ⟨fun ⟨y,h,e⟩ => ⟨⟨y,h⟩,e⟩,
      fun ⟨y,e⟩ => ⟨y.val,y.property,e⟩⟩
  exact ⟨ScalarDescent.span_eq_top f hf,
    ScalarDescent.projection f hf (fun a => a.property)⟩

lemma descends (hw : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
    (ho : RealMatrix W ∨ Complex.I ∈ F) :
    Descends F (sections E false W) (DefinedOrd E W F) := by
  obtain ⟨J,hJ⟩ := W.exists_in
  have h := descends_realized hF (stage.line E (iu F) false J W)
  rw [incline_alg _ _ _ _ ho, realized_line E hw hJ] at h
  exact (show (DefinedOrd E W F) = _ from
    funext fun _ => propext (iff_represents hw hF ho hJ)) ▸ h

public theorem result [Curve.ThetaAPI] : DefinedOrdAPI where
  pull_line_incl E _ _ h t J _ ho := incline E h t J ho
  iff_represents := fun hw hF ho _ hJ => iff_represents hw hF ho hJ
  iff_represents_rel := fun hw hF ho _ hJ => iff_rel hw hF ho hJ
  mono := mono
  zero := zero
  one := one
  add := add
  smul := smul
  mul := mul
  pull := pull
  definedOrd_markZ := markZ
  definedOrd_markX := markX
  definedOrd_markY := markY
  span _ _ _ hw hF ho := (descends hw hF ho).1
  projection _ _ _ hw hF ho := (descends hw hF ho).2

end DefinedProof
end OAI.NumberTheory.BSD.AG
