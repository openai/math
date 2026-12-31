module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import Mathlib.Algebra.Ring.Idempotent

import OAI.AlgebraicGeometry.Langlands.Affinoid.Binary
import OAI.AlgebraicGeometry.Langlands.Affinoid.DomainFlat
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-!
# Clopens and idempotents
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

/-- `e` is the idempotent corresponding to the clopen set `U`. -/
structure Indicator (U : Set (Berk A)) (e : A) : Prop where
  idem : IsIdempotentElem e
  mem : ∀ x, x ∈ U ↔ x e ≠ 0

namespace Indicator

variable {U V : Set (Berk A)} {e e' : A}

lemma map (h : Indicator U e) (f : A →ₐ[K] B) :
    Indicator (Berk.map f ⁻¹' U) (f e) :=
  ⟨h.idem.map f, fun _ => h.mem _⟩

section
omit [IsUltrametricDist A] [CompleteSpace A]

lemma univ : Indicator univ (1 : A) := ⟨.one, by simp⟩
lemma empty : Indicator ∅ (0 : A) := ⟨.zero, by simp⟩

lemma compl (h : Indicator U e) : Indicator Uᶜ (1 - e) := by
  refine ⟨h.idem.one_sub, fun x => ?_⟩
  rw [mem_compl_iff,h.mem,not_not]
  constructor
  · intro hx hx'
    have := map_add_le_add x (1-e) e
    norm_num [hx,hx'] at this
  · intro hx
    have : x (1 - e) * x e = 0 := by rw [← map_mul, sub_mul, h.idem.eq, one_mul, sub_self, map_zero]
    exact (mul_eq_zero.mp this).resolve_left hx

lemma inter (h : Indicator U e) (h' : Indicator V e') : Indicator (U ∩ V) (e * e') :=
  ⟨h.idem.mul h'.idem, fun _ => by rw [mem_inter_iff,h.mem,h'.mem,map_mul,mul_ne_zero_iff]⟩

lemma isOpen (h : Indicator U e) : IsOpen U := by
  have : U = {x | x e ≠ 0} := Set.ext h.mem
  exact this.symm ▸ isOpen_ne_fun (Berk.continuous_eval e) continuous_const

lemma isClopen (h : Indicator U e) : IsClopen U :=
  ⟨isOpen_compl_iff.mp h.compl.isOpen,h.isOpen⟩
end

variable (K)
include K

lemma eq_one (h : Indicator Set.univ e) : e = 1 :=
  (Berk.isUnit K (fun x => (h.mem x).mp trivial)).mul_left_cancel (by rw [h.idem.eq,mul_one])

lemma eq_zero (h : Indicator ∅ e) : e = 0 := by
  have hc := h.compl
  rw [compl_empty] at hc
  simpa using hc.eq_one K

lemma mul (h : Indicator U e) (h' : Indicator V e') (hs : U ⊆ V) :
    e * e' = e := by
  have hh := h.inter h'.compl
  rw [show U ∩ Vᶜ = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2 (hs hx.1)] at hh
  simpa [mul_sub, sub_eq_zero, eq_comm] using hh.eq_zero K

lemma unique (h : Indicator U e) (h' : Indicator U e') : e = e' := by
  calc
    e = e * e' := (h.mul K h' Subset.rfl).symm
    _ = e' := by rw [mul_comm]; exact h'.mul K h Subset.rfl

end Indicator

private lemma binary_ext {a : A} {f : A →ₐ[K] B} {g : A →ₐ[K] C}
    (hf : IsDom (plus a) f) (hg : IsDom (minus a) g) {e e' : A}
    (he : f e = f e') (he' : g e = g e') : e = e' := by
  apply sub_eq_zero.mp
  refine eq_zero_of_cover K _ fun x => ?_
  rcases le_total (x a) 1 with h|h
  · exact ⟨AffinoidAlg.of K B,f,_,h,hf,by rw [map_sub,he,sub_self]⟩
  · exact ⟨AffinoidAlg.of K C,g,_,h,hg,by rw [map_sub,he',sub_self]⟩

private lemma binary_indicator {U : Set (Berk A)} {a : A} {f : A →ₐ[K] B} {g : A →ₐ[K] C}
    (hf : IsDom (plus a) f) (hg : IsDom (minus a) g)
    (h : ∃ b, Indicator (Berk.map f ⁻¹' U) b)
    (h' : ∃ c, Indicator (Berk.map g ⁻¹' U) c) :
    ∃ e, Indicator U e := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := h'
  obtain ⟨D,l,hl⟩ := isRegion_binary K a
  obtain ⟨i,rfl,-⟩ := hf.subdomain hl inter_subset_left
  obtain ⟨j,he,-⟩ := hg.subdomain hl inter_subset_right
  have hci : Indicator (Berk.map (j.comp g) ⁻¹' U) (j c) := hc.map j
  rw [he] at hci
  obtain ⟨e,rfl,rfl⟩ := (binary hf hg i j he.symm hl).1 b c ((hb.map i).unique K hci)
  refine ⟨e,binary_ext hf hg (by rw [map_mul]; exact hb.idem) (by rw [map_mul]; exact hc.idem),
    fun x => ?_⟩
  rcases le_total (x a) 1 with h|h
  · obtain ⟨y,rfl⟩ := hf.surj h
    exact hb.mem y
  · obtain ⟨y,rfl⟩ := hg.surj h
    exact hc.mem y

private def separates (a : A) (x y : Berk A) :=
  x a < 1 ∧ 1 < y a ∨ y a < 1 ∧ 1 < x a

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
private lemma ind (s : List A) (f : A →ₐ[K] B) (U : Set (Berk B))
    (h : ∀ x ∈ U, ∀ y ∉ U, ∃ a ∈ s, separates (f a) x y) :
    ∃ e, Indicator U e := by
  induction s generalizing B with
  | nil =>
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨_, .empty⟩
    · have : U = univ := eq_univ_iff_forall.mpr (by simpa using h x hx)
      rw [this]; exact ⟨_, .univ⟩
  | cons a s ih =>
    obtain ⟨P,i,hi⟩ := isRegion_plus K (f a)
    obtain ⟨M,j,hj⟩ := isRegion_minus K (f a)
    refine binary_indicator hi hj (ih (i.comp f) _ ?_) (ih (j.comp f) _ ?_)
    · intro x hx y hy
      obtain ⟨b,hb,hb'⟩ := h (Berk.map i x) hx (Berk.map i y) hy
      rcases List.mem_cons.mp hb with rfl|hb
      · exact (hb'.elim (fun e => e.2.not_ge (hi.mem y)) (fun e => e.2.not_ge (hi.mem x))).elim
      exact ⟨b,hb,hb'⟩
    · intro x hx y hy
      obtain ⟨b,hb,hb'⟩ := h (Berk.map j x) hx (Berk.map j y) hy
      rcases List.mem_cons.mp hb with rfl|hb
      · exact (hb'.elim (fun e => e.1.not_ge (hj.mem x)) (fun e => e.1.not_ge (hj.mem y))).elim
      exact ⟨b,hb,hb'⟩

variable (K) {U : Set (Berk A)}

include K in
lemma exists_indicator (hu : IsClopen U) : ∃ e, Indicator U e := by
  let V (a : A) : Set (Berk A × Berk A) := {p | separates a p.1 p.2}
  have hv (a) : IsOpen (V a) := by
    unfold V separates
    rw [ofPred_or,ofPred_and,ofPred_and]
    have hx := (Berk.continuous_eval a).comp (continuous_fst (Y := Berk A))
    have hy := (Berk.continuous_eval a).comp (continuous_snd (X := Berk A))
    exact ((isOpen_lt hx continuous_const).inter (isOpen_lt continuous_const hy)).union
      ((isOpen_lt hy continuous_const).inter (isOpen_lt continuous_const hx))
  have hs : U ×ˢ Uᶜ ⊆ ⋃ a, V a := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨b,hb⟩ : ∃ b, x b ≠ y b := by
      by_contra! h
      exact hy ((Berk.ext h) ▸ hx)
    rcases hb.lt_or_gt with h|h
    · obtain ⟨a,ha⟩ := exists_sep K h
      exact mem_iUnion.mpr ⟨a, Or.inl ha⟩
    · obtain ⟨a,ha⟩ := exists_sep K h
      exact mem_iUnion.mpr ⟨a, Or.inr ha⟩
  obtain ⟨s,hs⟩ := (hu.isClosed.isCompact.prod hu.compl.isClosed.isCompact).elim_finite_subcover V hv hs
  refine ind s.toList (.id K A) U fun x hx y hy => ?_
  simpa [V] using hs (show (x,y) ∈ U ×ˢ Uᶜ from ⟨hx,hy⟩)

lemma isRegion_clopen (hu : IsClopen U) : IsRegion K U := by
  obtain ⟨e,h⟩ := exists_indicator K hu
  have : U = minus e := by
    ext x
    rw [h.mem]
    have : x e * x e = x e := by rw [← map_mul,h.idem.eq]
    change _ ↔ 1 ≤ x e
    exact ⟨fun hx => (mul_left_cancel₀ hx ((mul_one _).trans this.symm)).le,
      fun hx => (zero_lt_one.trans_le hx).ne'⟩
  rw [this]
  exact isRegion_minus K e

variable {K} {f : A →ₐ[K] B}

lemma IsDom.map_indicator (hf : IsDom U f) {e} (h : Indicator U e) : f e = 1 := by
  have hh := h.map f
  rw [show Berk.map f ⁻¹' U = univ from eq_univ_of_forall hf.mem] at hh
  exact hh.eq_one K

lemma IsDom.quot_indicator (hf : IsDom U f) {e} (h : Indicator U e) :
    Function.Surjective f ∧ RingHom.ker f = Ideal.span {1 - e} := by
  let I := Ideal.span {1 - e}
  have := Affinoid.isClosed K I
  have hi : I ≤ RingHom.ker f := by
    rw [show I = _ from rfl, Ideal.span_singleton_le_iff_mem]
    simp [hf.map_indicator h]
  let q := Ideal.Quotient.mkₐ K I
  have he : q e = 1 := by
    have : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub,map_one,sub_eq_zero] at this
    exact this.symm
  obtain ⟨l,hl⟩ := hf.exists_lift q (fun x => (h.mem _).mpr (by simp [he]))
  constructor
  · let g := Ideal.Quotient.liftₐ I f (fun _ ha => hi ha)
    have hg : g.comp l = .id _ _ := hf.ext (by rw [AlgHom.comp_assoc,hl]; ext; rfl)
    intro b
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (l b)
    exact ⟨a,(congrArg g ha).trans (DFunLike.congr_fun hg b)⟩
  · refine le_antisymm (fun a ha => ?_) hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    rw [←hl, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

lemma IsDom.surjective_clopen (hf : IsDom U f) (hu : IsClopen U) :
    Function.Surjective f :=
  (hf.quot_indicator (exists_indicator K hu).choose_spec).1

end OAI.AlgebraicGeometry.Langlands.Affinoid
