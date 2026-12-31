module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates

import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

/-!
# Rational domains
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Langlands

open Set Langlands.TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (K A) in
include K in
lemma isTest : IsTest A := ⟨fun {_} => (powerBounded_iff K _).mpr, fun {_} => Berk.isUnit K⟩

namespace IsDom

variable {U : Set (Berk A)} {f : A →ₐ[K] B}

lemma ext (h : IsDom U f) {g g' : B →ₐ[K] C} (he : g.comp f = g'.comp f) : g = g' :=
  h.ext_test (isTest K _) (continuous _) (continuous _) he

lemma exists_lift (h : IsDom U f) (g : A →ₐ[K] C) (hg : ∀ x, Berk.map g x ∈ U) :
    ∃ l : B →ₐ[K] C, l.comp f = g :=
  (h.factor (isTest K _) g (continuous _) hg).exists.imp fun _ h => h.2

def lift (h : IsDom U f) (g : A →ₐ[K] C) (hg : ∀ x, Berk.map g x ∈ U) :
    B →ₐ[K] C := (h.exists_lift g hg).choose

lemma lift_comp (h : IsDom U f) (g : A →ₐ[K] C) (hg : ∀ x, Berk.map g x ∈ U) :
    (h.lift g hg).comp f = g := (h.exists_lift g hg).choose_spec


@[simp] lemma lift_apply (h : IsDom U f) (g : A →ₐ[K] C) (hg : ∀ x, Berk.map g x ∈ U)
    (a : A) : h.lift g hg (f a) = g a := DFunLike.congr_fun (h.lift_comp g hg) _

lemma subdomain (h : IsDom U f) {V : Set (Berk A)} {g : A →ₐ[K] C} (k : IsDom V g)
    (hvu : V ⊆ U) : ∃ l : B →ₐ[K] C, l.comp f = g ∧ IsDom (Berk.map f ⁻¹' V) l := by
  obtain ⟨l,rfl⟩ := h.exists_lift g (fun x => hvu (k.mem x))
  exact ⟨_,rfl,k.of_comp h⟩

def equiv (h : IsDom U f) {g : A →ₐ[K] C} (k : IsDom U g) : B ≃ₐ[K] C :=
  .ofAlgHom (h.lift g k.mem) (k.lift f h.mem)
    (k.ext (by rw [AlgHom.comp_assoc, k.lift_comp, h.lift_comp]; rfl))
    (h.ext (by rw [AlgHom.comp_assoc, h.lift_comp, k.lift_comp]; rfl))

@[simp] lemma equiv_apply (h : IsDom U f) {g : A →ₐ[K] C} (k : IsDom U g) (a : A) :
    h.equiv k (f a) = g a := h.lift_apply g k.mem a

lemma equiv_symm (h : IsDom U f) {g : A →ₐ[K] C} (k : IsDom U g) :
    (h.equiv k).symm = k.equiv h := rfl

lemma bijective (h : IsDom univ f) : Function.Bijective f := by
  have := (IsDom.id.equiv h).bijective
  convert this using 1
  exact funext fun a => (equiv_apply IsDom.id h a).symm

end IsDom


variable {ι : Type} [Finite ι]

/-- Simultaneous rational inequalities. -/
def rat (a d : ι → A) : Set (Berk A) := {x | ∀ i, x (a i) ≤ x (d i)}

variable (K) in
private lemma exists_rat
    (a d : ι → A) (hd : ∀ x ∈ rat a d, ∀ i, x (d i) ≠ 0) :
    ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B) (q : TateAlg ι A →ₐ[K] B),
      IsDom (rat a d) f ∧ Function.Surjective q ∧
      (∀ b, q (algebraMap A _ b) = f b) ∧
      RingHom.ker q = Ideal.span (Set.range fun i =>
        X i * algebraMap A _ (d i) - algebraMap A _ (a i)) := by
  let c := IsScalarTower.toAlgHom K A (TateAlg ι A)
  let r (i) := X i * c (d i) - c (a i)
  let I := Ideal.span (range r)
  have := isClosed K I
  let q := Ideal.Quotient.mkₐ K I
  let f := q.comp c
  let z i := q (X i)
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hz : Generates f z := ⟨q,qs,fun _ => rfl,fun _ => rfl⟩
  have he (i) : z i * f (d i) = f (a i) := by
    apply sub_eq_zero.mp
    simpa [r,z,f] using show q (r i) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_range_self _))
  refine ⟨AffinoidAlg.of K _,f,q, ?_, qs, fun _ => rfl, Ideal.mk_ker⟩
  change IsDom _ f
  constructor
  · intro y i
    rw [Berk.map_apply, Berk.map_apply, ← he, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg y _) ((hz.power i).le y)
  intro T _ _ _ _ ht g hg hm
  have hu (i) : IsUnit (g (d i)) := ht.unit fun x => hd _ (hm x) i
  choose t ht' using fun i => (hu i).dvd (a := g (a i))
  have hp (i) : PowerBounded (t i) := by
    apply ht.power
    intro x
    have hx : 0 < x (g (d i)) :=
      lt_of_le_of_ne' (apply_nonneg x _) (hd _ (hm x) i)
    rw [← mul_le_mul_iff_right₀ hx, mul_one, ← map_mul, ← ht']
    exact hm x i
  let l := aeval g t (g.bound_of_continuous hg) hp
  have hr : I ≤ RingHom.ker l := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change l (r i) = 0
    simp [l,c,r,ht',mul_comm]
  let j := Ideal.Quotient.liftₐ I l (fun _ ha => hr ha)
  have jc : Continuous j := continuous_surjective q qs j (show Continuous l from continuous_aeval ..)
  have je (a) : j (f a) = g a := by
    change l (c a) = _
    simp [l,c]
  refine ⟨j, ⟨jc, DFunLike.ext _ _ je⟩, ?_⟩
  rintro k ⟨kc,ke⟩
  have ke' (a) : k (f a) = g a := DFunLike.congr_fun ke _
  refine hz.ext_cont kc jc (fun b => by rw [je,ke']) (fun i => ?_)
  apply (hu i).mul_right_cancel
  calc
    _ = g (a i) := by rw [← ke', ← map_mul, he, ke']
    _ = _ := by rw [← je, ← he, map_mul, je]

variable (K) in
lemma isRegion_rat (a d : ι → A) (hd : ∀ x ∈ rat a d, ∀ i, x (d i) ≠ 0) :
    IsRegion K (rat a d) := by
  obtain ⟨B,f,_,hf,-⟩ := exists_rat K a d hd
  exact hf.isRegion

lemma IsDom.rat_presentation {a d : ι → A} {f : A →ₐ[K] B}
    (h : IsDom (rat a d) f) (hd : ∀ x ∈ rat a d, ∀ i, x (d i) ≠ 0) :
    ∃ q : TateAlg ι A →ₐ[K] B,
      Function.Surjective q ∧ (∀ b, q (algebraMap A _ b) = f b) ∧
      RingHom.ker q = Ideal.span (Set.range fun i =>
        X i * algebraMap A _ (d i) - algebraMap A _ (a i)) := by
  obtain ⟨C,g,q,k,qs,qf,qk⟩ := exists_rat K a d hd
  refine ⟨(k.equiv h).toAlgHom.comp q, (k.equiv h).surjective.comp qs,
    by simp [qf], Eq.trans ?_ qk⟩
  ext p
  simp

lemma IsDom.rat_generates {a d : ι → A} {f : A →ₐ[K] B}
    (h : IsDom (rat a d) f) (hd : ∀ x ∈ rat a d, ∀ i, x (d i) ≠ 0) :
    ∃ z : ι → B, Generates f z ∧ ∀ i, z i * f (d i) = f (a i) := by
  obtain ⟨q,qs,qf,qk⟩ := h.rat_presentation hd
  refine ⟨fun i => q (X i), ⟨q,qs,qf,fun _ => rfl⟩, fun i => ?_⟩
  rw [← qf, ← qf (a i), ← sub_eq_zero, ← map_mul, ← map_sub, ← RingHom.mem_ker, qk]
  exact Ideal.subset_span (mem_range_self i)


section Laurent

variable (s t : Finset A)

def laurent : Set (Berk A) :=
  {x | (∀ a ∈ s, x a ≤ 1) ∧ ∀ b ∈ t, 1 ≤ x b}

def laurentLT : Set (Berk A) :=
  {x | (∀ a ∈ s, x a < 1) ∧ ∀ b ∈ t, 1 < x b}

section
omit [IsUltrametricDist A] [CompleteSpace A]

lemma laurentLT_subset : laurentLT s t ⊆ laurent s t :=
  fun _ h => ⟨fun a ha => (h.1 a ha).le, fun b hb => (h.2 b hb).le⟩

lemma isOpen_laurentLT : IsOpen (laurentLT s t) := by
  simp only [laurentLT, ofPred_and, ofPred_forall]
  exact (isOpen_biInter_finset (fun a _ => isOpen_lt (Berk.continuous_eval a) continuous_const)).inter
    (isOpen_biInter_finset (fun a _ => isOpen_lt continuous_const (Berk.continuous_eval a)))

lemma laurent_mem_nhds {x : Berk A} (hx : x ∈ laurentLT s t) :
    laurent s t ∈ nhds x :=
  Filter.mem_of_superset ((isOpen_laurentLT s t).mem_nhds hx) (laurentLT_subset s t)

private def laurA : s ⊕ t → A := Sum.elim Subtype.val (fun _ => 1)
private def laurD : s ⊕ t → A := Sum.elim (fun _ => 1) Subtype.val

private lemma laur_eq : laurent s t = rat (laurA s t) (laurD s t) := by
  ext
  simp [laurent,rat,laurA,laurD]


private lemma laur_ne : ∀ x ∈ rat (laurA s t) (laurD s t), ∀ i, x (laurD s t i) ≠ 0 := by
  rw [← laur_eq]
  rintro x hx (i|i)
  · simp [laurD]
  · exact (zero_lt_one.trans_le (hx.2 i i.prop)).ne'

end

variable (K) in
lemma isRegion_laurent : IsRegion K (laurent s t) := by
  rw [laur_eq]
  exact isRegion_rat K _ _ (laur_ne s t)

lemma IsDom.laurent_generates {f : A →ₐ[K] B} (h : IsDom (laurent s t) f) :
    ∃ z : t → B, Generates f (Sum.elim (fun a : s => f a) z) ∧
      ∀ b : t, z b * f b = 1 := by
  rw [laur_eq] at h
  obtain ⟨y,hy,he⟩ := h.rat_generates (laur_ne s t)
  refine ⟨fun b => y (.inr b), ?_, fun b => by simpa [laurD, laurA] using he (.inr b)⟩
  convert hy using 1
  ext (a|b)
  · simpa [laurD, laurA] using (he (.inl a)).symm
  · rfl

end Laurent


section Basis

variable (K) {x y : Berk A}

include K

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]
lemma exists_sep {a : A} (h : x a < y a) : ∃ b, x b < 1 ∧ 1 < y b := by
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hr0 := lt_of_le_of_lt (apply_nonneg x a) hr
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hc0 := zero_lt_one.trans hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ ((one_lt_div hr0).mpr hr')
  rw [div_pow, lt_div_iff₀ (pow_pos hr0 n)] at hn
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (pow_pos hr0 n) hc
  refine ⟨algebraMap K A ((c ^ (k+1))⁻¹) * a^n, ?_, ?_⟩
  · rw [map_mul, x.apply_algebraMap K, norm_inv, norm_zpow, map_pow, inv_mul_lt_iff₀
        (zpow_pos hc0 _), mul_one]
    exact (pow_le_pow_left₀ (apply_nonneg x a) hr.le _).trans_lt hk'
  · rw [map_mul, y.apply_algebraMap K, norm_inv, norm_zpow, map_pow, lt_inv_mul_iff₀
        (zpow_pos hc0 _), mul_one, add_comm, zpow_add₀ hc0.ne', zpow_one]
    exact (mul_le_mul_of_nonneg_left hk hc0.le).trans_lt hn

private lemma exists_sep_set {V : Set (Berk A)} (h : IsCompact V) (hx : x ∉ V) :
    ∃ s t, x ∈ laurentLT s t ∧ V ⊆ (laurent s t)ᶜ := by
  classical
  refine h.induction_on ⟨∅,∅,by simp [laurentLT], empty_subset _⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨s,t,hx,ht⟩
    exact ⟨s,t,hx,h.trans ht⟩
  · rintro _ _ ⟨s,t,hx,hv⟩ ⟨s',t',hx',hv'⟩
    refine ⟨s ∪ s', t ∪ t', ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · exact (Finset.mem_union.mp ha).elim (hx.1 a) (hx'.1 a)
    · exact (Finset.mem_union.mp ha).elim (hx.2 a) (hx'.2 a)
    rintro z (hz | hz) he
    · exact hv hz ⟨fun a ha => he.1 a (by simp [ha]), fun a ha => he.2 a (by simp [ha])⟩
    · exact hv' hz ⟨fun a ha => he.1 a (by simp [ha]), fun a ha => he.2 a (by simp [ha])⟩
  · intro y hy
    obtain ⟨a,ha⟩ : ∃ a, x a ≠ y a := by
      by_contra! he
      exact hx ((Berk.ext he).symm ▸ hy)
    rcases ha.lt_or_gt with h | h
    · obtain ⟨b,hx,hy⟩ := exists_sep K h
      exact ⟨{z | 1 < z b}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const (Berk.continuous_eval b)).mem_nhds hy),
        {b}, ∅, by simpa [laurentLT],
        fun z hz he => not_lt.mpr (he.1 b (by simp)) hz⟩
    · obtain ⟨b,hy,hx⟩ := exists_sep K h
      exact ⟨{z | z b < 1}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (Berk.continuous_eval b) continuous_const).mem_nhds hy),
        ∅, {b}, by simpa [laurentLT],
        fun z hz he => not_lt.mpr (he.2 b (by simp)) hz⟩

lemma exists_laurent {U : Set (Berk A)} (hu : U ∈ nhds x) :
    ∃ s t, x ∈ laurentLT s t ∧ laurent s t ⊆ U := by
  obtain ⟨V,hvu,hv,hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨s,t,hx',hst⟩ := exists_sep_set K hv.isClosed_compl.isCompact (show x ∉ Vᶜ from fun hn => hn hx)
  exact ⟨s,t,hx',(compl_subset_compl.mp hst).trans hvu⟩

end Basis

variable (K) in
lemma exists_region {x : Berk A} {U : Set (Berk A)} (hu : U ∈ nhds x) :
    ∃ V ∈ nhds x, IsRegion K V ∧ V ⊆ U := by
  obtain ⟨s,t,hx,hst⟩ := exists_laurent K hu
  exact ⟨_,laurent_mem_nhds _ _ hx,isRegion_laurent K _ _,hst⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
