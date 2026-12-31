module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational

import OAI.AlgebraicGeometry.Langlands.Affinoid.TwoVar

/-!
# Binary Tate acyclicity for a principal cut
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]
  {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
    [CompleteSpace D] [Affinoid K D]

def plus (a : A) : Set (Berk A) := {x | x a ≤ 1}
def minus (a : A) : Set (Berk A) := {x | 1 ≤ x a}

variable (K)

section
omit [IsUltrametricDist A] [CompleteSpace A]
private lemma plus_eq (a : A) : plus a = rat (fun _ : Unit => a) (fun _ => 1) := by
  simp [plus, rat]
private lemma minus_eq (a : A) : minus a = rat (fun _ : Unit => 1) (fun _ => a) := by
  simp [minus, rat]
private lemma ane (a : A) (x) (hx : x ∈ rat (fun _ : Unit => 1) (fun _ => a)) : x a ≠ 0 := by
  rw [← minus_eq] at hx
  exact (zero_lt_one.trans_le hx).ne'

private def num (a : A) : Bool → A | true => a | false => 1
private def den (a : A) : Bool → A | true => 1 | false => a
private lemma inter_eq (a : A) : plus a ∩ minus a = rat (num a) (den a) := by
  ext
  simp [plus, minus, rat, num, den, and_comm]
private lemma dne (a : A) (x) (hx : x ∈ rat (num a) (den a)) (i) : x (den a i) ≠ 0 := by
  rw [← inter_eq] at hx
  cases i
  · exact (zero_lt_one.trans_le hx.2).ne'
  · simp [den]
end

lemma isRegion_plus (a : A) : IsRegion K (plus a) := by
  rw [plus_eq]
  exact isRegion_rat K _ _ (by simp)

lemma isRegion_minus (a : A) : IsRegion K (minus a) := by
  rw [minus_eq]
  exact isRegion_rat K _ _ (fun x hx _ => ane a x hx)

lemma isRegion_binary (a : A) : IsRegion K (plus a ∩ minus a) := by
  rw [inter_eq]
  exact isRegion_rat K _ _ (dne a)

variable {K}

private lemma range_unit {α : Type} (f : Unit → α) : Set.range f = {f ()} :=
  Set.ext fun _ => ⟨by rintro ⟨⟨⟩,rfl⟩; rfl, by rintro rfl; exact Set.mem_range_self ()⟩

private lemma range_bool {α : Type} (f : Bool → α) : Set.range f = {f true, f false} := by
  ext
  simp [or_comm]

lemma IsDom.plus_presentation {a : A} {f : A →ₐ[K] B} (h : IsDom (plus a) f) :
    ∃ q : TateAlg Unit A →ₐ[K] B, Function.Surjective q ∧
      (∀ b, q (algebraMap A _ b) = f b) ∧ RingHom.ker q = Ideal.span {X () - algebraMap A _ a} := by
  rw [plus_eq] at h
  obtain ⟨q,qs,qf,qk⟩ := h.rat_presentation (by simp)
  exact ⟨q,qs,qf,by simpa [range_unit] using qk⟩

lemma IsDom.minus_presentation {a : A} {f : A →ₐ[K] B} (h : IsDom (minus a) f) :
    ∃ q : TateAlg Unit A →ₐ[K] B, Function.Surjective q ∧
      (∀ b, q (algebraMap A _ b) = f b) ∧ RingHom.ker q = Ideal.span {X () * algebraMap A _ a - 1} := by
  rw [minus_eq] at h
  obtain ⟨q,qs,qf,qk⟩ := h.rat_presentation (fun x hx _ => ane a x hx)
  exact ⟨q,qs,qf,by simpa [range_unit] using qk⟩


private lemma compat {U} {f : A →ₐ[K] B} (hf : IsDom U f) (i : B →ₐ[K] D)
    {p : TateAlg Unit A →ₐ[K] B} (ps : Function.Surjective p)
    (pf : ∀ a, p (algebraMap A _ a) = f a)
    {q : TateAlg Bool A →ₐ[K] D} (qi : ∀ a, q (algebraMap A _ a) = (i.comp f) a)
    (b : Bool) {u} (pk : RingHom.ker p = Ideal.span {u})
    (hu : side K A b u ∈ RingHom.ker q) (v) :
    q (side K A b v) = i (p v) := by
  have hle : RingHom.ker p ≤ RingHom.ker (q.comp (side K A b)) := by
    rw [pk, Ideal.span_singleton_le_iff_mem]
    exact hu
  have e := p.liftOfSurjective_comp ps (q.comp (side K A b)) hle
  generalize p.liftOfSurjective ps (q.comp (side K A b)) hle = j at e
  have : j = i := hf.ext (DFunLike.ext _ _ fun a => by
    simpa [pf,qi] using DFunLike.congr_fun e (algebraMap A _ a))
  subst j
  exact DFunLike.congr_fun e.symm v

/-- The two gluing/splitting conclusions. -/
lemma binary {a : A} {f : A →ₐ[K] B} {g : A →ₐ[K] C}
    (hf : IsDom (plus a) f) (hg : IsDom (minus a) g)
    (i : B →ₐ[K] D) (j : C →ₐ[K] D) (h : i.comp f = j.comp g)
    (hd : IsDom (plus a ∩ minus a) (i.comp f)) :
    (∀ b c, i b = j c → ∃ x, f x = b ∧ g x = c) ∧
      (∀ d, ∃ b c, i b - j c = d) := by
  obtain ⟨p,ps,pf,pk⟩ := hf.plus_presentation
  obtain ⟨m,ms,mg,mk⟩ := hg.minus_presentation
  rw [inter_eq] at hd
  obtain ⟨q,qs,qi,qk⟩ := hd.rat_presentation (dne a)
  simp only [range_bool,num,den,map_one,mul_one] at qk
  have hx : X true - algebraMap A _ a ∈ RingHom.ker q := by
    rw [qk]; exact Ideal.subset_span (by simp)
  have hy : X false * algebraMap A _ a - 1 ∈ RingHom.ker q := by
    rw [qk]; exact Ideal.subset_span (by simp)
  have he := compat hf i ps pf qi true pk (by simpa using hx)
  rw [h] at qi
  have he' := compat hg j ms mg qi false mk (by simpa using hy)
  constructor
  · intro b c hbc
    obtain ⟨u,rfl⟩ := ps b
    obtain ⟨v,rfl⟩ := ms c
    obtain ⟨x,h1,h2⟩ := side_glue K a u v (by
      rw [← qk, RingHom.mem_ker, map_sub, he, he', hbc, sub_self])
    refine ⟨x,?_,?_⟩
    · symm
      rwa [← pf, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, pk,
        Ideal.mem_span_singleton]
    · symm
      rwa [← mg, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, mk,
        Ideal.mem_span_singleton]
  · intro d
    obtain ⟨r,rfl⟩ := qs d
    have hx' : q (X true) * q (X false) = 1 := by
      rw [RingHom.mem_ker,map_sub,sub_eq_zero] at hx
      rw [mul_comm,hx]
      simpa [sub_eq_zero] using hy
    obtain ⟨u,v,hu⟩ := side_sum K q hx' r
    exact ⟨p u,-m (X () * v), by
      rw [map_neg, sub_neg_eq_add, ← he, ← he', map_mul (side _ _ _), side_X, map_mul q, hu]⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
