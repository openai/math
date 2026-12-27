module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Test
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The unramified test and bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

/-- Complete DVR with residue field k and uniformizer p. -/
structure Frame (p : Nat.Primes) (k : Type) [Field k] where
  W : Type
  [ring : CommRing W]
  [domain : IsDomain W]
  [dvr : IsDiscreteValuationRing W]
  [regular : Regular p W]
  [complete : Complete p W]
  red : W →+* k
  surj : Function.Surjective red
  ker (x) : red x = 0 ↔ (p : W) ∣ x

attribute [instance] Frame.ring Frame.domain Frame.dvr Frame.regular Frame.complete

variable {p : Nat.Primes} {k : Type} [Field k]

namespace Frame

variable (F : Frame p k)

lemma red_p : F.red p = 0 := (F.ker _).mpr dvd_rfl

abbrev test : Test p where
  R := F.W
  S := k
  red := F.red
  surj := F.surj
  p_zero := by simpa using F.red_p
  dp {x} hx := by
    have : RingHom.ker F.red ≤ pdIdeal p (RingHom.ker F.red) := fun {x} hx =>
      let ⟨y,e⟩ := (F.ker x).mp hx
      e.symm ▸ (pdIdeal _ _).mul_mem_right y (p_mem_pdIdeal F.red_p)
    exact (this hx).2

lemma ker_ideal : RingHom.ker F.red = pIdeal p F.W := by
  ext
  rw [pIdeal,Ideal.mem_span_singleton]
  exact F.ker _

lemma maximal : IsLocalRing.maximalIdeal F.W = pIdeal p F.W := by
  rw [← F.ker_ideal]
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective F.red F.surj)).symm

lemma unit {x : F.W} (hx : F.red x ≠ 0) : IsUnit x := by
  rw [← not_not (a := IsUnit _)]
  change x ∉ IsLocalRing.maximalIdeal F.W
  rw [maximal,← F.ker_ideal]
  exact hx

lemma irreducible : Irreducible (p : F.W) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr F.maximal

lemma torsionFree {M : Type*} [AddCommGroup M] [Module F.W M]
    (h : IsSMulRegular M (p : F.W)) : Module.IsTorsionFree F.W M where
  isSMulRegular r hr := by
    obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hr.ne_zero F.irreducible
    exact (u.isUnit.isSMulRegular M).mul (h.pow n)

lemma flat {A : Test p} (i : F.test.Hom A) : Test.Flat i := by
  let := i.r.toAlgebra
  have : Module.IsTorsionFree F.W A.R := by
    apply F.torsionFree
    intro x y he
    simp only [Algebra.smul_def,map_natCast] at he
    exact (Regular.isRegular _ _).left he
  exact inferInstanceAs (Module.Flat F.W A.R)

end Frame

/-- Elements and coefficient functionals giving finite expansions modulo p. -/
structure Coeffs {A B : Test p} (f : A.Hom B) where
  I : Type
  b : I → B.R
  π : I → B.R →+ A.R
  linear i : Test.Linear f (π i)
  same i : π i (b i) = 1
  diff {i j} : i ≠ j → π i (b j) = 0
  span (x : B.R) : ∃ (s : Finset I) (c : I → A.R),
    (p:B.R) ∣ x - ∑ i ∈ s, f.r (c i) * b i

namespace Frame

open Module
variable {F : Frame p k}
variable {A : Test p}

private structure Family (f : F.test.Hom A) where
  I : Type
  b : I → A.R
  span (x : A.R) : ∃ (s : Finset I) (c : I → F.W),
    (p : A.R) ∣ x - ∑ i ∈ s, f.r (c i) * b i
  ind (s : Finset I) (c : I → F.W) :
    (p : A.R) ∣ ∑ i ∈ s, f.r (c i) * b i → ∀ i ∈ s, (p : F.W) ∣ c i

private lemma family (f : F.test.Hom A) : Nonempty (Family f) := by
  let q := Ideal.Quotient.mk (pIdeal p A.R)
  have hq x : q x = 0 ↔ (p : A.R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let : Algebra k (A.R ⧸ pIdeal p A.R) :=
    (RingHom.liftOfSurjective F.red F.surj
      ⟨q.comp f.r,fun x hx => (hq _).mpr (by
        simpa using map_dvd f.r ((F.ker x).mp hx))⟩).toAlgebra
  have hqr x : q (f.r x) = algebraMap _ _ (F.red x) :=
    by symm; apply RingHom.liftOfSurjective_comp_apply
  let b := Module.Free.chooseBasis k (A.R ⧸ pIdeal p A.R)
  choose c hc using fun i => (show Function.Surjective q from Ideal.Quotient.mk_surjective) (b i)
  refine ⟨_,c,?_,?_⟩
  · intro x
    choose a ha using fun i => F.surj (b.repr (q x) i)
    refine ⟨(b.repr (q x)).support,a,(hq _).mp ?_⟩
    simp only [map_sub,map_sum,map_mul,hqr,hc,ha, ← Algebra.smul_def]
    exact sub_eq_zero.mpr (b.linearCombination_repr _).symm
  · intro s d h i hi
    rw [← hq] at h
    simp only [map_sum,map_mul,hqr,hc,← Algebra.smul_def] at h
    apply (F.ker _).mp
    exact linearIndependent_iff'.mp b.linearIndependent s (F.red ∘ d) h i hi

lemma coeffs (f : F.test.Hom A) : Nonempty (Coeffs f) := by
  classical
  obtain ⟨b⟩ := family f
  let := f.r.toAlgebra
  let g := Finsupp.linearCombination F.W b.b
  have smul (a : F.W) c : g (a • c) = f.r a * g c :=
    (map_smul ..).trans (Algebra.smul_def ..)
  have ind' (s : Finset b.I) (c : b.I → F.W) (n : ℕ) :
      (p:A.R)^n ∣ ∑ i ∈ s, f.r (c i) * b.b i →
      ∀ i ∈ s, (p:F.W)^n ∣ c i := by
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      rintro ⟨x,hx⟩
      choose! d hd using b.ind s c (by rw [hx, mul_assoc]; exact dvd_mul_right ..)
      have hd' : (p:A.R)^n ∣ ∑ i ∈ s, f.r (d i) * b.b i := by
        refine ⟨x,(Regular.isRegular p A.R).left ?_⟩
        change (p:A.R)*_ = (p:A.R)*_
        rw [Finset.mul_sum, ← mul_assoc, ← hx]
        exact Finset.sum_congr rfl fun i hi => by rw [hd i hi,map_mul,map_natCast,mul_assoc]
      exact fun i hi => by rw [hd i hi]; exact mul_dvd_mul_left _ (ih d hd' i hi)
  have ind (c) (n : ℕ) (h : (p:A.R)^n ∣ g c) (i) : (p:F.W)^n ∣ c i := by
    by_cases hi : i ∈ c.support
    · rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
      simp only [Algebra.smul_def] at h
      exact ind' _ _ _ h i hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact dvd_zero _
  have approx (x) (n : ℕ) : ∃ c, (p:A.R)^n ∣ x - g c := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨c,y,h⟩ := ih
      obtain ⟨s,a,z,hz⟩ := b.span y
      refine ⟨c + (p:F.W)^n • ∑ i ∈ s, Finsupp.single i (a i), z, ?_⟩
      rw [map_add, ← sub_sub,h,smul,map_pow,map_natCast, ← mul_sub,pow_succ,mul_assoc,map_sum]
      conv_rhs => rw [← hz]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g,Finsupp.linearCombination_single,Algebra.smul_def]
      rfl
  have pair (x) (n : ℕ) (c d)
      (hc : (p:A.R)^n ∣ x-g c) (hd : (p:A.R)^n ∣ x-g d) (i) :
      (p:F.W)^n ∣ c i - d i :=
    ind (c-d) n (by rw [map_sub,← sub_sub_sub_cancel_left (g d) (g c) x]; exact dvd_sub hd hc) i
  have ex (i x) : ∃ z, ∀ n : ℕ, ∀ c, (p:A.R)^n ∣ x-g c →
      Val.cls p n z = Val.cls p n (c i) := by
    choose d hd using approx x
    obtain ⟨z,hz⟩ := limit p (fun n => d n i) (fun n m h =>
      pair x n _ _ (hd n) ((pow_dvd_pow _ h).trans (hd m)) i)
    refine ⟨z,fun n c hc => ?_⟩
    rw [← (Val.cls_eq ..).mpr (hz n),Val.cls_eq]
    exact pair x _ _ _ (hd n) hc _
  choose π hp using ex
  have add (i x y) : π i (x+y) = π i x + π i y := by
    apply Val.ext_cls p
    intro n
    obtain ⟨c,hc⟩ := approx x n
    obtain ⟨d,hd⟩ := approx y n
    rw [map_add,hp i x n c hc,hp i y n d hd, ← map_add]
    exact hp i _ n (c+d) (by rw [map_add,add_sub_add_comm]; exact dvd_add hc hd)
  have val (i v) : π i (g v) = v i :=
    Val.ext_cls p (fun n => hp _ _ _ _ (by simp))
  have on (i j) : π i (b.b j) = if j=i then 1 else 0 := by
    simpa [g,Finsupp.single_apply] using val i (Finsupp.single j 1)
  refine ⟨b.I,b.b, fun i => ⟨⟨π i, by simpa using val i 0⟩,add i⟩,
    fun i r x => ?_, fun i => (on i i).trans (_root_.ite_eq_left rfl),
    fun e => (on ..).trans (_root_.ite_eq_right (Ne.symm e)), b.span⟩
  apply Val.ext_cls p
  intro n
  obtain ⟨c,hc⟩ := approx x n
  change Val.cls _ _ (π i _) = Val.cls _ _ (_ * π i x)
  rw [Val.cls_mul,hp i x n c hc,← Val.cls_mul]
  exact hp i _ n (r • c) (by rw [smul, ← mul_sub]; exact dvd_mul_of_dvd_right hc _)

lemma section_exists [Nontrivial A.S] (f : F.test.Hom A) :
    ∃ l, Test.Linear f l ∧ l 1 = 1 := by
  obtain ⟨c⟩ := coeffs f
  have : Nonempty c.I := by
    by_contra! he
    obtain ⟨s,z,h⟩ := c.span 1
    rw [show s = ∅ by ext x; exact isEmptyElim x] at h
    have h' : (p:A.S) ∣ 1 := by simpa using map_dvd A.red h
    simp [A.p_zero] at h'
  obtain ⟨i⟩ := this
  exact ⟨(c.π i).comp (AddMonoidHom.mulRight (c.b i)),
    fun r x => by simpa [mul_assoc] using c.linear i r (x*c.b i),
    by simpa using c.same i⟩

lemma cover [Nontrivial A.S] (f : F.test.Hom A) : Test.Cover f :=
  ⟨F.flat f,section_exists f⟩

end Frame

namespace Coeffs
variable {A X B : Test p} {a : A.Hom X} {j : A.Hom B} (c : Coeffs j)
variable (q : Test.Square a j)

abbrev proj (i : c.I) : Val p q.out.R →+ Val p X.R :=
  Val.map p (q.π (c.linear i))

abbrev elem (i : c.I) (v : Val p X.R) : Val p q.out.R :=
  q.right.r (c.b i) • Val.map p q.left.r v

lemma proj_elem [DecidableEq c.I] (i k : c.I) (v : Val p X.R) :
    c.proj q i (c.elem q k v) = if i = k then v else 0 := by
  obtain ⟨n,x,rfl⟩ := Val.exists_cls p v
  rw [proj,elem,Val.map_cls, ← Val.cls_mul,Val.map_cls,mul_comm,Test.Square.π_mul]
  split_ifs with h
  · simp [h,c.same]
  · simp [c.diff h]

lemma span_val (P : Val p q.out.R → Prop)
    (he : ∀ i v, P (c.elem q i v))
    (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (w) : P w := by
  obtain ⟨n,x,rfl⟩ := Val.exists_cls p w
  induction n generalizing x with
  | zero =>
    rw [(Val.cls_zero ..).mpr (by simp)]
    exact hz
  | succ n ih =>
    induction x using q.ind with
    | add => rw [map_add]; apply ha <;> assumption
    | pure y z =>
      obtain ⟨s,t,v,h⟩ := c.span z
      rw [sub_eq_iff_eq_add.mp h,map_add,mul_add,map_add]
      apply ha
      · rw [map_mul q.right.r,map_natCast,mul_left_comm,← pow_one (p:q.out.R), Val.cls_step]
        exact ih _
      · rw [map_sum, Finset.mul_sum,map_sum]
        refine Finset.sum_induction _ _ ha hz fun i _ => ?_
        rw [map_mul q.right.r, ← mul_assoc,
          show q.right.r (j.r (t i)) = q.left.r (a.r (t i)) from congr($(q.comm.symm).r (t i)),
          ← map_mul,mul_comm, Val.cls_mul, ← Val.map_cls]
        exact he ..

lemma support (w : Val p q.out.R) :
    ∃ s : Finset c.I, ∀ i ∉ s, c.proj q i w = 0 := by
  classical
  induction w using c.span_val q with
  | he i v => exact ⟨{i}, fun j h => by simp only [proj_elem, _root_.ite_eq_right (show j ≠ i by simpa using h)]⟩
  | hz => exact ⟨∅, fun _ _ => map_zero _⟩
  | ha x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t, fun i h => by
      simp at h
      rw [map_add,hs i h.1,ht i h.2,zero_add]⟩

lemma expand (w : Val p q.out.R) :
    ∃ s : Finset c.I, ∀ t : Finset c.I, s ⊆ t → ∑ i ∈ t, c.elem q i (c.proj q i w) = w := by
  classical
  induction w using c.span_val q with
  | he i v =>
    exact ⟨{i},fun t h => by
      rw [Finset.sum_eq_single_of_mem i (h (by simp)),proj_elem,_root_.ite_eq_left rfl]
      intro k _ e
      rw [proj_elem,_root_.ite_eq_right e]; simp [elem]⟩
  | hz => exact ⟨∅,by simp [elem]⟩
  | ha x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t, fun u h => ?_⟩
    obtain ⟨sx,sy⟩ := Finset.union_subset_iff.mp h
    conv_rhs => rw [← hs u sx,← ht u sy]
    simp [elem, Finset.sum_add_distrib]

lemma detect (w : Val p q.out.R) (h : ∀ i, c.proj q i w = 0) : w = 0 := by
  obtain ⟨s,e⟩ := c.expand q w
  simpa [h,elem] using (e s le_rfl).symm

end Coeffs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
