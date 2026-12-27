module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tuple

/-!
# Finite adelic correspondences

A finite list of shifts of level `U`, permuted mod the level by level
`V`. Gives norm and trace `E U → E V`, and a polynomial over
`E V` with a root for each shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

variable {ι : Type} {U V W : Level} {r : ι → G}

structure Corr (U V : Level) (r : ι → G) : Prop where
  perm {g : G} (hg : g ∈ V.sub) :
    ∃ e : Equiv.Perm ι, ∀ i, (r (e i))⁻¹ * (g * r i) ∈ U.sub

namespace Corr

lemma reps (h : Reps U.sub V.sub r) : Corr U V r :=
  ⟨fun hg => h.perm hg⟩

open GF E

variable (h : Corr U V r)

include h in
lemma perm_eval {v : G} (hv : v ∈ V.sub) :
    ∃ e : Equiv.Perm ι, ∀ (x : E U) (t : G) (i : ι),
      eval (t * v * r i) x = eval (t * r (e i)) x := by
  obtain ⟨e, he⟩ := h.perm hv
  exact ⟨e, fun x t i => (eval_same x (by simpa [mul_assoc] using he i)).symm⟩

variable [Fintype ι]

def prod : E U →* E V where
  toFun x := E.mk V (fun t => ∏ i, eval (t * r i) x)
    (by intro a t; simp [mul_assoc, eval_rat])
    (by
      intro t v hv
      obtain ⟨e, he⟩ := h.perm_eval hv
      exact Fintype.prod_equiv e _ _ (he x t))
  map_one' := ext' (by simp)
  map_mul' _ _ := ext' (by simp [Finset.prod_mul_distrib])

lemma eval_prod (x : E U) (t) :
    eval t (h.prod x) = ∏ i, eval (t * r i) x := eval_mk ..

def sum : E U →+ E V where
  toFun x := E.mk V (fun t => ∑ i, eval (t * r i) x)
    (by intro a t; simp [mul_assoc, eval_rat])
    (by
      intro t v hv
      obtain ⟨e, he⟩ := h.perm_eval hv
      exact Fintype.sum_equiv e _ _ (he x t))
  map_zero' := ext' (by simp)
  map_add' _ _ := ext' (by simp [Finset.sum_add_distrib])

lemma eval_sum (x : E U) (t) :
    eval t (h.sum x) = ∑ i, eval (t * r i) x := eval_mk ..

open Polynomial

private def split (x : E U) (t : G) : F[X] :=
  ∏ i, (X - C (eval (t * r i) x))

include h in
private lemma exists_coeff (x : E U) (n : ℕ) :
    ∃ y : E V, ∀ t, eval t y = (split (r := r) x t).coeff n := by
  refine ⟨E.mk V (fun t => (split (r := r) x t).coeff n) ?_ ?_, fun t => eval_mk ..⟩
  · intro a t
    change _ = (F.slash a⁻¹).toRingHom _
    rw [← coeff_map]
    simp [split, mul_assoc, eval_rat, Polynomial.map_prod]
  · intro t v hv
    obtain ⟨e, he⟩ := h.perm_eval hv
    apply congrArg (fun p : F[X] => p.coeff n)
    unfold split
    exact Fintype.prod_equiv e _ _ (fun i => by rw [he])

structure Equation (r : ι → G) (x : E U) (p : (E V)[X]) : Prop where
  monic : p.Monic
  splits (t : G) :
    p.map (E.eval t).toRingHom = ∏ i, (X - C (E.eval (t * r i) x))

include h in
lemma equation (x : E U) : ∃ p : (E V)[X], Equation r x p := by
  choose a ha using h.exists_coeff x
  let d := Fintype.card ι
  have hm (t) : (split (r := r) x t).Monic := monic_prod_X_sub_C _ _
  have hd (t) : (split (r := r) x t).natDegree = d := by
    unfold split
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [d]
  let p := ∑ n ∈ Finset.range (d+1), monomial n (a n)
  have hp (n) : p.coeff n = if n < d+1 then a n else 0 := by
    simp [p, coeff_monomial]
  refine ⟨p, ⟨monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_, fun t => ?_⟩⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hp, _root_.ite_eq_right (by omega)]
  · rw [hp, _root_.ite_eq_left (by omega)]
    refine ext' fun t => ?_
    rw [ha, map_one, ← hd t]
    exact hm t
  · change _ = split (r := r) x t
    refine Polynomial.ext fun n => ?_
    rw [coeff_map, hp]
    split_ifs with hn
    · exact ha n t
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)]

variable {x : E U} {p : (E V)[X]}

lemma Equation.root (hp : Equation r x p) (le : U ≤ V) (hr : Reps U.sub V.sub r) :
    p.eval₂ (pull le).toRingHom x = 0 := by
  obtain ⟨i, hi⟩ := hr.cover 1 (Subgroup.one_mem _)
  have hu : r i ∈ U.sub := by simpa using hi
  refine ext' fun t => ?_
  have hom : (E.eval t).toRingHom.comp (pull le).toRingHom = (E.eval t).toRingHom :=
    RingHom.ext fun _ => eval_pull ..
  change (E.eval t).toRingHom _ = _
  rw [Polynomial.hom_eval₂, hom, ← eval_map, hp.splits, Polynomial.eval_prod, map_zero]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [eval_fixed _ _ hu]

lemma Equation.image (hp : Equation r x p) (le : U ≤ V) (hr : Reps U.sub V.sub r)
    {A : Type*} [CommRing A] (f : E U →+* A) (g : E V →+* A)
    (he : ∀ y, f (pull le y) = g y) :
    (p.map g).eval (f x) = 0 := by
  rw [← show f.comp (pull le).toRingHom = g from RingHom.ext he]
  rw [eval_map, ← Polynomial.hom_eval₂, hp.root le hr, map_zero]

lemma Equation.over (hp : Equation r x p) (le : W ≤ V) (h : ∀ i, Shift U W (r i)) :
    p.map (pull le).toRingHom = ∏ i, (X - C (shift (r i) (h i) x)) := by
  refine Polynomial.ext fun n => ext' fun t => ?_
  show (E.eval t).toRingHom _ = (E.eval t).toRingHom _
  have hom : (E.eval t).toRingHom.comp (pull le).toRingHom = (E.eval t).toRingHom :=
    RingHom.ext fun _ => eval_pull ..
  rw [← coeff_map, ← coeff_map, map_map, hom, hp.splits]
  simp [Polynomial.map_prod]

omit [Fintype ι] in
lemma pin {R A : Type*} [Semiring R] [Field A] [CharZero A] [Finite ι]
    (g : R →+* A) (f : ι → R →+* A)
    (hs : ∀ x, ∃ i, g x = f i x) :
    ∃ i, ∀ x, g x = f i x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, (∀ x, ∃ i ∈ s, g x = f i x) → ∃ i, ∀ x, g x = f i x from
    this Finset.univ (by simpa)
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simpa using h 0
  | @insert i s _ ih =>
    intro h
    by_cases hi : ∀ x, g x = f i x
    · exact ⟨_,hi⟩
    obtain ⟨x,hx⟩ := not_forall.mp hi
    apply ih
    intro y
    choose I hI hval using fun n : ℕ => h (x + n * y)
    obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite I
    have ha := hval a
    have hb := hval b
    rw [he] at ha
    simp only [map_add, map_mul, map_natCast] at ha hb
    have ne : (a : A) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have hy : g y = f (I b) y :=
      mul_left_cancel₀ ne (by linear_combination ha - hb)
    refine ⟨I b, (Finset.mem_insert.mp (hI b)).resolve_left ?_, hy⟩
    intro hbi
    rw [hy, add_left_inj, hbi] at hb
    exact hx hb

/-- Competing point of the cover over a given point of the base
must occur among the listed split images. -/
lemma match_split (le : U ≤ V) (hr : Reps U.sub V.sub r)
    {A : Type*} [Field A] [CharZero A] (g : E V →+* A)
    (f : ι → E U →+* A)
    (hs : ∀ (x : E U) (p : (E V)[X]), Equation r x p → p.map g = ∏ i, (X - C (f i x)))
    (ω : E U →+* A) (he : ∀ y, ω (pull le y) = g y) :
    ∃ i, ∀ x, ω x = f i x := by
  apply pin
  intro x
  obtain ⟨p,hp⟩ := (reps hr).equation x
  have hx := hp.image le hr ω g he
  rw [hs x p hp, Polynomial.eval_prod] at hx
  simpa [Finset.prod_eq_zero_iff, sub_eq_zero] using hx

lemma conjugate (le : U ≤ V) (hr : Reps U.sub V.sub r)
    (wk : W ≤ V) (hw : ∀ i, Shift U W (r i))
    {A : Type*} [Field A] [Algebra ℂ A]
    (ω : E U →ₐ[ℂ] A) (φ : E W →ₐ[ℂ] A)
    (he : ∀ x, ω (pull le x) = φ (pull wk x)) :
    ∃ i, ∀ x, ω x = φ (shift (r i) (hw i) x) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  refine match_split le hr (φ.toRingHom.comp (pull wk).toRingHom)
    (fun i => (φ.comp (shift _ (hw i))).toRingHom) ?_ ω.toRingHom he
  intro x p hp
  rw [← map_map, hp.over wk hw]
  simp [Polynomial.map_prod]

lemma pull_shift (h : Corr U V r) (wk : W ≤ V) (hw : ∀ i, Shift U W (r i))
    (f : E U) :
    pull wk (h.prod f) = ∏ i, shift _ (hw i) f :=
  ext' (by simp [eval_prod])

lemma pull_shift_add (h : Corr U V r) (wk : W ≤ V) (hw : ∀ i, Shift U W (r i))
    (f : E U) :
    pull wk (h.sum f) = ∑ i, shift _ (hw i) f :=
  ext' (by simp [eval_sum])

end Corr

namespace E

lemma deck_eq_shift (g : G) (hg : g ∈ Subgroup.normalizer U.sub) (x : E U) :
    deck g hg x = shift g (.normal hg) x := ext' (by simp)

/-- Points of a normal cover are deck conjugate over each base point. -/
lemma conjugate (le : U ≤ V) (hn : V.sub ≤ Subgroup.normalizer U.sub)
    {A : Type*} [Field A] [Algebra ℂ A]
    (ω φ : E U →ₐ[ℂ] A) (he : ∀ x, ω (pull le x) = φ (pull le x)) :
    ∃ g, ∃ hg : g ∈ V.sub, ∀ x, ω x = φ (deck g (hn hg) x) := by
  obtain ⟨n,r,hr⟩ := U.reps V
  obtain ⟨i,hi⟩ := Corr.conjugate le hr le
    (fun i => .normal (hn (hr.mem i))) ω φ he
  exact ⟨r i, hr.mem i, fun x => by rw [deck_eq_shift]; exact hi x⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E
