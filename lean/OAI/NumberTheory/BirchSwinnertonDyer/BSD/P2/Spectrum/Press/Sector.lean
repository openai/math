module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {d L : Type} [Fintype d] [Fintype L]
variable {R : Type v} [Ring R] [Algebra ℚ R] {pos : L → Point d}

open Real (exp log)
open Fintype (card)

/-!
# Sectorization

To prove upper bounds one may always impose a sector restriction:
given a statistic on each leg (an additive statistic for each possible
choice there), we can assume its total across copies is fixed on each
leg. Indeed when amplifying a fixed selector, splitting into sectors
has just polynomially many blocks.
-/

namespace Power

variable {p : SVal d} {K : ℝ} {I : Type} (w : Power R pos p K I) (A : Grid L)

omit [Fintype d]

theorem sum_bound (hK : 0 ≤ K) {J : Type} (X : J → A.ix → w.G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j, w.val A (X j) ≤ r) (s : Finset J) (n : ℕ) (hs : s.card ≤ 2^n) :
    w.val A (∑ j ∈ s, X j) ≤ K^n * r := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, one_mul]
    rw [pow_zero] at hs
    rcases hs.eq_or_lt with e|e
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp e
      rw [Finset.sum_singleton]; exact h j
    · rwa [Finset.card_eq_zero.mp (by omega : s.card = 0), Finset.sum_empty, w.zero]
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨t, ht, e⟩ := Finset.exists_subset_card_eq (min_le_left s.card (2^n))
    rw [← Finset.sum_sdiff ht, pow_succ', mul_assoc]
    apply (w.add ..).trans
    apply mul_le_mul_of_nonneg_left _ hK
    apply max_le <;> apply ih
    · rw [Finset.card_sdiff_of_subset ht]; omega
    · omega

theorem block (X : A.ix → w.G) {D : Type} [Fintype D]
    (tag : ∀ l, A l → D) {n : ℕ} (hD : card (L → D) ≤ 2^n)
    (hK : 0 ≤ K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (B : Grid L) (f : ∀ l, B l → A l) (t : L → D),
      (∀ l y, tag l (f l y) = t l) →
        w.val B (fun y => X (Grid.map f y)) ≤ r) :
    w.val A X ≤ K^n * r := by
  let X' (t : L → D) (x : A.ix) := if (fun l => tag l (x l)) = t then X x else 0
  have hx : ∑ t, X' t = X := by funext x; simp [X']
  rw [← hx]
  refine w.sum_bound A hK X' hr ?_ _ _ hD
  intro t
  let B : Grid L := fun l => slot {y // tag l y = t l}
  let f : ∀ l, B l → A l := fun _ => Subtype.val
  apply le_trans _ (h B f t (fun _ y => y.property))
  apply le_trans _ (w.push B A f _)
  apply le_of_eq
  congr 1
  funext x
  unfold X'
  split
  · rename_i e
    let y : B.ix := fun l => ⟨x l, congrFun e l⟩
    rw [Fintype.sum_eq_single y]
    · rw [_root_.ite_eq_left (by rfl)]
    · intro z hz
      exact _root_.ite_eq_right (fun e => hz (funext fun l => Subtype.ext (congrFun e l)))
  · rename_i e
    symm
    apply Finset.sum_eq_zero
    intro y _
    exact _root_.ite_eq_right (by rintro rfl; exact e (funext fun l => (y l).property))

end Power

namespace Game

open Filter in
private theorem deamp {x y K : ℝ} {c l : ℕ} (hx : 0 < x) (hK : 0 < K)
    (h : ∀ n : ℕ, x^(2^n) ≤ K^((n+c)*l) * exp ((2:ℝ)^n * y)) :
    x ≤ exp y := by
  have lim : Tendsto (fun n : ℕ => ((n : ℝ) + c) / 2^n) atTop (nhds 0) := by
    have t k := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
    simpa [div_eq_mul_inv, add_mul] using (t 1).add ((t 0).const_mul (c : ℝ))
  have lim' := ((lim.mul_const (l * log K)).add_const y)
  rw [zero_mul, zero_add] at lim'
  rw [← Real.log_le_iff_le_exp hx]
  apply ge_of_tendsto' lim'
  intro n
  have h := Real.log_le_log (by positivity) (h n)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ)^n)
  apply h.trans
  apply le_of_eq
  field_simp

variable {E : Engine R pos} {g : Game L R} {p : ℝ}

open scoped Finset in
theorem cap_sector {Z : Type*} [AddCommMonoid Z] (stat : ∀ l, g.D l → Z)
    (h : ∀ {I : Type} [Fintype I] [Nonempty I] {w : E.Wt I}, E.ok w →
      ∀ {A} (s : g.Sel I A) {b}, g.Earn s b → ∀ (m : L → Z),
      (∀ l x, ∑ i, stat l (s l x i) = m l) →
      0 < g.val w s → g.val w s ≤ exp (card I * p - b)) :
    g.Cap E p := by
  apply cap_pos
  intro I _ _ w hw A s b he hx
  let D := Σ l, A l × I
  let d (x : D) := stat x.1 (s x.1 x.2.1 x.2.2)
  let c := card I
  have hp := zero_lt_one.trans_le E.one_le
  apply deamp (l := (card D) * card L) (c := c) hx hp
  intro n
  obtain ⟨J, _, v, B, t, _, hj, hv, ht, eq, hs⟩ := amplify hw he (2^n) (by positivity)
  choose src src_eq using (show ∀ l y j, ∃ x, stat l (t l y j) = d x from by
    intro l y j
    obtain ⟨a,i,e⟩ := hs l y j
    exact ⟨⟨l,a,i⟩, by rw [e]⟩)
  let tag l (y : B l) (x : D) : Fin (2^(n+c)) :=
    ⟨#{j | src l y j = x}, by
      refine (Finset.card_filter_le ..).trans_lt ?_
      rw [Finset.card_univ,hj,pow_add]
      exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)⟩
  rw [← eq, show (2:ℝ)^n * (card I * p - b) = card J * p - ((2^n : ℕ) : ℝ) * b by
    rw [hj]; push_cast; ring]
  apply v.block B _ tag (by simp [pow_mul, ←mul_assoc]) hp.le (Real.exp_pos _).le
  intro B' f m hm
  let t' : g.Sel J B' := fun l y => t l (f l y)
  change g.val v t' ≤ _
  rcases le_or_gt (g.val v t') 0 with hn|hn
  · exact hn.trans (Real.exp_pos _).le
  refine h hv t' (fun x => ht (Grid.map f x)) (fun l => ∑ x, (m l x).val • d x) ?_ hn
  intro l y
  simp only [t', src_eq, ←hm l y]
  rw [←Finset.sum_fiberwise']
  simp [tag]

/-- Keep only the weight-zero face of a table on the nonpositive side. -/
theorem cap_face {h : Game L R} (hh : h.Cap E p) (stat : ∀ l, g.D l → ℝ)
    (f : ∀ l, g.D l → h.D l)
    (hf : ∀ x, let wt : ℝ := ∑ l, stat l (x l); let y := fun l => f l (x l)
      g.score x ≤ h.score y ∧
      (wt ≠ 0 → g.entry x = 0) ∧
      (0 ≤ wt → g.entry x = h.entry y)) :
    g.Cap E p := by
  apply cap_sector stat
  intro I _ _ w hw A s b he m hm hx
  let wt (x : A.ix) (i : I) := ∑ l, stat l (s l (x l) i)
  have heq x : ∑ i, wt x i = ∑ l, m l := by
    unfold wt
    rw [Finset.sum_comm]
    simp only [hm]
  have hz : ∑ l, m l = 0 := by
    obtain ⟨x,hx⟩ := exists_ne_zero hx
    rw [← heq x]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hn
    exact hx (w.π.map_coord_zero i ((hf _).2.1 hn))
  let t : h.Sel I A := fun l x i => f l (s l x i)
  have eq : g.table w s = h.table w t := by
    funext x
    by_cases H : ∀ i, wt x i ≤ 0
    · have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => H i).mp ((heq x).trans hz)
      exact congrArg w.π (funext fun i => (hf _).2.2 (this _ (Finset.mem_univ _)).ge)
    · obtain ⟨i,hi⟩ : ∃ i, 0 < wt x i := by simpa using H
      obtain ⟨_,hz',ha⟩ := hf (g.profile s x i)
      exact Eq.trans (w.π.map_coord_zero i (hz' hi.ne'))
        (w.π.map_coord_zero i ((ha hi.le).symm.trans (hz' hi.ne'))).symm
  rw [val, eq]
  exact hh hw t (fun x => (he x).trans (Finset.sum_le_sum (fun i _ => (hf _).1)))

/-! ## Products with scalar game -/

variable {I J : Type} [Fintype I] [Fintype J] {A B : Grid L}
variable (h : Game L ℚ)

def prod (g : Game L R) (h : Game L ℚ) : Game L R where
  D l := g.D l × h.D l
  entry x := h.entry (fun l => (x l).2) • g.entry (fun l => (x l).1)
  score x := g.score (fun l => (x l).1) + h.score (fun l => (x l).2)

def scalarTable (s : h.Sel I A) (x : A.ix) : ℚ :=
  ∏ i, h.entry (h.profile s x i)

def scalarVal (q : SVal d) (pos : L → Point d) (s : h.Sel I A) : ℝ :=
  q (A.fmt pos) (h.scalarTable s)

def ScalarCap (q : SVal d) (pos : L → Point d) (z : ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] [Nonempty I] {A} (s : h.Sel I A) {b},
    h.Earn s b → h.scalarVal q pos s ≤ exp (card I * z - b)

variable {h} {q : SVal d} {z b c : ℝ}

/-- Upper bound after sectorization for scalar scores: pull back external array. -/
theorem cap_prod (stat : ∀ l, h.D l → ℝ) (hs : ∀ x, h.score x = ∑ l, stat l (x l))
    (hg : g.Cap E p) (hz : h.ScalarCap E.p pos z) :
    (g.prod h).Cap E (p+z) := by
  apply cap_sector (g := g.prod h) (fun l x => stat l x.2)
  intro I _ _ w hw A s b he m hm _
  let t : g.Sel I A := fun l y i => (s l y i).1
  let u : h.Sel I A := fun l y i => (s l y i).2
  let c := ∑ l, m l
  have eq (x) : ∑ i, h.score (h.profile u x i) = c := by
    simp only [hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => hm l (x l)
  have ht : g.Earn t (b-c) := by
    intro x
    rw [←eq x, sub_le_iff_le_add, ←Finset.sum_add_distrib]
    exact he x
  calc _ ≤ g.val w t * h.scalarVal E.p pos u := by
          rw [val, val, scalarVal, ←w.external]
          apply le_trans _ (w.pull A _ (fun _ x => (x,x)) _)
          apply le_of_eq
          congr 1
          funext x
          exact w.π.map_smul_univ _ _
       _ ≤ exp _ * exp _ :=
          mul_le_mul (hg hw t ht) (hz u (fun x => (eq x).ge))
            (E.geom.nonneg ..) (Real.exp_pos _).le
       _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem product (hp : (g.prod h).Cap E p) [Nonempty I]
    {w : E.Wt I} (hw : E.ok w) {t : g.Sel I A} (ht : g.Earn t b)
    {u : h.Sel I B} (hu : h.Earn u c) :
    g.val w t * h.scalarVal E.p pos u ≤ exp (card I * p - (b + c)) := by
  let s : (g.prod h).Sel I (A.pair B) := fun l y i => (t l y.1 i, u l y.2 i)
  apply le_trans _ (hp hw s ?_)
  · apply le_of_eq
    rw [val, scalarVal, ←w.external, val]
    congr 1
    funext x
    exact (w.π.map_smul_univ _ _).symm
  · intro x
    exact (add_le_add (ht (Grid.fst x)) (hu (Grid.snd x))).trans (Finset.sum_add_distrib ..).ge

omit [Fintype d] in section

private theorem scalar_reindex (e : J ≃ I) {s : h.Sel I A} (he : h.Earn s b) :
    ∃ t : h.Sel J A, h.Earn t b ∧ h.scalarVal q pos t = h.scalarVal q pos s := by
  refine ⟨fun l x j => s l x (e j), fun x => (he x).trans (e.sum_comp _).ge, ?_⟩
  exact congrArg (q _) (funext fun x => e.prod_comp (fun i => h.entry (h.profile s x i)))

private theorem scalar_join (hq : Scalar q) (s : h.Sel I A) (t : h.Sel J B) :
    h.scalarVal q pos (h.join s t) = h.scalarVal q pos s * h.scalarVal q pos t := by
  unfold scalarVal
  rw [←Grid.pair_scalar hq]
  exact congrArg (q _) (funext fun _ => Fintype.prod_sum_type _)

private theorem scalar_amp (hq : Scalar q) {s : h.Sel I A} (he : h.Earn s b)
    (n : ℕ) (hn : 0 < n) (hj : card J = n * card I) :
    ∃ B, ∃ t : h.Sel J B, h.Earn t (n*b) ∧
      h.scalarVal q pos t = h.scalarVal q pos s ^ n := by
  induction n, hn using Nat.le_induction generalizing J with
  | base =>
    simp only [Nat.succ_eq_add_one, zero_add, pow_one, Nat.cast_one, one_mul]
    exact ⟨_,scalar_reindex (Fintype.equivOfCardEq (by simpa using hj)) he⟩
  | succ n _ ih =>
    obtain ⟨B,t,ht,eq⟩ := ih (J:=Fin (n * card I)) (by simp)
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, ←eq, ←scalar_join hq]
    refine ⟨_,scalar_reindex (Fintype.equivOfCardEq ?_) (ht.join he)⟩
    simp [hj,Nat.succ_mul]

end

/-- Lower bound by synchronization and external products. -/
theorem cap_of_prod (hp : (g.prod h).Cap E p)
    (hz : ∀ q, h.ScalarCap E.p pos q → z ≤ q) :
    g.Cap E (p-z) := by
  apply cap_pos
  intro I _ _ w hw A s b hs hx
  rw [le_exp_iff hx, le_sub_comm]
  apply hz
  intro J _ _ B t c ht
  have hi : 0 < card I := Fintype.card_pos
  have hj : 0 < card J := Fintype.card_pos
  obtain ⟨U, _, u, _, s', _, hc, hu, hs', eq, _⟩ := amplify hw hs (card J) hj
  obtain ⟨_,t',ht',eq'⟩ := scalar_amp (pos:=pos) E.geom.toScalar ht _ hi (hc.trans (mul_comm ..))
  have h := product hp hu hs' ht'
  rw [hc,Nat.cast_mul,eq,eq'] at h
  apply le_of_pow_le_pow_left₀ hi.ne' (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (pow_pos hx (card J))
  apply h.trans
  apply le_of_eq
  conv_rhs => lhs; rw [←Real.exp_log hx]
  rw [←Real.exp_nat_mul, ←Real.exp_nat_mul, ←Real.exp_add]
  congr 1
  field_simp
  ring

end Game
end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
