module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}
variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z}
variable {s : Set I} {b : Block I}
variable {S : Series σ} {t : Stats C}

variable [Uncountable I] [S.Bond C]
open scoped Topology BigOperators

namespace Series.Exact

/-! ### Height-drop estimate -/

theorem height_drop (ex : S.Exact t.r A) (h : A.Valid b.s) (w : Height t X) (j) :
    w.val (S.row b X j) (S.bd b A j) =
      w.val (S.row b X j) (S.cyc b A j) + S.f t.e A j := by
  rw [w.drop _ (S.bd_le h j) (ex.size_cyc h j).symm, S.f_piece h j]

private theorem drop (ex : S.Exact t.r A) (w : Height t X)
    (j : ℤ) {ε K : ℝ} (he : 0 ≤ ε) (p q : Profile)
    (freq : ∃ᶠ b in fresh I,
      S.profile b j = p ∧ S.profile b (j+1) = q ∧
      w.Control (S.d b A j (j+1)) ε K) :
    S.f t.e A (j+1) ≤ ε + (K + 10 * ((p.n : ℝ) + q.n)) * t.r X := by
  rcases (t.r.nonneg X).eq_or_lt with e|pos
  · rwa [← e, mul_zero, add_zero,
      S.f_zero t.e ex.valid (t.e.ext.len_of_isZero (w.zero e.symm))]
  obtain ⟨f,-,fp,g⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  rw [← add_zero (ε + _), ← zero_mul ((p.n : ℝ) + q.n)]
  refine ge_of_tendsto' ((g.mul_const _).const_add _) fun n => ?_
  obtain ⟨d,h⟩ := (Batch.Common.leaf_bound A S w _ (fp n)).exists
  obtain ⟨G,k⟩ := ex.sample pos freq d
  have x := h G (fun i => (k i).1) .cyc
  have y := h G (fun i => (k i).2.1) .cyc
  let u l i := w.val (S.row (G.b i) X l) (S.cyc (G.b i) A l)
  have b (i) : u j i + (u (j+1) i + S.f t.e A (j+1)) ≤ ε + K * t.r X := by
    rw [← ex.height_drop (G.atB i) w (j+1), S.bd_next]
    exact (k i).2.2
  have e := Finset.expect_le_expect (s := Finset.univ) (fun i _ => b i)
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
      Fintype.expect_const, Fintype.expect_const] at e
  unfold u at e
  simp only [probe] at x y
  linarith only [e,x,y]

/-! ### Uniformity -/

variable (ex : S.Exact t.r A) (w : Bank t X)
include ex w

/-- Uniform Bessel bound in powers and liquid quotients.
A height estimate on each differential, by `access`, and
polarization. Thin for uniformity before choosing the cut. -/
theorem bessel (i : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Tray C) {Y : C} {B : Act σ Y} {q : a.obj X ⟶ Y}, w.Liquid q →
      (A.array a).Eqv B ∅ q → ∀ {U}, B.Inv ∅ U →
      S.f t.e (B.sub U) i ≤ a.n * ε + K * t.r.size U := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  choose k hk bound using fun b => w.access (S.d b A j (j+1)) ε he
  obtain ⟨⟨p,q,K⟩,freq⟩ : ∃ z : Profile × Profile × ℕ, ∃ᶠ b in fresh I,
      S.profile b j = z.1 ∧ S.profile b (j+1) = z.2.1 ∧ k b < z.2.2 :=
    frequently_countable (Eventually.of_forall (fun b => by
      obtain ⟨n,h⟩ := exists_nat_gt (k b)
      exact ⟨(_,_,n), rfl, rfl, h⟩)).frequently
  refine ⟨K + 10 * ((p.n : ℝ) + q.n), by positivity, ?_⟩
  intro a Y B g l e U u
  have := w.epi l
  refine (((ex.array a).epi e).sub u).drop (w.small a l U) j (by positivity) p q ?_
  refine (freq.and_eventually (e.often.and u.often)).mono ?_
  rintro b ⟨⟨r,s,h⟩,eb,ub⟩
  refine ⟨r,s, Height.Control.mono ?_ h.le⟩
  exact bound b a (S.d b (A.array a) j (j+1)) ((A.align_array a _).eval _) l
    (S.d b B j (j+1)) (eb.natural _) U _ (ub.arrow.natural _)

/-- Includes the subquotient bound: use `Inv.short_grade`. -/
theorem bessel_short (j : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (a : Tray C) {Y : C} {B : Act σ Y} {q : a.obj X ⟶ Y}, w.Liquid q →
      (A.array a).Eqv B ∅ q → ∀ {U V}, B.Inv ∅ U → B.Inv ∅ V → U ≤ V →
        ∀ {Z : C} {D : Act σ Z}, (B.sub U).Short (B.sub V) D →
        S.f t.e D j ≤ a.n * ε + K * t.r.size V := by
  obtain ⟨K,k,b⟩ := ex.bessel w j _ (half_pos he)
  obtain ⟨L,l,d⟩ := ex.bessel w (j+1) _ (half_pos he)
  refine ⟨K+L, add_nonneg k l, ?_⟩
  intro a Y B q g e U V u v le Z D h
  have := w.epi g
  apply (((((ex.array a).epi e).sub v).les h).right j).trans
  linarith [b a g e v, d a g e u, mul_le_mul_of_nonneg_left ((t.fin Y).size_mono le) l]

theorem bessel_one (j : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Y : C} {B : Act σ Y} {q : X ⟶ Y}, w.Liquid q → A.Eqv B ∅ q →
        ∀ {U V}, B.Inv ∅ U → B.Inv ∅ V → U ≤ V →
          S.f t.e (B.grade U V) j ≤ ε + K * t.r.size V := by
  obtain ⟨K,k,h⟩ := ex.bessel_short w j ε he
  refine ⟨K,k, ?_⟩
  intro Y B q g e U V u v le
  exact (h (.unit C) g e u v le (u.short_grade v le)).trans_eq (by simp)

theorem bessel_push (j : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Tray C) {Y : C} {B : Act σ Y} {g : a.obj X ⟶ Y},
      (A.array a).Eqv B ∅ g → ∀ {U}, (A.array a).Inv ∅ U →
      S.f t.e (B.sub (U.push g)) j ≤ a.n * ε + K * t.r.size U := by
  obtain ⟨K,k,h⟩ := ex.bessel_short w j ε he
  refine ⟨K,k, ?_⟩
  intro a Y B g e U u
  exact h a (w.self a) ((A.array a).eqv_id _) (u.inf e.kernel) u inf_le_left (u.short_push e)

end Series.Exact
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
