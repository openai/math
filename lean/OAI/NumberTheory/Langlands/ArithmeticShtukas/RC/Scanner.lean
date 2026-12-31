module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.Law.Realizable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Present
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Recovering rank and degree by a sequence of compatible realizations -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law Filter Topology

variable {R : Arith} [R.NeutralTensor] {D : Ac.{0}}

abbrev rack (q : AF R.C D) : BiAF R.C R.N D :=
  ((tensorBi R.C).pre (.id _) R.nObj).post q

structure Scanner (R : Arith) [R.NeutralTensor] where
  D : Ac.{0}
  [ab : Abel D]
  [meas : Measured D]
  [complete : LengthComplete D]
  q : ℕ → AF R.C D
  real (n : ℕ) : Realizable (observeBi (rack (q n)))
  left (n : ℕ) : (q n).LeftExact
  mass (X : R.C) : Tendsto (fun n => len D (q n X) - n * R.rk X) atTop (𝓝 (R.deg X))

attribute [instance] Scanner.ab Scanner.meas Scanner.complete

theorem trend_unique {r r' d d' : ℝ} {f : ℕ → ℝ}
    (h : Tendsto (fun n => f n - n * r) atTop (𝓝 d))
    (k : Tendsto (fun n => f n - n * r') atTop (𝓝 d')) :
    r = r' ∧ d = d' := by
  have diff {r d : ℝ} (h : Tendsto (fun n => f n - n * r) atTop (𝓝 d)) :
      Tendsto (fun n => f (n+1) - f n) atTop (𝓝 r) := by

    have t := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add_const r
    rw [sub_self,zero_add] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  have e := tendsto_nhds_unique (diff h) (diff k)
  subst r'
  exact ⟨rfl,tendsto_nhds_unique h k⟩

theorem len_co [Abel D] [Measured D] {X Y : D} (f : Mor X Y) :
    len D (co f) = len D Y - (len D).rk f :=
  eq_sub_of_add_eq' ((len D).sb_add_quot f.range)

namespace Scanner

variable (s : Scanner R) {X Y : R.C}

theorem image (f : Mor X Y) :
    Tendsto (fun n => (len s.D).rk ((s.q n).map f) - n * R.rk f.range.obj)
      atTop (𝓝 (R.deg f.range.obj)) := by
  have i : R.deg X - R.deg f.ker.obj = R.deg f.range.obj := by
    rw [R.deg_exact f.short_factor]
    ring
  rw [← i]
  refine ((s.mass X).sub (s.mass f.ker.obj)).congr' (Eventually.of_forall fun n => ?_)
  have p := s.left n f.exact_ker f.ker.incl_monic
  rw [← (len s.D).rk_add p.1, (len s.D).rk_monic p.2, R.rk_exact f.short_factor]
  ring


theorem cok (f : Mor X Y) :
    Tendsto (fun n => len s.D (co ((s.q n).map f)) - n * R.rk (co f))
      atTop (𝓝 (R.deg (co f))) := by
  have i : R.deg Y - R.deg f.range.obj = R.deg (co f) := by
    rw [R.deg_exact f.range.short]
    ring
  rw [← i]
  refine ((s.mass Y).sub (s.image f)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [len_co, R.rk_exact f.range.short]
  ring

theorem joint (f g : Mor X Y) (h : ∀ n, (s.q n).map f = (s.q n).map g) : f = g := by
  have e : Tendsto (fun n => (len s.D).rk ((s.q n).map (f-g)) - (n : ℝ) * 0) atTop (𝓝 0) := by
    simp [h]
  obtain ⟨r,d⟩ := trend_unique (s.image (f-g)) e
  have := R.rk_eq_zero.mp r
  have z := R.deg_eq_zero.mp d
  exact sub_eq_zero.mp (by rw [← Mor.factor_incl (f-g), z.eq_from (f-g).range.incl, Mor.seq_zero])


theorem compare {X' Y' : R.C} (f : Mor X Y) (g : Mor X' Y')
    (h : ∀ n, len s.D (co ((s.q n).map f)) = len s.D (co ((s.q n).map g))) :
    R.rk (co f) = R.rk (co g) ∧ R.deg (co f) = R.deg (co g) :=
  trend_unique (s.cok f) (by simpa only [h] using s.cok g)

theorem limit {T : R.C} [IsTorsion T] (f : Mor X Y) (i : IsoA (co f) T) :
    Tendsto (fun n => len s.D (co ((s.q n).map f))) atTop (𝓝 (R.deg T)) := by
  simpa [R.rk_iso i,R.deg_iso i] using s.cok f

end Scanner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
