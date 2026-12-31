module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.ExitSeed
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Flag equations carried by seeds

Leaves are centered square-integrable flags with all levels named
as seeds. A vine is a sum-expression with such leaves. We study
equations of such expressions that transfer through elimination.

A sufficient condition is for each intermediate flag to be "flat"
(it suffices to test against arbitrary cuts on disjoint wires).
The point is that it will pair to **zero** with compatible tests,
such as the prefixes used in grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open MeasureTheory

namespace Tile

variable {C G : Ac.{0}} [Tensor C] [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
  (F : TFun C G) {H K : G} {A B : C}

def broadcast (B : C) : RankHom (Sb (H ⊗ₒ F A)) (Sb (H ⊗ₒ F (B ⊗ₒ A))) where
  toFun := (ten F H).lcyl B
  map_sup' := (ten F H).lcyl_sup _
  map_inf' := (ten F H).lcyl_inf _
  map_top' := (ten F H).lcyl_top _
  map_bot' := (ten F H).lcyl_bot _
  scale := len G (F B)
  scale_nonneg := (len G).nonneg _
  rk_apply' p := (rk_lcyl F B p).trans (mul_comm ..)

variable [LengthComplete G]

abbrev Flag (H : G) (A : C) := Score2 (Sb (H ⊗ₒ F A))

/-- Test against a cut on a disjoint wire. -/
def test (z : Flag F H A) (p : Cut F H B) : ℝ :=
  ((broadcast F B).mapScore z).pair (.ind ((ten F H).cyl A p))

/-- Semiflatness (for centered flags). -/
def Flat (z : Flag F H A) : Prop :=
  ∀ {B} (p : Cut F H B), test F z p ≤ 0

theorem test_add (z w : Flag F H A) (p : Cut F H B) :
    test F z p + test F w p ≤ test F (z + w) p := by
  unfold test
  rw [Score2.toScore_add, RankHom.mapScore_add]
  exact Score.pair_ind_add_le ((broadcast F B).mapScore2 z).l2.l1
    ((broadcast F B).mapScore2 w).l2.l1 _

theorem test_unit (z : Flag F H A) :
    test F z (⊤ : Cut F H (tUnit C)) = z.mean := by
  have hu : (broadcast F (tUnit C) (H := H) (A := A)).scale = 1 :=
    ((len G).iso F.unit).symm.trans (len_tUnit G)
  rw [test, TensorPP.cyl_top, Score.pair_ind_top, RankHom.mean_mapScore, hu, one_mul]

def density (z : Flag F H A) (p : Cut F H B) (t : ℝ) : ℝ :=
  rk ((ten F H).rect p (z.ge t)) - if t ≤ 0 then rk p * len G (F A) else 0

theorem test_density (z : Flag F H A) (p : Cut F H B) :
    Integrable (density F z p) ∧ test F z p = ∫ t, density F z p t := by
  unfold density
  rw [← rk_cyl F A p]
  exact Score.pair_ind_by_layer ((broadcast F B).mapScore2 z).l2.l1 _

end Tile


section
open Filter _root_.Topology
variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

theorem law_of_levels (x : Score L) (y : Score M) (c : NNReal)
    (hr : ∀ t, rk (y.ge t) = c * rk (x.ge t)) : y.law = c • x.law := by
  refine Measure.ext_of_Ici _ _ fun t => ?_
  rw [← ofReal_measureReal (μ := y.law), ← ofReal_measureReal (μ := c • x.law),
    measureReal_nnreal_smul_apply, Score.law_real_Ici, Score.law_real_Ici, hr]

theorem flag_of_levels (x : Score2 L) (f : ℝ → M) (hm : Antitone f) (c : NNReal)
    (ht : rk (⊤ : M) = c * rk (⊤ : L))
    (hr : ∀ t, rk (f t) = c * rk (x.ge t)) :
    ∃ y : Score2 M, ∀ t, y.ge t = f t := by
  let := Ranked.metricSpace L
  have lim {l : Filter ℝ} {a : L} (h : Tendsto x.ge l (𝓝 a)) :
      Tendsto (fun t => rk (f t)) l (𝓝 (c * rk a)) := by
    simp_rw [hr]
    exact tendsto_const_nhds.mul ((continuous_rk.tendsto _).comp h)
  let y : Score M := {
    ge := f
    ge_eq t := eq_of_le_of_rk_ge (le_iInf₂ fun _ lt => hm lt.le) (by
      rw [hr]
      exact ge_of_tendsto (lim (x.tendsto_ge_left t)) (mem_of_superset self_mem_nhdsWithin
        (fun s lt => rk_mono (iInf₂_le s lt))))
    iSup_ge_eq_top := eq_of_le_of_rk_ge le_top (by
      rw [ht]
      exact le_of_tendsto' (lim x.tendsto_ge_atBot) (fun t => rk_mono (le_iSup f t)))
    iInf_ge_eq_bot := (eq_of_le_of_rk_ge bot_le (by
      have h := ge_of_tendsto' (lim x.tendsto_ge_atTop) (fun t => rk_mono (iInf_le f t))
      rw [rk_bot]
      rwa [rk_bot, mul_zero] at h)).symm }
  refine ⟨⟨y, ?_⟩, fun _ => rfl⟩
  rw [Score.L2, law_of_levels x.toScore y c hr]
  exact Integrable.smul_measure_nnreal x.l2

end

variable {O : Arith} {I : O.B → Type}

abbrev Hub.Flag (h : Hub O) := Tile.Flag h.F

def Hub.weight (h : Hub O) (H : h.R.G) : NNReal :=
  ⟨_, (len h.R.G).nonneg H⟩

theorem Hub.size (h : Hub O) (A : O.B) :
    len h.R.G (h.F A) = Arith.Bundle.rank A :=
  h.m.rank_eq (Arith.Bundle.gen A)

/-- An atomic expression: a centered flag with all levels named. -/
structure Leaf (x : Run I) (A : O.B) where
  src : x.Flag x.gen A
  name : ℝ → I A
  ge (t : ℝ) : src.ge t = x.seed (name t)
  centered : src.mean = 0

/-- A sum-expression. -/
inductive Vine (x : Run I) (A : O.B)
| atom (a : Leaf x A)
| add (u v : Vine x A)

variable {x : Run I} {A : O.B}
variable {h : Hub O} {H : h.R.G} {s : Tile.Sheet h.F I H} (r : Reach x h @s)

namespace Leaf

variable (a : Leaf x A)

include r in
theorem level_rank (t : ℝ) :
    rk (s (a.name t)) = len h.R.G H * rk (a.src.ge t) := by
  rw [a.ge]
  exact r.good.rank _

include r in
theorem exists_read : ∃ z : h.Flag H A, ∀ t, z.ge t = s (a.name t) := by
  refine flag_of_levels a.src _ ?_ (h.weight H) ?_ (a.level_rank r)
  · intro u v le
    apply r.le
    rw [← a.ge, ← a.ge]
    exact a.src.ge_antitone le
  · rw [Sb.rk_top, Sb.rk_top, len_tObj, len_tObj, x.rank, one_mul, Hub.size, Hub.size]
    rfl

def read : h.Flag H A := (a.exists_read r).choose

theorem ge_read (t : ℝ) : (a.read r).ge t = s (a.name t) :=
  (a.exists_read r).choose_spec t

theorem law_read : (a.read r).law = h.weight H • a.src.law :=
  law_of_levels _ _ _ (fun t => by rw [a.ge_read]; exact a.level_rank r t)

open Tile

private theorem test_aux {B : O.B} (p : h.Cut H B) :
    test h.F (a.read r) p ≤ 0 ∧
    (Fits h.F x.plan s p → 0 ≤ test h.F (a.read r) p) := by
  obtain ⟨i,e⟩ := test_density h.F (a.read r) p
  obtain ⟨j,f⟩ := Score.mean_by_layer a.src.l2.l1
  rw [Sb.rk_top, len_tObj, x.rank, one_mul, Hub.size, ← h.size] at j f
  rw [e, ← mul_zero (rk p), ← a.centered, f, ← integral_const_mul]
  constructor
  · apply integral_mono i (j.const_mul _)
    intro t
    dsimp only
    rw [density, a.ge_read, mul_sub, mul_ite, mul_zero, a.ge]
    exact sub_le_sub (r.good.flat _ _) le_rfl
  · intro hp
    apply integral_mono (j.const_mul _) i
    intro t
    dsimp only
    rw [density, a.ge_read, mul_sub, mul_ite, mul_zero, a.ge]
    exact sub_le_sub (hp _ _).ge le_rfl

theorem flat : Flat h.F (a.read r) :=
  fun p => (a.test_aux r p).1

theorem equality {B : O.B} {p : h.Cut H B} (hp : Fits h.F x.plan s p) :
    test h.F (a.read r) p = 0 :=
  (a.flat r p).antisymm ((a.test_aux r p).2 hp)

end Leaf

open Tile

namespace Vine

def read : Vine x A → h.Flag H A
| .atom a => a.read r
| .add u v => u.read + v.read

def src : Vine x A → x.Flag x.gen A
| .atom a => a.src
| .add u v => u.src + v.src

theorem read_start (u : Vine x A) : u.read .start = u.src := by
  induction u with
  | atom a =>
    exact Score2.ext (funext fun t => (a.ge_read .start t).trans (a.ge t).symm)
  | add u v ih jh => rw [read, src, ih, jh]

/-- Every intermediate sum is initially flat. -/
inductive Safe : Vine x A → Prop
| atom (a : Leaf x A) : Safe (.atom a)
| add {u v : Vine x A} (hu : Safe u) (hv : Safe v)
    (hf : Flat x.F (u.src + v.src)) : Safe (.add u v)

end Vine

/-- Flats remain flat and all safe equations are retained. -/
structure Mirrors (A : O.B) : Prop where
  flat {u : Vine x A} (hu : u.Safe) : Flat h.F (u.read r)
  eq {u v : Vine x A} (hu : u.Safe) (hv : v.Safe) (e : u.src = v.src) :
    u.read r = v.read r

theorem Mirrors.start : Mirrors (Reach.start (x := x)) A where
  flat hu := by
    cases hu with
    | atom a => exact a.flat .start
    | add _ _ hf => rw [Vine.read_start]; exact hf
  eq _ _ e := by rwa [Vine.read_start, Vine.read_start]

variable {r}

theorem Mirrors.equality (m : Mirrors r A) {u : Vine x A} (hu : u.Safe)
    {B : O.B} {p : h.Cut H B} (hp : Fits h.F x.plan s p) :
    test h.F (u.read r) p = 0 := by
  induction hu with
  | atom a => exact a.equality r hp
  | @add u v hu hv hf ih jh =>
    apply (m.flat (.add hu hv hf) p).antisymm
    rw [Vine.read]
    simpa only [ih, jh, add_zero] using test_add h.F (u.read r) (v.read r) p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
