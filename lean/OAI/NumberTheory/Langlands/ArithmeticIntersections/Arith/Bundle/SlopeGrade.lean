module

public import OAI.NumberTheory.Langlands.StrictSlope
public import OAI.NumberTheory.Langlands.Score.ExtLevel
public import OAI.NumberTheory.Langlands.Slab

/-!
# Grading a bundle by slopes

For every slab (extended endpoints, closed left-open right) we have a
short exact sequence of bundles

    high b → high a → grade [a,b)

where `high r` has slopes ≥ r. These arrows are strict for slopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} [Coherent R] (A : R.Bundle)

theorem tight_geE (r : EReal) : A.degree.Tight (A.hn.geE r) := by
  induction r with
  | top => exact A.degree.tight_bot
  | bot => exact A.degree.tight_top
  | coe r => exact (A.degree.opt_hn_ge r).tight

theorem rational_geE (r : EReal) : A.Rational (A.hn.geE r) :=
  d_ne_bot.mp (A.tight_geE r).ne_bot

/-- Subbundle of high slopes. -/
@[instance_reducible]
def high (r : EReal) : R.Bundle :=
  (A.rational_geE r).subbundle

/-- Inclusion of the subbundle of high slopes. -/
def highι (r : EReal) : Mor (A.high r).obj A.obj :=
  (A.sat (A.hn.geE r)).incl

theorem satMono_highι (r : EReal) : (A.highι r).SatMono :=
  Sb.satMono_incl _ (A.rational_geE r).isSat.2

theorem map_highι (r : EReal) :
    (A.high r).map A (A.highι r) = (A.hn.geE r).incl :=
  (A.rational_geE r).subbundle_map

theorem range_map_highι (r : EReal) :
    ((A.high r).map A (A.highι r)).range = A.hn.geE r := by
  rw [map_highι, Sb.range_incl]

theorem hn_high (r t : EReal) :
    (A.high r).hn.geE t = ((A.high r).map A (A.highι r)).pull (A.hn.geE t) := by
  induction t with
  | coe t =>
    exact (A.high r).hn_of_tight_range A (A.satMono_highι r)
      (by rw [range_map_highι]; exact A.tight_geE r) _
  | bot => rw [Score.geE_bot, Score.geE_bot, Mor.pull_top]
  | top => rw [Score.geE_top, Score.geE_top, map_highι,
      Mor.pull_bot, (Sb.incl_monic _).ker]

theorem rank_high (r : EReal) : (A.high r).rank = Ranked.rk (A.hn.geE r) :=
  rfl

/-- Inclusion for nested high parts. -/
def highMap {a b : EReal} (h : a ≤ b) :
    Mor (A.high b).obj (A.high a).obj :=
  Sb.ofLE (((A.rational_geE b).sat_le_sat (A.rational_geE a)).mpr
    (A.hn.geE_antitone h))

theorem highMap_highι {a b : EReal} (h : a ≤ b) :
    A.highMap h ≫ₐ A.highι a = A.highι b :=
  Sb.ofLE_incl _

theorem satMono_highMap {a b : EReal} (h : a ≤ b) :
    (A.highMap h).SatMono :=
  Mor.SatMono.of_seq (by rw [highMap_highι]; exact A.satMono_highι b)
    (A.satMono_highι a).monic

theorem range_map_highMap {a b : EReal} (h : a ≤ b) :
    ((A.high b).map (A.high a) (A.highMap h)).range = (A.high a).hn.geE b := by
  have m := ((A.high a).monic_map_iff A _).mpr (A.satMono_highι a).monic
  rw [hn_high, ← m.pull_push ((A.high b).map _ _).range, ← Mor.range_seq, ← map_seq,
    highMap_highι, range_map_highι]

theorem hn_highMap {a b : EReal} (h : a ≤ b) (t : EReal) :
    (A.high b).hn.geE t =
      ((A.high b).map (A.high a) (A.highMap h)).pull ((A.high a).hn.geE t) := by
  rw [A.hn_high b, A.hn_high a, ← Mor.seq_pull, ← map_seq, highMap_highι]

variable (s : Slab)

/-- Bundle of slopes in the slab. -/
@[instance_reducible]
def grade : R.Bundle :=
  ((A.high s.a).rational_geE s.b).quotBundle

/-- Projection to the grade. -/
def gradeπ : Mor (A.high s.a).obj (A.grade s).obj :=
  ((A.high s.a).sat ((A.high s.a).hn.geE s.b)).proj

theorem epic_gradeπ : (A.gradeπ s).Epic := Sb.proj_epic _

theorem map_gradeπ :
    (A.high s.a).map (A.grade s) (A.gradeπ s) =
      ((A.high s.a).hn.geE s.b).proj :=
  ((A.high s.a).rational_geE s.b).quotBundle_map

theorem ker_map_gradeπ :
    ((A.high s.a).map (A.grade s) (A.gradeπ s)).ker =
      (A.high s.a).hn.geE s.b := by rw [map_gradeπ, Sb.ker_proj]

theorem short_grade : ShortExactA (A.highMap s.le) (A.gradeπ s) := by
  refine ⟨(A.satMono_highMap s.le).monic, ExactA.iff_range.mpr ?_, A.epic_gradeπ s⟩
  rw [← ((A.high s.b).isSat_range _ (A.satMono_highMap s.le)).sat_eq,
    ← ((A.high s.a).isSat_ker (A.grade s) (A.gradeπ s)).sat_eq,
    range_map_highMap, ker_map_gradeπ]

theorem rank_grade :
    (A.grade s).rank = s.diff fun r => Ranked.rk (A.hn.geE r) := by
  rw [Slab.diff, ← A.rank_high, ← A.rank_high, rank_eq_rk, rank_eq_rk, rank_eq_rk]
  exact eq_sub_of_add_eq' (R.rk_exact (A.short_grade s)).symm

theorem hn_grade (t : EReal) :
    (A.grade s).hn.geE t = ((A.high s.a).map (A.grade s) (A.gradeπ s)).push
      ((A.high s.a).hn.geE t) := by
  induction t with
  | coe t =>
    exact (A.high s.a).hn_of_tight_ker (A.grade s) (A.epic_gradeπ s)
      (by rw [ker_map_gradeπ]; exact tight_geE ..) _
  | bot =>
    rw [Score.geE_bot, Score.geE_bot, map_gradeπ, Mor.push_top, (Sb.proj_epic _).range]
  | top => rw [Score.geE_top, Score.geE_top, Mor.push_bot]

theorem hn_high_top (r : EReal) : (A.high r).hn.geE r = ⊤ := by
  rw [hn_high, ← top_le_iff, ← Mor.push_le_iff, Mor.push_top, range_map_highι]

theorem hn_grade_top : (A.grade s).hn.geE s.a = ⊤ := by
  rw [hn_grade, hn_high_top, Mor.push_top, map_gradeπ, (Sb.proj_epic _).range]

theorem hn_grade_bot : (A.grade s).hn.geE s.b = ⊥ := by
  rw [hn_grade, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, ker_map_gradeπ]

theorem inRange_grade {a b : ℝ} (ha : ↑a ≤ s.a) (hb : s.b ≤ ↑b) :
    (A.grade s).hn.InRange a b := by
  constructor <;> intro t <;> rw [Score.ge_constant] <;> split
  · rename_i h
    exact (A.hn_grade_top s).ge.trans
      ((A.grade s).hn.geE_antitone ((EReal.coe_le_coe_iff.mpr h).trans ha))
  · exact bot_le
  · exact le_top
  · rename_i h
    exact ((A.grade s).hn.geE_antitone (hb.trans (EReal.coe_le_coe_iff.mpr
      (le_of_not_ge h)))).trans (A.hn_grade_bot s).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
