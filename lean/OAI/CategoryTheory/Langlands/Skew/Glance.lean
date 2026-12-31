module

public import OAI.CategoryTheory.Langlands.Skew.Sat
public import OAI.CategoryTheory.Langlands.Skew.Tensor
public import OAI.NumberTheory.Langlands.SerreFractions

/-!
# Localizing at full rank

A criterion by widths (`Test`) as in the central case.
`Glance` is the localization. Existence: see Localize.lean.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

open Filter Topology

variable {M : Model} {A B C : Bundle M}

def FullRank (f : Mor A B) : Prop :=
  eventualRank (len M.C) f = bulk A ∧ eventualRank (len M.C) f = bulk B

variable {D : Ac.{0}} [Abel D] [Measured D]

structure Test (F : AF (Bundle M) D) : Prop where
  rank {A B : Bundle M} (f : Mor A B) : (len D).rk (F.map f) = eventualRank (len M.C) f

/-- A choice of generic fiber (right fractions localization on
same objects, abelian, measured). -/
structure Glance (M : Model) where
  d : Serre.Data (Bundle M)
  ab : Abel d.cat
  ms : @Measured d.cat ab
  test : @Test _ _ ab ms d.F
  loc : d.RightFrac FullRank

namespace Glance
variable (G : Glance M)

/-- The generic category. -/
@[instance_reducible] def cat := G.d.cat

instance : Abel G.cat := G.ab
instance : Measured G.cat := G.ms

/-- The localization functor. -/
abbrev F : AF (Bundle M) G.cat := G.d.F

abbrev rep (X : G.cat) : Bundle M := X

theorem behavior : Test G.F := G.test

end Glance

namespace Test

variable {F : AF (Bundle M) D} (t : Test F)
include t

theorem tends (f : Mor A B) :
    Tendsto (slope (len M.C) f) atTop (𝓝 ((len D).rk (F.map f))) := by
  rw [t.rank]
  exact slope_tends ..

theorem linear {f : Mor A B} {r : ℝ}
    (h : ∀ d : ℝ≥0, spanAt (len M.C) f d = d * r) :
    (len D).rk (F.map f) = r := by
  refine tendsto_nhds_unique (t.tends f) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [slope, h, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hd.ne')]

theorem bulk_eq (X : Bundle M) : len D (F X) = bulk X := by
  rw [← Length.rk_aid, ← F.map_aid]
  exact t.linear fun d => by rw [spanAt, AF.map_aid, Length.rk_aid]; exact length_win ..

theorem iso (f : Mor A B) : (F.map f).IsIso ↔ FullRank f := by
  rw [(len_faithful D).isIso_iff, t.rank, t.bulk_eq, t.bulk_eq]; rfl

theorem bound (f : Mor A B) (d : ℝ≥0) :
    (len M.C).rk ((win d).map f) ≤ d * (len D).rk (F.map f) := by
  rcases eq_or_ne d 0 with rfl|h
  · exact ((len M.C).rk_le_src _).trans (by rw [length_win A 0]; simp)
  rw [mul_comm, ← div_le_iff₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h))]
  exact ge_of_tendsto (t.tends f) ((eventually_ge_atTop d).mono fun _ hd => slope_mono _ f hd)

theorem mono {f : Mor A B} (h : StrictIn f) : (F.map f).Monic := by
  rw [(len_faithful D).monic_iff, t.bulk_eq]
  exact t.linear fun d => ((len M.C).rk_monic (h d)).trans (length_win ..)

theorem epi {f : Mor A B} (h : ∀ d, ((win d).map f).Epic) : (F.map f).Epic := by
  rw [(len_faithful D).epic_iff, t.bulk_eq]
  exact t.linear fun d => ((len M.C).rk_epic (h d)).trans (length_win ..)

theorem faithful : F.Faithful := by
  intro X Y f g e
  apply sub_eq_zero.mp
  refine win_ext fun d => ?_
  rw [AF.map_zero, ← (len_faithful M.C).rk_eq_zero]
  refine le_antisymm ?_ ((len M.C).rk_nonneg _)
  simpa [e] using t.bound (f - g) d

theorem complex {f : Mor A B} {g : Mor B C} :
    F.map f ≫ₐ F.map g = 0 ↔ ∀ d, (win d).map f ≫ₐ (win d).map g = 0 := by
  rw [← F.map_seq, ← F.map_zero]
  constructor
  · exact fun e d => by rw [← AF.map_seq, t.faithful e, AF.map_zero]
  · exact fun h => congrArg F.map (win_ext fun d => by rw [AF.map_seq, AF.map_zero, h])

theorem exact {f : Mor A B} {g : Mor B C}
    (h : ∀ d, ExactA ((win d).map f) ((win d).map g)) :
    ExactA (F.map f) (F.map g) := by
  have z := t.complex.mpr fun d => (h d).seq_eq_zero
  apply (len_faithful D).exact_of_rk_add z ((len D).rk_add_le_of_seq_zero z |>.antisymm ?_)
  rw [t.bulk_eq, bulk, ← (len M.C).rk_add (h 1)]
  simpa using add_le_add (t.bound f 1) (t.bound g 1)

theorem short {f : Mor A B} {g : Mor B C} (h : Strict f g) : ShortExactA (F.map f) (F.map g) :=
  ⟨t.mono h.strictIn, t.exact fun d => (h d).exact, t.epi fun d => (h d).epic⟩

variable [LengthComplete M.C]

theorem ker (f : Mor A B) : ∃ (X : Bundle M) (i : Mor X A),
    StrictIn i ∧ ExactA (F.map i) (F.map f) := by
  obtain ⟨S, hs, h, l⟩ := sat_inner f
  obtain ⟨X, _, i, _, s, e⟩ := hs.sequence
  refine ⟨X, i, s.strictIn, (len_faithful D).exact_of_rk_add (t.complex.mpr fun d =>
    Mor.range_le_ker_iff.mp (by rw [e]; exact h d)) ?_⟩
  rw [← eq_sub_iff_add_eq, t.rank f, t.bulk_eq]
  refine t.linear fun d => ?_
  rw [mul_sub, bulk, ← length_win A d, ← l, ← e]; rfl

theorem image (f : Mor A B) : ∃ (X : Bundle M) (i : Mor X B),
    StrictIn i ∧ (F.map i).range = (F.map f).range := by
  obtain ⟨S, hs, h, l⟩ := sat_outer f
  obtain ⟨X, _, i, _, s, e⟩ := hs.sequence
  refine ⟨X, i, s.strictIn, Eq.symm ((len_faithful D).sb_eq ?_ ?_)⟩
  · obtain ⟨g, hg⟩ := (s.strictIn.factor f).mp fun d => by rw [e]; exact h d
    rw [← hg, F.map_seq]; exact Mor.range_seq_le ..
  · rw [← Length.rk, t.rank]
    refine (t.linear fun d => ?_).symm
    rw [← l, ← e]; rfl

end Test
end OAI.CategoryTheory.Langlands.Skew
