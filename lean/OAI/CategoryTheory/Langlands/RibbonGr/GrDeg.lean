module
public import OAI.CategoryTheory.Langlands.RibbonGr.GrAbel
public import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential reweighting

An additive (not necessarily positive) real-valued invariant on C induces
one on Gr C by multiplying by exp(-i) in grade i.
-/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C]

section
variable {X Y Z : Gr C} (f : Mor X Y) (g : Mor Y Z)

theorem proj_fixed (X : Gr C) (i : ℝ) (x : El (proj X i).range.obj) :
    proj X i ((proj X i).range.incl x) = (proj X i).range.incl x := by
  obtain ⟨y,hy⟩ := (proj X i).range.incl_mem x
  rw [← hy, ← Mor.seq_apply, proj_idem]

theorem sendsRange (i : ℝ) : f.Sends (proj X i).range (proj Y i).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨f x, ?_⟩
  rw [← Mor.seq_apply, ← proj_nat, Mor.seq_apply]

theorem shortRange (h : ShortExactA f g) (i : ℝ) :
    ShortExactA (sendsRange f i).restrict (sendsRange g i).restrict := by
  constructor
  · intro a b e
    apply (proj X i).range.incl_monic
    apply h.monic
    simpa using congrArg (proj Y i).range.incl e
  · intro b
    constructor
    · intro he
      obtain ⟨a,ha⟩ := (h.exact ((proj Y i).range.incl b)).mp
        (by simpa using congrArg (proj Z i).range.incl he)
      refine ⟨(proj X i).factor a, (proj Y i).range.incl_monic ?_⟩
      rw [Mor.Sends.restrict_incl_apply, Mor.factor_incl_apply, ← Mor.seq_apply, proj_nat,
        Mor.seq_apply, ha, proj_fixed]
    · rintro ⟨a,rfl⟩
      apply (proj Z i).range.incl_monic
      rw [Mor.Sends.restrict_incl_apply, Mor.Sends.restrict_incl_apply, Mor.map_zero]
      exact (h.exact _).mpr ⟨_,rfl⟩
  · intro c
    obtain ⟨b,hb⟩ := h.epic ((proj Z i).range.incl c)
    refine ⟨(proj Y i).factor b, (proj Z i).range.incl_monic ?_⟩
    rw [Mor.Sends.restrict_incl_apply, Mor.factor_incl_apply, ← Mor.seq_apply, proj_nat,
      Mor.seq_apply, hb, proj_fixed]
end

structure Signed (C : Ac) [Abel C] where
  d : C → ℝ
  add {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g → d Y = d X + d Z

namespace Signed
variable (s : Signed C) {X Y : C}

theorem viaIso (e : IsoA X Y) : s.d Y = s.d X + s.d 0 :=
  s.add (g := 0) (f := e.hom)
    ⟨e.hom_monic, fun y => iff_of_true (by simp) (e.hom_epic y),
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

@[simp] theorem zero : s.d 0 = 0 :=
  (add_eq_left.mp (s.viaIso (IsoA.refl 0)).symm)

theorem iso (e : IsoA X Y) : s.d X = s.d Y := by simpa using (s.viaIso e).symm

theorem eq_zero (hx : IsZeroA X) : s.d X = 0 := (s.iso hx.isoZero).trans s.zero

theorem plus (X Y : C) : s.d (bip X Y) = s.d X + s.d Y :=
  s.add (bip.short_inl ..)

/-- Contribution in grade i. -/
def part (A : Gr C) (i : ℝ) : ℝ :=
  Real.exp (-i) * s.d (U (proj A i).range.obj)

theorem part_zero {A : Gr C} {i : ℝ} (h : proj A i = 0) : s.part A i = 0 := by
  rw [part, s.eq_zero, mul_zero]
  apply U.map_isZero
  apply IsZeroA.iff_elements.mpr
  intro x
  apply (proj A i).range.incl_monic
  rw [Mor.map_zero, ← proj_fixed]
  generalize (proj A i).range.incl x = y
  rw [h, Mor.zero_apply]

theorem finite_part (A : Gr C) : (Function.support (s.part A)).Finite := by
  apply (dec A).finite.subset
  intro i hi h
  exact hi (s.part_zero (faithful h))

def lift : Signed (Gr C) where
  d A := ∑ᶠ i, s.part A i
  add {A B T f g} h := by
    rw [← finsum_add_distrib (s.finite_part A) (s.finite_part T)]
    apply finsum_congr
    intro i
    rw [part, s.add (exact_U (shortRange f g h i)), mul_add]
    rfl

theorem lift_single {A : Gr C} {i : ℝ} (h : Single A i) :
    s.lift.d A = Real.exp (-i) * s.d (U A) := by
  rw [show s.lift.d A = ∑ᶠ j, s.part A j from rfl, finsum_eq_single _ i]
  · have e : (proj A i).range.incl.IsIso := (proj A i).range.incl_monic.isIso (by
      intro x
      refine ⟨(proj A i).factor x, ?_⟩
      rw [Mor.factor_incl_apply, h.proj, Mor.aid_apply])
    rw [part, s.iso (U.iso e.iso)]
  · intro j hj
    refine s.part_zero (faithful ?_)
    rw [U_proj, h.formula, ite_eq_right hj.symm, AF.map_zero]

theorem lift_pos {A : Gr C} (ha : ¬ IsZeroA A)
    (hpos : ∀ {B : Gr C} {f : Mor B A}, f.Monic → ¬ IsZeroA (U B) → 0 < s.d (U B)) :
    0 < s.lift.d A := by
  apply finsum_pos _ _ (s.finite_part A)
  · intro i
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases h : IsZeroA (U (proj A i).range.obj)
    · exact le_of_eq (s.eq_zero h).symm
    · exact (hpos (proj A i).range.incl_monic h).le
  · by_contra! hn
    apply ha
    apply isZero_iff.mpr
    apply (dec A).ext_out
    intro i
    rw [Mor.seq_aid, Mor.seq_zero, ← U_proj]
    have h0 : IsZeroA (U (proj A i).range.obj) := by
      by_contra h
      exact (hn i).not_gt (mul_pos (Real.exp_pos _) (hpos (proj A i).range.incl_monic h))
    rw [← (proj A i).factor_incl, AF.map_seq, h0.eq_from (U.map (proj A i).range.incl), Mor.seq_zero]

theorem viaPlus {D : Ac} (F : AF D C) {A B T : D} (e : IsoA (bip A B) T) :
    s.d (F T) = s.d (F A) + s.d (F B) :=
  (s.iso ((F.iso e.symm).trans (F.bipIso A B))).trans (s.plus ..)

theorem ofPlus {T : C} (e : IsoA (bip X Y) T) : s.d T = s.d X + s.d Y :=
  (s.iso e.symm).trans (s.plus ..)
