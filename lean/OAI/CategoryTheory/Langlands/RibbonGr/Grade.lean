module

public import OAI.CategoryTheory.Langlands.RibbonGr.GrDeg
public import OAI.CategoryTheory.Langlands.RibbonGr.GrTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Ring

/-!
# The graded arithmetic category

Real gradings on both categories, with rank and degree reweighted by exp(-i).
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- The torsion maximum from the ungraded category is stable under the
grading; its universal property also identifies bundle conditions. -/
theorem tor_aux (X : Gr R.C) :
    ∃ (T : Gr R.C) (f : Mor T X), IsTorsion (U T) ∧
      ∀ {A : R.C} [IsTorsion A] (g : Mor A (U X)), g.range ≤ (U.map f).range := by
  obtain ⟨S,hS,hmax⟩ := R.tors_max' (U X)
  have : IsTorsion S.obj := ⟨hS⟩
  have hm {A : R.C} [IsTorsion A] (g : Mor A (U X)) : g.range ≤ S :=
    hmax _ (IsTorsion.of_epic g.factor_epic).zero
  have hs : Stable X S := by
    intro i x hx
    obtain ⟨y,rfl⟩ := Sb.mem_iff.mp hx
    exact hm (S.incl ≫ₐ (dec X).p i) ⟨y, Mor.seq_apply ..⟩
  refine ⟨_, hs.incl, this, fun g => ?_⟩
  change g.range ≤ S.incl.range
  rw [Sb.range_incl]
  exact hm g

theorem tor_iff {X : Gr R.C} : IsZeroA (map R.η X) ↔ IsTorsion (U X) :=
  isZero_iff.trans ⟨fun h => ⟨h⟩, fun h => h.zero⟩

theorem maxTor (X : Gr R.C) :
    ∃ S : Sb X, IsZeroA (map R.η S.obj) ∧
      ∀ T : Sb X, IsZeroA (map R.η T.obj) → T ≤ S := by
  obtain ⟨A,f,hA,h⟩ := tor_aux X
  refine ⟨f.range, tor_iff.mpr (IsTorsion.of_epic (exact_U.map_epic f.factor_epic)), ?_⟩
  intro T hT x hx
  have := tor_iff.mp hT
  exact h (U.map T.incl) (Sb.mem_iff.mp hx)

theorem detect_iff (X : Gr R.C) :
    DetectInto (map R.η) X ↔ IsBundle (U X) := by
  constructor
  · intro h
    obtain ⟨A,f,hA,hm⟩ := tor_aux X
    have e : f = 0 := h ((tor_iff.mpr hA).eq_from _)
    apply isBundle_iff.mpr
    intro S hS
    apply IsZeroA.iff_elements.mpr
    intro x
    obtain ⟨y,hy⟩ := hm S.incl ⟨x,rfl⟩
    apply S.incl_monic
    rw [← hy, e, AF.map_zero, Mor.zero_apply, Mor.map_zero]
  · intro h A f hf
    exact faithful (IsBundle.detect (congrArg U.map hf))

theorem cover (X : Gr R.C) :
    ∃ (A : Gr R.C) (f : Mor A X), DetectInto (map R.η) A ∧ f.Epic := by
  induction X using split_all with
  | @one X i h =>
    obtain ⟨A,f,hA,hf⟩ := R.cover' (U X)
    refine ⟨inc i A, arrow f ((single_inc ..).allows h f), (detect_iff _).mpr ⟨hA⟩, hf⟩
  | iso e ih =>
    obtain ⟨A,f,hA,hf⟩ := ih
    exact ⟨A, _, hA, hf.seq e.hom_epic⟩
  | plus _ _ ih ih' =>
    obtain ⟨A,f,hA,hf⟩ := ih
    obtain ⟨B,g,hB,hg⟩ := ih'
    refine ⟨bip A B, bip.map f g, (detect_iff _).mpr ?_, bip.epic_map hf hg⟩
    have := (detect_iff _).mp hA
    have := (detect_iff _).mp hB
    exact inferInstanceAs (IsBundle (bip (U A) (U B)))

def rk₀ (R : Arith) : Signed R.G := ⟨R.rank, fun h => R.rank_exact h⟩

def deg₀ (R : Arith) : Signed R.C := ⟨R.deg, fun h => R.deg_exact h⟩

theorem lifted_rank_tensor (X Y : Gr R.G) :
    (rk₀ R).lift.d (X ⊗ₒ Y) = (rk₀ R).lift.d X * (rk₀ R).lift.d Y := by
  let r := (rk₀ R).lift
  induction X using split_all with
  | @one X i hx =>
    induction Y using split_all with
    | @one Y j hy =>
      rw [(rk₀ R).lift_single (hx.tensor hy), (rk₀ R).lift_single hx, (rk₀ R).lift_single hy,
        neg_add, Real.exp_add]
      have e : (rk₀ R).d (U (X ⊗ₒ Y)) = _ := R.rank_tensor (U X) (U Y)
      rw [e]
      dsimp only [rk₀]
      ring
    | iso e ih => rw [← r.iso e, ← r.iso ((IsoA.refl X).tensor e), ih]
    | @plus A B _ _ _ ih ih' =>
      rw [r.plus A B, mul_add, ← ih, ← ih']
      exact r.viaPlus (tLeft X) (IsoA.refl _)
  | iso e ih => rw [← r.iso e, ← r.iso (e.tensor (IsoA.refl Y)), ih]
  | @plus A B _ _ _ ih ih' =>
    rw [r.plus A B, add_mul, ← ih, ← ih']
    exact r.viaPlus (tRight Y) (IsoA.refl _)

theorem lifted_deg_tensor (X Y : Gr R.C) (hx : IsBundle (U X)) :
    (deg₀ R).lift.d (X ⊗ₒ Y) =
      (rk₀ R).lift.d (map R.η X) * (deg₀ R).lift.d Y +
      (deg₀ R).lift.d X * (rk₀ R).lift.d (map R.η Y) := by
  let r := (rk₀ R).lift
  let d := (deg₀ R).lift
  refine split_induction (fun A => IsBundle (U A))
    (fun A => d.d (A ⊗ₒ Y) = r.d (map R.η A) * d.d Y + d.d A * r.d (map R.η Y))
    (fun _ hf => IsBundle.of_monic (exact_U.map_monic hf)) ?_ ?_ X hx
  · intro A i ha hA
    refine split_induction (fun _ => True)
      (fun B => d.d (A ⊗ₒ B) = r.d (map R.η A) * d.d B + d.d A * r.d (map R.η B))
      (fun _ _ => trivial) ?_ ?_ Y trivial
    · intro B j hb _
      rw [(deg₀ R).lift_single (ha.tensor hb), (deg₀ R).lift_single ha, (deg₀ R).lift_single hb,
        (rk₀ R).lift_single (ha.map R.η), (rk₀ R).lift_single (hb.map R.η), neg_add, Real.exp_add]
      have e : (deg₀ R).d (U (A ⊗ₒ B)) =
          (rk₀ R).d (U (map R.η A)) * (deg₀ R).d (U B) +
          (deg₀ R).d (U A) * (rk₀ R).d (U (map R.η B)) :=
        R.deg_tensor' (U A) (U B) hA.detectInto
      rw [e]
      ring
    · intro B B' T _ _ _ e _ _ _ h h'
      have he : d.d (A ⊗ₒ T) = d.d (A ⊗ₒ B) + d.d (A ⊗ₒ B') := d.viaPlus (tLeft A) e
      rw [he, h, h', d.ofPlus e, r.viaPlus (map R.η) e]
      ring
  · intro A A' T _ _ _ e _ _ _ h h'
    have he : d.d (T ⊗ₒ Y) = d.d (A ⊗ₒ Y) + d.d (A' ⊗ₒ Y) := d.viaPlus (tRight Y) e
    rw [he, h, h', d.ofPlus e, r.viaPlus (map R.η) e]
    ring

/-- Graded arithmetic; the original system embeds into grade zero. -/
@[instance_reducible] def extn (R : Arith) : Arith where
  C := Gr R.C
  G := Gr R.G
  ηT := mapT R.ηT
  exact := exact_map R.exact
  rightExact_left X _ _ _ f g h hg :=
    R.rightExact_left (U X) (f := U.map f) (g := U.map g) h hg
  exact_leftG X _ _ _ _ _ h := (short_iff ..).mpr (R.exact_leftG (U X) (exact_U h))
  deg := (deg₀ R).lift.d
  rank := (rk₀ R).lift.d
  rank_exact _ _ _ _ _ h := (rk₀ R).lift.add h
  rank_pos _ h := (rk₀ R).lift_pos h (fun _ hz => R.rank_pos hz)
  rank_unit := by
    rw [(rk₀ R).lift_single single_unit, neg_zero, Real.exp_zero, one_mul]
    exact R.rank_unit
  rank_tensor := lifted_rank_tensor
  deg_exact _ _ _ _ _ h := (deg₀ R).lift.add h
  tors_max' := maxTor
  cover' := cover
  unit_bundle' := (detect_iff _).mpr (inferInstanceAs (IsBundle (tUnit R.C)))
  deg_pos' X hx h := by
    have := tor_iff.mp hx
    exact (deg₀ R).lift_pos h (fun hf hz =>
      R.deg_pos' _ (IsTorsion.of_monic (exact_U.map_monic hf)).zero hz)
  exact_left' X hx _ _ _ _ _ h :=
    (short_iff ..).mpr (R.exact_left' (U X) ((detect_iff _).mp hx).detectInto (exact_U h))
  bundle_tensor' X Y hx hy := by
    have := (detect_iff _).mp hx
    have := (detect_iff _).mp hy
    exact (detect_iff _).mpr (inferInstanceAs (IsBundle (U X ⊗ₒ U Y)))
  deg_tensor' X Y hx := lifted_deg_tensor X Y ((detect_iff _).mp hx)
