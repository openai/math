module

public import OAI.NumberTheory.EffectiveVojta.HeightPresentation
public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Vojta.FixedRank.Fibre
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Heights of generating systems

`Generator.valueLists_eq` identifies the possible lists of values with
unit multiples of the evaluation tuple in line bundle coordinates.
Such lists always exist and give the same height. The height is invariant
under extension of algebraic fields.
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}} (G : Generator Y) {L : Y.Line}

theorem Generator.generates (e : G.L ≅ sheaf L) :
    L.Generates (fun i => raw e (G.s i)) :=
  ⟨fun _ => raw_reg e _, fun y =>
    let ⟨i, h⟩ := G.gen y
    ⟨i, (raw_generates e _ _ _).mp h⟩⟩

section
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem Generator.valueLists_eq (e : G.L ≅ sheaf L) (y : Y.pt R) :
    G.valueLists y =
      {vs | ∃ u : Rˣ, vs = List.ofFn (fun i => u.val * y.eval (raw e (G.s i)))} := by
  obtain ⟨b, hb⟩ := FixedRank.exists_basis e y
  ext
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨u, hu, eq⟩ := change_basis b f
    refine ⟨hu.unit, congrArg List.ofFn (funext fun i => ?_)⟩
    rw [values, eq, hb ⊤ (G.s i) le_rfl]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨b.trans (.smulOfUnit u), congrArg List.ofFn (funext fun i => ?_)⟩
    rw [values, LinearEquiv.trans_apply, hb ⊤ (G.s i) le_rfl]
    rfl

theorem Generator.nonempty_valueLists (y : Y.pt R) :
    (G.valueLists y).Nonempty :=
  ⟨_, (FixedRank.has_basis G.line y).some, rfl⟩

theorem Generator.exists_ne_zero_mem (y : Y.pt R) {vs} (h : vs ∈ G.valueLists y) :
    ∃ v ∈ vs, v ≠ 0 := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨i, hi⟩ := (G.generates e).exists_isUnit y.support
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (u.isUnit.mul (hi.map y.evalOs)).ne_zero⟩

end

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem coordHeight_ofFn {n : ℕ} (v : Fin n → F) :
    coordHeight (List.ofFn v) = projectiveHeight v :=
  projectiveHeight_congr
    (Set.ext fun _ => List.mem_iff_get.symm.trans List.mem_ofFn)

namespace Generator

private theorem coordHeight_raw (e : G.L ≅ sheaf L)
    (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = projectiveHeight (fun i => y.eval (raw e (G.s i))) := by
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact (coordHeight_ofFn _).trans
    (projectiveHeight_mul (Set.finite_range _) u.ne_zero)

theorem height_raw (e : G.L ≅ sheaf L) (y : Y.pt F) :
    G.height y = projectiveHeight (fun i => y.eval (raw e (G.s i))) :=
  coordHeight_raw G e y (Classical.epsilon_spec (G.nonempty_valueLists y))

theorem coordHeight_eq (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = G.height y := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  rw [G.height_raw e]
  exact coordHeight_raw G e y h

theorem height_eq (y : Y.pt F) (e : FixedRank.Fibre G.L y.hom ≃ₗ[F] F) :
    G.height y = projectiveHeight (G.values y e) :=
  (G.coordHeight_eq y ⟨e, rfl⟩).symm.trans (coordHeight_ofFn _)

end Generator

variable {F' : Type} [Field F'] [CharZero F'] [Algebra.IsAlgebraic ℚ F']

theorem Generator.height_map (y : Y.pt F) (i : F →+* F') :
    G.height (y.map i) = G.height y := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  rw [G.height_raw e, G.height_raw e]
  simp_rw [y.eval_map]
  exact projectiveHeight_map i _

theorem Presentation.height_map {M : Y.Modules} (P : Presentation M)
    (y : Y.pt F) (i : F →+* F') :
    P.height (y.map i) = P.height y :=
  congrArg₂ (· - ·) (P.pos.height_map y i) (P.neg.height_map y i)

end OAI.NumberTheory.EffectiveVojta
