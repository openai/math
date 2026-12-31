module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Encode
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic.Laws

/-! Sufficient input to produce the period comparison from the diagonal argument. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open _root_.CategoryTheory HTheory
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] [PeriodRings] [PeriodRingModel]

abbrev PageBase := Over (spec (QpBar p))
abbrev line := proj (QpBar p) 2
abbrev origin := basePt (QpBar p)

/-- A natural cup-compatible period map to jets with two tests on scalars. -/
structure Miniature where
  finite {X : PageBase p} (h : SP X) (i) : Module.Finite ℚ_[p] (E p X.left i)
  part (d : ℕ) {X : PageBase p} (h : SP X) (i) : DR.H DR.full X i →+ Page p d X.left i
  natural {X Y} (hx : SP X) (hy : SP Y) {d e} (l : e ≤ d)
      (g : Gp p) (f : Y.left ⟶ X.left) (w : f ≫ X.hom = Y.hom ≫ sp g.toRingHom) (i x) :
    printMap l g f i (part d hx i x) = part e hy i (DR.map DR.full g.toRingHom f w i x)
  cup (d) {X} (hx : SP X) {i j k} (e : i+j=k) (x y) :
    part d hx k (DR.cup (DR.self DR.full) X e x y) =
      printCup p d X.left e (part d hx i x) (part d hx j y)
  vanishes (d) {X} (hx : SP X) {i x} :
    x ∈ DR.Fil X i d → part d hx i x = 0
  constant (d) (h : SP (origin p)) (z : ℤ_[p]) :
    part d h 0 (algebraMap ℚ_[p] (QpBar p) z • DR.unit _) =
      algebraMap ℚ_[p] _ z ⊗ₜ (E p _).one
  residue (h : SP (origin p)) (x : Inte p) :
    same (J.res p) (part 1 h 0 (x.val • DR.unit _)) =
      algebraMap (QpBar p) _ x.val ⊗ₜ (E p _).one

variable {p}

namespace Miniature

variable (m : Miniature p)

/-- The calibration test on the projective line. -/
def Lit (c : RAdic.Chern (QpBar p) p) : Prop :=
  ∀ h : SP (line p), ∃ x μ, Associated μ (BdRPlus.t p) ∧
    m.part 2 h 2 x = J.mk p 2 μ ⊗ₜ c _ (projO _ 2)

variable {X Y : PageBase p} (hx : SP X) (hy : SP Y)

private lemma complete (i x) :
    ∃ y, ∀ d, J.cut p d y = m.part d hx i x := by
  have := m.finite hx i
  refine J.cut_complete _ (fun {d e} l => ?_)
  have h := m.natural hx hx l 1 (𝟙 _) rfl i x
  unfold printMap at h
  erw [RAdic.pull_id, DR.map_id] at h
  exact h

@[no_expose] def whole (i) : DR.H DR.full X i →+ BdRPlus p ⊗[ℚ_[p]] E p X.left i where
  toFun x := (m.complete hx i x).choose
  map_zero' := J.cut_ext fun d => by rw [(m.complete ..).choose_spec,map_zero,map_zero]
  map_add' x y := J.cut_ext fun d => by
    rw [(m.complete ..).choose_spec,map_add,map_add,
      (m.complete ..).choose_spec,(m.complete ..).choose_spec]

lemma cut_whole (d i x) :
    J.cut p d (m.whole hx i x) = m.part d hx i x := (m.complete ..).choose_spec d

lemma whole_cup {i j k} (e : i+j=k) (x y) :
    m.whole hx k (DR.cup (DR.self DR.full) X e x y) =
      baseChange₂ _ ((E p X.left).cup e) (m.whole hx i x) (m.whole hx j y) := by
  refine J.cut_ext fun d => ?_
  rw [cut_whole,m.cup]
  rw [J.cut,same_cup]
  erw [m.cut_whole,m.cut_whole]

lemma whole_natural (g : Gp p) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp g.toRingHom) (i x) :
    across (J.action g) (RAdic.pull etale p f i) (m.whole hx i x) =
      m.whole hy i (DR.map DR.full g.toRingHom f w i x) := by
  refine J.cut_ext fun d => ?_
  rw [cut_whole, ← m.natural hx hy (le_refl d), ← m.cut_whole]
  exact (across_same _ _ (J.action g) _ (J.push_mk (le_refl d) g) _ _).symm

lemma whole_constant (h : SP (origin p)) (z : ℤ_[p]) :
    m.whole h 0 (algebraMap ℚ_[p] (QpBar p) z • DR.unit _) =
      algebraMap ℚ_[p] _ z ⊗ₜ (E p _).one := by
  refine J.cut_ext fun d => ?_
  rw [cut_whole,constant,J.cut,same_tmul,AlgHom.commutes]

end Miniature
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
