module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitArithmeticTransport
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitComparison

/-!
# An epimorphism from the limiting mixed variation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

variable {J : Hall}

def go (j : Pass J B.D) := j.ψ.comp B.base.ψ

lemma go_eval (j : Pass J B.D) (x) (t) :
    J.eval x (go j t) = centerPt (j.lift x) t := by
  rw [centerPt,j.loc_lift]; rfl

def InverseLeadingTerm (G : Geometry B) (j : Pass J B.D) (d : J.A) : Prop :=
  ∀ x, J.eval x d = ((G.eval (centerPt (j.lift x))).coeff 2)⁻¹

lemma accent_exists (h : G.Good) (j : Pass J B.D) : ∃ d, InverseLeadingTerm G j d := by
  have u : IsUnit (go j (G.poly.coeff 2)) := by
    rw [Plain.unit_hall]
    intro p
    have k := (h.double _ (dry (j.pt p))).2
    change ((G.poly.map (B.base.pt (j.pt p)).toRingHom).coeff 2) ≠ 0 at k
    rw [Polynomial.coeff_map] at k
    exact k
  exact ⟨u.unit⁻¹.val, fun x => by
    rw [map_units_inv,IsUnit.unit_spec,go_eval]
    exact congrArg _ (Polynomial.coeff_map ..).symm⟩

def rigA (j : Pass J B.D) (T : LineCohomology.Line G n) :=
  (T.K.S.val.map (·.coeff 0)).map (go j)

lemma rigA_eval (j : Pass J B.D) (T : LineCohomology.Line G n) (x) :
    (rigA j T).map (J.eval x) = rig₀ T (centerPt (j.lift x)) :=
  Matrix.ext fun _ _ => (go_eval ..).trans (Polynomial.coeff_map ..).symm

def introA (G : Geometry B) (n : Type) [DecidableEq n] (J : Hall) (d : J.A) :
    Matrix n (G.Index n) J.A :=
  of fun i j => if j.1.val = 0 ∧ i = j.2 then d else 0

omit [Fintype n] in
lemma InverseLeadingTerm.intro_eval {j : Pass J B.D} {d} (hd : InverseLeadingTerm G j d) (x) :
    (introA G n J d).map (J.eval x) = G.R n (centerPt (j.lift x)) := by
  ext i t
  simp only [introA,Geometry.R, Matrix.map_apply,Matrix.smul_apply,of_apply,smul_eq_mul]
  split <;> simp [hd x]

variable [Tangent.Current] {k : Type} [DecidableEq k] [Fintype k]
  {j : Pass J B.D} {V : Panel 2 J k}

structure LimitEpi {c : BoundaryVariation b W} (u : (c.panel.pull j).Map V) : Prop where
  epi : u.Epi
  kills : u.β * c.N = 0
  kernel (v) : c.nc *ᵥ v = 0 → u.β.map σ *ᵥ v = 0

namespace Band
variable {a : SlitMarking D b} (g : Band a T j V)

def dR (d : J.A) :=
  g.link.dR * (rigA j T * introA G n J d)

variable (S : ∀ x, MarkedSector D (j.lift x)) (f : ConvolvedVariation D T W) (c : BoundaryVariation b W)
  {d : J.A} (hd : InverseLeadingTerm G j d)

-- parameters f hd explicit
include g S

def key (f : ConvolvedVariation D T W) (c : BoundaryVariation b W) (hd : InverseLeadingTerm G j d) :
    (c.panel.pull j).Map V where
  β := g.bet (S J.zero)
  ar x y r := by
    nth_rw 1 [g.const (S J.zero) f c (S x)]
    rw [g.ar (S x) f c (S y),g.const (S J.zero) f c (S y)]
    rfl
  morph x := by
    rw [g.const (S J.zero) f c (S x)]
    exact ⟨Groups.isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,
      g.weight _ f c,g.filt _ f c⟩
  dR := g.dR d
  comm x := by
    change _ = (g.bet (S J.zero)).map σ * (c.P (j.lift x)).val
    rw [dR,Matrix.map_mul,Matrix.map_mul,rigA_eval,hd.intro_eval,
      g.const (S J.zero) f c (S x), g.cmp _ f c, Matrix.mul_assoc]

lemma limitEpi : LimitEpi (g.key S f c hd) where
  epi := g.epi (S J.zero) f c
  kills := by
    apply Matrix.map_injective (σ).injective
    dsimp only
    rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    exact g.kills (S J.zero) f c
  kernel := g.kernel (S J.zero) f c
