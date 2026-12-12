module

import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.TimeBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LabelDisplacement
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.ChangeSlotProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
A trip on an alias, a shear, a punctured line.
Shear: adapt Mint/impact_bound; note no Antipodal needed.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec Equiv ArithmeticLayout
open scoped UpperHalfPlane
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Speed.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.MoreSpeed.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexFacts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CoverDepthLaw.holds

variable (L : TensorBand)

abbrev Token := Perm (L.X × L.X)

/-- Main-only. -/
def left : Perm L.X →* Token L where
  toFun g := g.prodCongr (.refl _)
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev leftLabels := (left L).comp (labels L)

/-- Cold shear, a column. -/
def flick (rev : Bool) (j : L.n) (v : L.n → ℤ) : Token L :=
  duet false (tip false (pluck rev j v))

/-- Matrix of a permutation. -/
def token (σ : Token L) : MatrixFamily L := fun _ _ _ => (thump σ).pmat ℂ

variable {L} {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {D e : ℝ}

lemma run_left (σ : Perm L.X) (x y : a.c.fuel.A L.X) :
    run (left L σ) (x ⊠ y) = (run σ x ⊠ y) := by
  change run ((σ : L.X ⇝ L.X) ⨷ (idG : L.X ⇝ L.X)) _ = _
  rw [run_par,run_id]

lemma left_add (σ : Perm L.X) (hσ : ∀ x y, σ (x+y) = σ x + σ y)
    (x y : L.X × L.X) : left L σ (x+y) = left L σ x + left L σ y :=
  Prod.ext (hσ ..) rfl

lemma GridPath.rename (hD : 0 ≤ D) (σ : Perm L.X) (hσ : ∀ x y, σ (x+y) = σ x + σ y)
    {x y : a.c.fuel.A L.X} (hx : Caps t.l t.u x) (h : y = run σ x) :
    GridPath W D e 1 x y (token L (left L σ)) := by
  subst y
  intro η
  have m := caps_witness L W
  apply Trail.single
  exact Lane.last (σ := left L σ) ⟨hx.pack m,(hx.run ⟨σ,hσ⟩).pack m,left_add σ hσ,
    by rw [run_left,dist_self]; exact hD⟩

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}

lemma GridPath.cut
    {ρ : deck p →* Perm L.X} {f : ℍ → a.c.fuel.A L.X}
    {C} (o : Oval t k C e p ρ f) (d : C ≤ D)
    {x y : ℍ} (edge : Edges U (p x) (p y) D k)
    {r : MatrixFamily L} (cut : ∀ η, Leg a.c.fuel η p ((left L).comp ρ) x y D (cue a η r)) :
    GridPath W D e 1 (f x) (f y) r := by
  let m := witness L W
  have o := o.mono (one_le_two.trans a.c.large) d le_rfl
  have joint : Oval t k D e p ((left L).comp ρ) (fun z => f z ⊠ m) := by
    refine o.map (isometry_pack_right m) (StateCross.wMap_right PreservesInterpolation.wMap_pack _)
      (fun γ z => ?_) (fun z => (o.caps z).pack (caps_witness ..)) (fun γ => left_add _ (o.sum γ))
    rw [o.eqv,MonoidHom.comp_apply,run_left]
  exact fun η => Trail.single (Lane.step joint edge (cut η))

/-- Integral column in Hodge frame with small coordinates supported in type zero. -/
def FrameBound {n : Type} [DecidableEq n] [Fintype n]
    (B : Pairing n) (F : Filtration n) (v : n → ℤ) (M : ℝ) : Prop :=
  ∃ (q : n → ℤ) (g : Matrix n n ℂ) (u : n → ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame B F q g ∧
    (fun i => (v i : ℂ)) = g *ᵥ u ∧ (∀ i, q i ≠ 0 → u i = 0) ∧ (∀ i, ‖u i‖ ≤ M)

def radius (n : Groups.FI) (T M : ℝ) : ℝ :=
  Fintype.card n.α * (200 * T * M)

variable {B : Pairing L.n} {F : Filtration L.n} {v : L.n → ℤ} {M C : ℝ} {N : ℕ}
lemma GridPath.plink (s : PairingBounds L B W C e N)
    (h : FrameBound B F v M) (d : radius L.I t.width M ≤ D)
    (rev : Bool) (j : L.n) :
    GridPath W D e 1 (lamp L B W F) (lamp L B W F) (token L (flick L rev j v)) := by
  intro η
  have c := (caps_lamp (B:=B) (F:=F) (W:=W)).pack (caps_witness L W)
  refine Trail.single (Lane.last (σ := flick L rev j v) ⟨c,c,?_,?_⟩)
  · intro x y; simp [flick,duet_apply,tip_add]; abel

  -- adapt Mint.Plays.hit
  refine (duet_cost L.R _ _ _ _ rfl rfl (StateSpace.lipschitz_restrict _)
    (fun _ _ => StateSpace.restrict_wire_int ..) false rev j _).trans (le_trans ?_ d)
  obtain ⟨q,g,u,hf,vu,b,sz⟩ := h
  have coords : frameCoords false g (fun i => (v i : ℂ)) = u := by
    rw [vu]
    simp [frameCoords,mulVec_mulVec,nonsing_inv_mul g ((isUnit_iff_isUnit_det _).mp hf.isUnit)]
  rw [Vec.Variations.assignment.choice hf.positive (s.coins hf.positive) hf,
    impact_frame _ _ _ _ _ hf.isUnit,coords,pluck_single,
    radius,← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  have ha := Vec.Speed.atA.localized_shear (s.maxwell 0 (by simp)) s.localized
  refine (impact_sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : q i = 0
  · refine (impact_letter StateSpace.ctensor_cfamily
      (fun _ _ _ => Vec.MoreSpeed.atA.family_move _) ha _ i j (by simp [h]) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ ha.1)
    cases rev <;> simpa using sz i
  rw [b _ h, neg_zero, ite_self, single_zero, impact_zero]
  exact mul_nonneg ha.1 ((norm_nonneg _).trans (sz i))

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
