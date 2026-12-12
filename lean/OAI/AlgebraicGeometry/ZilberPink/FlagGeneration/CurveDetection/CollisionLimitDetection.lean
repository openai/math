module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitScalarQuotient
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitFiltrationPropagation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitEpimorphism
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionDetection
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Detection by a convolved variation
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

variable [DecidableEq ι] [Tangent.Current]
open Groups MiddleConvolution

lemma test {s : Set ℂ} (d : ConfigFamily D.cove.out s)
    (o : PuncturedPlane s) (y : B.D.Mark) (e : B.D.loc y = d.param o)
    (t : d.Timed D.t)
    {V : PeriodVariation B n} (good : V.Good) (c : BoundaryVariation b V)
    (H : Matrix n n ℂ) (i j : ℤ)
    (stable : MiddleConvolution.Stable (d.band c.panel.toArithmeticSystem o y e) (hem c))
    (h : ∀ᶠ z in 𝓝[seam D.t y] y, loses c H i j z) :
    H ∈ tested (d.band c.panel.toArithmeticSystem o y e) ((c.fiber y).F i) (bank c y j) := by
  intro g hg
  obtain ⟨k,hk⟩ := (d.band _ _ _ e).inv_mem hg
  obtain ⟨q,rfl⟩ := all_loops k
  let p := sailPath d.param y e q
  let l := B.D.covering.liftPath p y p.source
  let x := l 1
  let r : Path y x := ⟨l,B.D.covering.liftPath_zero ..,rfl⟩
  have loc k : B.D.loc (l k) = p k := congrFun (B.D.covering.liftPath_lifts ..) k
  have m k : l k ∈ seam D.t y := by
    intro j ne
    rw [center,center,loc]
    conv_rhs => rw [e]
    exact t.slice (q k) o j ne
  have pass := ship c good H i j h r m
  have v := (loc 1).trans p.target
  have : GeneralLinearGroup.map σ (c.panel.shift y x v.symm) = g := by
    rw [c.panel.toArithmeticSystem.shift_symm,map_inv]
    rw [rep_loop] at hk
    exact (congrArg Inv.inv hk).trans (inv_inv _)
    exact v

  have morph : (c.fiber y).IsHom (c.fiber x) g.val := by
    rw [← this]
    exact c.morph _ _ v.symm
  have shift p : glSub g ((c.fiber y).F p) = (c.fiber x).F p :=
    morph.triple.strictF_surj (c.fiber y).opposed (c.fiber x).opposed (msurj_gl _) p
  rw [shift,bank, SupHomClass.map_sup,(stable g hg).glSub_eq,shift]
  exact fun u hu => pass ⟨u,hu,rfl⟩

variable {k : Type} [DecidableEq k] [Fintype k]
  {J : Hall} {j : Pass J B.D} {V : Panel 2 J k}

omit [DecidableEq ι] in
lemma LimitEpi.bd {c : BoundaryVariation b W} {u : (c.panel.pull j).Map V}
    (h : LimitEpi u) :
    fold c ≤ (u.β.map σ).mulVecLin.ker := by
  refine sup_le (fun v hv => h.kernel v hv) ?_
  rintro _ ⟨w,rfl⟩
  change _ *ᵥ (c.N.map σ *ᵥ w) = 0
  rw [mulVec_mulVec,← Matrix.map_mul,h.kills,Matrix.map_zero _ (map_zero _),zero_mulVec]

omit [DecidableEq ι] in
lemma LimitEpi.opening {c : BoundaryVariation b W} {u : (c.panel.pull j).Map V}
    (h : LimitEpi u) (x p) :
    ((c.fiber (j.lift x)).F p).map (u.β.map σ).mulVecLin = (V.fiber x).F p :=
  (u.morph x).triple.strictF_surj
    (c.fiber (j.lift x)).opposed (V.fiber x).opposed
    ((surjective_mulVec_map_iff _ σ).mpr h.epi) _

lemma ConvolvedVariation.finds [CocycleExtension]
    (f : ConvolvedVariation D T W) (a : SlitMarking D b)
    {R : VariationBase B} (gen : R.Generates W.toArithmeticSystem)
    {c : BoundaryVariation b W} {u : (c.panel.pull j).Map V} (limitEpi : LimitEpi u)
    (m : ℕ)
    (wide : ∃ h, (∀ p, T.High p h) ∧ ∀ s, (V.fiber s).F (h+1+m) = ⊤) :
    GeometricDetection.HodgeTest m R G.u D.t u := by
  refine ⟨f.good,gen,f.nonzero a c,f.speed,limitEpi.epi,limitEpi.kills,?_⟩
  obtain ⟨h,high,right⟩ := wide
  intro x q start line H P kills square loss
  let y := j.lift x
  have db := f.wide c y high
  have kb : hem c ≤ bank c y (h+1) := le_sup_left
  obtain ⟨s,d,o,e,t,dial⟩ := f.cold_dial a (B.D.loc y)
  have lock := f.cold_simpleSocle a c d o y e.symm dial (fun l => db (l.trans kb))
  have ab : (c.fiber y).F (h+1+m) ≤ bank c y (h+1) :=
    le_trans ((c.fiber y).opposed.antiF (by omega)) le_sup_right
  refine lock.scan (f.scales d o y e.symm a c dial) ab kb db ?_ ?_ limitEpi.bd
    ((limitEpi.opening x _).trans (right x)) square
  · rintro _ ⟨w,rfl⟩
    rw [mulVecLin_apply,mulVec_mulVec,kills,zero_mulVec]
    exact Submodule.zero_mem _
  · apply test d o y e.symm t f.good c H _ _ lock.base
    have mY : y ∈ seam D.t y := fun _ _ => rfl
    rw [← germ_chart mY start line.self_of_nhds.1 (line.mono fun _ k => k.2), eventually_map]
    filter_upwards [loss] with z hz
    rintro _ ⟨v,hv,rfl⟩
    rw [bank,sup_comm]
    have g := hz _ _ hv
    rw [add_sub_cancel_right] at g
    exact g
