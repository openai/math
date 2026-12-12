module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.AffineCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs

/-!
Archimedean realization of a chart. Adapting *Arithmetic estimates* Till.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open SurfaceMetric TopologicalSpace
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {C D e : ℝ} {c N : ℕ}

def AnalyticChart (P : Plane E) (φ : Move) (s : ℂ) : Opens ℂ :=
  ⟨{w | P.value (field φ) s w ≠ 0}, isOpen_ne_fun (by
    unfold Plane.value Plane.atP
    induction P.poly using MvPolynomial.induction_on with
    | C => simp; exact continuous_const
    | add _ _ i j => simp_rw [map_add]; exact i.add j
    | mul_X _ n i =>
      simp_rw [map_mul,MvPolynomial.eval₂Hom_X']
      cases n
      · exact i.mul continuous_id
      exact i.mul continuous_const) continuous_const⟩

structure ChartBranch (m : PlaneChart O E) (φ : Move) (s : ℂ) (N : ℕ) : Prop where
  walkable : Walkable m φ
  size :
    let U := AnalyticChart m.P φ s
    (U : Set ℂ)ᶜ.Finite ∧ 2 ≤ (U : Set ℂ)ᶜ.ncard ∧ (U : Set ℂ)ᶜ.ncard ≤ N

structure HalfPlaneLift (m : PlaneChart O E) (φ : Move) (s : ℂ) where
  p : ℍ → AnalyticChart m.P φ s
  fleet : SurfaceMetric.Fleet .hyp p
  y : ℍ → m.P.A →+* ℂ
  x : ℍ → O.Mark
  through (z) : At φ s (p z) (y z)
  beat (z) : Match m (y z) (x z)
  cont : Continuous x

variable {s w : ℂ}

lemma CostBounded.coastal [FiniteDimensional ℚ E] {p : Pool} (l : CostBounded L p N m) (g : Walkable m φ) :
    ChartBranch m φ s N := by
  refine ⟨g,?_⟩
  dsimp only
  rw [show (AnalyticChart m.P φ s : Set ℂ)ᶜ = holes m.P (field φ) s from Set.ext fun _ => not_not]
  exact l.size _ _

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Plank.holds

lemma ChartBranch.launch (h : ChartBranch m φ s N)
    {y₀ : m.P.A →+* ℂ} {x₀} (r : At φ s w y₀) (i : Match m y₀ x₀) :
    ∃ (C : HalfPlaneLift m φ s) (z : ℍ), (C.p z).val = w ∧ C.x z = x₀ := by
  obtain ⟨p,hp⟩ := Plank.line (AnalyticChart m.P φ s) h.size.1 ((Set.one_lt_ncard h.size.1).mp h.size.2.1)
  obtain ⟨z,hz⟩ := hp.surj ⟨w,r.ne⟩
  choose y b using fun z => At.exists (φ:=φ) (P:=m.P) (s:=s) (w:=(p z).val) (p z).prop
  have e : y z = y₀ := (b z).eq (by rw [hz]; exact r)
  obtain ⟨x,c,d,f⟩ := Walkable.lift h.walkable b
    (At.cont b continuous_const (continuous_subtype_val.comp hp.cover.continuous))
    (t₀:=z) (e.symm ▸ i : Match m (y z) x₀)
  exact ⟨⟨p,hp,y,x,b,f,c⟩,z,congrArg Subtype.val hz,d⟩

namespace HalfPlaneLift

variable (R : HalfPlaneLift m φ s)

lemma turn_y (γ : deck R.p) (z : ℍ) : R.y z = R.y (γ.val z) :=
  (R.through z).eq (by simpa only [deck_act] using R.through (γ.val z))

lemma turn (γ : deck R.p) (z : ℍ) : O.Same (R.x z) (R.x (γ.val z)) := by
  intro j
  change O.loc _ _ = _
  rw [← R.beat z j, ← R.beat _ j, R.turn_y]

variable (V)

def rotor : deck R.p →* Key L :=
  MonoidHom.mk' (fun γ => V.shift (R.turn γ default)) fun γ δ => by
    have k := constant V R.cont (R.cont.comp γ.val.continuous)
      (R.turn γ) default (δ.val default)
    exact (shift_trans V (R.turn δ default) (R.turn γ _) (R.turn (γ*δ) _)).trans
      (congrArg (· * _) k.symm)

lemma rotor_eq (γ) (z) : rotor V R γ = V.shift (R.turn γ z) :=
  constant V R.cont (R.cont.comp γ.val.continuous) (R.turn γ) default z

variable {V}

lemma marked (K : Kit m V) (h : ChartBranch m φ s N) :
    Marked (field φ) s ((imprint L).comp (rotor V R))
      (fun z => K.frame (R.beat z)) where
  source _ := Iff.rfl
  fin := h.size.1
  fleet := R.fleet
  lit _ := K.lit (R.through _) _
  cont := K.continuous
    (At.cont R.through continuous_const (continuous_subtype_val.comp R.fleet.cover.continuous))
    R.cont _
  turn γ z := by
    rw [MonoidHom.comp_apply,rotor_eq _ _ _ z]
    exact K.flip _ _ (R.turn_y γ z) _

open scoped Manifold ContDiff

lemma oval (h : ChartBranch m φ s N) (g : GridTimeBounds V W c C D e N) :
    Oval t k C e R.p ((paint L).comp ((imprint L).comp (rotor V R)))
      (fun z => neon V W (R.x z)) := by
  rw [show (paint L).comp ((imprint L).comp (rotor V R)) = (labels L).comp (rotor V R) from
    MonoidHom.ext (fun γ => paint_imprint ((rotor V R) γ))]
  let F := V.F ∘ R.x ∘ UpperHalfPlane.ofComplex
  have point (z : ℍ) : F z = V.F (R.x z) := by simp [F]
  rw [show (fun z => neon V W (R.x z)) = (fun z : ℍ => lamp L V.B W (F z))
      by simp_rw [point]; rfl]
  apply g.light.oval h.size.1 h.size.2.1 h.size.2.2 R.fleet
  refine ⟨IsIntegralRep.of_hom ((Units.coeHom _).comp (rotor V R)),fun _ _ => V.positive _,?_,?_,?_⟩
  · intro z hz
    have hc : HolAt UpperHalfPlane.ofComplex z := UpperHalfPlane.contMDiffAt_ofComplex hz
    have hp : Hol R.p := R.fleet.hol
    apply V.horizontal _ _ (R.cont.continuousAt.comp hc.continuousAt)
    intro j b
    simp_rw [Function.comp_apply, ← R.beat _ j, RingHom.comp_apply]
    exact At.analytic (.of_forall fun _ => R.through _) analyticAt_const
      (contMDiffAt_iff_contDiffAt.mp (((contMDiff_subtype_val.comp hp) _).comp z hc)).analyticAt _
  · intro γ; exact V.isom _
  · intro γ z; rw [point,point,rotor_eq _ _ _ z]; exact V.flag _

end HalfPlaneLift

structure FourierArray (m : PlaneChart O E) (V : TensorPresentation O L.n) (c : ℕ) extends Kit m V where
  step : Frame F → Frame F → MatrixFamily L
  reliable : Reliable c (stripe L) step

lemma CostBounded.lantern [FiniteDimensional ℚ E] (sc : Steps c)
    {p : Pool} (l : CostBounded L p N m) (g : Walkable m (.id _)) (V : TensorPresentation O L.n) :
    Nonempty (FourierArray m V c) := by
  obtain ⟨K⟩ := Kit.exists g V
  obtain ⟨step,r⟩ := sc l.anchor K.F (stripe L)
  exact ⟨⟨K,step,r⟩⟩

lemma GridTimeBounds.trip (g : GridTimeBounds V W c C D e N)
    {x y : a.c.fuel.A L.X} (hx : Caps t.l t.u x)
    (b : High L) (eq : y = color b x) :
    GridPath W D e 1 x y (token L (stripe L b)) :=
  GridPath.rename g.nonneg _ (paint_add b) hx eq

namespace FourierArray
variable (R : FourierArray m V c)
variable {v : ℂ} {x x' : O.Mark} {y z : m.P.A →+* ℂ}

lemma cruise (co : ChartBranch m φ s N) (g : GridTimeBounds V W c C D e N)
    (h : At φ s v y) (h' : At φ s w z)
    (i : Match m y x) (j : Match m z x') (b d : High L)
    (edge : Edges (AnalyticChart m.P φ s) v w D k) :
    GridPath W D e 3 (color b (neon V W x)) (color d (neon V W x'))
      (R.step (R.F.push b (R.frame i)) (R.F.push d (R.frame j))) := by
  obtain ⟨r,u,rfl,rfl⟩ := co.launch h i
  obtain ⟨v,rfl⟩ : ∃ v : ℍ, (r.p v).val = w :=
    (r.fleet.surj ⟨w,h'.ne⟩).imp (fun _ e => congrArg _ e)
  obtain rfl := h.eq (r.through _)
  obtain rfl := h'.eq (r.through _)
  have f : O.Same (r.x v) x' := fun l => ((r.beat v l).symm).trans (j l)
  have arch := r.marked R.toKit co
  have hop := GridPath.cut (W:=W) (r.oval co g) g.deep edge
    (fun η => (R.reliable.arch arch u v).1 a η D g.cost)
  rw [R.toKit.flip (r.beat v) j rfl f, g.neon f, ← Torsor.push_mul, ← color_mul,
      R.reliable.deck (arch.lit u) (arch.lit v)]
  exact ((g.trip caps_neon _ rfl).mul hop).mul
    (g.trip (caps_color b caps_neon) b⁻¹ (by rw [← color_mul,inv_mul_cancel,color_one]))

end FourierArray

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
