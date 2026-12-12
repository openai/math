module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitRadialMarkings
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothCoordinate

/-!
# Boundary of the family at a collision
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
open scoped unitInterval

variable {b : NearbyMark B}

namespace SlitMarking
variable (a : SlitMarking D b)
variable {x y : (LimitFiber D).Mark} {τ : ℂ}

include a in
lemma face_exists : ∃ p, G.toStrip.Over D.cove.out B.base p :=
  G.toStrip.exists_over _ _ fun _ _ => (dry_good a.geo _ _).mp

def face : Pass (LimitFiber D) G.H where
  toHom := a.face_exists.choose
  lift := ⟨_,a.continuous_glow continuous_id continuous_const (quiet D b)⟩
  loc_lift x := by
    have h := a.face_exists.choose_spec
    change G.H.loc (a.glow _) = _
    rw [a.glow_loc]
    apply G.toStrip.ext_pt
    · rw [h.base_pt,warm_base]
      refine B.injective_coord ?_
      rw [B.coord_base,basePt_coord, center,heading_loc]; rfl
    · rw [h.z_pt,warm_z]; rfl

lemma face_over : G.toStrip.Over D.cove.out B.base a.face.toHom := a.face_exists.choose_spec

def coast : Coast (LimitFiber D) G.U where
  F := G.H
  base := a.face.toHom
  loc := (pilot G).lift.toHom
  t := G.base.ψ (B.X none)
  smooth := by
    classical
    refine smooth_coord G.total _ (some none) ?_
    rw [G.toStrip.base_X,G.total.partialD_X,ite_eq_left rfl]
    exact isUnit_one
  zero := by rw [a.face_over.base_ψ,B.base_X,splice,map_zero]
  away := by
    refine loc_of_cut G.interior _ (fun s => ?_)
    rw [G.open.total_good]
    change (∃ p, B.open.coord p = G.total.coord s ∘ some ∧ G.open.Good p (s G.z)) ↔ _
    rw [← G.toStrip.base_coord]
    change _ ↔ B.coord (G.base.pt s) none ≠ 0
    constructor
    · rintro ⟨p,e,-⟩
      rw [← e]
      exact ((B.good_open _).mp (B.open.good_coord p)).2
    · intro h
      let p := B.open.point _ ((B.good_open _).mpr ⟨B.good_coord _,h⟩)
      have e : B.loc.pt p = G.base.pt s :=
        B.injective_coord ((B.coord_loc _).trans (B.open.coord_point ..))
      refine ⟨p,B.open.coord_point .., (good_open ..).mpr ?_⟩
      rw [e]; exact G.toStrip.good_coord _

def square : a.coast.edge.Square B.edge where
  ambient := G.base.ψ
  face := (proj D).ψ
  openMap := (pilot G).openBase.ψ
  pos := Nat.zero_lt_one
  power := by rw [pow_one]; rfl
  onFace := congrArg Hom.ψ a.face_over.base.symm
  onOpen := congrArg Hom.ψ (lift_over G).base.symm

open Tangent

def ray (h : InLogDomain D b x τ) : Ray G.H.A where
  point i := (warm a.geo (InSlitDomain.shrink h i)).toRingHom
  z := rayLog τ

lemma sends (h : InLogDomain D b x τ) :
    a.square.Sends (a.ray h) (b.ray _ _ h.radius) where
  point i := congrArg (forget B.H) (warm_base a.geo (InSlitDomain.shrink h i))
  arg i _ := by rw [show a.square.e = 1 from rfl,Nat.cast_one,mul_one]; rfl

lemma ray_t (h : InLogDomain D b x τ) (i : I) :
    (a.ray h).point i a.coast.edge.t = (b.ray _ _ h.radius).point i B.edge.t :=
  DFunLike.congr_fun ((a.sends h).point i) _

lemma family {X : Type} [TopologicalSpace X] {x : X → (LimitFiber D).Mark} {z : X → ℂ}
    (cx : Continuous x) (cz : Continuous z) (h : ∀ s, InLogDomain D b (x s) (z s)) :
    a.coast.edge.Family (fun s => a.ray (h s)) where
  cont := (forget G.H).continuous.comp (continuous_warm a.geo (cx.comp continuous_fst)
    ((Complex.continuous_ofReal.comp continuous_snd.subtype_val).mul
      (Puiseux.continuous_q.comp (cz.comp continuous_fst)))
    (fun p => InSlitDomain.shrink (h p.1) p.2))
  arg := (b.family (continuous_heading.comp cx) cz (fun s => (h s).radius)).arg.mono
    (fun p hp e => hp ((a.ray_t (h p.1) p.2).trans e))

def through (h : InLogDomain D b x τ) :
    Path (a.face.lift x) (a.flow x τ) where
  toFun i := a.glow (InSlitDomain.shrink h i)
  continuous_toFun := a.continuous_glow continuous_const
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
  source' := a.glow_eq _ (quiet D b x) (by simp)
  target' := (a.glow_eq _ h (by simp)).trans (a.flow_glow h).symm

lemma map_through (h : InLogDomain D b x τ) (i : I) :
    G.H.eval (a.through h i) = (a.ray h).point i :=
  congrArg (forget G.H) (a.glow_loc (InSlitDomain.shrink h i))

lemma runs (h : InLogDomain D b x τ) :
    a.coast.edge.Runs (a.ray h) ((LimitFiber D).eval x) (G.U.eval (a.seat x τ)) where
  start := by rw [← a.map_through,(a.through h).source,a.face.eval_lift]; rfl
  finish := by rw [← a.map_through,(a.through h).target,flow,(pilot G).lift.eval_lift]; rfl

  cont := ((forget G.H).continuous.comp
    (G.H.loc.continuous.comp (a.through h).continuous)).congr (a.map_through h)
  arg := (b.runs _ _ h.radius).arg.mono (fun i hi e => hi ((a.ray_t h i).trans e))
  exp i := by erw [a.ray_t h i]; exact (b.runs _ _ h.radius).exp i

lemma ray_eq (e : (LimitFiber D).loc x = (LimitFiber D).loc y) {τ'}
    (k : τ = τ') (h : InLogDomain D b x τ) (d : InLogDomain D b y τ') : a.ray h = a.ray d := by
  subst τ'
  exact Tangent.Ray.ext (funext fun i => congrArg (forget G.H)
    (warm_eq a.geo (InSlitDomain.shrink h i) (InSlitDomain.shrink d i) e)) rfl

def funnel : PathPullback _ _ a.coast.edge where
  lift := ⟨_,a.cont.comp_continuous (continuous_id.prodMk (continuous_high D b)) (hot D b)⟩
  ray x := a.ray (hot D b x)
  family := a.family continuous_id (continuous_high D b) (hot D b)
  runs x := a.runs (hot D b x)
  steady e := a.ray_eq e (high_eq b e) _ _
