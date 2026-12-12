module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionVerticalFixedSpace
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitSpecialization

/-!
# Bounding the fixed space by smoothing the collision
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

open MiddleConvolution

/-- A fork in the smooth fiber, sufficiently close to a cold fiber. -/
structure NearbySlit (D : CollisionGeometry G) (b : NearbyMark B) where
  y : B.D.Mark
  τ : ℂ
  small : ‖Puiseux.q τ‖ < 2 * b.rad y
  p : B.U.Pt
  coord : B.open.coord p = splice (center B y) (Puiseux.q τ)
  z : disk G.open p
  fork : Fork z 0 (center B y G.u * Puiseux.q τ)

lemma disk_iff (g : D.Good) (y : B.D.Mark) (τ : ℂ) {p}
    (e : B.open.coord p = splice (center B y) (Puiseux.q τ)) (z) :
    z ∈ disk G.open p ↔
      D.cove.out.Good (B.D.loc y) z ∧ z ≠ center B y G.u * Puiseux.q τ := by
  change G.open.Good p z ↔ _
  rw [good_open, g.wind (B.D.loc y) _ (by rw [B.coord_loc,e]; rfl),
    B.coord_loc,e]
  rfl

lemma breeze (g : D.Good) (b : NearbyMark B) : Nonempty (NearbySlit D b) := by
  let y := B.D.zero
  let u := center B y G.u
  have un : u ≠ 0 := g.ne_speed _
  -- as MarkedSector
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), D.cove.full.Good (B.D.loc y) z :=
    Polynomial.continuous _ |>.continuousAt |>.eventually_ne (D.cove.zero _)
  obtain ⟨r,rp,h⟩ := Metric.eventually_nhds_iff_ball.mp h
  simp only [Metric.mem_ball,dist_zero_right] at h
  have ur := norm_pos_iff.mpr un
  have br := b.pos y
  obtain ⟨τ,hτ⟩ := Puiseux.sector_nonempty (show 0 < min (2 * b.rad y) (r / ‖u‖) by positivity)
  change ‖Puiseux.q τ‖ < min (2 * b.rad y) (r / ‖u‖) at hτ
  obtain ⟨sm,lt⟩ := lt_min_iff.mp hτ
  let t := u * Puiseux.q τ
  have ne : t ≠ 0 := mul_ne_zero un (Puiseux.q_ne _)
  have tr : ‖t‖ < r := by rw [norm_mul,mul_comm]; exact (lt_div_iff₀ ur).mp lt
  let p := B.U.loc (b.seat y τ)
  have e := b.coord y τ sm.le
  have m z : z ∈ disk G.open p ↔ (z ≠ 0 ∧ D.cove.full.Good (B.D.loc y) z) ∧ z ≠ t := by
    rw [disk_iff g y τ e, D.cove.good]
  let z : disk G.open p := ⟨-t,(m _).mpr
    ⟨⟨neg_ne_zero.mpr ne,h _ (by simpa)⟩,fun e => ne (by linear_combination -e/2)⟩⟩
  refine ⟨⟨y,τ,sm,p,e,z,
    fun k => ((m _).mp k).1.1 rfl,
    fun k => ((m _).mp k).2 rfl, ?_, ?_⟩⟩
  · change t - 0 = -(-t - 0); simp
  intro v vn hv
  have l : ‖v‖ < ‖t‖ := by simpa [z] using hv
  exact (m v).mpr ⟨⟨vn,h _ (l.trans tr)⟩, ne_of_apply_ne norm l.ne⟩

namespace NearbySlit
variable (d : NearbySlit D b) (a : SlitMarking D b)

abbrev fresh : C(disk G.open d.p,G.U.Pt) := onLine G.open d.p

lemma good (g : D.Good) (w : disk G.open d.p) :
    D.cove.out.Good (B.D.loc d.y) w :=
  ((disk_iff g _ _ d.coord _).mp w.property).1

def stale (g : D.Good) : C(disk G.open d.p,(LimitFiber D).Pt) :=
  ⟨fun w => D.cove.out.make _ _ (d.good g w),
    D.cove.out.continuous_make continuous_const continuous_subtype_val⟩

abbrev slit := segment ℝ 0 (center B d.y G.u * Puiseux.q d.τ)

lemma heat (w : disk G.open d.p) (hw : (w:ℂ) ∉ d.slit)
    {x} (e : (LimitFiber D).loc x = d.stale a.geo w) :
    InLogDomain D b x d.τ ∧ G.U.loc (a.seat x d.τ) = d.fresh w := by
  have ey : B.D.loc (heading D x) = B.D.loc d.y := by
    rw [heading_loc,e]
    exact D.cove.out.make_base _ _ (d.good a.geo w)
  have cy : center B (heading D x) = center B d.y := by rw [center,center,ey]
  have ow : offset D x = w := (congrArg (fun p => p D.cove.out.z) e).trans
    (D.cove.out.make_z _ _ (d.good a.geo w))
  have hot : InLogDomain D b x d.τ := by
    rw [InLogDomain, InSlitDomain, b.same_rad ey, ow, scale,cy]
    refine ⟨d.small,fun i k => hw ?_⟩
    rw [slit,segment_eq_image']
    refine ⟨i,i.property,?_⟩
    dsimp only
    rw [sub_zero,zero_add,Complex.real_smul,k,mul_left_comm]
  refine ⟨hot,G.open.ext_pt ?_ ?_⟩
  · rw [show G.open.base.pt (d.fresh w) = d.p from G.open.make_base _ _ w.property]
    apply B.open.injective_coord
    rw [a.coord hot,cy,d.coord]
  · rw [a.z hot, ow]; exact (G.open.make_z _ _ w.property).symm

variable [Tangent.Current]

lemma loopMatrix_same (V : ArithmeticSystem 2 G.U n)
    {x} (e : (LimitFiber D).loc x = d.stale a.geo d.z) (k)
    (r : Path d.z d.z) (h : ∀ i, (r i : ℂ) ∉ d.slit) :
    loopMatrix V (a.seat x d.τ) (sailPath d.fresh _ k r) =
    loopMatrix (a.funnel.pull V) x (sailPath _ x e r) := by
  let p := sailPath _ x e r
  let l := (LimitFiber D).covering.liftPath p x p.source
  have lp i : (LimitFiber D).loc (l i) = p i := congrFun ((LimitFiber D).covering.liftPath_lifts ..) i
  have heat i := d.heat a _ (h i) (lp i)
  let q : Path (a.seat x d.τ) (a.seat (l 1) d.τ) := {
    toFun i := a.seat (l i) d.τ
    continuous_toFun := a.cont.comp_continuous (l.continuous.prodMk continuous_const)
      (fun i => (heat i).1)
    source' := congrArg (fun y => a.seat y d.τ) ((LimitFiber D).covering.liftPath_zero ..)
    target' := rfl }
  have y := (lp 1).trans p.target
  have u := a.same y (heat 1).1
  have t : sailPath d.fresh _ k r = (q.map G.U.loc.continuous).cast rfl u.symm :=
    Path.ext (funext fun i => (heat i).2.symm)
  unfold loopMatrix
  rw [t, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map,
    V.betti_lift _ _ _ (.mk q) _ u (Path.Homotopic.Quotient.cast_heq ..).symm,
    a.equal_shift V y (heat 1).1]
  rfl

end NearbySlit

lemma ConvolvedVariation.verticalFixed_bound [Tangent.Current]
    (f : ConvolvedVariation D T W) (a : SlitMarking D b) :
    ∃ x, Module.finrank ℂ (hush D.cove.out.base (a.frost T) x) ≤ Fintype.card n := by
  obtain ⟨d⟩ := breeze f.geo b
  obtain ⟨x,e⟩ := (LimitFiber D).surjective (d.stale a.geo d.z)
  have z := (d.heat a d.z d.fork.outside e).2
  refine ⟨x, MiddleConvolution.bound (S := G.open) rfl f.tandem f.carries.noVerticalInvariants _ d.z z d.fork _ ?_⟩
  intro r h v hv
  change loopMatrix T.L _ (sailPath d.fresh _ z r) *ᵥ v = v
  rw [d.loopMatrix_same a T.L e z r h]
  apply hv
  intro i
  refine Eq.trans ?_ (congrArg _ e).symm
  exact (D.cove.out.make_base _ _ (d.good a.geo (r i))).trans
    (D.cove.out.make_base _ _ (d.good a.geo d.z)).symm
