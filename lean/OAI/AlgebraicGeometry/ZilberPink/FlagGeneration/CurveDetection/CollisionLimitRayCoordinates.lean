module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitSlitComplement
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology

/-!
# Point coordinates on rays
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

lemma heading_loc (x) :
    B.D.loc (heading D x) = D.cove.out.base.pt ((LimitFiber D).loc x) :=
  (proj D).loc_lift x

lemma heading_good (x) : D.cove.out.Good (B.D.loc (heading D x)) (offset D x) := by
  rw [heading_loc]; exact D.cove.out.good_coord _

variable {x y : (LimitFiber D).Mark} {w : ℂ}

lemma warm_good (g : D.Good) (h : InSlitDomain D b x w)
    (p : B.H.Pt) (e : B.coord p = splice (center B (heading D x)) w) :
    G.toStrip.Good p (offset D x) := by
  rw [g.wind (B.D.loc (heading D x)) p (by rw [e]; rfl), e]
  exact ⟨heading_good x,h.ne⟩

def basePt (h : InSlitDomain D b x w) : B.H.Pt :=
  B.point _ (b.small _ _ h.1.le).1

lemma basePt_coord (h : InSlitDomain D b x w) :
    B.coord (basePt h) = splice (center B (heading D x)) w :=
  B.coord_point ..

def warm (g : D.Good) (h : InSlitDomain D b x w) : G.H.Pt :=
  G.make _ _ (warm_good g h _ (basePt_coord h))

lemma warm_base (g : D.Good) (h : InSlitDomain D b x w) :
    G.base.pt (warm g h) = basePt h := G.make_base ..

lemma warm_z (g : D.Good) (h : InSlitDomain D b x w) :
    warm g h G.z = offset D x := G.make_z ..

lemma warm_eq (g : D.Good) (h : InSlitDomain D b x w) (k : InSlitDomain D b y w)
    (e : (LimitFiber D).loc x = (LimitFiber D).loc y) :
    warm g h = warm g k := by
  refine G.toStrip.ext_pt (B.injective_coord ?_) (by rw [warm_z,warm_z,offset_eq e])
  rw [warm_base,warm_base,basePt_coord,basePt_coord,
    center,center,heading_loc,heading_loc,e]

variable {X : Type} [TopologicalSpace X]

lemma continuous_warm (g : D.Good)
    {a : X → (LimitFiber D).Mark} {z : X → ℂ} (ca : Continuous a) (cz : Continuous z)
    (h : ∀ s, InSlitDomain D b (a s) (z s)) :
    Continuous (fun s => warm g (h s)) := by
  refine G.toStrip.continuous_make (B.continuous_of_coord ?_) (continuous_offset.comp ca)
  simp_rw [basePt_coord]
  exact continuous_splice ((continuous_center B).comp (continuous_heading.comp ca)) cz

variable {τ : ℂ}

def brow (D : CollisionGeometry G) (b : NearbyMark B) (x : (LimitFiber D).Mark) (τ : ℂ) :=
  b.seat (heading D x) τ

lemma brow_coord (h : InLogDomain D b x τ) :
    B.open.coord (B.U.loc (brow D b x τ)) = splice (center B (heading D x)) (Puiseux.q τ) :=
  b.coord _ _ h.radius

lemma continuous_brow {a : X → (LimitFiber D).Mark} {τ : X → ℂ}
    (ca : Continuous a) (ct : Continuous τ) (h : ∀ s, InLogDomain D b (a s) (τ s)) :
    Continuous (fun s => brow D b (a s) (τ s)) :=
  b.cont.comp_continuous ((continuous_heading.comp ca).prodMk ct) (fun s => (h s).radius)

lemma brow_good (g : D.Good) (h : InLogDomain D b x τ) :
    G.open.Good (B.U.loc (brow D b x τ)) (offset D x) :=
  (good_open ..).mpr (warm_good g h _ ((B.coord_loc _).trans (brow_coord h)))

def bright (g : D.Good) (h : InLogDomain D b x τ) : G.U.Pt :=
  G.open.make _ _ (brow_good g h)

lemma bright_base (g : D.Good) (h : InLogDomain D b x τ) :
    G.open.base.pt (bright g h) = B.U.loc (brow D b x τ) := G.open.make_base ..

lemma bright_z (g : D.Good) (h : InLogDomain D b x τ) :
    bright g h G.open.z = offset D x := G.open.make_z ..

lemma bright_lift (g : D.Good) (h : InLogDomain D b x τ) :
    (pilot G).lift.pt (bright g h) = warm g h := by
  apply G.toStrip.ext_pt
  · refine B.injective_coord ?_
    rw [(lift_over G).base_pt,B.coord_loc,bright_base,brow_coord h, warm_base g h, basePt_coord h]
  · rw [(lift_over G).z_pt, bright_z, warm_z g h]

def morning (g : D.Good) (b : NearbyMark B) : C(canopy D b, G.U.Pt) where
  toFun p := bright g p.prop
  continuous_toFun :=
    G.open.continuous_make
      (B.U.loc.continuous.comp (continuous_brow continuous_subtype_val.fst
        continuous_subtype_val.snd (fun p => p.prop)))
      (continuous_offset.comp continuous_subtype_val.fst)
