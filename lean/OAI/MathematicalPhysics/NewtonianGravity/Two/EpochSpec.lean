module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Epoch
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs

/-!
# Epoch cut interface
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Final NC
open scoped ContDiff

namespace EpochCut

variable {d : ℕ}

/-- Epoch cut as reduced slice; generic masses. -/
def slice (c : EpochCut) (v : Two.Vars (PC d)) : RPt d :=
  c.split.ord v.1 (c.decode (v.1, v.2.1, v.2.2.1, pcRead d v.2.2.2))

def repack (x : EpochLoc d) : Two.Vars (PC d) :=
  (x.2.1.mass, x.1, x.2.1.1, x.2.2)

/-- Regularized point as a function of epoch coordinates. -/
def reg (c : EpochCut) (x : EpochLoc d) : RPt d :=
  (sys x.2.1.mass d).ofOrd (c.state x)

theorem slice_repack (c : EpochCut) (x : EpochLoc d) :
    c.slice (repack x) = c.reg x := rfl

/-- Regularized point at fixed energy. -/
def station (c : EpochCut) (x : Loc d) : RPt d := c.reg (-1 / 2, x)

theorem station_ofOrd (c : EpochCut) (x : Loc d) :
    c.station x = (sys x.1.mass d).ofOrd (c.here x) := rfl

/-- Regularity and identities on domain (generic form). -/
structure Regular (c : EpochCut) (v : Vars d) : Prop where
  has : c.HasRadius v (c.radius v)
  unique : ∀ {ρ}, c.HasRadius v ρ → c.radius v = ρ
  ncRadius : NCAt c.radius v
  nc : NCAt c.decode v
  ncA : NCAt c.decodeA v
  norm : ‖(c.decode v).1.2‖ = c.radius v
  apo : c.split.IsApo v.1 (c.decode v)
  outer : outerRad (c.decode v) = v.2.2.2.2
  rays : rays (c.decode v) = Geographic.reduced 0 v.2.2.1 v.2.2.2.1
  J_eq : J (c.decode v) = v.2.2.1 • north d
  hom (w : Vars d) :
    homPrim (c.decode v) (fderiv ℝ c.decode v w) = apoForm v.2.2.2 w.2.2.2
  form_eq (w u : Vars d) :
    form d (fderiv ℝ c.decode v w) (fderiv ℝ c.decode v u) =
      portForm d w.2.2.2 u.2.2.2
  readable : Readable 0 (c.decode v)
  lon : readLon 0 (c.decode v) = 0
  read_eq : read 0 (c.decode v) = v.2.2.2

/-- Regularity and identities on domain, for normalized parameters and the
primitive gauge. This is the version used by the lift arguments. The
primitive over split A is for *fixed masses*, but variable energy and spin. -/
structure StateFacts (c : EpochCut) (x : EpochLoc d) : Prop where
  regular : c.Regular (vars x)
  dom : c.state x ∈ Split.A.dom x.2.1.mass
  H : Split.A.H x.2.1.mass (c.state x) = x.1
  J : J (c.state x) = x.2.1.1 • north d
  nc : NCAt c.state x
  hom (v : EpochLoc d) (h : v.2.1.2 = 0) :
    homPrim (c.state x) (fderiv ℝ c.state x v) = (epochPrim d).beta x.2 v.2.2
  form_eq (v w : EpochLoc d) (hv : v.2.1.2 = 0) (hw : w.2.1.2 = 0) :
    form d (fderiv ℝ c.state x v) (fderiv ℝ c.state x w) = std d v.2.2 w.2.2

/-- Reading at any point with vertical angular momentum (ordinary split
coordinates): epoch coordinates after bringing longitude to zero. -/
structure ReadFacts
    (s : Split) (m : M) (h j θ : ℝ) (x : Pt d) : Prop where
  adm : Admissible j (read θ x)
  eq_trial : mapPt (azimuth d (-readLon θ x)) x = trial j (read θ x) ‖x.1.2‖
  matches_cut (c : EpochCut) (hs : c.split = s)
      (hg : c.Good (m, h, j, read θ x)) (hr : ‖x.1.2‖ ∈ Set.Ioo c.lo c.hi) :
    c.decode (m, h, j, read θ x) = mapPt (azimuth d (-readLon θ x)) x
  exists_cut : ∃ c : EpochCut, c.split = s ∧ c.Good (m, h, j, read θ x) ∧
    ‖x.1.2‖ ∈ Set.Ioo c.lo c.hi

/-- Ecliptic symmetry helpers on inputs. -/
def up (x : EpochLoc 2) : EpochLoc 3 := (x.1, x.2.1, pcUp x.2.2)
def flip (x : EpochLoc 3) : EpochLoc 3 := (x.1, x.2.1, pcRefl x.2.2)

open scoped RealInnerProductSpace

/-- At trial points, before solving for inner radius. -/
structure TrialFacts (j : ℝ) (z : Port d) (ρ : ℝ) : Prop where
  outer : outerRad (trial j z ρ) = z.2
  inner : innerRad (trial j z ρ) = (ρ, 0)
  orth : ⟪(trial j z ρ).1.2, (trial j z ρ).2.2⟫ = 0
  rays : rays (trial j z ρ) = Geographic.reduced 0 j z.1
  J : J (trial j z ρ) = j • north d
  readable : Readable 0 (trial j z ρ)
  lon : readLon 0 (trial j z ρ) = 0
  read_eq : read 0 (trial j z ρ) = z

/-- Epoch API for fixed dimension. -/
structure API (d : ℕ) : Prop where
  open_good (c : EpochCut) : IsOpen {v : Vars d | c.Good v}
  open_valid (c : EpochCut) : IsOpen {x : EpochLoc d | c.Valid x}
  open_at (c : EpochCut) : IsOpen {x : Loc d | c.At x}
  regular {c : EpochCut} {v : Vars d} : c.Good v → c.Regular v
  facts {c : EpochCut} {x : EpochLoc d} : c.Valid x → c.StateFacts x
  ncHere {c : EpochCut} {x : Loc d} : c.At x → NCAt c.here x
  slice {c : EpochCut} {x : EpochLoc d} (hx : c.Valid x) :
    SliceFamilyAt ω (std d) c.slice (repack x)
  ncSlice {c : EpochCut} {x : EpochLoc d} (hx : c.Valid x) :
    NCAt c.slice (repack x)
  ncReg {c : EpochCut} {x : EpochLoc d} (hx : c.Valid x) :
    NCAt c.reg x
  ncStation {c : EpochCut} {x : Loc d} (hx : c.At x) :
    NCAt c.station x
  decode_inj_rot {c : EpochCut} {v v' : Vars d} {R : V d →L[ℝ] V d}
      (g : c.Good v) (g' : c.Good v') (hm : v.1 = v'.1) (hR : IsRot R)
      (heq : mapPt R (c.decode v) = c.decode v') :
    v = v' ∧ R = 1
  state_inj_rot {c : EpochCut} {x x' : EpochLoc d} {R : V d →L[ℝ] V d}
      (g : c.Valid x) (g' : c.Valid x') (hm : x.2.1.2 = x'.2.1.2) (hR : IsRot R)
      (heq : mapPt R (c.state x) = c.state x') :
    x = x' ∧ R = 1
  read_open : IsOpen {u : ℝ × Pt d | Readable u.1 u.2}
  read_nc {θ : ℝ} {x : Pt d} : Readable θ x →
    NCAt (fun u : ℝ × Pt d => (readLon u.1 u.2, read u.1 u.2)) (θ, x)
  read_facts {θ : ℝ} {x : Pt d} {s : Split} {m : M} {h j : ℝ}
      (hr : Readable θ x) (hm : m.Pos) (hj : 0 < j)
      (ha : s.IsApo m x) (hh : s.H m x = h) (hJ : J x = j • north d) :
    ReadFacts s m h j θ x
  trial_exists_cut {s : Split} {m : M} {h j ρ : ℝ} {z : Port d}
      (hm : m.Pos) (hz : Admissible j z) (hp : 0 < ρ)
      (ha : s.IsApo m (trial j z ρ)) (hh : s.H m (trial j z ρ) = h) :
    ∃ c : EpochCut, c.split = s ∧ c.Good (m, h, j, z) ∧ ρ ∈ Set.Ioo c.lo c.hi
  trial {j : ℝ} {z : Port d} {ρ : ℝ} (hz : Admissible j z) (hp : 0 < ρ) :
    TrialFacts j z ρ

end EpochCut

open EpochCut

structure EpochAPI : Prop where
  atDim {d : ℕ} (hd : d = 2 ∨ d = 3) : EpochCut.API d
  valid_up (c : EpochCut) (x : EpochLoc 2) : c.Valid (up x) ↔ c.Valid x
  valid_flip (c : EpochCut) (x : EpochLoc 3) : c.Valid (EpochCut.flip x) ↔ c.Valid x
  state_up {c : EpochCut} {x : EpochLoc 2} (hx : c.Valid x) :
    c.state (up x) = mapPt planeIncl (c.state x)
  state_flip {c : EpochCut} {x : EpochLoc 3} (hx : c.Valid x) :
    c.state (EpochCut.flip x) = mapPt (flipAxis 3 2) (c.state x)

end OAI.MathematicalPhysics.NewtonianGravity.Two
