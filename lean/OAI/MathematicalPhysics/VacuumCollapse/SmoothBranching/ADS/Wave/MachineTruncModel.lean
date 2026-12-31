module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncTrio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs

/-!
# Station model

Reflecting proof; see ADS, station mechanics (the truncation expansion).

* `Boat.Gtr true`: through dipole order.
* `Boat.Gtr false`: ignoring dipoles.
* `Boat.Gopt`: for finer truncation at a given site. As in `Gtr true` except
  that the external coefficients coupling to energy density are replaced
  by the full optical potential of the partner evaluated at broad rays
  through the site.

All in cell units. The ingredients:
* log-free self-gradient `afG`;
* log and level terms as a constant field (`Boat.selfField`);
* through-interaction coefficients from each partner;
* angular and phase detuning terms.

These formulas use the satellite-divided variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Optical potential on unit energy rays through time `q`, coming from
a partner at `q'` (without global physical scaling). -/
def opticField (q q' u' lam' : K) (X' : Sheaf) (n : KS2) : K :=
  u' * ∫ᶻ w, lam' ^ satDeg w *
    (Pack.optic (Pack.inst q' u' (X' w)) (Pack.inst q' u' (X' w))
      (Pack.twBroad q ((2 : K) • Pack.momUnit n))).re ∂gridZ

namespace Boat

/-- Log and level. -/
def selfField (v : Boat) (lam : Site → K) (i : Site) : Trio :=
  Trio.scalar (fun _ => -v.speed.d0 - K.log (v.grid.u i) * budMass (lam i) (v.x i))

/-- With supplied through-interaction fields, including log and level. -/
def trGrad (v : Boat) (lam : Site → K) (Y : Site → Trio) : Bank :=
  fun i => afG (lam i) (v.x i) + (Y i).bend (v.x i) -
    v.grid.u i • Sheaf.detune v.speed.Ω (v.speed.ν i) (v.x i)

variable [Through]

/-- Contribution to the field at i from j. -/
def share (v : Boat) (full : Bool) (lam : Site → K) (i j : Site) : Trio :=
  if i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0 then
    Trio.share (v.grid.q i - v.grid.q j) (if full then v.grid.u i else 0)
      (if full then v.grid.u j else 0) (budTrio (lam j) (v.x j))
  else 0

def sumField (v : Boat) (full : Bool) (lam : Site → K) (i : Site) : Trio :=
  v.selfField lam i + Trio.integral siteZ (v.share full lam i)

/-- Model; `full` for including dipole terms. -/
def Gtr (v : Boat) (full : Bool) (lam : Site → K) : Bank :=
  v.trGrad lam (v.sumField full lam)

/-- As `share` with optical replacement. -/
def shine (v : Boat) (lam : Site → K) (i j : Site) : Trio :=
  Trio.mk
    (if i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0 then
      opticField (v.grid.q i) (v.grid.q j) (v.grid.u j) (lam j) (v.x j)
    else 0)
    (v.share true lam i j).second
    (v.share true lam i j).third

def optField (v : Boat) (lam : Site → K) (i : Site) : Trio :=
  v.selfField lam i + Trio.integral siteZ (v.shine lam i)

def Gopt (v : Boat) (lam : Site → K) : Bank :=
  v.trGrad lam (v.optField lam)

/-! ## Components -/

variable (v : Boat) (lam : Site → K) (i j : Site)

theorem share_false :
    v.share false lam i j =
      if i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0 then
        Trio.scalar (Through.total (v.grid.q i - v.grid.q j) (budρ (lam j) (v.x j)))
      else 0 := by
  simp [share, Trio.share, Trio.scalar]

@[simp] theorem share_false_second : (v.share false lam i j).second = 0 := by
  rw [share_false]
  split <;> rfl

@[simp] theorem share_false_third : (v.share false lam i j).third = 0 := by
  rw [share_false]
  split <;> rfl

@[simp] theorem shine_second : (v.shine lam i j).second = (v.share true lam i j).second := rfl

@[simp] theorem shine_third : (v.shine lam i j).third = (v.share true lam i j).third := rfl

@[simp] theorem sumField_false_second : (v.sumField false lam i).second = 0 := by
  funext n
  simp [sumField, selfField, Trio.integral_second]

@[simp] theorem sumField_false_third : (v.sumField false lam i).third = 0 := by
  funext n
  simp [sumField, selfField, Trio.integral_third]

@[simp] theorem optField_second : (v.optField lam i).second = (v.sumField true lam i).second := by
  funext n
  simp [optField, sumField, Trio.integral_second]

@[simp] theorem optField_third : (v.optField lam i).third = (v.sumField true lam i).third := by
  funext n
  simp [optField, sumField, Trio.integral_third]

theorem sumField_false_first (n : KS2) :
    (v.sumField false lam i).first n =
      (-v.speed.d0 - K.log (v.grid.u i) * budMass (lam i) (v.x i)) +
      ∫ᶻ j, (if i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0 then
        Through.total (v.grid.q i - v.grid.q j) (budρ (lam j) (v.x j)) n else 0) ∂siteZ := by
  simp only [sumField, Trio.add_first, Pi.add_apply, Trio.integral_first]
  exact congrArg (_ + ·) <| integralZ_congr' fun j _ => by rw [share_false]; split <;> rfl

theorem optField_first (n : KS2) :
    (v.optField lam i).first n =
      (-v.speed.d0 - K.log (v.grid.u i) * budMass (lam i) (v.x i)) +
      ∫ᶻ j, (if i ≠ j ∧ v.grid.u i ≠ 0 ∧ v.grid.u j ≠ 0 then
        opticField (v.grid.q i) (v.grid.q j) (v.grid.u j) (lam j) (v.x j) n else 0) ∂siteZ := by
  simp only [optField, Trio.add_first, Pi.add_apply, Trio.integral_first]
  exact congrArg (_ + ·) <| integralZ_congr' fun j _ => by rw [shine]; split <;> rfl

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
