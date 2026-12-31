module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitLens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensLensPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeHost

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Moor

-- internal

/-!
# Catalog for cases

Parameters fixed for each lens, computed from the nominal layout and station.
Each tape has a centered time (the case's `center` to add to obtain absolute time)
and box independent of controls. The exterior catalog `xAlbum` is identical
to `album` except that terminal times extend further.

See `Anchor` and `Mooring` for the underlying formulas. For clearance
and nominal ruling assertions see `Casing`, for mixed clocks `Timing`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ribbon

/-- Stripe width used for slow derivative costs in the tail. -/
def stripe [Epoch] : ℋ (ℝ → X 2 → ℝ) := /-impl-/
  fun t θ => waist (Moor.rate t θ)

@[expose]
def ribbonSpan [Epoch] [Cur] (h : ℝ) : Span where
  lo := -(Real.log K.val) ^ 2
  ℓ := waist h
  B := diffB
  R0 := R0
  r := shutter
  κ := rates.κ
  m := Source.m rates
  α := rates.α

/-- Content specific to a lens. -/
structure Survey where
  key : Ray.Phase 3
  line : ℝ → X 4
  mast : ℝ
  hi : ℝ
  xHi : ℝ

-- begin internal
-- Opaque even to the kernel on replay: e.g. comparing spans of shifted
-- lenses shouldn't try to compare their survey formulas.

private opaque sealedSurvey [Epoch] [Cur] :
    {f : Kit.Lens → Survey // ∀ l, f l =
      (let A := Moor.mount l (ribbonSpan (lensPrice l.track))
       ⟨A.key, Moor.ride A, A.mast, A.c.hi, Moor.stamp l .outer l.stop⟩)} :=
  ⟨_, fun _ => rfl⟩

-- end internal

def survey [Epoch] [Cur] (_l : Kit.Lens) : Survey := /-impl-/
  sealedSurvey.val _l

@[expose] section

variable [Epoch]

def rail [Cur] (l : Kit.Lens) : Rail where
  c := ⟨ribbonSpan (lensPrice l.track), (survey l).hi, l.t⟩
  key := (survey l).key
  line := (survey l).line
  mast := (survey l).mast

def xRail [Cur] (l : Kit.Lens) : Rail :=
  { rail l with c := { (rail l).c with hi := (survey l).xHi } }

/-- Terminal levels and other parameters for interior ribbons. -/
def album : ℋ (Album Kit.Lens) where
  active := {l | l.Ok}
  atIndex l := (rail l).c
  radius := K.val

def xAlbum : ℋ (Album Kit.Lens) :=
  { album with atIndex := fun l => (xRail l).c }

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
