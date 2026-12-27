module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsY
public import OAI.NumberTheory.BirchSwinnertonDyer.Pro

/-!
# Full-depth signals

An intermediate interface. Full-depth probes on all stars.
Calibration to finite depth will involve only short stars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear

open _root_.CategoryTheory CategoryTheory Limits Common Raw SharedCat FM

variable (g : Gear)

abbrev places := Splaces ℚ g.S
abbrev actual := g.station.systemY g.D
abbrev principal (a : g.slot) := g.actual.obj a

abbrev stage (a : g.slot) (d : ℝ) : Subobject (g.principal a) :=
  (g.D.wide a.val g.M.ab).stage g.places (fun _ => d)

/-- Calibrated signal starts by reading the full slot. -/
structure Signal where
  F : Finset ℝ ⥤ Book g.C
  q : Shape → Book g.C
  π (T : Shape) : F.obj T.face ⟶ q T
  project {T} (h : g.Sharp T) : Pro.const.obj (g.principal h.slot) ⟶ q T

variable {g}

namespace Signal

variable (s : g.Signal)

structure Probe (T : Shape) where
  y : Book g.C
  p : s.F.obj T.face ⟶ y

abbrev probe (T : Shape) : s.Probe T :=
  ⟨s.q T,s.π T⟩

abbrev test (b : (T : Shape) → ℝ → s.Probe T) (T : Shape) :
    WithTop ℝ → s.Probe T :=
  WithTop.recTopCoe (s.probe T) (b T)

abbrev vox (b : (T : Shape) → ℝ → s.Probe T) : Vox (Book g.C) :=
  ⟨g.D.volume, s.F, fun T d => (s.test b T d).y, fun T d => (s.test b T d).p⟩

/-- An actual representative gives the same full reading as the ambient x. -/
def Reads {T} (h : g.Sharp T) (x : El (s.F.obj T.face))
    (y : PEl (g.principal h.slot)) : Prop :=
  ap (s.π T) x = ap (s.project h) y

structure Current : Prop where
  full (b : (T : Shape) → ℝ → s.Probe T) (fee pool) :
    (s.vox b).Full (g.field fee pool)
  epi {T} (h : g.Sharp T) : Epi (s.project h)
  ker {T} (h : g.Sharp T) (y : PEl (g.principal h.slot)) :
    ap (s.project h) y = 0 ↔ ∀ d : ℝ, y ∈ asP (g.stage h.slot d)
  path {T U} (h : g.Sharp T) (k : g.Sharp U)
    (p : T.Path U) {x y} (w : s.Reads h x y) :
    s.Reads k (ap (s.F.map (homOfLE p.sub)) x)
      (pap (g.actual.map (homOfLE p.le)) y)

end Signal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
