module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatDual

/-!
# More operations on jets

A symmetric API for two-wave jets (two-color square-free polynomials,
represented as iterated dual numbers here).
Coefficients: base `jb`, singles `js`, cross `jc`.
Colors are booleans. `jslice` sees just one single.
This will serve both the abstract calculation (`Shell`)
and the concrete extraction from finite differences (`Table`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Beat

open TrivSqZeroExt
open scoped DualNumber

variable {R S ι : Type} [CommRing R] [CommRing S]

/-- Base projection (dual numbers). -/
def db : R[ε] →+* R := (fstHom R R R).toRingHom

/-- The untwisted differential on jets (just act on each coefficient). -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.onJets (D : Diff ι R) : Diff ι (Jet R) :=
  D.onDual.onDual

/-- Base projection. -/
def jb : Jet R →+* R := db.comp db
/-- Include as a constant jet. -/
def jin : R →+* Jet R := (inlHom _ _).comp (inlHom _ _)

/-- Restrict to one axis; with base projection definitionally `jb`. -/
def jslice (c : Bool) : Jet R →+* R[ε] :=
  let f : Jet R →+* R[ε] := cond c db (dMap db)
  f.copy (fun x => ⟨jb x, (f x).snd⟩) (by cases c <;> rfl)

/-- Single coefficient. -/
def js (c : Bool) : Jet R →+ R :=
  (sndHom R R).toAddMonoidHom.comp (jslice c).toAddMonoidHom

/-- Cross coefficient. -/
def jc : Jet R →+ R :=
  (sndHom R R).toAddMonoidHom.comp (sndHom _ _).toAddMonoidHom

variable (c : Bool) (x y : Jet R)

@[simp] theorem jslice_fst : (jslice c x).fst = jb x := rfl
@[simp] theorem jslice_snd : (jslice c x).snd = js c x := rfl

theorem jet_ext {x y : Jet R} (hb : jb x = jb y) (hs : ∀ c, js c x = js c y) (hc : jc x = jc y) :
    x = y := ext (ext hb (hs true)) (ext (hs false) hc)

theorem js_mul : js c (x*y) = jb x * js c y + js c x * jb y := by
  rw [← jslice_snd, map_mul, DualNumber.snd_mul]
  simp only [jslice_fst, jslice_snd]

theorem jc_mul :
    jc (x*y) = jb x * jc y + js true x * js false y + (js false x * js true y + jc x * jb y) := by
  let x' : R[ε][ε] := x
  let y' : R[ε][ε] := y
  change (x' * y').snd.snd = _
  rw [DualNumber.snd_mul, snd_add, DualNumber.snd_mul, DualNumber.snd_mul]
  rfl

@[simp] theorem jb_jin (a : R) : jb (jin a) = a := rfl
@[simp] theorem js_jin (a : R) : js c (jin a) = 0 := by cases c <;> rfl
@[simp] theorem jc_jin (a : R) : jc (jin a) = 0 := rfl
@[simp] theorem js_one : js c (1 : Jet R) = 0 := by cases c <;> rfl
@[simp] theorem jc_one : jc (1 : Jet R) = 0 := rfl

def Jet.of (a : R) (f : Bool → R) (b : R) : Jet R := Jet.mk a (f false) (f true) b

@[simp] theorem jb_of (a : R) (f b) : jb (Jet.of a f b) = a := rfl
@[simp] theorem js_of (a : R) (f b) : js c (Jet.of a f b) = f c := by cases c <;> rfl
@[simp] theorem jc_of (a : R) (f b) : jc (Jet.of a f b) = b := rfl

def jmap (f : R →+* S) : Jet R →+* Jet S := dMap (dMap f)

@[simp] theorem jb_map (f : R →+* S) :
    jb (jmap f x) = f (jb x) := rfl

@[simp] theorem js_map (f : R →+* S) :
    js c (jmap f x) = f (js c x) := by cases c <;> rfl

@[simp] theorem jc_map (f : R →+* S) :
    jc (jmap f x) = f (jc x) := rfl

@[simp] theorem jb_d (D : Diff ι R) (i) :
    jb (D.onJets i x) = D i (jb x) := rfl

@[simp] theorem js_d (D : Diff ι R) (i) :
    js c (D.onJets i x) = D i (js c x) := by cases c <;> rfl

@[simp] theorem jc_d (D : Diff ι R) (i) :
    jc (D.onJets i x) = D i (jc x) := rfl

theorem jslice_d (D : Diff ι R) (i) :
    jslice c (D.onJets i x) = D.onDual i (jslice c x) := by
  cases c <;> rfl

namespace Quick

-- Cache instances to speed up repeated work with duals (especially nested duals).

@[reducible] scoped instance (priority := high) : CommRing R[ε] := inferInstance
@[reducible] scoped instance (priority := high) [Algebra ℚ R] : Algebra ℚ R[ε] := inferInstance

-- Speed up map_add, map_sum etc on ring homs by witnessing the needed
-- property directly (searching paths through HomClass hierarchy can add up).

variable {U V : Type*} [NonAssocSemiring U] [NonAssocSemiring V]
scoped instance : ZeroHomClass (U →+* V) U V := inferInstance
scoped instance : AddHomClass (U →+* V) U V := inferInstance
scoped instance : AddMonoidHomClass (U →+* V) U V := inferInstance
scoped instance : MulHomClass (U →+* V) U V := inferInstance

end Quick

end Beat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
