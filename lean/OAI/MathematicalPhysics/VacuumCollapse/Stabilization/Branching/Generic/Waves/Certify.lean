module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.BurstCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Certifying a probing model

Conditions for quality as in `Cut`. See Cd3, Cf. Work at a fixed
station. A single consists of a pre-long page and a field; a pair
also has a mixed field. We check residuals of the wave equations
with the sensors frozen. A weak condition lets us ignore the changes of
sensor readings. Also we check a seam condition at high regularity,
but only modulo tiny error at low regularity.

In case of voice tags, we check single and mixed equations through
the first variation. In particular, thaw the background signals for
the slow variation (slot with no probe).

Use raw fields, not required to be canonical outside our region.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab SmoothBranching.Stab Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

/- Optional shortcuts for calculus. Use with all three FastInstances
scopes. As in FastInstances, take care with implicit dependencies,
and only use with elementwise matrix norms. -/

namespace WaveFast

@[reducible] scoped instance (priority := 1002) (E : Type*) [NormedAddCommGroup E] :
    TopologicalSpace E := by infer_instance

@[reducible] scoped instance (priority := 1002) :
    NormedAddCommGroup (Ten ℝ) := by infer_instance
@[reducible] scoped instance (priority := 1002) :
    NormedSpace ℝ (Ten ℝ) := by infer_instance

@[reducible] scoped instance (priority := 1002) :
    NormedAddCommGroup (Jet2 (Ten ℝ)) := by infer_instance
@[reducible] scoped instance (priority := 1002) :
    NormedSpace ℝ (Jet2 (Ten ℝ)) := by infer_instance

@[reducible] scoped instance (priority := 1002) :
    NormedAddCommGroup (LC SymIx ℝ) := by infer_instance
@[reducible] scoped instance (priority := 1002) :
    NormedSpace ℝ (LC SymIx ℝ) := by infer_instance

@[reducible] scoped instance (priority := 1002) :
    NormedAddCommGroup (Reduced.Param × Jet2 (Ten ℝ)) := by infer_instance
@[reducible] scoped instance (priority := 1002) :
    NormedSpace ℝ (Reduced.Param × Jet2 (Ten ℝ)) := by infer_instance

end WaveFast

open scoped WaveFast
namespace Test

variable {θ : Turf}

/-! ## Region and regularity -/

def Here (M : Mold) (x : Hy (V 4)) : Prop :=
  Ev (x ∈ M.cap 1) ∧ x 0 ≲ 1

def Bright (τ : Take θ) (M : Mold) (x : V 4) : Prop :=
  x ∈ M.cap 1 ∧ x ≠ τ.tip.tip (x 0)

structure Energy (τ : Take θ) (M : Mold) (f : Hy Field) : Prop where
  jet {x : Hy (V 4)} : Here M x → JetAt poly (θ.S * 98 / 100) 1 f.uncurry x
  red {t : Hy ℝ} : t ≲ 1 →
    Ev (jnorm (precision θ) f.uncurry (τ.tip.tip t) = 0)
  fades {x : V 4} : Bright τ M x → Fades f.uncurry x

def Echo (τ : Take θ) (M : Mold) (f : Hy Field) : Prop :=
  Ev (∀ x ∈ M.cap 1, f.uncurry (x + tx τ.P 0) = f.uncurry x)

def Twist (τ : Take θ) (M : Mold) (z : ℂ) (f : Hy (Cx Field)) : Prop :=
  Ev (∀ x ∈ M.cap 1, ∀ w : ℂ,
    (f w).uncurry (x + tx τ.P 0) = (f (w * z)).uncurry x)

/-- Smoothness modulo tiny errors. -/
def Silk (θ : Turf) (M : Mold) (f : Hy Field) : Prop :=
  ∃ g : Hy Field, ∀ x : Hy (V 4), Here M x →
    JetAt poly (θ.S + 1000) 1 g.uncurry x ∧ Generic.Close (f.uncurry x) (g.uncurry x)

def CrossWeak (τ : Take θ) (M : Mold) (l r : Hy Field) : Prop :=
  ∀ b : Jet1 (Ten ℝ) →L[ℝ] Jet1 (Ten ℝ) →L[ℝ] ℝ, ∀ x : V 4, Bright τ M x →
    Fades (fun y => b (j1 l.uncurry y) (j1 r.uncurry y)) x

/-! ## Playback -/

def play [Cusp.Engine] (τ : Take θ) (q : Page) : Field :=
  τ.tip.play τ.cut τ.P (fun _ => Page.long θ q)

def dplay [Cusp.Engine] [Tracks] (τ : Take θ) (v : Voice) (w : ℂ) (q : Page) : Field :=
  τ.tip.dplay (v.song τ w).tip τ.cut τ.P (fun _ => Page.long θ q)
    (Drive.wind v.z (v.tag θ (Page.long θ q)) w).tape

/-! ## Frozen wave residuals -/

abbrev State := Reduced.Param × Jet2 (Ten ℝ)

abbrev state (τ : Take θ) : V 4 → State :=
  (τ.scene.state τ.u).uncurry

abbrev dstate (τ : Take θ) (o : Song θ) (x : V 4) : State :=
  ((τ.scene.denv τ.u o.u).uncurry x, j2 o.u.uncurry x)

abbrev l (τ : Take θ) : V 4 → LC SymIx ℝ := (τ.scene.lc τ.u).uncurry

def dl (τ : Take θ) (o : Song θ) (x : V 4) : LC SymIx ℝ :=
  fderiv ℝ Reduced.form.lin (state τ x) (dstate τ o x)

/-- Mixed source coefficient, without sensors. -/
noncomputable def H (z : State) : Jet2 (Ten ℝ) →L[ℝ] Jet2 (Ten ℝ) →L[ℝ] Ten ℝ :=
  let ι := ContinuousLinearMap.inr ℝ Reduced.Param (Jet2 (Ten ℝ))
  (fderiv ℝ (fderiv ℝ Reduced.form.resid) z).bilinearComp ι ι

def residual (τ : Take θ) (f : Field) (x : V 4) : Ten ℝ :=
  (l τ x).resid (j2 f.uncurry x)

def dresidual (τ : Take θ) (o : Song θ) (f df : Field) (x : V 4) : Ten ℝ :=
  residual τ df x + (dl τ o x).resid (j2 f.uncurry x)

def bill (τ : Take θ) (g h : Field) (x : V 4) : Ten ℝ :=
  H (state τ x) (j2 g.uncurry x) (j2 h.uncurry x)

def dbill (τ : Take θ) (o : Song θ) (g h dg dh : Field) (x : V 4) : Ten ℝ :=
  fderiv ℝ H (state τ x) (dstate τ o x) (j2 g.uncurry x) (j2 h.uncurry x) +
  bill τ dg h x + bill τ g dh x

/-! ## Certificates -/

structure Clear [Cusp.Engine] (τ : Take θ) (M : Mold) (a : Hy Single) : Prop where
  size (k : ℕ) : Weyl.size k a.1 ≲[poly] 1
  page : ∃ R : ℝ, 0 < R ∧ Ev (Function.support a.1 ⊆ Page.box R)
  energy : Energy τ M a.2
  echo : Echo τ M a.2
  silk : Silk θ M (a.2 - play τ a.1)
  tiny {x : Hy (V 4)} : Here M x → Generic.Close (residual τ a.2 x) 0

structure Shade [Cusp.Engine] [Tracks] (τ : Take θ) (M : Mold) (a : Hy Single)
    (v : Voice) (da : Hy (Cx Field)) : Prop where
  energy (w : ℂ) : Energy τ M (da w)
  twist : Twist τ M v.z da
  silk (w : ℂ) : Silk θ M (da w - dplay τ v w a.1)
  tiny (w : ℂ) {x : Hy (V 4)} : Here M x →
    Generic.Close (dresidual τ (v.song τ w) a.2 (da w) x) 0

structure Blend (τ : Take θ) (M : Mold) (g h f : Hy Field) : Prop where
  energy : Energy τ M f
  echo : Echo τ M f
  silk : Silk θ M f
  cross : CrossWeak τ M g h
  tiny {x : Hy (V 4)} : Here M x → Generic.Close (residual τ f x + bill τ g h x) 0

structure ShadeBlend [Tracks] (τ : Take θ) (M : Mold) (g h f : Hy Field)
    (v : Voice) (dg dh df : Hy (Cx Field)) : Prop where
  energy (w : ℂ) : Energy τ M (df w)
  twist : Twist τ M v.z df
  silk (w : ℂ) : Silk θ M (df w)
  left (w : ℂ) : CrossWeak τ M (dg w) h
  right (w : ℂ) : CrossWeak τ M g (dh w)
  tiny (w : ℂ) {x : Hy (V 4)} : Here M x →
    Generic.Close (dresidual τ (v.song τ w) f (df w) x + dbill τ (v.song τ w) g h (dg w) (dh w) x) 0

end Test

open Test

class CertifyAPI [Cusp.Engine] [Gear.Climate] [Tracks] [Cut] : Prop where
  pair {θ : Turf} {s : Show θ} {M : Mold} {a b : Hy Single} {f : Hy Field} :
    Vocal s s.toTake M → Clear s.toTake M a → Clear s.toTake M b →
    Blend s.toTake M a.2 b.2 f →
    Joined s M a b f
  shade {θ : Turf} {s : Show θ} {M : Mold} {a b : Hy Single} {f : Hy Field}
      {v : Voice} {da db df : Hy (Cx Field)} :
    (∀ w, WInput .base s.toTake M.lo (v.song s.toTake w) (fun t => Real.exp (v.ν * s.rates.κ * t))) →
    Shade s.toTake M a v da → Shade s.toTake M b v db →
    ShadeBlend s.toTake M a.2 b.2 f v da db df →
    Linked s M a b f v da db df

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
