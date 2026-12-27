module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Gauge

/-!
# Squares for gauges

We consider integral projectives and maps on their gauges
(maps of the underlying groups on the slice). We test for
commutation with arrows in finite fibers by clearing denominators.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Log Probe P3

variable (R : Realization) (U : R.sat.C)

abbrev Cast (X Y : Raw R.A) :=
  ((R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y)

variable (p : Nat.Primes) (k : ℕ)

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.fint {R : Realization} (X : Raw R.A) (p : Nat.Primes) :=
  (Raw.baseChange (R.afi p)).obj X

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Hom.toF {r : Realization} {v : Nat.Primes}
    {X Y : Raw r.A} (f : X.fint v ⟶ Y.fint v) :
    X.finite v ⟶ Y.finite v :=
  (Raw.baseChange (r.fi v).subtype).map f

@[instance_reducible]
def fintFrame (X : Raw R.A) :
    Raw.Frame (R.redF p k) (X.fint p) where
  __ := R.evalFrame (CoeffMod.cyc (p.val^k)) X
  incl_proj i j := ((R.evalFrame (CoeffMod.cyc (p.val^k)) X).incl_proj i j).trans
    (R.redF_afi p _ _).symm

variable {X Y Z T : Raw R.A}

/-- Action on gauges by an integral tower arrow. -/
def fgauge (f : X.fint p ⟶ Y.fint p) :
    (R.gauge U (p.val^k)).obj X ⟶ (R.gauge U (p.val^k)).obj Y :=
  (R.sat.over U).map ((R.fintFrame p k X).map (R.fintFrame p k Y) f)

theorem fgauge_eq {a : X.fint p ⟶ Y.fint p}
    {b : (Raw.baseChange (R.reduce (p.val^k))).obj X ⟶
      (Raw.baseChange (R.reduce (p.val^k))).obj Y}
    (e : a.matrix.map (R.redF p k) = b.matrix) :
    R.fgauge U p k a = (R.sat.over U).map ((Raw.evaluate _).map b) := by
  unfold fgauge
  apply congrArg (R.sat.over U).map
  refine (R.fintFrame p k X).entry_ext (R.fintFrame p k Y) fun i j => ?_
  rw [Raw.Frame.incl_map_proj]
  exact (congrArg (· j i) e).trans ((Raw.evaluateFrame _).incl_map_proj
    (Raw.evaluateFrame _) b i j).symm

theorem fgauge_id :
    R.fgauge U p k (𝟙 (X.fint p)) = 𝟙 _ := by
  rw [fgauge, Raw.Frame.map_id]; exact (R.sat.over U).map_id _

@[reassoc]
theorem fgauge_comp (a : X.fint p ⟶ Y.fint p) (b : Y.fint p ⟶ Z.fint p) :
    R.fgauge U p k (a ≫ b) = R.fgauge U p k a ≫ R.fgauge U p k b := by
  unfold fgauge; rw [Raw.Frame.map_comp _ (R.fintFrame p k Y)]; exact (R.sat.over U).map_comp _ _

theorem fgauge_add (a b : X.fint p ⟶ Y.fint p) :
    R.fgauge U p k (a+b) = R.fgauge U p k a + R.fgauge U p k b := by
  unfold fgauge; rw [Raw.Frame.map_add, Functor.map_add]

theorem fgauge_afi (f : X ⟶ Y) :
    R.fgauge U p k ((Raw.baseChange (R.afi p)).map f) = (R.gauge U _).map f :=
  R.fgauge_eq U p k (b := (Raw.baseChange (R.reduce (p.val^k))).map f)
    (Matrix.ext fun _ _ => R.redF_afi ..)

variable {R U}

abbrev Cast.down (f : R.Cast U X Y) :=
  gaugeDown (dvd_zero (p.val^k)) f

/-- Slice equation for a horizontal pair of arrows in the finite fiber.
Both sides are tested after clearing a common denominator. -/
def Traces (f : R.Cast U X Y) (g : R.Cast U Z T)
    (a : X.finite p ⟶ Z.finite p) (b : Y.finite p ⟶ T.finite p) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (A : X.fint p ⟶ Z.fint p) (B : Y.fint p ⟶ T.fint p),
    A.toF = m • a ∧ B.toF = m • b ∧
    ∀ n : ℕ, Cast.down p n f ≫ R.fgauge U p n B =
      R.fgauge U p n A ≫ Cast.down p n g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
