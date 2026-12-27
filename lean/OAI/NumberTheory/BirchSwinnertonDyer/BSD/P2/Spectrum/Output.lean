module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum


open Ops CategoryTheory

structure ShapeOutput {d : Type} [Fintype d] (P : Shifts d) (Q : Probe.{0}) where
  nonempty : Nonempty d
  X : Q.RAb
  [mul : ∀ U, Mul (X U)]
  comm {U} (x y : X U) : x * y = y * x
  assoc {U} (x y z : X U) : x * y * z = x * (y * z)
  distrib {U} (x y z : X U) : (x + y) * z = x * z + y * z
  square {U} {x : X U} : x * x = 0 → x = 0
  res_mul {U V} (f : V ⟶ U) (x y : X U) : X.res f (x * y) = X.res f x * X.res f y
  act : P.Poly → (X ⟶ X)
  act_add (p q) : act (p + q) = act p + act q
  act_one : act 1 = 𝟙 X
  act_mul (p q) : act (p * q) = act q ≫ act p
  rel (e) : act (P.rel e) = 0
  multiplier (p) {U} (x y : X U) : act p (x * y) = act p x * y
  packet : Band d → X.Part
  mono : Monotone packet
  packet_add {b U} {x y : X U} : packet b x → packet b y → packet b (x + y)
  packet_rat {b U} (q : ℚ) {x : X U} :
    packet b x → packet b (act (algebraMap ℚ _ q) x)
  packet_mul {a b U} {x y : X U} :
    packet a x → packet b y → packet (a + b) (x * y)
  packet_shift {b U} (l) {x : X U} :
    packet b x → packet (b.shift (P.shape l)) (act (MvPolynomial.X l) x)
  mass (b) : Probe.h (packet b) ⊥ = ENNReal.ofReal b.mass
  meet (a b) : packet (a ⊓ b) = packet a ⊓ packet b
  cover {U} (x : X U) : Probe.Loc (fun f => ∃ b, packet b (X.res f x))

namespace ShapeOutput

variable {d : Type} [Fintype d] {P : Shifts d} {Q : Probe.{0}} (s : ShapeOutput P Q) {U V : Q.C}

section
attribute [local instance] mul

instance : NonUnitalCommRing (s.X U) where
  mul_assoc := s.assoc
  mul_comm := s.comm
  right_distrib := s.distrib
  left_distrib x y z := by rw [s.comm, s.distrib, s.comm y, s.comm z]
  zero_mul x := by simpa using s.distrib 0 0 x
  mul_zero x := by rw [s.comm]; simpa using s.distrib 0 0 x

end

@[simp] theorem act_zero : s.act 0 = 0 := by simpa using s.act_add 0 0

def op : P.Poly →+* End s.X where
  toFun := s.act
  map_zero' := s.act_zero
  map_add' := s.act_add
  map_one' := s.act_one
  map_mul' := s.act_mul

instance : Module ℚ (s.X U) where
  smul q x := s.act (algebraMap ℚ _ q) x
  smul_zero q := (s.act _).app_zero
  smul_add q x y := (s.act _).app_add _ _
  add_smul a b x := by
    change s.act (algebraMap ℚ _ (a+b)) x = _
    rw [map_add, s.act_add]; rfl
  zero_smul x := by
    change s.act (algebraMap ℚ _ 0) x = _
    rw [map_zero, s.act_zero]; rfl
  one_smul x := by
    change s.act (algebraMap ℚ _ 1) x = _
    rw [map_one, s.act_one]; rfl
  mul_smul a b x := by
    change s.act (algebraMap ℚ _ (a*b)) x = _
    rw [map_mul, s.act_mul]; rfl

theorem act_algebraMap (q : ℚ) (x : s.X U) :
    s.act (algebraMap ℚ _ q) x = q • x := rfl

@[simp] theorem res_smul (f : V ⟶ U) (q : ℚ) (x : s.X U) :
    s.X.res f (q • x) = q • s.X.res f x :=
  (s.act _).natural f x

instance : IsScalarTower ℚ (s.X U) (s.X U) where
  smul_assoc _ x y := (s.multiplier _ x y).symm

instance : SMulCommClass ℚ (s.X U) (s.X U) where
  smul_comm q x y := by
    change q • (x * y) = x * (q • y)
    rw [mul_comm x, ← smul_mul_assoc, mul_comm]

end ShapeOutput

/-- Specializing to box-shaped shift bounds. -/
abbrev Output {d : Type} [Fintype d] (P : Presentation d) (Q : Probe.{0}) :=
  ShapeOutput P.shifts Q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
