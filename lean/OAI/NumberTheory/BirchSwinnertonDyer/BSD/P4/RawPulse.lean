module
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.GoodOver
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.BirchSwinnertonDyer.Tag


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Congruence in the integral category. -/
def Congruent {A : Type*} [AddCommGroup A] (m : ℕ) (x y : A) : Prop :=
  ∃ z, x - y = m • z

variable {D : Type*} [Category* D] [Preadditive D]

abbrev arch : Place ℚ := .infinite ratInf
abbrev archBand := Pane.band arch

structure SectorRep where
  ι : Shape
  G (p : Nat.Primes) (n : ℕ) : ArchSector → Matrix ι ι (ZMod (p.val ^ n))
  unit (p n γ) : IsUnit (G p n γ)
  lc (p n) : IsLocallyConstant (G p n)

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.sectorRep (A : Coeff) : SectorRep where
  ι := A.ι
  G p n γ := ((A.act p γ.gal).map (PadicInt.toZModPow n)).transpose
  unit p n γ :=
    (Matrix.isUnit_transpose _).mpr
      ((Group.isUnit γ.gal).map (A.act p) |>.map (PadicInt.toZModPow n).mapMatrix)
  lc p n := by
    refine (IsLocallyConstant.iff_continuous _).mpr (continuous_matrix ?_)
    intro i j
    exact (PadicInt.continuous_toZModPow n).comp
      (((A.continuous_act p).comp continuous_subtype_val).matrix_elem j i)

instance : Coe Coeff SectorRep := ⟨Coeff.sectorRep⟩

/-- A map into Betti copies of the arch slot (all durations). -/
structure Stream (C : SectorRep) (W : Pole ⥤ D) (X : D) (s : ℝ) where
  entry : C.ι → ∀ t : ℝ, X ⟶ (archBand s t).obj W
  shorten (a) {t t' : ℝ} (h : t ≤ t') :
    entry a t' ≫ (archBand s t').move (archBand s t) W = entry a t

/-- The sector label γ matches a place x. -/
def Here (x : PlaceOver arch) (γ : ArchSector) : Prop :=
  ∀ z, ‖γ.emb z‖ = x.val.abs z

variable {C : SectorRep} {W : Pole ⥤ D} {s t : ℝ}

/-- A global wire lift of the stream modulo `p^n`. The profile Z is expected
to have arch component −s. Test Betti compatibility after masking to
any clopen on which we have arranged an integral lift of the Galois matrix. -/
def Stream.Lift {X} (f : Stream C W X s) (Z : Pole) (p : Nat.Primes) (n : ℕ)
    (wire : C.ι → (X ⟶ W.obj Z)) : Prop :=
  ∀ (t : ℝ) (U : TopologicalSpace.Clopens (PlaceOver arch))
    (M : Matrix C.ι C.ι ℤ)
    (_ : ∀ x ∈ U, ∀ γ, Here x γ → M.castInt (ZMod (p.val ^ n)) =
      (C.G p n γ).transpose)
    (a),
    Congruent (p.val ^ n)
      (f.entry a t ≫ (archBand s t).mask W U)
      (∑ b, M a b • (wire b ≫ (archBand s t).read W Z ≫ (archBand s t).mask W U))

/-- Integral square matrix of maps for prefix extension. -/
structure RawPulse (C : SectorRep) (W : Pole ⥤ D) (s t : ℝ) where
  col : C.ι → Stream C W ((archBand s t).obj W) s
  prefix_id (a b) : (col b).entry a t = if a = b then 𝟙 _ else 0

namespace RawPulse

variable (P : RawPulse C W s t)

abbrev entry (a b : C.ι) (z : ℝ) := (P.col b).entry a z

lemma shorten (a b : C.ι) {x y : ℝ} (h : x ≤ y) :
    P.entry a b y ≫ (archBand s y).move (archBand s x) W = P.entry a b x :=
  (P.col b).shorten a h

lemma exact (a b : C.ι) : P.entry a b t = if a = b then 𝟙 _ else 0 := P.prefix_id a b

def Lands (Z : Pole) (p : Nat.Primes) (n : ℕ) : Prop :=
  ∀ b, ∃ wire, (P.col b).Lift Z p n wire

end RawPulse

/-- Parameters in a request for a raw pulse. Axis `x`. Profile `Z`.
Arch prefix from depth `s` to `t` (pole −s). Scale `w`.
Requested moduli dividing `N`. -/
structure Request where
  x : ℝ
  Z : Pole
  s : ℝ
  t : ℝ
  w : ℝ
  N : ℕ

/-- Width condition, etc. -/
structure Request.Valid (r : Request) (d : ℝ) : Prop where
  aligned (y : PlaceOver arch) : r.Z y.lab = -r.s
  le : r.s ≤ r.t
  pos : 0 < r.w
  N_pos : 0 < r.N
  width : r.t - r.s + d * r.w ≤ r.Z.width

def fee (d w : ℝ) (p : Nat.Primes) (n : ℕ) : Pole :=
  (d * w * n * Real.log p.val) • Pole.atBase (.finite p)

variable {R : Type*} [Ring R] {S : ℝ → Subring R}

/-- Simultaneous choice of pulses. Constants `d` and `F`: resp. fee
constant, monotone function for ratio losses (allows prefix-duration divided by w going to
infinity slowly). -/
structure SoftMill (C : SectorRep) (L : Plot R) (W : ∀ x, Pole ⥤ RawOver (S x)) where
  d : ℝ
  one_le : 1 ≤ d
  F : ℝ → ℝ
  F_nonneg (x : ℝ) : 0 ≤ F x
  F_mono : Monotone F
  pulse (r : Request) (h : r.Valid d) : RawPulse C (W r.x) r.s r.t
  lands (r h) (p : Nat.Primes) (n : ℕ) (hn : p.val ^ n ∣ r.N) :
    (pulse r h).Lands (r.Z + fee d r.w p n) p n
  good {I : Type} (budget : Budget I)
      (r : I → Request) (h : ∀ i, (r i).Valid d)
      (a b : I → C.ι) (z : I → ℝ)
      (ht : ScaledModerate budget.v budget.T (fun i => (r i).t - (r i).s))
      (hw : ScaledModerate budget.v budget.T (fun i => (r i).w))
      (hi : ScaledModerate budget.v budget.T (fun i => (r i).w⁻¹))
      (hz : ScaledModerate budget.v budget.T (fun i => z i - (r i).s))
      (hF : ScaledModerate budget.v budget.T (fun i => F (((r i).t - (r i).s) / (r i).w))) :
    L.GoodOver budget (fun i => (pulse (r i) (h i)).entry (a i) (b i) (z i))

/-- Strong form of the pulse theorem with explicit rates.
The size regime for w and its inverse is unrestricted; the function
for ratio losses can be taken to be exp. -/
structure Mill (C : SectorRep) (L : Plot R) (W : ∀ x, Pole ⥤ RawOver (S x))
    extends SoftMill C L W where
  F_eq : F = Real.exp
  quick {I : Type} (budget : Budget I)
      (r : I → Request) (h : ∀ i, (r i).Valid d)
      (a b : I → C.ι) (z : I → ℝ)
      (ht : ScaledModerate budget.v budget.T (fun i => (r i).t - (r i).s))
      (hz : ScaledModerate budget.v budget.T (fun i => z i - (r i).s))
      (hr : ScaledModerate budget.v budget.T
        (fun i => Real.exp (((r i).t - (r i).s) / (r i).w))) :
    L.GoodOver budget (fun i => (pulse (r i) (h i)).entry (a i) (b i) (z i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
