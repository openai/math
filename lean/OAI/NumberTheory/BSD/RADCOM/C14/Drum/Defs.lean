module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Ops

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

structure Drum (W : Coh) where
  Y : W.C.RF
  primes : GoodSet
  p : Nat.Primes
  q : Nat.Primes

namespace Drum
variable {W : Coh} (D : Drum W)

def ρ : ℝ := D.Y.ρ

/-- A drum suitable for tape comparison. -/
structure Good [W.Here] : Prop where
  rf : D.Y.WeakRF D.primes
  pos : 0 < D.ρ
  p_mem : D.p ∈ D.primes
  q_mem : D.q ∈ D.primes
  ne : D.p ≠ D.q

def extend (A : W.C.Ob) : Drum W :=
  { D with Y := D.Y.right A }

def S (B : Box) (w : ℝ) : W.C.Ob := D.Y.S B w
def T (w : ℝ) : W.C.Ob := D.Y.T w

@[simp] theorem primes_extend (A) : (D.extend A).primes = D.primes := rfl
@[simp] theorem p_extend (A) : (D.extend A).p = D.p := rfl
@[simp] theorem q_extend (A) : (D.extend A).q = D.q := rfl

theorem S_extend (A B w) : (D.extend A).S B w = D.S B w * A := rfl
theorem T_extend (A w) : (D.extend A).T w = D.T w * A := rfl

/-- Distinguished place (prime p). -/
abbrev v [W.Here] : W.Place := W.place D.p

def bev (B : Box) (w : ℝ) : W.C.Back.Arr := (D.Y.eval B w).back
def bup (A B : Box) (w : ℝ) : W.C.Back.Arr := (D.Y.res B A w).back

def bdel (r : Nat.Primes) (B : Box) (w u : ℝ) : W.C.Back.Arr :=
  ((D.Y.slot B).rad r u w).back

def btrim (r : Nat.Primes) (w u : ℝ) : W.C.Back.Arr :=
  (D.Y.tape.rad r u w).back

def ev (B : Box) (w : ℝ) := W.Harr (D.bev B w)
def up (A B : Box) (w : ℝ) := W.Harr (D.bup A B w)
def del (r : Nat.Primes) (B : Box) (w u : ℝ) := W.Harr (D.bdel r B w u)
def trim (r : Nat.Primes) (w u : ℝ) := W.Harr (D.btrim r w u)

def cross [W.Here] (r : Nat.Primes) (h : ℝ) (A B : Box) (w : ℝ) : W.C.Back.Arr :=
  (D.Y.cross r h B A w).back

/-- Cuts indexed by width. -/
abbrev Strip (W : Coh) := ℝ → W.G.Back.Cut

/-- Cuts indexed by box and width. -/
abbrev Thread (W : Coh) := Box → Strip W

/-- A rational cut considered at all widths (identifying via q). -/
structure Pinned (B : Box) (U : Strip W) : Prop where
  regular (w) : W.Regular (D.S B w) (U w)
  q {u w : ℝ} : u ≤ w → (D.del D.q B w u).map (U w) = U u

/-- Stability within a box. -/
structure Stable (B : Box) (U : Strip W) : Prop extends D.Pinned B U where
  p {u w : ℝ} : u ≤ w → (D.del D.p B w u).map (U w) = U u

/-- Stability and splitting for the box `B`. Exerts no conditions outside
subbands of `B`. -/
structure Splits (B : Box) (U : Thread W) : Prop where
  stable {I : Band} : I ≤ B.band → D.Stable (B.withBand I) (U (B.withBand I))
  split {ι : Type} [Fintype ι] {A : ι → Box} (hA : B.Split A) (w : ℝ) :
    Finset.univ.sup (fun i => (D.up (A i) B w).map (U (A i) w)) = U B w

/-- Stability across boxes with a common fraction. -/
structure Stitched (U : Thread W) (a : ℝ) : Prop where
  stable (B) : D.Stable B (U B)
  up {A B : Box} : A ≤ B → ∀ w, (D.up A B w).map (U A w) ≤ U B w
  len (B w) : len (U B w) = W.r (D.S B w) * a

/-- Preimages strict for inclusions. -/
def Tight (U : Thread W) : Prop :=
  ∀ ⦃A B : Box⦄, A ≤ B → ∀ w, (D.up A B w).comap (U B w) = U A w

/-- Cost on a slot. -/
def cost (B : Box) (U : Strip W) (w : ℝ) : ℝ :=
  W.cost (D.S B w) (U w)

/-- Vanishing at low frequency. -/
def Low (U : Thread W) : Prop :=
  ∀ B : Box, Tendsto (fun t : ℝ => D.cost (B.translate t) (U (B.translate t)) B.mass)
    atBot (𝓝 0)

/-- Down-crossing parameters (from A to B). -/
structure Down (r : Nat.Primes) (h : ℝ) (A B : Box) : Prop where
  mem : r ∈ D.primes
  nonneg : 0 ≤ h
  align : Box.Aligned r h B A
  eq : A.band.translate (-logPrime r) = B.band

variable [W.Here]

/-- Specialization on a slot. -/
def bar (r : Nat.Primes) (h : ℝ) (B : Box) (w : ℝ) : W.G.Back.Cut → W.C.Back.Cut :=
  (W.place r).bar h (D.S B w)

/-- A coherent cut system. -/
structure Coherent (U : Thread W) (a : ℝ) : Prop extends D.Stitched U a where
  low : D.Low U
  crossing : ∀ᶠ r in cofinite, ∀ ⦃h A B⦄, D.Down r h A B → ∀ w,
    (D.cross r h A B w).map (D.bar r h A w (U A w)) ≤ D.bar r h B w (U B w)

end Drum
end OAI.NumberTheory.BSD.RADCOM.C14
