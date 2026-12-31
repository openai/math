module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Sheaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SatDeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gauze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeThrough

/-!
# A single cell of the station

Reflecting proof. Vocabulary for the model problem at one site, in the flat picture.
Cell units (i.e. scaled with the site's own time unit).
See ADS, imech. Using divided variables for the possibly dormant species.

* `afG` is the flat self-gradient (one cell) at log parameter zero, by label matching.
* `budρ`, `budTime`, `budImpact`: moments, as densities in probability area.
* `Bud` records the variables, including the divided packets themselves.
* `Bud.G`: the model gradient at this bud, including through subtraction.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## A weight for near-vertical cores

The definition via a multiple includes the exact vanishing case `s=0`. -/

section
variable [Zoom] {E : Type} [Prices E]

def PriceTilt [SMul K E] (cost : ℝ) (s : K) (x : E) : Prop :=
  ∃ y, Price cost y ∧ x = s • y

variable [AddCommGroup E] [Module K E]
variable {p q : ℝ} {s a : K} {x y : E}

theorem priceTilt_iff (hs : s ≠ 0) :
    PriceTilt p s x ↔ Price p (s⁻¹ • x) := by
  refine ⟨?_, fun h => ⟨_, h, (smul_inv_smul₀ hs x).symm⟩⟩
  rintro ⟨z,h,rfl⟩
  exact (inv_smul_smul₀ hs z).symm ▸ h

theorem PriceTilt.mono (h : PriceTilt p s x) (hq : q ≤ p) : PriceTilt q s x :=
  let ⟨_, h, e⟩ := h
  ⟨_, h.mono hq, e⟩

theorem PriceTilt.smul [PriceSMul K E] (ha : Price p a) (hx : PriceTilt q s x) :
    PriceTilt (p+q) s (a • x) := by
  obtain ⟨_,hx,rfl⟩ := hx
  exact ⟨_, ha.smul hx, smul_comm _ _ _⟩

variable [PriceGroup E]

theorem PriceTilt.zero : PriceTilt p s (0 : E) :=
  ⟨_, .zero, (smul_zero s).symm⟩

@[simp] theorem priceTilt_zero_iff : PriceTilt p 0 x ↔ x = 0 :=
  ⟨fun ⟨_,_,e⟩ => e.trans (zero_smul _ _), fun h => h.symm ▸ PriceTilt.zero⟩

theorem PriceTilt.add (hx : PriceTilt p s x) (hy : PriceTilt p s y) :
    PriceTilt p s (x+y) := by
  obtain ⟨_,hx,rfl⟩ := hx
  obtain ⟨_,hy,rfl⟩ := hy
  exact ⟨_, hx.add hy, (smul_add _ _ _).symm⟩

theorem PriceTilt.neg (h : PriceTilt p s x) : PriceTilt p s (-x) := by
  obtain ⟨_,h,rfl⟩ := h
  exact ⟨_, h.neg, (smul_neg _ _).symm⟩

theorem PriceTilt.sub (hx : PriceTilt p s x) (hy : PriceTilt p s y) :
    PriceTilt p s (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end

variable [Request] [Design] [Block] [Loom]

/-! ## Corrected rotations -/

namespace Sheaf

/-- Rotate space and color phases. -/
def act (r : KS3) (α : Word) (x : Sheaf) : Sheaf :=
  fun u => KC.phase (α ⬝ᵥ u) • Pack.rspin r (x u)

/-- Axial rotation corrected by winding. -/
def turn (wind : Word) (θ : K) : Sheaf → Sheaf :=
  act (KS3.az θ) (θ • wind)

def Axial (wind : Word) (x : Sheaf) : Prop :=
  ∀ θ, turn wind θ x = x

def Tilt (cost : ℝ) (s : K) (wind : Word) (x : Sheaf) : Prop :=
  ∀ θ, PriceTilt cost s (turn wind θ x - x)

theorem tilt_zero_iff (cost) (wind) (x) :
    Tilt cost 0 wind x ↔ Axial wind x := by
  simp only [Tilt, priceTilt_zero_iff, sub_eq_zero, Axial]

end Sheaf

/-! ## Flat self-interaction -/

def afGap (w u v : Word) : ℕ :=
  (satDeg u + satDeg v + satDeg (u + v - w) - satDeg w) / 2

/-- Flat self-gradient at log parameter `L`. Weight by powers of the satellite occupation
`lam` to account for satellite division. -/
def afLog (L lam : K) (x : Sheaf) : Sheaf :=
  fun w z => ∫ᶻ u, (∫ᶻ v, lam ^ afGap w u v • Pack.af L (x u) (x v) (x (u + v - w)) z ∂gridZ)
    ∂gridZ

def afG (lam : K) (x : Sheaf) : Sheaf := afLog 0 lam x

/-! ## Pairings and moments -/

/-- Twice-real pairing with satellite powers restored. -/
def budPair (lam : K) (x y : Sheaf) : K :=
  ∫ᶻ w, lam ^ satDeg w * (2 * (Pack.kip2 (x w) (y w)).re) ∂gridZ

/-- Energy of one packet. -/
def waveMass (a : Rad) : K := (Pack.kip2 a (Pack.mADens 1 a)).re

def budMass (lam : K) (x : Sheaf) : K :=
  ∫ᶻ w, lam ^ satDeg w * waveMass (x w) ∂gridZ

def budρ (lam : K) (x : Sheaf) : KS2 → K :=
  fun n => ∫ᶻ w, lam ^ satDeg w * (Pack.mρ (x w) (x w) n).re ∂gridZ

def budTime (lam : K) (x : Sheaf) : KS2 → K :=
  fun n => ∫ᶻ w, lam ^ satDeg w * (Pack.mTime (x w) (x w) n).re ∂gridZ

def budImpact (lam : K) (x : Sheaf) : KS2 → Fin 3 → K :=
  fun n i => ∫ᶻ w, lam ^ satDeg w * (Pack.mImpact (x w) (x w) n i).re ∂gridZ

/-! ## Single site variables -/

@[ext (iff := false)] structure Bud where
  /-- Satellite occupation. -/
  lam : K
  /-- Level. -/
  b : K
  /-- Rotation speed. -/
  w : Fin 3 → K
  /-- Common angular field. -/
  W : KS2 → K
  /-- Detuning in the color phases. -/
  nu : Word
  /-- Divided packets. -/
  X : Sheaf

namespace Bud

def tuple : Bud ≃ K × K × (Fin 3 → K) × (KS2 → K) × Word × Sheaf where
  toFun x := (x.lam, x.b, x.w, x.W, x.nu, x.X)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

-- Instance search on a product can need terms larger than the usual limit.

set_option synthInstance.maxSize 4096

-- Spell out operations for cheaper reduction at projections.

instance : AddCommGroup Bud :=
  { tuple.addCommGroup with
    zero := ⟨0, 0, 0, 0, 0, 0⟩
    add x y := ⟨x.lam + y.lam, x.b + y.b, x.w + y.w, x.W + y.W, x.nu + y.nu, x.X + y.X⟩
    sub x y := ⟨x.lam - y.lam, x.b - y.b, x.w - y.w, x.W - y.W, x.nu - y.nu, x.X - y.X⟩
    neg x := ⟨-x.lam, -x.b, -x.w, -x.W, -x.nu, -x.X⟩ }

instance : Module K Bud :=
  { tuple.addEquiv.module K with
    smul t x := ⟨t • x.lam, t • x.b, t • x.w, t • x.W, t • x.nu, t • x.X⟩ }

instance : Prices Bud := Gauze.prices tuple
instance : Arcs Bud := Gauze.arcs tuple
instance : Gauze Bud := Gauze.equiv tuple

end

theorem price_iff {p} {x : Bud} : Price p x ↔
    Price p x.lam ∧ Price p x.b ∧ Price p x.w ∧ Price p x.W ∧ Price p x.nu ∧ Price p x.X :=
  Iff.rfl

theorem arc_iff {x : K → Bud} : Arc x ↔
    Arc (fun s => (x s).lam) ∧ Arc (fun s => (x s).b) ∧ Arc (fun s => (x s).w) ∧
    Arc (fun s => (x s).W) ∧ Arc (fun s => (x s).nu) ∧ Arc (fun s => (x s).X) :=
  Iff.rfl

variable (x y : Bud) (a : K)

@[simp] theorem zero_lam : (0 : Bud).lam = 0 := rfl
@[simp] theorem add_lam : (x + y).lam = x.lam + y.lam := rfl
@[simp] theorem sub_lam : (x - y).lam = x.lam - y.lam := rfl
@[simp] theorem neg_lam : (-x).lam = -x.lam := rfl
@[simp] theorem smul_lam : (a • x).lam = a • x.lam := rfl

def eye_lam : Eye Bud K :=
  ⟨lam, add_lam, fun _ _ => rfl, fun h => h.1, fun h => h.1⟩

@[simp] theorem zero_b : (0 : Bud).b = 0 := rfl
@[simp] theorem add_b : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_b : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_b : (-x).b = -x.b := rfl
@[simp] theorem smul_b : (a • x).b = a • x.b := rfl

def eye_b : Eye Bud K :=
  ⟨b, add_b, fun _ _ => rfl, fun h => h.2.1, fun h => h.2.1⟩

@[simp] theorem zero_w : (0 : Bud).w = 0 := rfl
@[simp] theorem add_w : (x + y).w = x.w + y.w := rfl
@[simp] theorem sub_w : (x - y).w = x.w - y.w := rfl
@[simp] theorem neg_w : (-x).w = -x.w := rfl
@[simp] theorem smul_w : (a • x).w = a • x.w := rfl

def eye_w : Eye Bud (Fin 3 → K) :=
  ⟨w, add_w, fun _ _ => rfl, fun h => h.2.2.1, fun h => h.2.2.1⟩

@[simp] theorem zero_W : (0 : Bud).W = 0 := rfl
@[simp] theorem add_W : (x + y).W = x.W + y.W := rfl
@[simp] theorem sub_W : (x - y).W = x.W - y.W := rfl
@[simp] theorem neg_W : (-x).W = -x.W := rfl
@[simp] theorem smul_W : (a • x).W = a • x.W := rfl

def eye_W : Eye Bud (KS2 → K) :=
  ⟨W, add_W, fun _ _ => rfl, fun h => h.2.2.2.1, fun h => h.2.2.2.1⟩

@[simp] theorem zero_nu : (0 : Bud).nu = 0 := rfl
@[simp] theorem add_nu : (x + y).nu = x.nu + y.nu := rfl
@[simp] theorem sub_nu : (x - y).nu = x.nu - y.nu := rfl
@[simp] theorem neg_nu : (-x).nu = -x.nu := rfl
@[simp] theorem smul_nu : (a • x).nu = a • x.nu := rfl

def eye_nu : Eye Bud Word :=
  ⟨nu, add_nu, fun _ _ => rfl, fun h => h.2.2.2.2.1, fun h => h.2.2.2.2.1⟩

@[simp] theorem zero_X : (0 : Bud).X = 0 := rfl
@[simp] theorem add_X : (x + y).X = x.X + y.X := rfl
@[simp] theorem sub_X : (x - y).X = x.X - y.X := rfl
@[simp] theorem neg_X : (-x).X = -x.X := rfl
@[simp] theorem smul_X : (a • x).X = a • x.X := rfl

def eye_X : Eye Bud Sheaf :=
  ⟨X, add_X, fun _ _ => rfl, fun h => h.2.2.2.2.2, fun h => h.2.2.2.2.2⟩

instance : Inhabited Bud := ⟨0⟩

structure Joint {P R : Type} [Reps P R] (x : P → Bud) (U : Set P) : Prop where
  lam : LiftsOn (fun p => (x p).lam) U
  b : LiftsOn (fun p => (x p).b) U
  w : LiftsOn (fun p => (x p).w) U
  W : LiftsOn (fun p : P × KS2 => (x p.1).W p.2) {p | p.1 ∈ U}
  nu : LiftsOn (fun p => (x p).nu) U
  X : Sheaf.Joint (fun p => (x p).X) U

end Bud

/-! ## Model gradient -/

namespace Bud

def σ (x : Bud) : K := budMass x.lam x.X

def ρ (x : Bud) : KS2 → K := budρ x.lam x.X

def time (x : Bud) : KS2 → K := budTime x.lam x.X

def impact (x : Bud) : KS2 → Fin 3 → K := budImpact x.lam x.X

variable [Through]

def pot (x : Bud) : KS2 → K :=
  fun n => x.W n - Through.val 0 x.ρ n - x.b

def G (x : Bud) : Sheaf :=
  fun u => afG x.lam x.X u + Pack.mADens (fun n => (x.pot n : KC)) (x.X u) -
    Pack.rang x.w (x.X u) - (u ⬝ᵥ x.nu) • x.X u

end Bud

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
