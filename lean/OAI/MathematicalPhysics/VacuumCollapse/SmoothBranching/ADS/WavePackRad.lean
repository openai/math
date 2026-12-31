module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySpin

/-!
# Radiation spinors

Amplitude and phase-space types over K for the reflecting problem. See ADS qpack, qpackwall. The spinor convention
for the oscillator leg is that of `ADS.Spin`; we import the analogous
operations here to K.

`Rad` amplitudes (typically in a centered diamond) have two helicity components:
* 0 : positive, temporal factor `exp(−itE)`, phase weight −4
* 1 : opposite, same temporal sign, phase weight 4.

The energy here is in cell units, `E=|z|²/4`. Particle norm in the amplitude
picture uses Lebesgue measure in `z`. The `helic` condition is the phase constraint
only; spatial parity-even will be imposed separately as `rflip a = a`.
`WallOsc` (typically wall diamond) has just one component; it has the positive
phase law (`chiral`) and determines the opposite component by reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Ultra Matrix
open scoped ComplexConjugate

variable [Zoom]

namespace KSpin

abbrev CVec (n : ℕ) := Fin n → KC
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) KC

def mat2 (a b c d : KC) : CMat 2 :=
  Matrix.of (arr2 (arr2 a b) (arr2 c d))

def pauli : Fin 3 → CMat 2 :=
  arr3 (mat2 1 0 0 (-1)) (mat2 0 1 1 0) (mat2 0 (-KC.I) KC.I 0)

def psigma (v : Fin 3 → K) : CMat 2 :=
  ∑ i, (v i : KC) • pauli i

def slash (x : Fin 4 → K) : CMat 2 :=
  (x 0 : KC) • (1 : CMat 2) + psigma (space x)

/-- Matrix dual for phase: λ†(dual x)λ = 2 p·x. -/
def dual (x : Fin 4 → K) : CMat 2 :=
  (-(x 0 : KC)) • (1 : CMat 2) + psigma (space x)

def eps : CMat 2 := mat2 0 1 (-1) 0

def qmat (q : Fin 4 → K) : CMat 2 :=
  ((reQ q : K) : KC) • (1 : CMat 2) - KC.I • psigma (imQ q)

/-- Real spinor columns to complex 2-vector. -/
def asSpin (v : Fin 4 → K) : CVec 2 :=
  arr2 (KC.mk (v 0) (v 2)) (KC.mk (v 1) (v 3))

def asReal (z : CVec 2) : Fin 4 → K :=
  arr4 (z 0).re (z 1).re (z 0).im (z 1).im

def nullVec (z : CVec 2) : Fin 4 → K :=
  arr4 ((KC.normSq (z 0) + KC.normSq (z 1)) / 2)
       ((KC.normSq (z 0) - KC.normSq (z 1)) / 2)
       (conj (z 0) * z 1).re
       (conj (z 0) * z 1).im

def spinOne (z : CVec 2) (i : Fin 3) : KC :=
  z ⬝ᵥ ((eps * pauli i) *ᵥ z)

/-- Spin-two polarization. -/
def pol (z : CVec 2) : CMat 3 :=
  Matrix.of (fun i j => spinOne z i * spinOne z j)

/-- Species rotation and species reflection on a single leg. -/
def phase (θ : K) (v : Fin 4 → K) : Fin 4 → K :=
  asReal (KC.phase θ • asSpin v)

def flip (v : Fin 4 → K) : Fin 4 → K :=
  arr4 (v 0) (v 1) (-v 2) (-v 3)

@[simp] theorem asReal_asSpin (z : Fin 4 → K) : asReal (asSpin z) = z := by
  funext i
  fin_cases i <;> simp [asReal, asSpin]

@[simp] theorem asSpin_asReal (z : CVec 2) : asSpin (asReal z) = z := by
  funext i
  fin_cases i <;> simp [asSpin, asReal]

theorem asSpin_injective : Function.Injective asSpin :=
  Function.LeftInverse.injective asReal_asSpin

theorem asReal_injective : Function.Injective asReal :=
  Function.LeftInverse.injective asSpin_asReal

@[simp] theorem asReal_zero : asReal 0 = 0 := by
  funext i
  fin_cases i <;> simp [asReal]

@[simp] theorem asReal_add (z w : CVec 2) : asReal (z + w) = asReal z + asReal w := by
  funext i
  fin_cases i <;> simp [asReal]

@[simp] theorem asReal_neg (z : CVec 2) : asReal (-z) = -asReal z := by
  funext i
  fin_cases i <;> simp [asReal]

@[simp] theorem asReal_smul (t : K) (z : CVec 2) : asReal (t • z) = t • asReal z := by
  funext i
  fin_cases i <;> simp [asReal]

@[simp] theorem asSpin_zero : asSpin 0 = 0 := asReal_injective (by simp)
@[simp] theorem asSpin_add (z w : Fin 4 → K) : asSpin (z + w) = asSpin z + asSpin w :=
  asReal_injective (by simp)
@[simp] theorem asSpin_neg (z : Fin 4 → K) : asSpin (-z) = -asSpin z := asReal_injective (by simp)
@[simp] theorem asSpin_smul (t : K) (z : Fin 4 → K) : asSpin (t • z) = t • asSpin z :=
  asReal_injective (by simp)

def spinEquiv : (Fin 4 → K) ≃ₗ[K] CVec 2 where
  toFun := asSpin
  invFun := asReal
  left_inv := asReal_asSpin
  right_inv := asSpin_asReal
  map_add' := asSpin_add
  map_smul' := asSpin_smul

@[simp] theorem asSpin_phase (θ : K) (z : Fin 4 → K) : asSpin (phase θ z) = KC.phase θ • asSpin z :=
  asSpin_asReal _

theorem phase_add (θ θ' : K) (z : Fin 4 → K) : phase (θ + θ') z = phase θ (phase θ' z) :=
  asSpin_injective (by simp only [asSpin_phase, KC.phase_add, mul_smul])

@[simp] theorem phase_zero (z : Fin 4 → K) : phase 0 z = z := asSpin_injective (by simp)
@[simp] theorem phase_pi (z : Fin 4 → K) : phase K.pi z = -z :=
  asSpin_injective (by simp)

@[simp] theorem asSpin_flip (z : Fin 4 → K) (i : Fin 2) :
    asSpin (flip z) i = conj (asSpin z i) := by
  apply KC.ext <;> fin_cases i <;> simp [flip, asSpin]

@[simp] theorem flip_flip (z : Fin 4 → K) : flip (flip z) = z :=
  asSpin_injective (by ext i : 1; simp)

theorem flip_phase (θ : K) (z : Fin 4 → K) : flip (phase θ z) = phase (-θ) (flip z) :=
  asSpin_injective (by ext i : 1; simp)

end KSpin

namespace Pack

/-- Spinor. -/
abbrev Sp := Fin 4 → K

/-- Helicity amplitudes. -/
abbrev Hel := Fin 2 → KC

end Pack

/-- Radiation spinor amplitude. -/
abbrev Rad := Pack.Sp → Pack.Hel

namespace Pack

/-- Phase space, position and dual. -/
abbrev Zond := Sp × Sp

/-- Positive-frequency graviton oscillator state (see `chiral`). -/
abbrev WallOsc := Sp → KC

/-- Plane-wave energy in cell units. -/
def erg (z : Sp) : K := (z ⬝ᵥ z) / 4

def chiral (x : WallOsc) : Prop :=
  ∀ θ z, x (KSpin.phase θ z) = KC.phase (-4 * θ) * x z

/-- Winding number, one for each helicity. -/
def winding : Fin 2 → K := arr2 (-4) 4

def helic (x : Rad) : Prop :=
  ∀ θ z j, x (KSpin.phase θ z) j = KC.phase (winding j * θ) * x z j

open KSpin

/-- Invert the direction of the plane wave. -/
def antip (z : Sp) : Sp :=
  asReal (arr2 (conj (asSpin z 1)) (-conj (asSpin z 0)))

/-- Spatial inversion (distinct from single-leg species reflection). -/
def rflip (x : Rad) : Rad :=
  fun z j => x (antip z) j.rev

@[simp] theorem winding_zero : winding 0 = -4 := rfl
@[simp] theorem winding_one : winding 1 = 4 := rfl
@[simp] theorem winding_rev (j : Fin 2) : winding j.rev = -winding j := by
  fin_cases j
  · change 4 = -(-(4:K)); simp
  · rfl

@[simp] theorem asSpin_antip (z : Sp) :
    asSpin (antip z) = arr2 (conj (asSpin z 1)) (-conj (asSpin z 0)) := asSpin_asReal _

theorem antip_phase (θ : K) (z : Sp) : antip (phase θ z) = phase (-θ) (antip z) :=
  asSpin_injective (by funext i; fin_cases i <;> simp)

@[simp] theorem antip_antip (z : Sp) : antip (antip z) = -z :=
  asSpin_injective (by funext i; fin_cases i <;> simp)

variable {x y : Rad}

theorem chiral.even {a : WallOsc} (h : chiral a) (z : Sp) : a (-z) = a z := by
  rw [← phase_pi, h, show -4 * K.pi = 2 * K.pi * (-2) by ring]
  have : IntK (-2) := (IntK.natCast 2).neg
  rw [← KC.wave, this.wave_eq_one, one_mul]

theorem helic.even (h : helic x) (z : Sp) : x (-z) = x z := by
  funext j
  rw [← phase_pi, h, show winding j * K.pi = 2 * K.pi * (winding j / 2) by ring]
  have : IntK (winding j / 2) := by
    fin_cases j <;> norm_num
    · exact (IntK.natCast 2).neg
    · exact IntK.natCast 2
  rw [← KC.wave, this.wave_eq_one, one_mul]

theorem helic.rflip (h : helic x) : helic (Pack.rflip x) := by
  intro θ z j
  simp only [Pack.rflip, antip_phase, h (-θ), winding_rev, neg_mul_neg]

theorem helic.rflip_rflip (h : helic x) : Pack.rflip (Pack.rflip x) = x := by
  funext z j
  simp only [Pack.rflip, antip_antip, Fin.rev_rev, h.even]

theorem helic.zero : helic 0 :=
  fun _ _ _ => (mul_zero _).symm

theorem helic.add (h : helic x) (g : helic y) : helic (x + y) := by
  intro θ z j
  simp only [Pi.add_apply, h θ, g θ, mul_add]

theorem helic.neg (h : helic x) : helic (-x) := by
  intro θ z j
  simp only [Pi.neg_apply, h θ, mul_neg]

theorem helic.sub (h : helic x) (g : helic y) : helic (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem helic.smul {R : Type} [SMul R KC] [SMulCommClass R KC KC] (h : helic x) (t : R) :
    helic (t • x) := by
  intro θ z j
  simp only [Pi.smul_apply, h θ]
  exact smul_comm t (KC.phase _) _

variable {a b : WallOsc}

theorem chiral.zero : chiral 0 :=
  fun _ _ => (mul_zero _).symm

theorem chiral.add (h : chiral a) (g : chiral b) : chiral (a + b) := by
  intro θ z
  simp only [Pi.add_apply, h θ, g θ, mul_add]

theorem chiral.neg (h : chiral a) : chiral (-a) := by
  intro θ z
  simp only [Pi.neg_apply, h θ, mul_neg]

theorem chiral.sub (h : chiral a) (g : chiral b) : chiral (a - b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem chiral.smul {R : Type} [SMul R KC] [SMulCommClass R KC KC] (h : chiral a) (t : R) :
    chiral (t • a) := by
  intro θ z
  simp only [Pi.smul_apply, h θ]
  exact smul_comm t (KC.phase _) _

end Pack

/-! ## Reading the spin formulas -/

namespace ZoomCalc

open KSpin

variable {x : Fin 4 → K} {u : Hy (V 4)} {z : CVec 2} {w : Hy (CV 2)}

theorem Reads.asSpin (h : Reads x u) : Reads (asSpin x) (Spin.asSpin u) := by
  intro i
  fin_cases i
  · exact (h.apply 0).mk (h.apply 2)
  · exact (h.apply 1).mk (h.apply 3)

theorem Reads.asReal (h : Reads z w) : Reads (asReal z) (Spin.asReal w) := by
  intro i
  fin_cases i
  · exact (h.apply 0).re
  · exact (h.apply 1).re
  · exact (h.apply 0).im
  · exact (h.apply 1).im

theorem Reads.spinPhase {θ : K} {t : Hy ℝ} (g : Reads θ t) (h : Reads x u) :
    Reads (KSpin.phase θ x) (Spin.phase t u) := by
  have hp : Reads (KC.phase θ) (Complex.exp (Complex.I * t)) :=
    g.phase.congr (.of_forall (congrArg Complex.exp (mul_comm _ _)))
  exact (hp.smul h.asSpin).asReal

theorem Reads.spinFlip (h : Reads x u) : Reads (KSpin.flip x) (Spin.flip u) := by
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · exact (h.apply 2).neg
  · exact (h.apply 3).neg

theorem Reads.nullVec (h : Reads z w) : Reads (nullVec z) (Spin.nullVec w) := by
  have a := (h.apply 0).normSq
  have b := (h.apply 1).normSq
  have c := (h.apply 0).conj.mul (h.apply 1)
  intro i
  fin_cases i
  · exact (a.add b).div (.ofNat 2) two_ne_zero
  · exact (a.sub b).div (.ofNat 2) two_ne_zero
  · exact c.re
  · exact c.im

theorem Reads.spinMat {a b c d : KC} {ar br cr dr : Hy ℂ}
    (ha : Reads a ar) (hb : Reads b br) (hc : Reads c cr) (hd : Reads d dr) :
    Reads (mat2 a b c d) (Spin.mat2 ar br cr dr) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem Reads.spinEps : Reads eps Spin.eps :=
  .spinMat .zero .one (.neg .one) .zero

theorem Reads.pauli (i : Fin 3) : Reads (pauli i) (Spin.pauli i) := by
  fin_cases i
  · exact .spinMat .one .zero .zero (.neg .one)
  · exact .spinMat .zero .one .one .zero
  · exact .spinMat .zero (.neg .I) .I .zero

theorem Reads.psigma {v : Fin 3 → K} {t : Hy (V 3)} (h : Reads v t) :
    Reads (psigma v) (Spin.psigma t) :=
  .sum (fun i _ => (h.apply i).ofK.smul (.pauli i))

theorem Reads.qmat (h : Reads x u) : Reads (qmat x) (Spin.qmat u) := by
  have him : Reads (imQ x) (imQ u) := fun i => h.apply i.castSucc
  have hre : Reads (reQ x) (reQ u) := h.apply 3
  exact (hre.ofK.smul .one).sub (.smul .I him.psigma)

theorem Reads.spinSlash (h : Reads x u) : Reads (slash x) (Spin.slash u) := by
  have hs : Reads (space x) (space u) := fun i => h.apply i.succ
  exact ((h.apply 0).ofK.smul .one).add hs.psigma

theorem Reads.spinDual (h : Reads x u) : Reads (dual x) (Spin.dual u) := by
  have hs : Reads (space x) (space u) := fun i => h.apply i.succ
  exact ((h.apply 0).ofK.neg.smul .one).add hs.psigma

theorem Reads.spinOne (h : Reads z w) (i : Fin 3) :
    Reads (spinOne z i) (Spin.spinOne w i) := by
  have g := (Reads.spinEps.mul (.pauli i)).mulVec h
  exact .sum (s := Finset.univ) (fun j _ => (h.apply j).mul (g.apply j))

theorem Reads.pol (h : Reads z w) : Reads (pol z) (Spin.pol w) :=
  fun i j => (h.spinOne i).mul (h.spinOne j)

end ZoomCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
