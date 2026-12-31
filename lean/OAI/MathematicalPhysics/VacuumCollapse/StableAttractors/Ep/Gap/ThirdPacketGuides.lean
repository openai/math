module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap.ThirdPacketGap

/-!
# Steps of the low frame projection

Intermediate hypotheses and estimates for the derivation of
`gap_bound`. For the variation in `Drift`, we can gainfully
switch to a finite difference at a sufficiently small step.
The Weyl step compares coefficients and gets transport-bracket
equations (here for actual size frequencies). The geometry step
recognizes inputs for these equations on the optical axis as
frame data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet PS ER Source
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Box in a shorter tube, closed under time shifts of size `K^(−2*l)` in powers. -/
def short (w : ℋ Z4) : Prop :=
  box (2*l) w ∧ ∃ t : ℋ ℝ, Ev (t ∈ Set.Icc (-Δ) 0) ∧ K.Bd (-2*l) (w.1 0 - t)

/-- Growth inverse to the finite difference step. -/
def jump [Cur] : ℝ := K.val ^ (40 : ℝ)

section
variable [Cur]

/-- Base geometry. -/
def baseG : Glass := printGlass false 0 0

/-- Varied geometry. -/
def plusG (h : TenF) (i : ℤ) : Glass :=
  printGlass false i (jump⁻¹ • linLowLF h)

/-- Generator symbol. -/
def gen (G : Glass) (a : ℝ) : Symb :=
  fun w => (qScope.gen G a w).submatrix BIndex.y BIndex.y

end

/-- Flight with finite difference source. -/
structure Current (G G' : ℋ Glass) (S : ℋ (ℝ → Symb)) : Prop where
  wide {w v : ℋ Z4} : short w →
    K.Bd (-2*l) (v.1 - w.1) → K.Bd (q - 2*l) (v.2 - w.2) → short v
  patch {w : ℋ Z4} : short w → ∃ P : Patch qScope, Eq (α := ℋ Z4) P.z w ∧ P.ℓ = q ∧ P.d = z ∧
    P.Fits G ∧ P.Fits G'
  sym {w : ℋ Z4} : short w → ∀ a : ℋ ℝ, K.Bd 0 a → K.ASym cap 100 (S a) w
  plot {w : ℋ Z4} : short w → K.Plot .arc (fun a => S a w)
  evolve {w : ℋ Z4} : short w → ∀ a : ℋ ℝ, K.Bd 0 a →
    K.Bd (-2)
      (a • pd (.inl 0) (S a) w -
        ((qScope.plan.prod a (gen G a) (S a) w - qScope.plan.prod a (S a) (gen G a) w)
          + a • jump • (gen G' a w - gen G a w)))

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

/-- Correction from left to Weyl. -/
def crossTerm (s : Symb) : Symb :=
  fun w => (Complex.I / 2) • ∑ j : Fin 3, pd (.inl j.succ) (pd (.inr j) s) w

/-- Weyl subprincipal (order zero when principal is order one). -/
def weyl [Cur] (S : ℝ → Symb) : Symb :=
  K.pcoeff .arc S 1 + crossTerm (S 0)

/-- Polarization block (scalar + rotation generator), Weyl order zero of generator
at the precision of interest. -/
def spinor (G : Glass) : Symb := fun w => cx (G.turnY w)

def comm (b x : Block) : Block := b * x - x * b

/-- Hamiltonian transport. -/
def along (f : Z4 → ℝ) (x : Symb) : Symb :=
  fun w => pd (.inl 0) x w +
    ∑ j : Fin 3, (pd (.inr j) f w • pd (.inl j.succ) x w -
      pd (.inl j.succ) f w • pd (.inr j) x w)

def poisson (x y : Symb) : Symb :=
  fun w => ∑ j : Fin 3, (pd (.inr j) x w * pd (.inl j.succ) y w -
    pd (.inl j.succ) x w * pd (.inr j) y w)

/-- Antisymmetrized first Weyl bidifferential. -/
def firstW (x y : Symb) : Symb :=
  (-Complex.I / 2) • (poisson x y - poisson y x)

/-- Transport laws for principal `x` and Weyl subprincipal `y`. `b`, playing the
role of a higher generator coefficient, should not matter: the commutator vanishes
on scalar `x`. -/
structure WeylEstimate (G G' : ℋ Glass) (x y : ℋ Symb) (w : ℋ Z4) : Prop where
  sym : K.ASym cap 110 y w
  phase : K.Bd (-1.9)
    (along G.ham x w - (comm (spinor G w) (x w) +
       Packet.root _ (jump • (G'.ham - G.ham)) w))
  sub : ∃ b : ℋ Block, K.Bd 0.1 b ∧ K.Bd (-1.9)
    (along G.ham y w - (comm (spinor G w) (y w) +
      comm b (x w) + firstW (spinor G) x w + jump • (spinor G' w - spinor G w)))

/-- The Weyl step asserts these laws for flight with finite difference source. -/
def WeylStep : Prop :=
  ∀ {G G' : ℋ Glass} {S : ℋ (ℝ → Symb)}, Current G G' S →
    ∀ {w : ℋ Z4}, short w → WeylEstimate G G' (S 0) (weyl S) w

/-- Section phase of the generator: minus the Hamiltonian on `ξ_v = −1`.
(Distinct from `Glass.phase` for change of coordinates.) -/
def phase (G : Glass) (t : ℝ) (u : Stage) : ℝ :=
  -G.ham (FVec.testAt (X.cons t 0) u)

/-- Section spin of the generator. -/
def angle (G : Glass) (t : ℝ) (u : Stage) : ℝ :=
  G.spin (FVec.testAt (X.cons t 0) u)

def interval : Set ℝ := Set.Icc (-Δ) 0

/-- Generator data matching the frame:

* `gain`: its scalar part (`Glass.gain`) and finite difference.
* `bounded`: ordinary bounds near pole for base phase and spin.
* `host`: their jets at the pole near aligned ones generating `gear` by adjoint action.
* `torque`: finite difference of phase and spin passes to low frame as
  torque to high accuracy. -/
structure Bearings (h : ℋ TenF) (i : ℋ ℤ) : Prop where
  gain : Ev (∀ w, baseG.gain w = 1 ∧
    jump * ((plusG h i).gain w - 1) =
      -scaleZ (scaleCoeff h) (w.1 0 + earlyTime i))
  bounded {t : ℋ ℝ} {u : ℋ Stage} :
    Ev (t ∈ interval) → K.Bd (-2*l) (u - pole) →
      ordinary.Sym 2 (phase baseG t) u 1 1 ∧ ordinary.Sym 1 (angle baseG t) u 1 1
  host {t : ℋ ℝ} : Ev (t ∈ interval) → ∃ H σ : ℋ (Stage → ℝ),
    K.g.Sym (cfg.N+2) (phase baseG t - H) pole 1 (K.val ^ (-200 : ℝ)) ∧
    K.g.Sym 1 (angle baseG t - σ) pole 1 (K.val ^ (-200 : ℝ)) ∧
    Ev (Aligned cfg rates H σ ∧ ad cfg H σ = gear (t + earlyTime i))
  torque {t : ℋ ℝ} : Ev (t ∈ interval) →
    K.Bd (-1)
      (project (extract cfg (jump • (phase (plusG h i) t - phase baseG t))
        (jump • (angle (plusG h i) t - angle baseG t))) -
        torque (packetRead h) (t + earlyTime i))
  cont {t : ℋ ℝ} : Ev (t ∈ interval) →
    Ev (ContinuousAt (Ep.torque (packetRead h)) (t + earlyTime i))

/-- The geometry step asserts this match. -/
def GeometryStep : Prop :=
  ∀ {h : ℋ TenF}, Clean h → ∀ i : ℋ ℤ, Bearings h i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap
