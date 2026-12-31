module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Spec

/-!
# Decorations on sum gates and the rank-one lemma

An atom gives *incoming* transports, and an affine mismatch;
a palette combines atoms. `RankOne` is the synthesis lemma
at the level of densities instead of integrals; it even permits
an arbitrary Schwartz spacetime response. The total cost of all
atoms must stay limited after multiplying by a small common gain,
including polynomial weights. Proof of this lemma in `Rank`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {n : ℕ}

/-- Matrix with unit determinant, preserving the last coordinate. -/
def UnitMatrix (A : Mat 3) : Prop := A 2 = Mat.one 3 2 ∧ A.det = 1

structure Atom (n : ℕ) where
  tx : Fin n → Tx
  c : ℝ
  v : X 4
  deriving Inhabited

namespace Atom
variable (a : Atom n)

def phase (z : X 4) : ℝ := a.c + a.v ⬝ᵥ z

def Ok (A : Mat 3) := ∀ i, (a.tx i).Ok ∧ (a.tx i).A = A

def cost (m : ℕ) : ℝ := wgt m a.c * wgt m a.v * ∏ i, wgt m (a.tx i).d

def send (f : Fin n → Signal) (i : Fin n) : Signal := (a.tx i).send (f i)

/-- Signed product of the transported inputs read at event z for
given helicity choices, times the mismatch. Before including the
scattering coefficient. -/
def response (P : Collision n) (f : Fin n → Signal) (z : X 4) (hv : Fin n → Hel) : ℂ :=
  Complex.exp (Complex.I * a.phase z) * P.factor (a.send f) z hv

end Atom

structure Palette (n : ℕ) where
  keys : Finset Addr
  row : Addr → Atom n
  deriving Inhabited

namespace Palette

/-- Nonempty keys and all atoms use valid Tx with common matrix. -/
def Ok (p : Palette n) (A : Mat 3) : Prop :=
  p.keys.Nonempty ∧ ∀ k ∈ p.keys, (p.row k).Ok A

/-- Weighted coefficient bounds, even counting absolute values.
To be applied with a common positive gain at every row. -/
def Light (p : ℋ (Palette n)) (g : ℋ ℝ) : Prop :=
  ∀ m : ℕ, ordinary.Dom (g * ∑ k ∈ p.keys, (p.row k).cost m) 1

end Palette

/-- Positive-component scalar test. -/
def probe (t : X 3 → ℂ) (f : Signal) : ℂ := ∫ y, t y * f y .pos

def probes (t : X 3 → ℂ) (f : Fin n → Signal) : ℂ :=
  ∏ i, Far.signAct i (probe t (f i))

/-- Synthesis wire gain regime. -/
structure FineGain (g : ℋ ℝ) : Prop where
  pos : Ev (0 < g)
  upper : ordinary.Dom (g * Ep.slow 1) 1
  lower : ordinary.Dom (1 : ℋ ℝ) (g * Ep.slow 1)

abbrev Composer (n : ℕ) :=
  Collision n → Mat 3 → ℝ → (X 4 → ℂ) → (X 3 → ℂ) → Palette n

/-- Up to infinitesimal errors the palette implements density
"w times signed product of probes", isolating positive helicities. -/
def Palette.Sings (p : ℋ (Palette n)) (P : Collision n)
    (g : ℋ ℝ) (w : ℋ (X 4 → ℂ)) (t : ℋ (X 3 → ℂ)) : Prop :=
  ∀ (f : ℋ (Fin n → Signal)), (∀ i : Fin n, Schwartz (f i)) →
    ∀ (z : ℋ (X 4)), ordinary.Dom z 1 →
      ∀ hv : Fin n → Hel,
        Cv (g • (∑ k ∈ p.keys, (p.row k).response P f z hv) -
          if hv = (fun _ => .pos) then w z * probes t f else 0) 0

/-- Implement a single rank-one mode with atoms of a fixed amplitude `g`.
The collision is fixed in the test; row-distinct perturbations come later.
Notice we need this palette choice to be *internal*. -/
def Composer.Good (r : ℋ (Composer n)) : Prop :=
  ∀ (P : Collision n), P.Ok →
    ∀ (A : Mat 3), UnitMatrix A →
    ∀ (g : ℋ ℝ), FineGain g →
    ∀ (w : ℋ (X 4 → ℂ)), ordinary.Rapid w 1 →
    ∀ (t : ℋ (X 3 → ℂ)), ordinary.Rapid t 1 →
    Ev ((r P A g w t).Ok A) ∧ Palette.Light (r P A g w t) g ∧
      Palette.Sings (r P A g w t) P g w t

/-- The rank-one density synthesis target. -/
def RankOne : Prop := ∀ n : ℕ, ∃ r : ℋ (Composer n), Composer.Good r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
