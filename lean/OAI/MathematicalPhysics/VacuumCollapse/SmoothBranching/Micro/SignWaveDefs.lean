module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField

/-!
# Wave sign calculus: conventions

See V §A5.
Sign diagonalization rewrites wave (or paradifferential wave) generators
as a system of two signs, uncoupled at principal or even higher orders.
The signs represent the two roots of the dispersion relation at each
nonzero spatial frequency.

Here we define

* the symbols of the two signs, uniformly for a range of problems;
* abstract frames: exactly invertible operators that can be applied
  in the equation at each time;
* `SignChoice`: providing a frame given a finite jet of wave coefficients.

Its properties are in other files, notably WaveAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra

variable {n : ℕ} {I : Type}

def pol (σ : Bool) : ℝ := if σ then -1 else 1

lemma pol_true : pol true = -1 := rfl

lemma pol_false : pol false = 1 := rfl

lemma pol_not (σ : Bool) : pol (!σ) = -pol σ := by
  cases σ <;> simp [pol]

lemma pol_sq (σ : Bool) : pol σ ^ 2 = 1 := by
  cases σ <;> simp [pol]

lemma pol_ne (σ : Bool) : pol σ ≠ 0 := by
  cases σ <;> simp [pol]

/-! ## Extra accelerations -/

/-- To be added to a wave generator. -/
def accelBoost (A B : FOp n I I) : FOp n (Bool × I) (Bool × I) :=
  binj true ∘ₗ (A ∘ₗ bpr false + B ∘ₗ bpr true)

section

variable (A B : FOp n I I)

lemma accelBoost_apply (x) :
    accelBoost A B x = binj true (A (bpr false x) + B (bpr true x)) := rfl

lemma accelBoost_zero : accelBoost (0 : FOp n I I) 0 = 0 := by
  simp [accelBoost]

lemma bpr_false_accelBoost (x) : bpr false (accelBoost A B x) = 0 := by
  rw [accelBoost_apply, bpr_binj_ne (by decide)]

lemma bpr_true_accelBoost (x) :
    bpr true (accelBoost A B x) = A (bpr false x) + B (bpr true x) := by
  rw [accelBoost_apply, bpr_binj_self]

lemma bentry_accelBoost (i j : Bool) :
    bentry (accelBoost A B) i j = if i then (if j then B else A) else 0 :=
  LinearMap.ext fun _ => by
    cases i <;> cases j <;> simp [bentry, accelBoost_apply]

lemma accelBoost_add (A' B' : FOp n I I) :
    accelBoost (A + A') (B + B') = accelBoost A B + accelBoost A' B' :=
  bentry_ext fun i j => by
    rw [bentry_add, bentry_accelBoost, bentry_accelBoost, bentry_accelBoost]
    cases i <;> cases j <;> simp

lemma accelBoost_smul (z : ℂ) : accelBoost (z • A) (z • B) = z • accelBoost A B :=
  bentry_ext fun i j => by
    rw [bentry_smul, bentry_accelBoost, bentry_accelBoost]
    cases i <;> cases j <;> simp

end

/-! ## Symbols -/

namespace WC

variable (w w' : WC n I)

def D (z : PS n) : ℝ := w.d z.1 ⬝ᵥ z.2

def Hsq (z : PS n) : ℝ := w.D z ^ 2 + z.2 ⬝ᵥ (w.c z.1 *ᵥ z.2)

def H (z : PS n) : ℝ := Real.sqrt (w.Hsq z)

/-- Wave Hamiltonian of a given sign. `false` matches the Bichar convention. -/
def p (σ : Bool) (z : PS n) : ℝ :=
  -(w.D z) - pol σ * w.H z

variable [DecidableEq I]

def correctedSpace (x : V n) (i : Fin n) : Matrix I I ℂ :=
  w.L x i - (w'.d x i + ∑ j, pd j (fun y => w.c y j i) x) • (1 : Matrix I I ℂ)

def correctedTime (x : V n) : Matrix I I ℂ :=
  w.L0 x - (∑ j, pd j (fun y => w.d y j) x) • (1 : Matrix I I ℂ)

/-- Generator for transport of half-densities at sign base level (wave 1/2).
Here w' represents the time derivative. -/
def rayRate (σ : Bool) : MSym n I I := fun z =>
  (2 * (pol σ * w.H z))⁻¹ •
    ((∑ i, z.2 i • w.correctedSpace w' z.1 i) - w.p σ z • w.correctedTime z.1)

variable [Fintype I]

/-- Shift to wave level j. -/
def rate (j : ℝ) (σ : Bool) : MSym n I I :=
  sobShift (j - 1/2) (w.p σ) (w.rayRate w' σ)

variable (m0 m1 : MSym n I I)

omit [DecidableEq I] [Fintype I] in
/-- Correction when adding acceleration A u + B v, with symbols **i m0**, **m1**. -/
def addRate (σ : Bool) : MSym n I I := fun z =>
  (2 * (pol σ * w.H z))⁻¹ • (m0 z - w.p σ z • m1 z)

def boostedRate (j : ℝ) (σ : Bool) : MSym n I I :=
  w.rate w' j σ + w.addRate m0 m1 σ

omit [DecidableEq I] [Fintype I] in
lemma addRate_zero : w.addRate 0 0 = 0 := by
  funext σ z
  simp [addRate]

lemma boostedRate_zero : w.boostedRate w' 0 0 = w.rate w' := by
  funext j σ
  simp [boostedRate, addRate_zero]

end WC

/-! ## Joint regularity (three spatial dimensions) -/

namespace WC

variable [Fintype I]

/-- On an open interval T: joint regularity, spatial periodicity, hyperbolicity. -/
structure Region (T : Set ℝ) (k : ℕ) (w : ℝ → WC 3 I) : Prop where
  isOpen : IsOpen T
  conn : IsPreconnected T
  cd {t : ℝ} (ht : t ∈ T) (x : V 3) : ContDiffAt ℝ k (Ground.uncurry w) (tx t x)
  per {t : ℝ} (ht : t ∈ T) : TPer (w t)
  hyp {t : ℝ} (ht : t ∈ T) : ∃ M, (w t).Hyp M

/-- Bounds, typically used on a closed subinterval of a region. -/
structure Limited (b : Budget) (T : Hy (Set ℝ)) (k : ℕ) (w : Hy (ℝ → WC 3 I)) : Prop where
  jet {t : Hy ℝ} (ht : Ev (t ∈ T)) (x : Hy (V 3)) :
    JetAt b k 1 (Ground.uncurry w) (tx t x)
  hyp {t : Hy ℝ} (ht : Ev (t ∈ T)) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev ((w t).Hyp M)

section

variable {T T' : Set ℝ} {k k' : ℕ} {w : ℝ → WC 3 I}

lemma Region.of_le (h : Region T k w) (hk : k' ≤ k) : Region T k' w :=
  { h with cd := fun ht x => (h.cd ht x).of_le (by exact_mod_cast hk) }

lemma Region.restrict (h : Region T k w) (hs : T' ⊆ T) (ho : IsOpen T')
    (hc : IsPreconnected T') : Region T' k w :=
  ⟨ho, hc, fun ht => h.cd (hs ht), fun ht => h.per (hs ht), fun ht => h.hyp (hs ht)⟩

end

variable {b : Budget} {T T' : Hy (Set ℝ)} {k k' : ℕ} {w : Hy (ℝ → WC 3 I)}

lemma Limited.of_le (h : Limited b T k w) (hk : k' ≤ k) : Limited b T k' w :=
  { h with jet := fun ht x => (h.jet ht x).of_le (.of_forall hk) }

lemma Limited.restrict (h : Limited b T k w) (hs : Ev (T' ⊆ T)) : Limited b T' k w :=
  ⟨fun ht => h.jet ((hs.and ht).mono fun q => q.1 q.2),
   fun ht => h.hyp ((hs.and ht).mono fun q => q.1 q.2)⟩

end WC

/-! ## Frames -/

/-- A wave↔sign encoder with inverse decoder. Ddot represents its
time derivative. -/
@[ext]
structure SignFrame (n : ℕ) (I : Type) where
  D : FOp n (Bool × I) (Bool × I)
  E : FOp n (Bool × I) (Bool × I)
  Ddot : FOp n (Bool × I) (Bool × I)
  DE : D ∘ₗ E = LinearMap.id
  ED : E ∘ₗ D = LinearMap.id

namespace SignFrame

variable (F : SignFrame n I)
variable (G : FOp n (Bool × I) (Bool × I))

@[simp] lemma D_E (x) : F.D (F.E x) = x :=
  LinearMap.congr_fun F.DE x

@[simp] lemma E_D (x) : F.E (F.D x) = x :=
  LinearMap.congr_fun F.ED x

/-- The signed generator. -/
def signed : FOp n (Bool × I) (Bool × I) :=
  (F.Ddot + F.D ∘ₗ G) ∘ₗ F.E

lemma signed_D (x) : F.signed G (F.D x) = F.Ddot x + F.D (G x) := by
  rw [signed, LinearMap.comp_apply, E_D]
  rfl

lemma signed_add (H : FOp n (Bool × I) (Bool × I)) :
    F.signed (G + H) = F.signed G + F.D ∘ₗ H ∘ₗ F.E := by
  rw [signed, signed, LinearMap.comp_add, ← add_assoc]
  rfl

lemma signed_sub (H : FOp n (Bool × I) (Bool × I)) :
    F.signed G - F.signed H = F.D ∘ₗ (G - H) ∘ₗ F.E := by
  exact sub_eq_iff_eq_add'.mpr (by rw [← signed_add, add_sub_cancel])

/-- Would-be derivative of decoder. -/
def Edot : FOp n (Bool × I) (Bool × I) :=
  -(F.E ∘ₗ F.Ddot ∘ₗ F.E)

lemma decoded (x) :
    F.Edot x + F.E (F.signed G x) = G (F.E x) := by
  simp [Edot, signed]

lemma wcomp (r s : ℝ) :
    weightOp (vsob (n := n) (I := I) r) ∘ₗ weightOp (vsob s) =
    weightOp (vsob (r+s)) := by
  rw [weightOp, weightOp, diagOp_comp, weightOp]
  apply congrArg
  funext i
  change ((brk (freq i.1) ^ r : ℝ) : ℂ) * ((brk (freq i.1) ^ s : ℝ) : ℂ) =
    ((brk (freq i.1) ^ (r + s) : ℝ) : ℂ)
  rw [Real.rpow_add (brk_pos _), Complex.ofReal_mul]

lemma wzero :
    weightOp (vsob (n := n) (I := I) 0) = LinearMap.id :=
  LinearMap.ext fun x => funext fun i => by
    change ((brk (freq i.1) ^ (0 : ℝ) : ℝ) : ℂ) * x i = x i
    simp

/-- Change sign variables by Λ^r. -/
def shift (r : ℝ) : SignFrame n I where
  D := weightOp (vsob r) ∘ₗ F.D
  E := F.E ∘ₗ weightOp (vsob (-r))
  Ddot := weightOp (vsob r) ∘ₗ F.Ddot
  DE := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ F.D, F.DE, LinearMap.id_comp,
      wcomp, add_neg_cancel, wzero]
  ED := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc F.D, wcomp,
      neg_add_cancel, wzero, LinearMap.id_comp, F.ED]

lemma shift_zero : F.shift 0 = F := by
  apply SignFrame.ext <;> simp only [shift, neg_zero, wzero] <;> rfl

lemma shift_shift (r s : ℝ) : (F.shift s).shift r = F.shift (r+s) := by
  apply SignFrame.ext <;> simp only [shift]
  · rw [← LinearMap.comp_assoc, wcomp]
  · rw [LinearMap.comp_assoc, wcomp, neg_add_rev]
  · rw [← LinearMap.comp_assoc, wcomp]

lemma signed_shift (r : ℝ) :
    (F.shift r).signed G = weightOp (vsob r) ∘ₗ F.signed G ∘ₗ weightOp (vsob (-r)) := by
  simp only [signed, shift]
  rw [LinearMap.comp_assoc, ← LinearMap.comp_add]
  rfl

end SignFrame

/-! ## Frame choice by time jets -/

/-- A jet in time of a field. Suitable when ordinary derivatives apply. -/
def timeJet {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → X → E) (t : ℝ) : ℕ → X → E :=
  fun j x => (deriv^[j]) (fun s => u s x) t

section
variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → X → E) (t : ℝ)

lemma timeJet_zero : timeJet u t 0 = u t := rfl

lemma timeJet_one (x : X) : timeJet u t 1 x = deriv (fun s => u s x) t := rfl

lemma timeJet_succ (j : ℕ) (x : X) :
    timeJet u t (j+1) x = deriv (fun s => timeJet u s j x) t := by
  unfold timeJet
  rw [Function.iterate_succ_apply']

end

class SignChoice where
  /-- Low-level frame chooser; inputs will be truncated before using. -/
  chooseBase {n : ℕ} {I : Type} [Fintype I] (k : ℕ) (w : ℕ → WC n I)
    (m0 m1 : ℕ → MSym n I I) : SignFrame n I

variable [Fintype I] [SignChoice]

/-- Sign frame at depth k, wave level s, from instantaneous jets in time.
Extras m0, m1 as in WC.addRate. -/
def jetBoostFrame (k : ℕ) (s : ℝ) (w : ℕ → WC n I) (m0 m1 : ℕ → MSym n I I) :
    SignFrame n I :=
  let cut := fun j => min j (k+1)
  (SignChoice.chooseBase k (w ∘ cut) (m0 ∘ cut) (m1 ∘ cut)).shift (s - 1/2)

/-- Sign frame, no extras. -/
def jetWaveFrame (k : ℕ) (s : ℝ) (w : ℕ → WC n I) : SignFrame n I :=
  jetBoostFrame k s w 0 0

/-- The sign frame for a wave equation with extra accelerations. -/
def boostFrame (k : ℕ) (s : ℝ) (w : ℝ → WC n I) (m0 m1 : ℝ → MSym n I I) (t : ℝ) :
    SignFrame n I :=
  jetBoostFrame k s (timeJet w t) (timeJet m0 t) (timeJet m1 t)

/-- The sign frame for a wave equation. -/
def waveFrame (k : ℕ) (s : ℝ) (w : ℝ → WC n I) (t : ℝ) : SignFrame n I :=
  jetWaveFrame k s (timeJet w t)

lemma jetBoostFrame_congr {k : ℕ} {w w' : ℕ → WC n I} {m0 m1 m0' m1' : ℕ → MSym n I I}
    (hw : ∀ j ≤ k + 1, w j = w' j)
    (hm : ∀ j ≤ k + 1, m0 j = m0' j)
    (hn : ∀ j ≤ k + 1, m1 j = m1' j) (s : ℝ) :
    jetBoostFrame k s w m0 m1 = jetBoostFrame k s w' m0' m1' := by
  let cut := fun j => min j (k+1)
  have aux {X : Type} {u v : ℕ → X} (h : ∀ j ≤ k + 1, u j = v j) : u ∘ cut = v ∘ cut :=
    funext fun _ => h _ (min_le_right ..)
  simp only [jetBoostFrame]
  rw [aux hw, aux hm, aux hn]

lemma jetWaveFrame_congr {k : ℕ} {w w' : ℕ → WC n I}
    (hw : ∀ j ≤ k + 1, w j = w' j) (s : ℝ) :
    jetWaveFrame k s w = jetWaveFrame k s w' :=
  jetBoostFrame_congr hw (fun _ _ => rfl) (fun _ _ => rfl) _

lemma jetBoostFrame_shift (k : ℕ) (r s : ℝ) (w : ℕ → WC n I) (m0 m1) :
    (jetBoostFrame k s w m0 m1).shift r = jetBoostFrame k (r+s) w m0 m1 := by
  simp only [jetBoostFrame, SignFrame.shift_shift, add_sub_assoc]

lemma jetWaveFrame_shift (k : ℕ) (r s : ℝ) (w : ℕ → WC n I) :
    (jetWaveFrame k s w).shift r = jetWaveFrame k (r+s) w :=
  jetBoostFrame_shift ..

lemma boostFrame_shift (k : ℕ) (r s : ℝ) (w : ℝ → WC n I) (m0 m1 t) :
    (boostFrame k s w m0 m1 t).shift r = boostFrame k (r+s) w m0 m1 t :=
  jetBoostFrame_shift ..

lemma waveFrame_shift (k : ℕ) (r s : ℝ) (w : ℝ → WC n I) (t : ℝ) :
    (waveFrame k s w t).shift r = waveFrame k (r+s) w t :=
  jetBoostFrame_shift ..

attribute [irreducible] jetBoostFrame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
