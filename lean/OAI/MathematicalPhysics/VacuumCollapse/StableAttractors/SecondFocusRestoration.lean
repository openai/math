module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import Mathlib.RingTheory.Nilpotent.Exp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI

-- internal

/-!
# Remodulation calculus in truncated rings

V K. Corner representation uses deleted and restored (demodulated)
pencils as for the outer expansion. To pass to Cartesian Helmholtz
correction in each column we remodulate. This file defines the physical
columns and derives their equation: exact comparison with the demodulated
wave residual, `RemodOK.relation`.

We calculate in the quotient `Q` of the sheet ring by equality of coefficient
germs through a chosen tick. Derivatives are total and well-defined there;
we prove product and chain rules as needed on `Good` (smooth elements).
The ring decomposes into angular modes. On each mode, rotation is given
by an exponential factor; in positive degree we use nilpotent exponentials.
We prove it respects multiplication, and the chain rule for derivatives.

Then specialize to geometric data (`Scene`). In the truncated ring,
form a scaled pencil by the same definitions used in the sheet ring.
We show the total jets computed from this pencil, upon rotation, are
exactly physical jets with the expected weights (`F_total`). Then scaled
wave residuals agree up to the characteristic prefactor (determinant of
slow metric). We read this identity at the leading unsolved tick.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-! ## Physical columns -/
@[expose] public section

open ER Corner Focus Focus.Rows

namespace Focus.Rows

/-- Exponential through degree `n`. -/
def expCut (w : Sheet) (n : ℕ) (k : ℤ) : Sheet :=
  ∑ j ∈ Finset.range (n+1), ((Complex.I * k)^j / j.factorial) • w^j

/-- The scalar exponential contribution from the base coefficient. -/
def rotor (ψ : Sheet) (k : ℤ) (x : Pt) : ℂ :=
  Complex.exp (Complex.I * k * coef 0 ψ x)

/-- Formal angular translation by ψ, for ψ slow (zero non-mean harmonics). -/
def rotate (ψ f : Sheet) : Sheet :=
  ⟨fun i x => rotor ψ i.k x *
    coef i (expCut (ψ - C (coef 0 ψ)) (i.n+1) i.k * f) x⟩

theorem coef_rotate (i : Tone) (ψ f : Sheet) (x : Pt) :
    coef i (rotate ψ f) x = rotor ψ i.k x *
      coef i (expCut (ψ - C (coef 0 ψ)) (i.n+1) i.k * f) x := rfl

theorem coef_rotate_mean {i : Tone} (hi : i.k = 0) (ψ f : Sheet) :
    coef i (rotate ψ f) = coef i f := /-impl-/ by
  funext x
  rw [coef_rotate, hi, rotor, expCut, Finset.sum_range_succ']
  simp

theorem base_expCut (ψ : Sheet) (n : ℕ) (k : ℤ) :
    coef 0 (expCut (ψ - C (coef 0 ψ)) n k) = 1 := /-impl-/ by
  rw [expCut, Finset.sum_range_succ']
  simp [pow_succ, coef_one]

open Filter Topology

def SmoothTo (z : Tick) (x : Pt) (f : Sheet) : Prop :=
  ∀ i : Tone, i.tick ≤ z → CAt ⊤ (coef i f) x

def SlowTo (z : Tick) (x : Pt) (f : Sheet) : Prop :=
  ∀ i : Tone, i.tick ≤ z → i.k ≠ 0 → coef i f =ᶠ[𝓝 x] 0

theorem leading_mul {x : Pt} (g : Sheet) {f : Sheet} (j : Tone)
    (hf : ∀ l : Tone, l.tick < j.tick → coef l f x = 0) :
    coef j (g * f) x = coef 0 g x * coef j f x := /-impl-/ by
  change coef j (atPt x (g * f)) = _
  rw [atPt_mul, mul_comm, coef_mul_of_vanish hf, mul_comm]
  rfl

end Focus.Rows

namespace Corner

/-- Lab derivative scaled by a⁴, including fast-time term. -/
def naturalD (h : Hub) (s : Fin 4) (f : Sheet) : Sheet :=
  (if s = 0 then period * sdiff 0 f + angDer f else 0)
   + ∑ i, Face.inner.B h i s * sdiff i.succ f

namespace Phys

def input (h : Hub) (m : Ten Sheet) (p : Ports Sheet) : Inp Sheet :=
  Inp.mk m (fun s l => naturalD h s (m l))
    (fun s t l => naturalD h s (naturalD h t (m l))) (fun l => p (.setting l))

def field (h : Hub) (m : Ten Sheet) (p : Ports Sheet) : Ten Sheet :=
  driven (input h m p) (fun l => p (.drive l))

end Phys

namespace Coil
variable (c : Coil) (h : Hub)

/-- Phase shift for remodulation. -/
def offset : Sheet :=
  Face.const rho * c.mix h .inner

/-- Inner metric with oscillation restored. -/
def physical : Ten Sheet :=
  fun l => rotate (c.offset h) (c.slow .inner l + Face.inner.p * c.amp .inner l)

def physicalPorts : Ports Sheet :=
  Ports.scale period fun l => inset (c.port l)

/-- Physical (undeleted) wave residual in the inner representation. -/
def physicalWave : Ten Sheet :=
  Phys.field h (c.physical h) c.physicalPorts

/-- Determinant of constant-order slow metric. -/
def slowDet (x : Pt) : ℂ :=
  Raw.det (fun l => coef 0 (c.slow .inner l) x)

/-- Smoothness, harmonic and nondegeneracy hypotheses for the conversion
(`rho` facts passed in to keep imports small). -/
structure RemodOK (z : Tick) (x : Pt) : Prop where
  smooth_rho : CAt ⊤ rho x
  time_rho : pd 0 rho = 0
  ne_rho : rho x ≠ 0
  smooth_mix : SmoothTo z x (c.mix h .inner)
  slow_mix : SlowTo z x (c.mix h .inner)
  smooth_g : ∀ l, SmoothTo z x (c.slow .inner l)
  slow_g : ∀ l, SlowTo z x (c.slow .inner l)
  smooth_amp : ∀ l, SmoothTo z x (c.amp .inner l)
  slow_port : ∀ l, SlowTo z x (inset (c.port l))
  smooth_B : ∀ i s, SmoothTo z x (Face.inner.B h i s)
  slow_B : ∀ i s, SlowTo z x (Face.inner.B h i s)
  det : c.slowDet x ≠ 0

end Corner.Coil

end

-- begin internal

/-! ## Truncated-ring calculation -/
section
namespace Rotation
open ER Corner Focus Focus.Rows Filter Topology

/-- Fix truncation order and point. -/
structure Test where
  z : Tick
  x : Pt

variable (T : Test)

def ideal : Ideal Sheet where
  carrier := {f | ∀ i : Tone, i.tick ≤ T.z → coef i f =ᶠ[𝓝 T.x] 0}
  zero_mem' := fun _ _ => .rfl
  add_mem' hf hg i hi := by simpa using (hf i hi).add (hg i hi)
  smul_mem' f g hg i hi := by
    change coef i (f * g) =ᶠ[_] 0
    rw [coef_mul]
    have h : ∀ᶠ y in 𝓝 T.x, ∀ p ∈ i.splits, coef p.2 g y = 0 :=
      (eventually_all_finset _).mpr fun p hp =>
        hg _ ((Tone.mem_splits.mp hp).le_right.trans hi)
    filter_upwards [h] with y hy
    rw [Finset.sum_apply, Finset.sum_eq_zero fun p hp => by simp [hy p hp]]
    rfl

def Q := Sheet ⧸ ideal T

instance : CommRing (Q T) := inferInstanceAs (CommRing (Sheet ⧸ ideal T))
instance : Algebra ℂ (Q T) := inferInstanceAs (Algebra ℂ (Sheet ⧸ ideal T))
instance : Algebra ℚ (Q T) := inferInstanceAs (Algebra ℚ (Sheet ⧸ ideal T))

def q : Sheet →ₐ[ℂ] Q T := Ideal.Quotient.mkₐ ..

variable {T}

theorem eq {f g : Sheet} : q T f = q T g ↔
    ∀ i : Tone, i.tick ≤ T.z → coef i f =ᶠ[𝓝 T.x] coef i g := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ i : Tone, i.tick ≤ T.z → coef i (f-g) =ᶠ[_] 0) ↔ _
  simp [EventuallyEq, sub_eq_zero]

theorem ind {P : Q T → Prop} (a : Q T) (h : ∀ f, P (q T f)) : P a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact h f

def lift {α : Type*} (F : Sheet → α)
    (h : ∀ ⦃f g⦄, q T f = q T g → F f = F g) : Q T → α :=
  Quotient.lift F fun _ _ e => h (Quotient.sound e)

/-! ### Differential calculus -/

/-- Slow-variable differentiation, through the tick. -/
def σ (s : Fin 4) : Q T → Q T :=
  lift (q T ∘ sdiff s) fun _ _ e => eq.mpr fun i hi =>
    pd_congr_ev s (eq.mp e i hi)

theorem σq (s : Fin 4) (f : Sheet) : σ s (q T f) = q T (sdiff s f) := rfl

def δ : Q T → Q T :=
  lift (q T ∘ angDer) fun _ _ e => eq.mpr fun i hi =>
    (eq.mp e i hi).mono fun _ h => congrArg ((Complex.I * i.k) * ·) h

theorem δq (f : Sheet) : δ (q T f) = q T (angDer f) := rfl

def Good : Q T → Prop :=
  lift (SmoothTo T.z T.x) fun _ _ e => propext
    ⟨fun hf i hi => (hf i hi).congr (eq.mp e i hi).symm,
     fun hg i hi => (hg i hi).congr (eq.mp e i hi)⟩

theorem good_q {f : Sheet} : Good (q T f) ↔ SmoothTo T.z T.x f := Iff.rfl

variable {a b : Q T}

namespace Good

theorem add (ha : Good a) (hb : Good b) : Good (a+b) := by
  induction a using ind; induction b using ind
  rw [← map_add]
  exact fun i hi => (ha i hi).add (hb i hi)

theorem mul (ha : Good a) (hb : Good b) : Good (a*b) := by
  induction a using ind; induction b using ind
  rw [← map_mul]
  intro i hi
  rw [coef_mul, Finset.sum_fn]
  refine ContDiffAt.sum ?_
  intro p hp
  have h := Tone.mem_splits.mp hp
  exact (ha _ (h.le_left.trans hi)).mul (hb _ (h.le_right.trans hi))

theorem sub (ha : Good a) (hb : Good b) : Good (a-b) := by
  induction a using ind; induction b using ind
  rw [← map_sub]
  exact fun i hi => (ha i hi).sub (hb i hi)

theorem single {i : Tone} {u : W} (hu : CAt ⊤ u T.x) :
    Good (q T (oneAt i u)) := by
  intro j _
  rw [coef_oneAt]; split
  exact hu
  exact CAt.const _

theorem zero : Good (0 : Q T) := by
  rw [← map_zero (q T)]
  exact fun _ _ => CAt.const 0

theorem C {u : W} (hu : CAt ⊤ u T.x) : Good (q T (C u)) := single hu

theorem scalar (c : ℂ) : Good (algebraMap ℂ (Q T) c) := by
  rw [← AlgHom.commutes (q T)]
  exact C (CAt.const c)

theorem one : Good (1 : Q T) := by simpa using scalar (T := T) 1

theorem pow (ha : Good a) (n : ℕ) : Good (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem sum {ι : Type*} {S : Finset ι} {f : ι → Q T}
    (h : ∀ i ∈ S, Good (f i)) : Good (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem pd (ha : Good a) (s : Fin 4) : Good (σ s a) := by
  induction a using ind
  exact fun i hi => (ha i hi).pd s le_top

theorem ang (ha : Good a) : Good (δ a) := by
  induction a using ind
  exact fun i hi => (CAt.const (Complex.I * i.k)).mul (ha i hi)

end Good

theorem ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Pt → E} {x : Pt} (hu : CAt ⊤ u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
  (hu.lower (show (1 : ℕ∞) ≤ _ from le_top)).ev (by simp) |>.mono fun _ h => h.diff1

variable (s : Fin 4)

theorem σ_add (ha : Good a) (hb : Good b) :
    σ s (a+b) = σ s a + σ s b := by
  induction a using ind; induction b using ind
  rw [← map_add, σq, σq, σq, ← map_add, eq]
  intro i hi
  filter_upwards [ev (ha i hi), ev (hb i hi)] with y hf hg
  exact pd_add s hf hg

theorem σ_sub (ha : Good a) (hb : Good b) :
    σ s (a-b) = σ s a - σ s b := by
  rw [eq_sub_iff_add_eq, ← σ_add s (ha.sub hb) hb, sub_add_cancel]

theorem σ_mul (ha : Good a) (hb : Good b) :
    σ s (a*b) = σ s a * b + a * σ s b := by
  induction a using ind; induction b using ind
  rename_i f g
  rw [← map_mul, σq, σq, σq, ← map_mul, ← map_mul, ← map_add, eq]
  intro i hi
  have H : ∀ᶠ y in 𝓝 T.x, ∀ p ∈ i.splits,
      DifferentiableAt ℝ (coef p.1 f) y ∧ DifferentiableAt ℝ (coef p.2 g) y := by
    refine (eventually_all_finset _).mpr fun p hp => ?_
    have m := Tone.mem_splits.mp hp
    exact (ev (ha _ (m.le_left.trans hi))).and (ev (hb _ (m.le_right.trans hi)))
  filter_upwards [H] with y hy
  rw [coef_sdiff, coef_mul, Finset.sum_fn, pd_sum, coef_add, coef_mul, coef_mul,
    Pi.add_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun p hp => pd_mul s (hy p hp).1 (hy p hp).2
  · exact fun p hp => (hy p hp).1.mul (hy p hp).2

theorem σ_C (u : W) : σ s (q T (C u)) = q T (C (pd s u)) := by
  rw [σq]
  congr 1
  ext i y
  rw [coef_sdiff, coef_C, coef_C]
  split
  · rfl
  · exact pd_const s 0

theorem σ_scalar (c : ℂ) : σ s (algebraMap ℂ (Q T) c) = 0 := by
  rw [← AlgHom.commutes (q T)]
  change σ s (q T (C (fun _ => c))) = 0
  rw [σ_C, show pd s (fun _ : Pt => c) = 0 from funext fun _ => pd_const .., map_zero, map_zero]

theorem σ_zero : σ s (0 : Q T) = 0 := by simpa using σ_scalar (T := T) s 0
theorem σ_one : σ s (1 : Q T) = 0 := by simpa using σ_scalar (T := T) s 1

theorem σ_pow (ha : Good a) (n : ℕ) : σ s (a^(n+1)) = (n+1) * a^n * σ s a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, σ_mul s (ha.pow _) ha, ih, pow_succ, Nat.cast_succ]
    ring

theorem δ_add (a b : Q T) : δ (a+b) = δ a + δ b := by
  induction a using ind; induction b using ind
  rw [← map_add, δq, δq, δq, ← map_add]
  congr 1
  ext i; simp [mul_add]

theorem δ_zero : δ (0 : Q T) = 0 := by simpa using δ_add (0 : Q T) 0

theorem δ_sub (a b : Q T) : δ (a-b) = δ a - δ b := by
  rw [eq_sub_iff_add_eq, ← δ_add, sub_add_cancel]

theorem δ_mul (a b : Q T) : δ (a*b) = δ a * b + a * δ b := by
  induction a using ind; induction b using ind
  rw [← map_mul, δq, δq, δq, ← map_mul, ← map_mul, ← map_add]
  congr 1
  ext i y
  simp only [coef_angDer, coef_mul, coef_add, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Finset.sum_apply, Pi.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← (Tone.mem_splits.mp hp).k, Int.cast_add]
  ring

theorem δ_sum {ι : Type*} (S : Finset ι) (f : ι → Q T) :
    δ (∑ i ∈ S, f i) = ∑ i ∈ S, δ (f i) :=
  map_sum (⟨⟨δ, δ_zero⟩, δ_add⟩ : Q T →+ Q T) f S

theorem δσ (ha : Good a) : δ (σ s a) = σ s (δ a) := by
  induction a using ind
  rw [σq, δq, δq, σq, eq]
  intro i hi
  filter_upwards [ev (ha i hi)] with y hf
  simpa using! (pd_mul s (differentiableAt_const (Complex.I * i.k)) hf).symm

/-! ### Mode decomposition -/

def ik (k : ℤ) : ℂ := Complex.I * k
local notation "ι" => algebraMap ℂ (Q T)
def Mode (k : ℤ) (a : Q T) : Prop := δ a = ι (ik k) * a
def Slow (a : Q T) := Mode 0 a

variable {k l : ℤ}

theorem Mode.mul (ha : Mode k a) (hb : Mode l b) : Mode (k+l) (a*b) := by
  unfold Mode
  rw [δ_mul, ha, hb, show ik (k+l) = ik k + ik l by simp [ik, mul_add], map_add]
  ring

theorem mode_q (f : Sheet) : Mode k (q T f) ↔
    ∀ i : Tone, i.tick ≤ T.z → i.k ≠ k → coef i f =ᶠ[𝓝 T.x] 0 := by
  rw [Mode, ← Algebra.smul_def, ← map_smul, δq, eq]
  simp only [coef_angDer, coef_smul, EventuallyEq, Pi.smul_apply, smul_eq_mul, ik, Pi.zero_apply]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  by_cases h : i.k = k
  · simp [h]
  · have hn : Complex.I * i.k ≠ Complex.I * k := by
      simpa [Complex.I_ne_zero] using h
    simp [h, mul_eq_mul_right_iff, hn]

theorem Mode.pd (ha : Mode k a) : Mode k (σ s a) := by
  induction a using ind
  rw [mode_q] at ha
  rw [σq, mode_q]
  intro i hi h
  rw [coef_sdiff]
  exact (pd_congr_ev s (ha i hi h)).trans (.of_forall fun _ => pd_const s 0)

theorem single_mode (i : Tone) (u : W) :
    Mode i.k (q T (oneAt i u)) := by
  rw [mode_q]
  intro j _ hj
  rw [coef_oneAt, ite_eq_right (mt (congrArg Tone.k) hj)]

namespace Slow

theorem of_sheet {f : Sheet} (h : SlowTo T.z T.x f) : Slow (q T f) :=
  (mode_q _).mpr h

theorem iff : Slow a ↔ δ a = 0 := by simp [Slow, Mode, ik]

theorem ang (ha : Slow a) : δ a = 0 := iff.mp ha

theorem zero : Slow (0 : Q T) := iff.mpr δ_zero

theorem add (ha : Slow a) (hb : Slow b) : Slow (a+b) := by
  rw [iff, δ_add, ha.ang, hb.ang, add_zero]

theorem sub (ha : Slow a) (hb : Slow b) : Slow (a-b) := by
  rw [iff, δ_sub, ha.ang, hb.ang, sub_zero]

theorem onMode (ha : Slow a) (hb : Mode k b) : Mode k (a*b) :=
  zero_add k ▸ Mode.mul ha hb

theorem mul (ha : Slow a) (hb : Slow b) : Slow (a*b) := ha.onMode hb

theorem pd (ha : Slow a) : Slow (σ s a) := Mode.pd s ha

theorem C (u : W) : Slow (q T (C u)) := single_mode 0 u

theorem scalar (c : ℂ) : Slow (ι c) := by
  rw [← AlgHom.commutes (q T)]
  exact C (fun _ => c)

theorem one : Slow (1 : Q T) := by simpa using scalar (T := T) 1

theorem pow (ha : Slow a) (n : ℕ) : Slow (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem sum {α : Type*} {S : Finset α} {f : α → Q T}
    (h : ∀ i ∈ S, Slow (f i)) : Slow (∑ i ∈ S, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Slow

theorem expand (f : Sheet) :
    q T f = ∑ i ∈ T.z.through, q T (oneAt i (coef i f)) := by
  rw [← map_sum, eq]
  intro i hi
  simp [hi]

theorem mode_ind {P : Q T → Prop} (a : Q T)
    (mode : ∀ k a, Mode k a → P a)
    (add : ∀ a b, P a → P b → P (a+b)) : P a := by
  induction a using ind
  rw [expand]
  exact Finset.sum_induction _ _ add (mode 0 _ Slow.zero) (fun i _ => mode _ _ (single_mode ..))

theorem good_mode_ind {P : Q T → Prop}
    (mode : ∀ k a, Good a → Mode k a → P a)
    (add : ∀ a b, Good a → Good b → P a → P b → P (a+b))
    (ha : Good a) : P a := by
  induction a using ind
  rw [expand]
  refine (Finset.sum_induction _ (fun a => Good a ∧ P a)
    (fun a b h g => ⟨h.1.add g.1, add a b h.1 g.1 h.2 g.2⟩)
    ⟨.zero, mode 0 _ .zero Slow.zero⟩ ?_).2
  intro i hi
  have hs := Good.single (i := i) (T := T) (ha i (Tick.mem_through.mp hi))
  exact ⟨hs, mode _ _ hs (single_mode ..)⟩

/-! ### Exponentials -/

open IsNilpotent (exp exp_eq_sum exp_zero exp_add_of_commute)

theorem exp_formula {n : ℕ} (hn : a ^ n = 0) :
    exp a = ∑ j ∈ Finset.range n, ι ((j.factorial : ℂ)⁻¹) * a ^ j := by
  rw [exp_eq_sum hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]
  have e : algebraMap ℚ (Q T) = (ι).comp (algebraMap ℚ ℂ) := Subsingleton.elim ..
  rw [e, RingHom.comp_apply]
  simp

theorem σ_sum {α : Type*} {S : Finset α} {f : α → Q T}
    (h : ∀ i ∈ S, Good (f i)) : σ s (∑ i ∈ S, f i) = ∑ i ∈ S, σ s (f i) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, σ_zero]
  | @insert i S hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem (s := S) hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, σ_add _ (h i (by simp)) (.sum hs), ih hs]

theorem σ_exp (ha : Good a) (hn : IsNilpotent a) :
    σ s (exp a) = exp a * σ s a := by
  obtain ⟨n, hn⟩ := hn
  have hn' : a^(n+1) = 0 := by rw [pow_succ, hn, zero_mul]
  conv_lhs => rw [exp_formula hn', σ_sum _ (fun j _ => (Good.scalar _).mul (ha.pow _)),
    Finset.sum_range_succ', pow_zero, mul_one, σ_scalar, add_zero]
  rw [exp_formula hn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((j+1).factorial : ℂ)⁻¹ * (j+1) = (j.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j), mul_one]
  rw [σ_mul _ (.scalar _) (ha.pow _), σ_scalar, zero_mul, zero_add, σ_pow _ ha,
    ← e, map_mul, map_add, map_natCast, map_one]
  simp only [mul_assoc]

theorem Slow.exp (ha : Slow a) (hn : IsNilpotent a) : Slow (exp a) := by
  obtain ⟨n, hn⟩ := hn
  rw [exp_formula hn]
  exact .sum fun j _ => (Slow.scalar _).mul (ha.pow _)

theorem Good.exp (ha : Good a) (hn : IsNilpotent a) : Good (exp a) := by
  obtain ⟨n, hn⟩ := hn
  rw [exp_formula hn]
  exact .sum fun j _ => (Good.scalar _).mul (ha.pow _)

theorem nil_coef (f : Sheet) (hf : coef 0 f = 0) (n : ℕ) (i : Tone)
    (hi : i.tick.degree < n) : coef i (f^n) = 0 := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [pow_succ, coef_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases h : p.2 = 0
    · rw [h, hf, mul_zero]
    · have := Tick.strictMono_degree ((Tone.mem_splits.mp hp).lt_left h)
      rw [ih _ (by omega), zero_mul]

variable (T) (ψ : Sheet)

def tail : Sheet := ψ - C (coef 0 ψ)

def arg (k : ℤ) : Q T :=
  ι (ik k) * q T (tail ψ)

theorem arg_pow {n : ℕ} (hn : T.z.n+1 < n) (k : ℤ) :
    arg T ψ k ^ n = 0 := by
  rw [arg, mul_pow, ← map_pow (q T)]
  refine mul_eq_zero_of_right _ ?_
  rw [← map_zero (q T), eq]
  intro i hi
  have hz : T.z.degree ≤ T.z.n+1 := by
    unfold Tick.degree; cases T.z.δ <;> simp
  rw [nil_coef _ (by simp [tail]) _ _ (((Tick.strictMono_degree.monotone hi).trans hz).trans_lt hn),
    coef_zero]

theorem arg_nil (k : ℤ) : IsNilpotent (arg T ψ k) :=
  ⟨_, arg_pow T ψ (Nat.lt_succ_self _) k⟩

/-- Exponential with the actual nilpotent-series prescription; `E_cut` compares
with an explicit finite formula as used for defining physical columns. -/
def E (k : ℤ) : Q T :=
  q T (C (rotor ψ k)) * exp (arg T ψ k)

def cut (n : ℕ) (k : ℤ) : Sheet :=
  C (rotor ψ k) * expCut (tail ψ) n k

theorem E_cut {n : ℕ} (hn : T.z.n+1 ≤ n) (k : ℤ) :
    E T ψ k = q T (cut ψ n k) := by
  rw [E, exp_formula (arg_pow _ _ (Nat.lt_succ_of_le hn) _), cut, map_mul, expCut, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [arg, mul_pow, ← mul_assoc, ← map_pow (ι), ← map_mul, map_smul, Algebra.smul_def,
    map_pow, ik, div_eq_inv_mul]

theorem E_zero : E T ψ 0 = 1 := by
  have : rotor ψ 0 = 1 := by ext; simp [rotor]
  simp [E, arg, ik, this, exp_zero]

theorem E_add (k l : ℤ) : E T ψ (k+l) = E T ψ k * E T ψ l := by
  have ei : ik (k+l) = ik k + ik l := by simp [ik, mul_add]
  have ep : rotor ψ (k+l) = rotor ψ k * rotor ψ l := by
    ext; simp [rotor, mul_add, add_mul, Complex.exp_add]
  have ea : arg T ψ (k+l) = arg T ψ k + arg T ψ l := by simp [arg, ei, add_mul]
  rw [E, E, E, ep, map_mul, map_mul, ea,
    exp_add_of_commute (Commute.all ..) (arg_nil ..) (arg_nil ..)]
  exact mul_mul_mul_comm ..

variable {T ψ}

theorem slow_E (hs : Slow (q T ψ)) (k : ℤ) : Slow (E T ψ k) := by
  have ht : Slow (q T (tail ψ)) := by
    rw [tail, map_sub]; exact hs.sub (.C _)
  have ha : Slow (arg T ψ k) := (Slow.scalar _).mul ht
  exact (Slow.C _).mul (ha.exp (arg_nil ..))

theorem q_C_congr {u v : W} (h : u =ᶠ[𝓝 T.x] v) :
    q T (C u) = q T (C v) := by
  refine eq.mpr fun i _ => ?_
  rw [coef_C, coef_C]
  split
  · exact h
  · exact .rfl

theorem σ_cexp {u : W} (hu : CAt ⊤ u T.x) :
    σ s (q T (C (Complex.exp ∘ u))) =
      q T (C (Complex.exp ∘ u)) * σ s (q T (C u)) := by
  rw [σ_C, σ_C, ← map_mul, ← map_mul]
  apply q_C_congr
  filter_upwards [ev hu] with y hy
  exact pd_of s hy.hasFDerivAt.cexp

theorem jet_E (hg : Good (q T ψ)) (k : ℤ) :
    Good (E T ψ k) ∧ ∀ s, σ s (E T ψ k) = E T ψ k * ι (ik k) * σ s (q T ψ) := by
  let u : W := fun y => ik k * coef 0 ψ y
  have h0 := hg 0 (by simp)
  have hu : CAt ⊤ u T.x := (CAt.const _).mul h0
  have hp : Good (q T (C (rotor ψ k))) := .C hu.cexp
  have ea : arg T ψ k = ι (ik k) * q T ψ - q T (C u) := by
    have eu : u = (fun _ => ik k) * (coef 0 ψ) := rfl
    rw [arg, tail, map_sub, mul_sub, eu, map_mul, map_mul, ← AlgHom.commutes (q T)]
    rfl
  have ha : Good (arg T ψ k) := by rw [ea]; exact ((Good.scalar _).mul hg).sub (.C hu)
  have hn := arg_nil T ψ k
  refine ⟨hp.mul (ha.exp hn), fun s => ?_⟩
  have dp : σ s (q T (C (rotor ψ k))) =
      q T (C (rotor ψ k)) * σ s (q T (C u)) := σ_cexp s hu
  rw [E, σ_mul _ hp (ha.exp hn), dp, σ_exp _ ha hn, ea,
    σ_sub _ ((Good.scalar _).mul hg) (.C hu), σ_mul _ (.scalar _) hg, σ_scalar]
  ring

/-! ### Rotation -/

variable (ψ)

theorem rotate_cut (i : Tone) (f : Sheet) :
    coef i (rotate ψ f) = coef i (cut ψ (i.n+1) i.k * f) := by
  rw [cut, mul_assoc, coef_C_mul]
  rfl

def rot : Q T → Q T :=
  lift (q T ∘ rotate ψ) fun f g h => eq.mpr fun i hi => by
    rw [rotate_cut, rotate_cut]
    refine (eq (T := T)).mp ?_ i hi
    rw [map_mul, map_mul, h]

theorem rot_q (f : Sheet) : rot ψ (q T f) = q T (rotate ψ f) := rfl

theorem rot_add (a b : Q T) : rot ψ (a+b) = rot ψ a + rot ψ b := by
  induction a using ind; induction b using ind
  rw [← map_add, rot_q, rot_q, rot_q, ← map_add]
  congr 1
  exact Rows.ext fun i => by rw [coef_add, rotate_cut, rotate_cut, rotate_cut, mul_add, coef_add]

theorem rotate_uniform (f : Sheet) (i : Tone) (hi : i.tick ≤ T.z) :
    coef i (rotate ψ f) =ᶠ[𝓝 T.x] coef i (cut ψ (T.z.n+1) i.k * f) := by
  rw [rotate_cut]
  refine (eq (T := ⟨i.tick, T.x⟩)).mp ?_ i le_rfl
  rw [map_mul, map_mul, ← E_cut (n := i.n+1) ⟨i.tick, T.x⟩ _ le_rfl,
    ← E_cut ⟨i.tick, T.x⟩ _ (Nat.succ_le_succ hi.1)]

variable {ψ}

theorem rot_mode (hs : Slow (q T ψ)) (ha : Mode k a) :
    rot ψ a = E T ψ k * a := by
  induction a using ind
  rename_i f
  have van (l : ℤ) : Mode k (q T (cut ψ (T.z.n+1) l * f)) := by
    rw [map_mul, ← E_cut _ _ le_rfl]
    exact (slow_E hs l).onMode ha
  rw [rot_q, E_cut _ _ le_rfl, ← map_mul, eq]
  intro i hi
  refine (rotate_uniform ψ f i hi).trans ?_
  by_cases h : i.k = k
  · rw [h]
  · exact ((mode_q _).mp (van _) i hi h).trans ((mode_q _).mp (van _) i hi h).symm

variable (hs : Slow (q T ψ))

include hs

theorem rot_slow (ha : Slow a) : rot ψ a = a := by
  rw [rot_mode hs ha, E_zero, one_mul]

theorem rot_mul (a b : Q T) : rot ψ (a*b) = rot ψ a * rot ψ b := by
  induction a using mode_ind with
  | mode k a ha =>
    induction b using mode_ind with
    | mode l b hb =>
      rw [rot_mode hs (ha.mul hb), rot_mode hs ha, rot_mode hs hb, E_add]
      exact mul_mul_mul_comm ..
    | add _ _ h g => rw [mul_add, rot_add, h, g, rot_add, mul_add]
  | add _ _ h g => rw [add_mul, rot_add, h, g, rot_add, add_mul]

def rotateHom : Q T →+* Q T where
  toFun := rot ψ
  map_zero' := rot_slow hs .zero
  map_one' := rot_slow hs .one
  map_add' := rot_add ψ
  map_mul' := rot_mul hs

theorem rot_ang (a : Q T) : δ (rot ψ a) = rot ψ (δ a) := by
  induction a using mode_ind with
  | mode k a ha =>
    rw [ha, rot_mul hs, rot_slow hs (.scalar _), rot_mode hs ha]
    exact (slow_E hs k).onMode ha
  | add _ _ h g => rw [rot_add, δ_add, δ_add, rot_add, h, g]

theorem rot_good (hg : Good (q T ψ)) (ha : Good a) : Good (rot ψ a) := by
  refine good_mode_ind (P := fun a => Good (rot ψ a)) ?_ ?_ ha
  · intro k a ga ma
    rw [rot_mode hs ma]
    exact (jet_E hg k).1.mul ga
  · intro a b _ _ h g
    rw [rot_add]; exact h.add g

theorem rot_pd (hg : Good (q T ψ)) (ha : Good a) :
    σ s (rot ψ a) = rot ψ (σ s a) + σ s (q T ψ) * rot ψ (δ a) := by
  refine good_mode_ind (P := fun a =>
    σ s (rot ψ a) = rot ψ (σ s a) + σ s (q T ψ) * rot ψ (δ a)) ?_ ?_ ha
  · intro k a ga ma
    rw [ma, rot_mul hs, rot_slow hs (.scalar _), rot_mode hs ma, rot_mode hs (ma.pd s),
      σ_mul _ (jet_E hg k).1 ga, (jet_E hg k).2]
    ring
  · intro a b ga gb h g
    rw [rot_add, σ_add _ (rot_good hs hg ga) (rot_good hs hg gb), h, g,
      σ_add _ ga gb, δ_add, rot_add, rot_add, mul_add]
    exact add_add_add_comm ..

end Rotation
end

section
namespace Rotation
open ER Corner Focus Focus.Rows Filter Topology

structure Scene where
  test : Test
  c : Coil
  h : Hub
  ok : c.RemodOK h test.z test.x

namespace Scene
variable (S : Scene)
local notation "A" => Q S.test
local notation "π" => q S.test

/-! ### Geometry in the truncated ring -/

def R : A := π (Face.const rho)
def p : A := π Face.inner.p
def eps : A := π period
def τ (s : Fin 4) : A := if s = 0 then 1 else 0
def B (s i : Fin 4) : A :=
  Fin.cases (S.τ s * S.eps) (fun j => π (Face.inner.B S.h j s)) i

/-- Lab vector field without fast time. -/
def L (s : Fin 4) (a : A) := ∑ i, S.B s i * σ i a

def N (s : Fin 4) (a : A) := S.L s a + S.τ s * δ a

def D (s : Fin 4) (a : A) := S.R * S.L s a

def ds (s : Fin 4) := S.L s S.R

theorem good_R : Good S.R :=
  .C (S.ok.smooth_rho.clm Complex.ofRealCLM)

theorem good_p : Good S.p :=
  .C (CAt.clm (S.ok.smooth_rho.inv S.ok.ne_rho) Complex.ofRealCLM)

theorem slow_R : Slow S.R := .C _
theorem slow_p : Slow S.p := .C _
theorem slow_period : Slow S.eps := single_mode ⟨2, 2, false⟩ 1

theorem inv : S.R * S.p = 1 := by
  rw [R, p, Face.p, Face.const, Face.const, ← map_mul, ← map_mul,
    ← map_one π, ← C.map_one]
  apply q_C_congr
  filter_upwards [S.ok.smooth_rho.continuousAt.eventually_ne S.ok.ne_rho] with y hy
  simpa using (congrArg Complex.ofReal (mul_inv_cancel₀ hy))

variable (s : Fin 4) {a b : Q S.test}

theorem good_τ : Good (S.τ s) := by unfold τ; split; exact .one; exact .zero
theorem slow_τ : Slow (S.τ s) := by unfold τ; split; exact .one; exact .zero

theorem good_B (i : Fin 4) : Good (S.B s i) :=
  Fin.cases ((S.good_τ s).mul (.single (CAt.const 1))) (fun j => S.ok.smooth_B j s) i

theorem slow_B (i : Fin 4) : Slow (S.B s i) :=
  Fin.cases ((S.slow_τ s).mul S.slow_period) (fun j => .of_sheet (S.ok.slow_B j s)) i

theorem good_L (ha : Good a) : Good (S.L s a) :=
  .sum fun i _ => (S.good_B s i).mul (ha.pd i)

theorem slow_L (ha : Slow a) : Slow (S.L s a) :=
  .sum fun i _ => (S.slow_B s i).mul (ha.pd i)

theorem good_N (ha : Good a) : Good (S.N s a) :=
  (S.good_L s ha).add ((S.good_τ s).mul ha.ang)

theorem good_D (ha : Good a) : Good (S.D s a) :=
  S.good_R.mul (S.good_L s ha)

theorem slow_D (ha : Slow a) : Slow (S.D s a) :=
  S.slow_R.mul (S.slow_L s ha)

theorem good_ds : Good (S.ds s) := S.good_L _ S.good_R
theorem slow_ds : Slow (S.ds s) := S.slow_L _ S.slow_R

theorem L_add (ha : Good a) (hb : Good b) : S.L s (a+b) = S.L s a + S.L s b := by
  simp only [L, σ_add _ ha hb, mul_add, Finset.sum_add_distrib]

theorem L_one : S.L s 1 = 0 := by simp [L, σ_one]

theorem L_mul (ha : Good a) (hb : Good b) : S.L s (a*b) = S.L s a * b + a * S.L s b := by
  rw [L, L, L, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [σ_mul _ ha hb, mul_add, mul_assoc, mul_left_comm (S.B s i) a]

theorem N_mul (ha : Good a) (hb : Good b) : S.N s (a*b) = S.N s a * b + a * S.N s b := by
  rw [N, N, N, S.L_mul _ ha hb, δ_mul]
  ring

theorem N_R : S.N s S.R = S.ds s := by rw [N, S.slow_R.ang, mul_zero, add_zero]; rfl

theorem D_add (ha : Good a) (hb : Good b) : S.D s (a+b) = S.D s a + S.D s b := by
  rw [D, D, D, S.L_add _ ha hb, mul_add]

theorem D_mul (ha : Good a) (hb : Good b) : S.D s (a*b) = S.D s a * b + a * S.D s b := by
  rw [D, D, D, S.L_mul _ ha hb, mul_add, mul_assoc, mul_left_comm S.R a]

theorem D_δ (ha : Good a) : S.D s (δ a) = δ (S.D s a) := by
  simp only [D, L, δ_mul, δ_sum, S.slow_R.ang, (S.slow_B s _).ang,
    δσ _ ha, zero_mul, zero_add]

theorem D_p : S.D s S.p = -(S.ds s * S.p) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, D, ds, ← S.L_mul _ S.good_R S.good_p, S.inv, L_one]

theorem map_N (f : Sheet) : π (naturalD S.h s f) = S.N s (π f) := by
  rw [N, L, Fin.sum_univ_succ, naturalD, map_add, map_sum]
  simp only [B, Fin.cases_zero, Fin.cases_succ, σq, δq, map_mul]
  by_cases hs : s = 0
  · rw [τ, ite_eq_left hs, ite_eq_left hs, map_add, map_mul, one_mul, one_mul, add_right_comm]
    rfl
  · simp [τ, hs]

theorem map_D (f : Sheet) : π (Face.inner.D S.h s f) = S.D s (π f) := by
  rw [D, L, Fin.sum_univ_succ, mul_add, Finset.mul_sum, Face.D, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [B, Fin.cases_zero, σq, τ]
    by_cases hs : s = 0
    · rw [ite_eq_left hs, ite_eq_left hs, Face.scale, map_mul, map_mul, one_mul,
        mul_comm (π period) (π (Face.const rho)), mul_assoc]
      rfl
    · simp [hs]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, B, Fin.cases_succ, mul_left_comm]
    rfl

theorem σ_R (i : Fin 4) : σ i S.R = π (Face.const (pd i rho)) := by
  rw [R, Face.const, σ_C]
  apply q_C_congr
  filter_upwards [ev S.ok.smooth_rho] with y hy
  exact pd_clm i Complex.ofRealCLM hy

theorem map_ds : π (Face.inner.ds S.h s) = S.ds s := by
  have hz : σ 0 S.R = 0 := by
    rw [σ_R, S.ok.time_rho, Face.const,
      show (fun y : Pt => (((0 : Pt → ℝ) y) : ℂ)) = 0 by ext; simp,
      map_zero, map_zero]
  rw [ds, L, Fin.sum_univ_succ, hz, mul_zero, zero_add, Face.ds, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, B, Fin.cases_succ, σ_R]
  rfl

/-! ### Covariance

`F` on the truncated ring is rotation by the geometrical phase offset.
The demodulated differentiation operator `J` (lab, scaled by a⁴ρ) is
therefore intertwined with the physical `ρ N`. We also calculate the
scaled second lab derivatives, to identify them later with the pencil's
second derivative slots (after restoration).
-/

def offset := S.c.offset S.h
def ψ := π S.offset
def χ := π (S.c.mix S.h .inner)
def phaseQ := axisQ S.D S.ds S.χ

theorem ψ_eq : S.ψ = S.R * S.χ := map_mul π _ _

theorem good_χ : Good S.χ := S.ok.smooth_mix

theorem good_ψ : Good S.ψ := S.ψ_eq.symm ▸ S.good_R.mul S.good_χ
theorem slow_ψ : Slow S.ψ := by
  rw [ψ_eq]
  exact S.slow_R.mul (.of_sheet S.ok.slow_mix)

theorem Q_eq : S.phaseQ s = S.τ s + S.L s S.ψ := by
  rw [ψ_eq, S.L_mul _ S.good_R S.good_χ, ← add_assoc]
  rfl

theorem good_Q : Good (S.phaseQ s) := by
  rw [Q_eq]; exact (S.good_τ s).add (S.good_L _ S.good_ψ)

theorem slow_Q : Slow (S.phaseQ s) := by
  rw [Q_eq]; exact (S.slow_τ s).add (S.slow_L _ S.slow_ψ)

def F : A →+* A := rotateHom S.slow_ψ

theorem good_F (ha : Good a) : Good (S.F a) := rot_good S.slow_ψ S.good_ψ ha

theorem F_fix (ha : Slow a) : S.F a = a := rot_slow S.slow_ψ ha

theorem L_F (ha : Good a) :
    S.L s (S.F a) = S.F (S.L s a) + S.L s S.ψ * S.F (δ a) := by
  have h (i : Fin 4) : σ i (S.F a) = S.F (σ i a) + σ i S.ψ * S.F (δ a) :=
    rot_pd i S.slow_ψ S.good_ψ ha
  simp only [L, h, mul_add, Finset.sum_add_distrib, map_sum, RingHom.map_mul,
    S.F_fix (S.slow_B _ _), Finset.sum_mul, mul_assoc]

def J (a : A) := S.D s a + S.R * S.phaseQ s * δ a

theorem F_J (ha : Good a) : S.F (S.J s a) = S.R * S.N s (S.F a) := by
  have h : δ (S.F a) = S.F (δ a) := rot_ang S.slow_ψ a
  rw [J, N, D, S.L_F _ ha, h, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
    S.F_fix S.slow_R, S.F_fix (S.slow_Q s), Q_eq]
  ring

theorem good_J (ha : Good a) : Good (S.J s a) :=
  (S.good_D _ ha).add ((S.good_R.mul (S.good_Q s)).mul ha.ang)

theorem F_J2 (t : Fin 4) (ha : Good a) :
    S.F (S.J s (S.J t a) - S.ds s * S.J t a) = S.R^2 * S.N s (S.N t (S.F a)) := by
  rw [RingHom.map_sub, S.F_J _ (S.good_J _ ha), RingHom.map_mul, S.F_fix (S.slow_ds s),
    S.F_J _ ha, S.N_mul _ S.good_R (S.good_N _ (S.good_F ha)), N_R]
  ring

theorem J_add (ha : Good a) (hb : Good b) : S.J s (a+b) = S.J s a + S.J s b := by
  rw [J, J, J, S.D_add _ ha hb, δ_add, mul_add, add_add_add_comm]

theorem J_slow (ha : Slow a) : S.J s a = S.D s a := by
  rw [J, ha.ang, mul_zero, add_zero]

theorem J_p_mul (ha : Good a) :
    S.J s (S.p * a) = S.p * (S.D s a - S.ds s * a) + S.phaseQ s * δ a := by
  rw [J, S.D_mul _ S.good_p ha, D_p, δ_mul, S.slow_p.ang, zero_mul, zero_add,
    mul_right_comm S.R _ (S.p * δ a), ← mul_assoc S.R, inv]
  ring

theorem J_last (t : Fin 4) (ha : Good a) :
    S.J s (S.phaseQ t * δ a) =
      S.D s (S.phaseQ t) * δ a + S.phaseQ t * δ (S.D s a - S.ds s * a) +
        S.ds s * (S.phaseQ t * δ a) + S.R * S.phaseQ s * S.phaseQ t * δ (δ a) := by
  rw [J, S.D_mul _ (S.good_Q t) ha.ang, δ_mul, (S.slow_Q t).ang, S.D_δ _ ha, δ_sub,
    δ_mul, (S.slow_ds s).ang]
  ring

/-! ### The pencil in the truncated ring -/

def G : Ten A := π ∘ S.c.slow .inner
def amp : Ten A := π ∘ S.c.amp .inner
def ports : Ports A := π ∘ S.c.physicalPorts

def P : Pencil A :=
  pencil S.D S.ds δ S.p (Ports.scale S.R S.ports) S.G S.phaseQ S.amp

def phys : Inp A := π ∘ Phys.input S.h (S.c.physical S.h) S.c.physicalPorts

theorem slow_ports (l : Port) : Slow (S.ports l) := by
  rw [ports, Function.comp_apply, Coil.physicalPorts, Ports.scale, map_mul, map_pow]
  exact (S.slow_period.pow _).mul (.of_sheet (S.ok.slow_port l))

variable (i : IdS)

theorem good_G : Good (S.G i) := S.ok.smooth_g i
theorem slow_G : Slow (S.G i) := .of_sheet (S.ok.slow_g i)
theorem good_amp : Good (S.amp i) := S.ok.smooth_amp i

def V := S.D s (S.amp i) - S.ds s * S.amp i

theorem good_g : Good (S.P.g i) :=
  (S.good_G i).add (S.good_p.mul (S.good_amp i))

theorem good_V : Good (S.V s i) :=
  (S.good_D s (S.good_amp i)).sub ((S.good_ds s).mul (S.good_amp i))

theorem J_g : S.J s (S.P.g i) = S.P.g1 s i := by
  change S.J s (S.G i + S.p * S.amp i) = _
  rw [S.J_add _ (S.good_G i) (S.good_p.mul (S.good_amp i)),
    S.J_slow _ (S.slow_G i), S.J_p_mul _ (S.good_amp i), ← add_assoc]
  rfl

theorem J_g1 (t : Fin 4) :
    S.J s (S.P.g1 t i) - S.ds s * S.P.g1 t i =
      S.P.g2 s t i + S.R * S.P.q s * S.P.q t * S.P.ddot i := by
  have e : S.P.g1 t i =
      S.D t (S.G i) + S.p * S.V t i + S.phaseQ t * δ (S.amp i) := rfl
  have h := S.good_D t (S.good_G i)
  have hv := S.good_p.mul (S.good_V t i)
  rw [e, S.J_add _ (h.add hv) ((S.good_Q t).mul (S.good_amp i).ang),
    S.J_add _ h hv, S.J_slow _ (S.slow_D _ (S.slow_G i)),
    S.J_p_mul _ (S.good_V t i), S.J_last _ _ (S.good_amp i), ← V]
  change _ = S.D s (S.D t (S.G i)) - S.ds s * S.D t (S.G i) +
    S.p * (S.D s (S.V t i) - 2 * S.ds s * S.V t i) +
    S.D s (S.phaseQ t) * δ (S.amp i) + S.phaseQ s * δ (S.V t i) +
    S.phaseQ t * δ (S.V s i) + S.R * S.phaseQ s * S.phaseQ t * δ (δ (S.amp i))
  ring

theorem physical :
    π (S.c.physical S.h i) = S.F (S.P.g i) := by
  rw [Coil.physical, ← rot_q, map_add, map_mul]
  rfl

theorem F_port (l : Port) :
    S.F (S.P (.port l)) = S.R ^ l.weight * S.ports l :=
  S.F_fix ((S.slow_R.pow _).mul (S.slow_ports l))

theorem F_total :
    S.F ∘ S.P.total S.R = S.phys.scale S.R := by
  funext l
  cases l <;> simp only [Function.comp_apply, Pencil.total, phys, Inp.mk, Inp.scale,
    Phys.input, IdI.weight, S.map_N, S.physical]
  · rw [pow_zero, one_mul]
  · rw [pow_one, ← J_g, S.F_J _ (S.good_g _)]
  · rw [← S.F_J2 _ _ (S.good_g _), J_g, J_g1]
    rfl
  · exact S.F_port (.setting _)

/-! ### Residual identity -/

theorem map_ink_port (l : Port) :
    π (Ports.scale Face.inner.scale (fun l => inset (S.c.port l)) l)
      = Ports.scale S.R S.ports l := by
  rw [Ports.scale, Face.scale, Ports.scale, ports, Function.comp_apply, Coil.physicalPorts,
    Ports.scale, map_mul, map_mul, map_pow, map_pow, map_mul, mul_pow, ← mul_assoc, R]
  exact congrArg (· * _) (mul_comm ..)

theorem map_ink :
    (S.c.ink S.h .inner (S.c.mix S.h .inner)).map π = S.P := by
  funext l
  let B := mapPoly (π : Sheet →+* A)
  have d (s) {f a} : B.rel 0 f a → B.rel 0 (fun x => Face.inner.D S.h s (f x)) (S.D s a) := by
    rintro rfl; exact S.map_D s _
  change B.rel 0 (fun _ => S.c.ink S.h .inner (S.c.mix S.h .inner) l) (S.P l)
  apply pencil.polyrel (hD := d)
  · exact S.map_ds
  · rintro f _ rfl; rfl
  · rfl
  · exact S.map_ink_port
  · exact fun _ => rfl
  · apply axisQ.polyrel (hD := d)
    · exact S.map_ds
    · rfl
  · exact fun _ => rfl

theorem map_inner : π (S.c.innerWave S.h i) = S.P.full S.R i := by
  change (π : Sheet →+* A) _ = _
  rw [Coil.innerWave, Pencil.map_full, map_ink]; rfl

def drive : Ten A := fun l => S.ports (.drive l)

theorem map_phys : π (S.c.physicalWave S.h i) = driven S.phys S.drive i := by
  change (π : Sheet →+* A) _ = _
  rw [Coil.physicalWave, Phys.field, map_driven]; rfl

theorem F_drive : S.F ∘ S.P.drive = S.R^2 • S.drive :=
  funext fun l => S.F_port (.drive l)

theorem F_det : S.F (Raw.det S.P.G) = Raw.det S.G :=
  Raw.det.polyrel (mapPoly S.F) (fun _ => S.P.G) S.G (fun l => S.F_fix (S.slow_G l))

theorem driven_scale :
    driven (S.phys.scale S.R) (S.R^2 • S.drive) = S.R^2 • driven S.phys S.drive := by
  rw [driven, driven, Inp.num_scale, Inp.den_scale, smul_sub, smul_comm S.phys.den]

theorem F_full :
    S.F (S.P.full S.R i) = Raw.det S.G * S.R^2 * driven S.phys S.drive i := by
  change S.F (Raw.det S.P.G * driven (S.P.total S.R) S.P.drive i) = _
  rw [RingHom.map_mul, map_driven, F_total, F_drive, F_det, driven_scale, mul_assoc]
  rfl

def factor : Sheet :=
  Raw.det (S.c.slow .inner) * Face.const rho ^ 2

theorem map_factor :
    π S.factor = Raw.det S.G * S.R^2 := by
  have e : π (Raw.det (S.c.slow .inner)) = Raw.det S.G :=
    Raw.det.polyrel (mapPoly (π : Sheet →+* A)) (fun _ => S.c.slow .inner) S.G (fun _ => rfl)
  rw [factor, map_mul, map_pow, e]
  rfl

theorem residual :
    π (rotate S.offset (S.c.innerWave S.h i)) =
      π (S.factor * S.c.physicalWave S.h i) := by
  change S.F (π (S.c.innerWave S.h i)) = _
  rw [map_inner, map_mul, map_factor, map_phys, F_full]

def coeffFactor : ℂ :=
  S.c.slowDet S.test.x * (rho S.test.x : ℂ)^2

theorem ne_coeffFactor : S.coeffFactor ≠ 0 :=
  mul_ne_zero S.ok.det (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr S.ok.ne_rho))

def atZero (x : Pt) : Sheet →+* ℂ := constantCoeff.comp (atPtHom x)

theorem base_factor :
    coef 0 S.factor S.test.x = S.coeffFactor := by
  have e : atZero S.test.x (Raw.det (S.c.slow .inner)) = S.c.slowDet S.test.x :=
    Raw.det.polyrel (mapPoly (atZero S.test.x)) (fun _ => S.c.slow .inner)
      (fun l => coef 0 (S.c.slow .inner l) S.test.x) (fun _ => rfl)
  change atZero S.test.x S.factor = _
  rw [factor, map_mul, map_pow, e]
  rfl

/-! ### Reading the leading coefficient -/

theorem result (j : Tone) (hj : j.tick ≤ S.test.z)
    (h : ∀ l : Tone, l.tick < S.test.z → coef l (S.c.innerWave S.h i) S.test.x = 0) :
    rotor S.offset j.k S.test.x * coef j (S.c.innerWave S.h i) S.test.x =
      S.coeffFactor * coef j (S.c.physicalWave S.h i) S.test.x := by
  induction j using (InvImage.wf Tone.tick wellFounded_lt).induction with
  | h j ih =>
    have inner (l : Tone) (hl : l.tick < j.tick) := h l (hl.trans_le hj)
    have phys (l : Tone) (hl : l.tick < j.tick) :
        coef l (S.c.physicalWave S.h i) S.test.x = 0 := by
      have e := ih l hl (hl.le.trans hj)
      rw [inner l hl, mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left S.ne_coeffFactor
    have e := (eq.mp (S.residual i) j hj).self_of_nhds
    rw [leading_mul _ _ phys, base_factor, coef_rotate, leading_mul _ _ inner,
      base_expCut, Pi.one_apply, one_mul] at e
    exact e

theorem smooth : SmoothTo S.test.z S.test.x (S.c.physical S.h i) := by
  rw [← good_q, S.physical]
  exact S.good_F (S.good_g i)

end Scene
end Rotation
end

-- end internal

/-! ## Results -/

public section

open ER Corner Focus Focus.Rows

namespace Corner.Coil.RemodOK

variable {c : Coil} {h : Hub} {z : Tick} {x : Pt}

theorem smooth_physical (hc : c.RemodOK h z x) (l : IdS) :
    SmoothTo z x (c.physical h l) := /-impl-/
  Rotation.Scene.smooth ⟨⟨z, x⟩, c, h, hc⟩ l

/-- On the first unsolved tick, exact conversion of each residual. -/
theorem relation (hc : c.RemodOK h z x) {l : IdS}
    (before : ∀ i : Tone, i.tick < z → coef i (c.innerWave h l) x = 0)
    {i : Tone} (hi : i.tick ≤ z) :
    rotor (c.offset h) i.k x * coef i (c.innerWave h l) x =
      c.slowDet x * (rho x : ℂ)^2 * coef i (c.physicalWave h l) x := /-impl-/
  Rotation.Scene.result ⟨⟨z, x⟩, c, h, hc⟩ l i hi before

end Corner.Coil.RemodOK

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
