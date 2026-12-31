module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light
public import Mathlib.RingTheory.FreeRing

/-!
# Calibration via stalks: interface

`Stalks` is germ data furnished by the corner and power-graph argument.
It implies the limiting scalar action via `Patching.ray_patch`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-- Abstract scripts evaluated by markers and spot projections. -/
abbrev ScriptWord (p : ℕ) [Fact p.Prime] := FreeRing (Spot p ⊕ ℕ × Nib Intpt)

variable {p : ℕ} [Fact p.Prime]

namespace ScriptWord

def bit (U : Spot p) : ScriptWord p := FreeRing.of (.inl U)

def pen (i : ℕ) (m : Nib Intpt) : ScriptWord p := FreeRing.of (.inr (i,m))

section
variable {R : Type*} [Ring R] (b : Spot p → R) (f : ℕ → Nib Intpt → R)

def eval : ScriptWord p →+* R := FreeRing.lift (Sum.elim b (Function.uncurry f))

@[simp] theorem eval_bit (U) : eval b f (bit U) = b U := by simp [eval,bit]
@[simp] theorem eval_pen (i m) : eval b f (pen i m) = f i m := by simp [eval,pen]

end

open scoped Classical in
def localEval {R : Type*} [Ring R] (w : Face p) (f : ℕ → Nib Intpt → R) :
    ScriptWord p →+* R :=
  eval (fun U => if w ∈ U then 1 else 0) f

@[simp] theorem localEval_bit {R : Type*} [Ring R] (w : Face p) (f : ℕ → Nib Intpt → R)
    (U) [Decidable (w ∈ U)] :
    localEval w f (bit U) = if w ∈ U then 1 else 0 := by
  unfold localEval
  rw [eval_bit]
  split <;> simp_all

@[simp] theorem localEval_pen {R : Type*} [Ring R] (w : Face p) (f : ℕ → Nib Intpt → R) (i m) :
    localEval w f (pen i m) = f i m := by simp [localEval]

/-- All words in the designated markers. -/
def uses (p : ℕ) [Fact p.Prime] (s : Set ℕ) : Subring (ScriptWord p) :=
  Subring.closure (Set.range bit ∪ {x | ∃ i ∈ s, ∃ m, pen i m = x})

theorem bit_mem (s : Set ℕ) (U) : bit U ∈ uses p s :=
  Subring.subset_closure (.inl ⟨_,rfl⟩)

theorem pen_mem {s : Set ℕ} {i} (h : i ∈ s) (m) : pen i m ∈ uses p s :=
  Subring.subset_closure (.inr ⟨_,h,_,rfl⟩)

theorem uses_le {s : Set ℕ} {B : Subring (ScriptWord p)} (h : ∀ U, bit U ∈ B)
    (k : ∀ i ∈ s, ∀ m, pen i m ∈ B) : uses p s ≤ B := by
  refine Subring.closure_le.mpr ?_
  rintro x (⟨_,rfl⟩ | ⟨_,i,_,rfl⟩)
  · apply h
  · apply k _ i

theorem uses_mono {s t : Set ℕ} (h : s ⊆ t) : uses p s ≤ uses p t :=
  uses_le (bit_mem _) (fun _ i => pen_mem (h i))

theorem exists_level (x : ScriptWord p) : ∃ n : ℕ, x ∈ uses p (Set.Iic n) := by
  induction x using FreeRing.induction_on with
  | neg_one => exact ⟨0, neg_mem (one_mem _)⟩
  | of b =>
    rcases b with U | ⟨i,m⟩
    · exact ⟨0,bit_mem _ U⟩
    · exact ⟨i,pen_mem Set.self_mem_Iic m⟩
  | add x y hx hy =>
    obtain ⟨n,hx⟩ := hx
    obtain ⟨m,hy⟩ := hy
    exact ⟨max n m,add_mem (uses_mono (Set.Iic_subset_Iic.mpr (le_max_left ..)) hx)
      (uses_mono (Set.Iic_subset_Iic.mpr (le_max_right ..)) hy)⟩
  | mul x y hx hy =>
    obtain ⟨n,hx⟩ := hx
    obtain ⟨m,hy⟩ := hy
    exact ⟨max n m,mul_mem (uses_mono (Set.Iic_subset_Iic.mpr (le_max_left ..)) hx)
      (uses_mono (Set.Iic_subset_Iic.mpr (le_max_right ..)) hy)⟩

end ScriptWord

def wind (j : ℤ) : TiltO p ≃+* TiltO p := frobeniusEquiv (TiltO p) p ^ j

def beat (j : ℤ) (x : Ray p) : ℝ := (p:ℝ) ^ j * x.h

/-- Parameters for a phase jump. -/
structure JumpData (p : ℕ) [Fact p.Prime] where
  i : ℕ
  j : ℤ
  l : ℝ
  w : ℝ
  l' : ℝ
  w' : ℝ
  r : ℝ
  c : TiltO p
  z : Intpt
  fits : FitsMark i l w
  fits' : FitsMark i l' w'

namespace JumpData
variable (J : JumpData p)

/-- Strict margins, but closed contact inequality. -/
structure Good (D : ℝ) (x : Ray p) : Prop where
  start : J.l' < J.l + beat J.j x
  finish : J.l + J.w + beat J.j x < J.l' + J.w'
  short : J.w' < beat J.j x - D
  read : J.r < beat J.j x - D
  close : ‖x.face.eval J.z - Tilt.sharp J.c.1‖ ≤ (p:ℝ)⁻¹

def value : TiltO p := wind J.j J.c

variable {R : Type*} [Ring R] (f : ℕ → Nib Intpt → R)

def clip : R := f J.i (.read 0 (J.l + J.w)) - f J.i (.read 0 J.l)

/-- Read after putting on target interval. -/
def left : R :=
  f J.i (.read J.z J.r) * (f J.i (.put J.l' J.w') * J.clip f)

/-- Read directly. -/
def right : R :=
  f J.i (.read J.z J.r) * J.clip f

variable {S : Type*} [Ring S] (g : R →+* S)

lemma map_left : g (J.left f) = J.left (fun i n => g (f i n)) := by simp [left,clip]
lemma map_right : g (J.right f) = J.right (fun i n => g (f i n)) := by simp [right,clip]

end JumpData

def ScriptWord.Detected (s : ScriptWord p) (D : ℝ) (w : Face p) (V : Spot p) : Prop :=
  ∃ (E : Point) (M : Type) (_ : AddCommGroup M) (_ : Module E.R M)
    (P : Pens Intpt E.R M) (deep : ℝ → Submodule E.R M),
    JV (E:=E) (V.lens D) P deep ∧ (∀ x : M, p • x = 0) ∧
    ScriptWord.localEval w P.run s ≠ 0

def ScriptWord.Visible (s : ScriptWord p) (D : ℝ) : Prop :=
  ∃ w : Face p, ∀ U : Spot p, w ∈ U → ∃ V ≤ U, w ∈ V ∧ s.Detected D w V

open Filter Topology

universe u

/-- Calibration in germs over each depth. No restriction maps needed:
just persistence of scalar equations when depth decreases. -/
structure Stalks (p : ℕ) [Fact p.Prime] where
  patch : {d : ℝ // 0 ≤ d} → Patching.{0,u} (Ray p) (ScriptWord p)
  σ : ∀ d x, TiltO p →+* (patch d).germ x
  separates (d) (n : ℕ) : (patch d).Separates (ScriptWord.uses p (Set.Ioi n))
  localize (d) (n : ℕ) (b) (K : Set (Ray p)) (h : ContinuousOn Ray.t K) (x) (hx : x ∈ K) :
    ∃ a ∈ ScriptWord.uses p (Set.Ioi n),
      ∀ᶠ y in 𝓝[K] x, (patch d).at_ y a = σ d y b
  bit (d) (x) (U : Spot p) [Decidable (x.face ∈ U)] :
    (patch d).at_ x (ScriptWord.bit U) = if x.face ∈ U then 1 else 0
  persist {d e} (hle : d ≤ e) (x) (a b) :
    (patch e).at_ x a = σ e x b → (patch d).at_ x a = σ d x b
  detects (d) (a) : (∀ x, (patch d).at_ x a = 0) → ¬a.Visible d.val
  jump (d : {d : ℝ // 0 ≤ d}) (x) (J : JumpData p) (good : J.Good d.val x) :
    (patch d).at_ x (J.left ScriptWord.pen) =
      σ d x J.value * (patch d).at_ x (J.right ScriptWord.pen)
