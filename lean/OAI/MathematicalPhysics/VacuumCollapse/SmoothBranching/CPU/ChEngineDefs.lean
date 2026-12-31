module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The chain engine: algebra

A grid-based product of short oscillatory steps. The frequency integrals have kernel
phase `S(x,k) - y·k`. A linear mask slot per step allows cuts at each output and in
phase space. We totalise integration (as in the microlocal analysis) to make much
of this algebra unconditional.

Time arguments are **input then output**; space arguments are **output then input**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

noncomputable section

open MeasureTheory

/-! ### Totalising the vector integral -/

variable {α : Type} [MeasureSpace α]

section

variable {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

/-- Vector Hamel integral in finite dimension. -/
def intV : (α → E) →ₗ[ℂ] E :=
  (Module.evalEquiv ℂ E).symm.toLinearMap ∘ₗ {
    toFun f := {
      toFun l := Micro.hintegral volume (fun x => l (f x))
      map_add' l m := map_add _ (fun x => l (f x)) (fun x => m (f x))
      map_smul' c l := map_smul _ c (fun x => l (f x))
    }
    map_add' f g := LinearMap.ext fun l => by
      change Micro.hintegral volume (fun x => l (f x + g x)) = _
      simp only [map_add]
      exact map_add _ (fun x => l (f x)) (fun x => l (g x))
    map_smul' c f := LinearMap.ext fun l => by
      change Micro.hintegral volume (fun x => l (c • f x)) = _
      simp only [map_smul]
      exact map_smul _ c (fun x => l (f x))
  }

theorem dual_intV (l : E →ₗ[ℂ] ℂ) (f : α → E) :
    l (intV f) = Micro.hintegral volume (fun x => l (f x)) :=
  DFunLike.congr_fun ((Module.evalEquiv ℂ E).apply_symm_apply _) l

theorem map_intV (l : E →ₗ[ℂ] F) (f : α → E) :
    l (intV f) = intV (fun x => l (f x)) := by
  refine (Module.evalEquiv ℂ F).injective (LinearMap.ext fun m => ?_)
  change (m ∘ₗ l) (intV f) = m (intV _)
  rw [dual_intV, dual_intV]
  rfl

end

theorem intV_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [FiniteDimensional ℂ E] {f : α → E} (hf : Integrable f) :
    intV f = ∫ x, f x := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ _
  refine (Module.evalEquiv ℂ E).injective (LinearMap.ext fun l => ?_)
  let L := LinearMap.toContinuousLinearMap l
  exact (dual_intV l f).trans ((Micro.hintegral_eq volume (L.integrable_comp hf)).trans
    (L.integral_comp_comm hf))

section

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem intV_add (f g : α → E) :
    intV (fun x => f x + g x) = intV f + intV g := map_add _ f g

theorem intV_sub (f g : α → E) :
    intV (fun x => f x - g x) = intV f - intV g := map_sub _ f g

theorem intV_smul (c : ℂ) (f : α → E) :
    intV (fun x => c • f x) = c • intV f := map_smul _ c f

theorem intV_smul_real [Module ℝ E] [IsScalarTower ℝ ℂ E] (c : ℝ) (f : α → E) :
    intV (fun x => c • f x) = c • intV f :=
  map_smul (intV.restrictScalars ℝ) c f

theorem intV_sum {ι : Type} (s : Finset ι) (f : ι → α → E) :
    intV (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, intV (f i) := by
  rw [← map_sum]
  simp only [← Finset.sum_apply]

theorem intV_zero : intV (fun _ : α => (0 : E)) = 0 := map_zero _

theorem intV_congr {f g : α → E} (h : ∀ x, f x = g x) : intV f = intV g :=
  congrArg _ (funext h)

end

@[expose] section

namespace Ch
open scoped Extensions.Matrix

open EAlg
open Micro (cis)
open scoped Matrix Real Matrix.Norms.Elementwise
sb_fix_matrix

/-! ### Chain grids and symbols -/

abbrev Mtx := Matrix SymIx SymIx ℂ
abbrev SpK := V 3 → V 3 → Mtx
abbrev Band := ℝ → ℝ → V 3 → V 3 → ℝ
abbrev Masks := ℕ → Band

/-- Generator, matrix amplitude (Bool says impulse), and aperture. -/
structure Sym where
  S : Band
  a : Bool → ℝ → ℝ → V 3 → V 3 → Mtx
  χ : V 3 → ℝ

/-- Time discretisation, indexed by a (not necessarily initial) closed interval;
step `i` goes from index `i` to `i+1`. -/
structure Grid where
  time : ℕ → ℝ
  lo : ℕ
  hi : ℕ

namespace Grid

variable (G : Grid)

def steps : Finset ℕ := Finset.Ico G.lo G.hi

@[simp] theorem mem_steps {i : ℕ} : i ∈ G.steps ↔ G.lo ≤ i ∧ i < G.hi :=
  Finset.mem_Ico

def pulse (imp : Bool) (i : ℕ) : Bool := imp && i == G.lo
def start : ℝ := G.time G.lo
def stop : ℝ := G.time G.hi
def span : ℝ := G.stop - G.start

def sub (i j : ℕ) : Grid := ⟨G.time, i, j⟩

/-- Replace the endpoints by exact timestamps; the `s` update wins. -/
def ends (s t : ℝ) : Grid :=
  ⟨fun i => if i = G.lo then s else if i = G.hi then t else G.time i, G.lo, G.hi⟩

/-- Interior timestamps agree, up to shift of origin. -/
def Mirror (H : Grid) (d : ℝ) : Prop :=
  G.hi - G.lo = H.hi - H.lo ∧
    ∀ j, 0 < j → j < G.hi - G.lo → G.time (G.lo+j) + d = H.time (H.lo+j)

variable (imp : Bool) (i j : ℕ) (s t : ℝ)

@[simp] theorem pulse_lo : G.pulse imp G.lo = imp := by simp [pulse]

theorem pulse_other (hi : i ≠ G.lo) : G.pulse imp i = false := by simp [pulse, hi]

@[simp] theorem pulse_false : G.pulse false i = false := rfl

@[simp] theorem sub_lo : (G.sub i j).lo = i := rfl
@[simp] theorem sub_hi : (G.sub i j).hi = j := rfl
@[simp] theorem sub_time : (G.sub i j).time = G.time := rfl
@[simp] theorem sub_start : (G.sub i j).start = G.time i := rfl
@[simp] theorem sub_stop : (G.sub i j).stop = G.time j := rfl
@[simp] theorem sub_steps : (G.sub i j).steps = Finset.Ico i j := rfl

theorem sub_steps_mono (hi : G.lo ≤ i) (hj : j ≤ G.hi) :
    (G.sub i j).steps ⊆ G.steps :=
  Finset.Ico_subset_Ico hi hj

theorem sub_pulse (hi : G.lo ≤ i) {k : ℕ} (hk : k ∈ (G.sub i j).steps) :
    (G.sub i j).pulse (G.pulse imp i) k = G.pulse imp k := by
  simp only [mem_steps, sub_lo] at hk
  rcases eq_or_ne k i with rfl|h
  · simp [pulse]
  · rw [pulse_other _ _ _ h, pulse_other]
    omega

@[simp] theorem sub_sub (k l : ℕ) : (G.sub i j).sub k l = G.sub k l := rfl
@[simp] theorem sub_full : G.sub G.lo G.hi = G := rfl

@[simp] theorem ends_lo : (G.ends s t).lo = G.lo := rfl
@[simp] theorem ends_hi : (G.ends s t).hi = G.hi := rfl
@[simp] theorem ends_steps : (G.ends s t).steps = G.steps := rfl
@[simp] theorem ends_pulse : (G.ends s t).pulse = G.pulse := rfl

theorem ends_time :
    (G.ends s t).time i =
      if i = G.lo then s else if i = G.hi then t else G.time i := rfl

@[simp] theorem ends_start : (G.ends s t).start = s := ite_eq_left rfl

theorem ends_stop (h : G.lo < G.hi) : (G.ends s t).stop = t := by
  rw [stop, ends_hi, ends_time, ite_eq_right h.ne', ite_eq_left rfl]

@[simp] theorem ends_orig : G.ends G.start G.stop = G := by
  suffices (G.ends G.start G.stop).time = G.time from
    congrArg (fun f => Grid.mk f G.lo G.hi) this
  funext i
  rw [ends_time]
  split_ifs with e e
  · rw [e]; rfl
  · rw [e]; rfl
  · rfl

@[simp] theorem ends_ends (u v : ℝ) : (G.ends s t).ends u v = G.ends u v := by
  suffices ((G.ends s t).ends u v).time = (G.ends u v).time from
    congrArg (fun f => Grid.mk f G.lo G.hi) this
  funext i
  rw [ends_time, ends_time, ends_time, ends_lo, ends_hi]
  split_ifs <;> rfl

end Grid

/-! ### Kernel composition -/

namespace SpK

/-- Kernel composition. Associativity will require regularity! -/
def comp (L R : SpK) : SpK := fun x y => intV (fun z => L x z * R z y)

variable (A B C : SpK)

theorem comp_apply (x y : V 3) :
    (A.comp B) x y = intV (fun z => A x z * B z y) := rfl

theorem add_comp :
    comp (A+B) C = A.comp C + B.comp C := by
  funext x y
  simp only [comp, Pi.add_apply, add_mul, intV_add]

theorem comp_add :
    A.comp (B+C) = A.comp B + A.comp C := by
  funext x y
  simp only [comp, Pi.add_apply, mul_add, intV_add]

theorem smul_comp (c : ℝ) :
    comp (c • A) B = c • A.comp B := by
  funext x y
  simp only [comp, Pi.smul_apply, smul_mul_assoc, intV_smul_real]

theorem comp_smul (c : ℝ) :
    A.comp (c • B) = c • A.comp B := by
  funext x y
  simp only [comp, Pi.smul_apply, mul_smul_comm, intV_smul_real]

@[simp] theorem zero_comp : comp 0 A = 0 := by
  simpa only [zero_smul] using smul_comp A A 0

@[simp] theorem comp_zero : comp A 0 = 0 := by
  simpa only [zero_smul] using comp_smul A A 0

end SpK

/-! ### Site-linearity -/

namespace Masks

/-- Change one mask. -/
def put (M : Masks) (i : ℕ) (m : Band) : Masks :=
  fun j => if j = i then m else M j

/-- Prefix of the first, suffix of the second. -/
def splice (M N : Masks) (i : ℕ) : Masks :=
  fun j => if j < i then M j else N j

/-- Telescope summand: prefix of M, M-N, suffix of N. -/
def diff (M N : Masks) (i : ℕ) : Masks :=
  (M.splice N i).put i (M i - N i)

variable (M : Masks) (i : ℕ) (m : Band)

@[simp] theorem put_eq : M.put i m i = m := ite_eq_left rfl

theorem put_ne {j : ℕ} (hj : j ≠ i) : M.put i m j = M j := ite_eq_right hj

@[simp] theorem put_self : M.put i (M i) = M := by
  funext j
  rcases eq_or_ne j i with rfl|h
  · exact put_eq ..
  · exact put_ne _ _ _ h

end Masks

/-- Multilinear in the specified masks; independent of all others. -/
structure BySite {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Finset ℕ) (f : Masks → E) : Prop where
  congr {M N : Masks} : (∀ i ∈ s, M i = N i) → f M = f N
  add (M : Masks) {i : ℕ} : i ∈ s → ∀ a b, f (M.put i (a+b)) = f (M.put i a) + f (M.put i b)
  smul (M : Masks) {i : ℕ} : i ∈ s → ∀ (c : ℝ) a, f (M.put i (c • a)) = c • f (M.put i a)

namespace BySite

variable {s : Finset ℕ} {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {f : Masks → E} (h : BySite s f)
  (M : Masks) {i : ℕ} (hi : i ∈ s)

include h

theorem put_out (hn : i ∉ s) (a : Band) : f (M.put i a) = f M :=
  h.congr fun _ hj => M.put_ne _ _ (ne_of_mem_of_not_mem hj hn)

include hi

def linear : Band →ₗ[ℝ] E where
  toFun a := f (M.put i a)
  map_add' := h.add M hi
  map_smul' := h.smul M hi

theorem zero (h0 : M i = 0) : f M = 0 := calc
  _ = f (M.put i 0) := by rw [← h0, Masks.put_self]
  _ = 0 := map_zero (h.linear M hi)

theorem sub (a b : Band) :
    f (M.put i (a-b)) = f (M.put i a) - f (M.put i b) :=
  map_sub (h.linear M hi) a b

theorem sum {ι : Type} (w : Finset ι) (a : ι → Band) :
    f (M.put i (∑ j ∈ w, a j)) = ∑ j ∈ w, f (M.put i (a j)) :=
  map_sum (h.linear M hi) _ _

omit hi

theorem post (l : E →ₗ[ℝ] F) : BySite s (fun M => l (f M)) where
  congr H := congrArg l (h.congr H)
  add M _ hi a b := by rw [h.add M hi, map_add]
  smul M _ hi c a := by rw [h.smul M hi, map_smul]

omit h in
theorem telescope {G : Grid} (hf : BySite G.steps f) (M N : Masks) :
    f M - f N = ∑ i ∈ G.steps, f (M.diff N i) := by
  by_cases hd : G.lo ≤ G.hi
  · let v := fun i => f (M.splice N i)
    have ht : v G.hi = f M :=
      hf.congr fun i hi => ite_eq_left ((G.mem_steps.mp hi).2)
    have hb : v G.lo = f N :=
      hf.congr fun i hi => ite_eq_right (not_lt_of_ge (G.mem_steps.mp hi).1)
    calc
      _ = v G.hi - v G.lo := by rw [ht, hb]
      _ = ∑ i ∈ G.steps, (v (i+1) - v i) := by
        rw [Grid.steps, Finset.sum_Ico_eq_sub _ hd, Finset.sum_range_sub v,
          Finset.sum_range_sub v, sub_sub_sub_cancel_right]
      _ = _ := Finset.sum_congr rfl fun i hi => by
        have e : (M.splice N i).put i (M i) = M.splice N (i+1) := by
          funext j
          unfold Masks.put Masks.splice
          split_ifs with he <;> first | subst j; rfl | rfl | omega
        have d : (M.splice N i).put i (N i) = M.splice N i := by
          rw [show N i = M.splice N i i from (ite_eq_right (lt_irrefl i)).symm, Masks.put_self]
        rw [Masks.diff, hf.sub _ hi, e, d]
  · have e : G.steps = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e, Finset.sum_empty]
    exact sub_eq_zero.mpr (hf.congr fun _ hmem => (by simp [e] at hmem))

omit h in
theorem pi {ι : Type} {g : Masks → ι → F} (hg : ∀ x, BySite s (fun M => g M x)) :
    BySite s g where
  congr H := funext fun x => (hg x).congr H
  add M _ hi a b := funext fun x => (hg x).add M hi a b
  smul M _ hi c a := funext fun x => (hg x).smul M hi c a

omit h in
theorem single (l : Band →ₗ[ℝ] E) (i : ℕ) :
    BySite {i} (fun M => l (M i)) where
  congr H := congrArg l (H i (Finset.mem_singleton_self _))
  add M _ hi a b := by
    rcases Finset.mem_singleton.mp hi with rfl
    simp only [Masks.put_eq, map_add]
  smul M _ hi c a := by
    rcases Finset.mem_singleton.mp hi with rfl
    simp only [Masks.put_eq, map_smul]

end BySite

/-- Extract terms at any chosen subset of the sites. -/
theorem BySite.extract {E : Type} [SeminormedAddCommGroup E] [Module ℝ E]
    {s : Finset ℕ} {f : Masks → E} (hf : BySite s f) (M : Masks) (t : Finset ℕ) (ht : t ⊆ s)
    {ι : Type} (w : ℕ → Finset ι) (a : ℕ → ι → Band)
    (hne : ∀ i ∈ t, (w i).Nonempty) (he : ∀ i ∈ t, M i = ∑ j ∈ w i, a i j) :
    ∃ N : Masks,
      (∀ i ∈ t, ∃ j ∈ w i, N i = a i j) ∧
      (∀ i ∉ t, N i = M i) ∧
      ‖f M‖ ≤ (∏ i ∈ t, ((w i).card : ℝ)) * ‖f N‖ := by
  induction t using Finset.induction_on generalizing M with
  | empty => exact ⟨M, by simp⟩
  | @insert i t hi ih =>
    have ht' := Finset.insert_subset_iff.mp ht
    have hin := Finset.mem_insert_self i t
    obtain ⟨j, hj, hmax⟩ := (w i).exists_max_image
      (fun j => ‖f (M.put i (a i j))‖) (hne i hin)
    obtain ⟨N, hN, hOut, hb⟩ := ih (M.put i (a i j)) ht'.2
      (fun k hk => hne k (Finset.mem_insert_of_mem hk)) fun k hk => by
        rw [Masks.put_ne _ _ _ (ne_of_mem_of_not_mem hk hi)]
        exact he k (Finset.mem_insert_of_mem hk)
    refine ⟨N, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with e | h
      · subst k
        exact ⟨j, hj, by rw [hOut i hi, Masks.put_eq]⟩
      · exact hN k h
    · intro k hk
      obtain ⟨hki, hkt⟩ := not_or.mp (mt Finset.mem_insert.mpr hk)
      rw [hOut k hkt, Masks.put_ne _ _ _ hki]
    · calc
        _ = ‖∑ j ∈ w i, f (M.put i (a i j))‖ := by
          rw [← hf.sum M ht'.1, ← he i hin, Masks.put_self]
        _ ≤ (w i).card * ‖f (M.put i (a i j))‖ := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using norm_sum_le_of_le _ hmax
        _ ≤ _ := by
          rw [Finset.prod_insert hi, mul_assoc]
          exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-! ### Iterating kernels -/

namespace SpK

private theorem append_site {s : Finset ℕ} {f : Masks → SpK}
    (hf : BySite s f) (i : ℕ) (hi : i ∉ s) (l : Band →ₗ[ℝ] SpK) :
    BySite (insert i s) (fun M => comp (l (M i)) (f M)) where
  congr H := by
    rw [H i (Finset.mem_insert_self ..),
      hf.congr (fun j hj => H j (Finset.mem_insert_of_mem hj))]
  add M j hj a b := by
    rcases Finset.mem_insert.mp hj with e | h
    · subst j
      simp only [Masks.put_eq, hf.put_out M hi, map_add, add_comp]
    · simp only [Masks.put_ne M j _ (ne_of_mem_of_not_mem h hi).symm, hf.add M h, comp_add]
  smul M j hj c a := by
    rcases Finset.mem_insert.mp hj with e | h
    · subst j
      simp only [Masks.put_eq, hf.put_out M hi, map_smul, smul_comp]
    · simp only [Masks.put_ne M j _ (ne_of_mem_of_not_mem h hi).symm, hf.smul M h, comp_smul]

/-- Stack from the bottom up (first step on the right). -/
def stack (K : ℕ → SpK) (lo : ℕ) : ℕ → SpK
  | 0 => 0
  | j+1 => if lo < j then comp (K j) (stack K lo j) else if lo = j then K j else 0

variable (K : ℕ → SpK)

theorem stack_zero {lo hi : ℕ} (h : hi ≤ lo) : stack K lo hi = 0 := by
  cases hi with
  | zero => rw [stack]
  | succ j => rw [stack, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem stack_one (i : ℕ) : stack K i (i+1) = K i := by
  rw [stack, ite_eq_right (lt_irrefl i), ite_eq_left rfl]

theorem stack_succ {i j : ℕ} (h : i < j) :
    stack K i (j+1) = comp (K j) (stack K i j) := by
  rw [stack, ite_eq_left h]

theorem stack_shift (K' : ℕ → SpK) (a b c d : ℕ) (hlen : b-a = d-c)
    (h : ∀ i, i < b-a → K (a+i) = K' (c+i)) :
    stack K a b = stack K' c d := by
  induction b generalizing d with
  | zero => rw [stack_zero K (Nat.zero_le _), stack_zero K' (by omega)]
  | succ b ih =>
    rcases lt_trichotomy a b with hlt|e|hgt
    · cases d with
      | zero => omega
      | succ d =>
        have e := h (b-a) (by omega)
        rw [show a + (b-a) = b by omega, show c + (b-a) = d by omega] at e
        rw [stack_succ K hlt, stack_succ K' (by omega), e,
          ih d (by omega) (fun i hi => h i (by omega))]
    · subst b
      rw [stack_one, show d = c+1 by omega, stack_one]
      exact h 0 (by omega)
    · rw [stack_zero K hgt, stack_zero K' (by omega)]

theorem stack_congr (K' : ℕ → SpK) (a b : ℕ)
    (h : ∀ i ∈ Finset.Ico a b, K i = K' i) :
    stack K a b = stack K' a b :=
  stack_shift K K' a b a b rfl fun i hi => h _ (Finset.mem_Ico.mpr (by omega))

theorem stack_site (l : ℕ → Band →ₗ[ℝ] SpK) (a b : ℕ) :
    BySite (Finset.Ico a b) (fun M => stack (fun i => l i (M i)) a b) := by
  have hz (s : Finset ℕ) : BySite s (fun _ => (0 : SpK)) :=
    ⟨fun _ => rfl, fun _ _ _ _ _ => (add_zero _).symm,
      fun _ _ _ _ _ => (smul_zero _).symm⟩
  induction b with
  | zero =>
    simp only [stack_zero _ (Nat.zero_le _)]
    exact hz _
  | succ b ih =>
    rcases lt_trichotomy a b with hlt|e|hgt
    · have e : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
        ext
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      simp only [stack_succ _ hlt, e]
      exact append_site ih b (by simp) (l b)
    · subst b
      have e : Finset.Ico a (a+1) = {a} := by
        ext; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp only [stack_one, e]
      exact BySite.single (l a) a
    · simp only [stack_zero _ (show b+1 ≤ a from hgt)]
      exact hz _

end SpK

/-! ### A single oscillatory step -/

namespace Sym

variable (F : Sym)

/-- Integrand without aperture and Fourier normalisation. -/
def wave (m : Band) (imp : Bool) (s t : ℝ) (x y : V 3) : V 3 → Mtx := fun k =>
  cis (F.S s t x k - y ⬝ᵥ k) • m s t x k • F.a imp s t x k

/-- Short kernel. -/
def kernel (m : Band) (imp : Bool) (s t : ℝ) : SpK := fun x y =>
  (F.χ x * F.χ y / (2 * π)^3) • intV (F.wave m imp s t x y)

variable (imp : Bool) (s t : ℝ)

def kernelLin : Band →ₗ[ℝ] SpK where
  toFun m := F.kernel m imp s t
  map_add' m n := by
    funext x y
    unfold kernel wave
    simp only [Pi.add_apply, add_smul, smul_add, intV_add]
  map_smul' c m := by
    funext x y
    unfold kernel wave
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
      smul_comm _ c, intV_smul_real]

variable (m n : Band) (x y : V 3)

theorem kernel_zero_left (hx : F.χ x = 0) : F.kernel m imp s t x y = 0 := by
  rw [kernel, hx, zero_mul, zero_div, zero_smul]

theorem kernel_zero_right (hy : F.χ y = 0) : F.kernel m imp s t x y = 0 := by
  rw [kernel, hy, mul_zero, zero_div, zero_smul]

/-- Extract a spatial factor at one output. Includes locality of the mask. -/
theorem kernel_factor (c : ℝ)
    (h : F.χ x ≠ 0 → ∀ k, F.a imp s t x k ≠ 0 → m s t x k = c * n s t x k) :
    F.kernel m imp s t x y = c • F.kernel n imp s t x y := by
  by_cases hx : F.χ x = 0
  · rw [F.kernel_zero_left _ _ _ _ _ _ hx, F.kernel_zero_left _ _ _ _ _ _ hx, smul_zero]
  rw [kernel, kernel, smul_comm c, ← intV_smul_real c]
  apply congrArg
  refine intV_congr fun k => ?_
  rw [wave, wave]
  by_cases ha : F.a imp s t x k = 0
  · simp only [ha, smul_zero]
  · rw [h hx k ha, mul_smul, ← smul_comm c]

theorem kernel_congr
    (h : ∀ x, F.χ x ≠ 0 → ∀ k, F.a imp s t x k ≠ 0 → m s t x k = n s t x k) :
    F.kernel m imp s t = F.kernel n imp s t := by
  funext x y
  simpa only [one_smul] using F.kernel_factor imp s t m n x y 1
    (fun hx k ha => by rw [h x hx k ha, one_mul])

end Sym

/-! ### Chains -/

namespace Sym

variable (F : Sym) (M : Masks) (imp : Bool) (G : Grid)

def step (i : ℕ) : SpK :=
  F.kernel (M i) (G.pulse imp i) (G.time i) (G.time (i+1))

def chain : SpK :=
  SpK.stack (F.step M imp G) G.lo G.hi

theorem chain_site : BySite G.steps (fun M => F.chain M imp G) :=
  SpK.stack_site (fun i => F.kernelLin (G.pulse imp i) (G.time i) (G.time (i+1))) _ _

theorem chain_shift (F' : Sym) (M' : Masks) (imp' : Bool) (H : Grid)
    (hlen : G.hi - G.lo = H.hi - H.lo)
    (h : ∀ i, i < G.hi - G.lo →
      F.step M imp G (G.lo+i) = F'.step M' imp' H (H.lo+i)) :
    F.chain M imp G = F'.chain M' imp' H :=
  SpK.stack_shift _ _ _ _ _ _ hlen h

theorem chain_congr (F' : Sym) (M' : Masks) (imp' : Bool)
    (h : ∀ i ∈ G.steps, F.step M imp G i = F'.step M' imp' G i) :
    F.chain M imp G = F'.chain M' imp' G :=
  SpK.stack_congr _ _ _ _ h

theorem chain_zero (h : G.hi ≤ G.lo) : F.chain M imp G = 0 :=
  SpK.stack_zero _ h

theorem chain_one (h : G.hi = G.lo+1) :
    F.chain M imp G = F.kernel (M G.lo) imp G.start G.stop := by
  rw [chain, Grid.stop, h, SpK.stack_one, step, Grid.pulse_lo]
  rfl

theorem chain_last (i : ℕ) (hi : G.lo < i) (h : G.hi = i+1) :
    F.chain M imp G = (F.step M imp G i).comp (F.chain M imp (G.sub G.lo i)) := by
  rw [chain, h, SpK.stack_succ _ hi]
  rfl

theorem step_sub (i j : ℕ) (hi : G.lo ≤ i) (k : ℕ) (hk : k ∈ (G.sub i j).steps) :
    F.step M (G.pulse imp i) (G.sub i j) k = F.step M imp G k := by
  rw [step, Grid.sub_pulse G imp i j hi hk]
  rfl

theorem chain_sub (i j : ℕ) (hi : G.lo ≤ i) :
    F.chain M (G.pulse imp i) (G.sub i j) = SpK.stack (F.step M imp G) i j :=
  SpK.stack_congr _ _ i j (F.step_sub M imp G i j hi)

theorem chain_zero_right (x y : V 3) (hy : F.χ y = 0) : F.chain M imp G x y = 0 := by
  suffices ∀ i x, SpK.stack (F.step M imp G) G.lo i x y = 0 from this _ _
  intro i
  induction i with
  | zero => intro x; rw [SpK.stack]; rfl
  | succ i ih =>
    intro x
    rw [SpK.stack]
    split
    · simp only [SpK.comp, ih, mul_zero, intV_zero]
    split
    · exact F.kernel_zero_right _ _ _ _ _ _ hy
    · rfl

/-- Spatial factor through the last mask, at a fixed output point.
In particular this applies to spatial masks varying in time. -/
theorem chain_factor (m : Band) (x y : V 3) (c : ℝ)
    (h : F.χ x ≠ 0 → ∀ k,
      m (G.time (G.hi-1)) G.stop x k = c * M (G.hi-1) (G.time (G.hi-1)) G.stop x k) :
    F.chain (M.put (G.hi-1) m) imp G x y = c • F.chain M imp G x y := by
  rcases le_or_gt G.hi G.lo with he|he
  · simp only [chain_zero _ _ _ _ he, Pi.zero_apply, smul_zero]
  rcases eq_or_ne G.hi (G.lo+1) with he'|he'
  · have d : G.hi-1 = G.lo := by omega
    rw [d] at h
    rw [d, chain_one _ _ _ _ he', chain_one _ _ _ _ he', Masks.put_eq]
    exact F.kernel_factor _ _ _ _ _ _ _ _ (fun hx k _ => h hx k)
  let i := G.hi-1
  have hi : G.lo < i := by unfold i; omega
  have hj : G.hi = i+1 := by unfold i; omega
  rw [F.chain_last _ imp G i hi hj, F.chain_last M imp G i hi hj]
  have hn : i ∉ (G.sub G.lo i).steps := by simp
  change SpK.comp (F.step (M.put i m) imp G i) (F.chain (M.put i m) _ _) x y = _
  rw [(F.chain_site imp _).put_out M hn, SpK.comp, SpK.comp, ← intV_smul_real]
  refine intV_congr fun z => ?_
  rw [step, step, Masks.put_eq, ← hj, ← smul_mul_assoc]
  unfold Grid.stop at h
  rw [F.kernel_factor _ _ _ m (M i) x z c (fun hx k _ => h hx k)]

theorem chain_zero_left (x y : V 3) (hx : F.χ x = 0) : F.chain M imp G x y = 0 := by
  simpa only [Masks.put_self, zero_smul] using
    F.chain_factor M imp G (M (G.hi-1)) x y 0 (fun h => (h hx).elim)

end Sym

/-! ### Spacetime action with impulse -/

namespace Sym

variable (F : Sym) (M : Masks) (G : Grid)

def bridge (p q : V 4) : Mtx :=
  F.chain M true (G.ends (q 0) (p 0)) (sp p) (sp q)

theorem bridge_site (p q : V 4) : BySite G.steps (fun M => F.bridge M G p q) :=
  (F.chain_site true (G.ends (q 0) (p 0))).post
    ({ toFun := fun K => K (sp p) (sp q)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : SpK →ₗ[ℝ] Mtx)

def act : CFld →ₗ[ℂ] CFld where
  toFun Y p := intV (fun q => F.bridge M G p q *ᵥ Y q)
  map_add' _ _ := by
    funext p
    simp only [Pi.add_apply, Matrix.mulVec_add, intV_add]
  map_smul' _ _ := by
    funext p
    simp only [Pi.smul_apply, Matrix.mulVec_smul, intV_smul, RingHom.id_apply]

theorem act_apply (Y : CFld) (p : V 4) :
    F.act M G Y p = intV (fun q => F.bridge M G p q *ᵥ Y q) := rfl

theorem act_site (Y : CFld) : BySite G.steps (fun M => F.act M G Y) := by
  refine BySite.pi (fun p => ?_)
  have h : BySite G.steps (fun M q => F.bridge M G p q *ᵥ Y q) :=
    BySite.pi fun q => (F.bridge_site G p q).post {
      toFun A := A *ᵥ Y q
      map_add' _ _ := Matrix.add_mulVec ..
      map_smul' _ _ := Matrix.smul_mulVec ..
    }
  exact h.post (intV.restrictScalars ℝ)

end Sym

end Ch

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
