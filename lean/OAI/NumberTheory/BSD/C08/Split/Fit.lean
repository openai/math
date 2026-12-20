module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

open HeckeWeil.AR Filter Topology

variable {C : Stage} [C.Full] {X : C.Obj} (f g : X ⟶ₒ X)

/-- Nil part, as a limit of kernels of powers. -/
def fitNil : X.Cut := ⨆ n : ℕ, (f ^ n).ker

/-- Invertible part, as a limit of images of powers. -/
def fitInv : X.Cut := ⨅ n : ℕ, (f ^ n).range

theorem ker_le_fitNil : f.ker ≤ f.fitNil := by
  simpa [fitNil] using (le_iSup (fun n : ℕ => (f ^ n).ker) 1)

theorem tendsto_fitNil :
    Tendsto (fun n : ℕ => (f ^ n).ker) atTop (𝓝 f.fitNil) := by
  apply tendsto_atTop_iSup
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [mem_ker, pow_succ', mul_apply, mem_ker.mp hx, map_zero]

theorem tendsto_fitInv :
    Tendsto (fun n : ℕ => (f ^ n).range) atTop (𝓝 f.fitInv) := by
  apply tendsto_atTop_iInf
  apply antitone_nat_of_succ_le
  intro n
  rw [pow_succ, range, mul_map]
  exact map_le_range ..

theorem fit_isCompl : IsCompl f.fitNil f.fitInv := by
  have hvol : len f.fitInv + len f.fitNil = X.vol := by
    apply tendsto_nhds_unique (f.tendsto_fitInv.len.add f.tendsto_fitNil.len)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    simpa using ((f ^ n).rank ⊤).symm
  -- Length of the overlap for the n-th approximants is len(range n)-len(range 2n).
  have hdouble : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hoverlap : len (f.fitInv ⊓ f.fitNil) = len f.fitInv - len f.fitInv := by
    apply tendsto_nhds_unique (f.tendsto_fitInv.inf_nhds f.tendsto_fitNil).len
    apply (f.tendsto_fitInv.len.sub (f.tendsto_fitInv.len.comp hdouble)).congr'
    filter_upwards with n
    simp only [Function.comp_apply, pow_add, range, mul_map]
    exact sub_eq_of_eq_add' ((f ^ n).rank _).symm
  rw [sub_self, len_eq_zero] at hoverlap
  apply IsCompl.symm
  refine ⟨disjoint_iff.mpr hoverlap, codisjoint_iff.mpr (len_eq_total.mp ?_)⟩
  rw [← len_val, hoverlap, Cut.len_bot, zero_add] at hvol
  exact hvol

variable {f g}

omit [C.Full] in
private theorem stable_ker_of_commute (h : Commute f g) :
    g.Stable f.ker := by
  apply map_le.mpr
  intro x hx
  rw [mem_ker, ← mul_apply, h.eq, mul_apply, mem_ker.mp hx, map_zero]

theorem stable_fitNil (h : Commute f g) : g.Stable f.fitNil :=
  Stable.iSup fun n => stable_ker_of_commute (h.pow_left n)

theorem stable_fitInv (h : Commute f g) : g.Stable f.fitInv := by
  apply Stable.iInf
  intro n
  rw [Stable, range, ← mul_map, ← (h.pow_left n).eq, mul_map]
  exact map_mono _ le_top

/-- The nil parts for two commuting operators with injective difference are disjoint.
We give a slightly more precise statement. -/
theorem fitNil_le_fitInv (h : Commute f g) (inj : Function.Injective (f-g : X ⟶ₒ X)) :
    f.fitNil ≤ g.fitInv := by
  -- g is injective on each kernel of each power of f.
  have hker (n : ℕ) (x : X) (hf : (f ^ n) x = 0) (hg : g x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hf
    | succ n IH =>
      rw [pow_succ, mul_apply] at hf
      have hgf : g (f x) = 0 := by
        rw [← mul_apply, ← h.eq, mul_apply, hg, map_zero]
      apply inj
      rw [map_zero, sub_apply, hg, IH _ hf hgf, sub_self]
  -- Thus also surjective there by length.
  have hsurj (n : ℕ) : g.map (f ^ n).ker = (f ^ n).ker := by
    have hk : (f ^ n).ker ⊓ g.ker = ⊥ := by
      ext x
      simp only [Cut.mem_inf, mem_ker, Cut.mem_bot]
      exact ⟨fun hx => hker _ _ hx.1 hx.2, by rintro rfl; simp⟩
    apply eq_of_len_eq (stable_ker_of_commute (h.pow_left n))
    simpa [hk] using g.rank (f ^ n).ker
  apply iSup_le
  intro n
  apply le_iInf
  intro m
  have : (g ^ m).map (f ^ n).ker = (f ^ n).ker := by
    induction m with
    | zero => rw [pow_zero, one_map]
    | succ m IH => rw [pow_succ, mul_map, hsurj, IH]
  exact this ▸ map_le_range ..

variable (f) in
/-- Fitting projector onto the nil part. -/
def fitProj : X ⟶ₒ X :=
  Cut.project f.fitNil f.fitInv f.fit_isCompl

variable (f) in
theorem fitProj_idem : f.fitProj * f.fitProj = f.fitProj :=
  (Cut.isProj_project _ _ f.fit_isCompl).sq

theorem commute_fitProj (h : Commute g f) :
    Commute g f.fitProj :=
  (Cut.commute_project_iff f.fit_isCompl _).mpr ⟨stable_fitNil h.symm, stable_fitInv h.symm⟩

variable (f)

theorem range_fitProj : f.fitProj.range = f.fitNil :=
  Cut.range_project ..

theorem ker_fitProj : f.fitProj.ker = f.fitInv :=
  Cut.ker_project ..

theorem ker_le_range_fitProj : f.ker ≤ f.fitProj.range :=
  f.range_fitProj.symm ▸ f.ker_le_fitNil

variable {f}

theorem fitProj_mul_eq_zero (h : Commute f g) (inj : Function.Injective (g-f : X ⟶ₒ X)) :
    f.fitProj * g.fitProj = 0 := by
  have hk : g.fitProj.range ≤ f.fitProj.ker := by
    rw [range_fitProj, ker_fitProj]
    exact fitNil_le_fitInv h.symm inj
  exact Hom.ext fun x => mem_ker.mp (hk (range_mem _ x))

/-- Fitting projection commutes with exact continuous transport. -/
theorem map_fitProj {Y : C.Obj} (φ : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (ψ : X.Cut → Y.Cut)
    (hc : Continuous ψ)
    (hk : ∀ (t : X ⟶ₒ X), ψ t.ker = (φ t).ker) (hr : ∀ (t : X ⟶ₒ X), ψ t.range = (φ t).range)
    (f : X ⟶ₒ X) :
    φ f.fitProj = (φ f).fitProj := by
  have h₁ : ψ f.fitNil = (φ f).fitNil :=
    tendsto_nhds_unique
      (by simpa only [Function.comp_def, hk, map_pow] using
        (hc.tendsto _).comp f.tendsto_fitNil)
      (φ f).tendsto_fitNil
  have h₂ : ψ f.fitInv = (φ f).fitInv :=
    tendsto_nhds_unique
      (by simpa only [Function.comp_def, hr, map_pow] using
        (hc.tendsto _).comp f.tendsto_fitInv)
      (φ f).tendsto_fitInv
  have he : φ f.fitProj * φ f.fitProj = φ f.fitProj := by rw [← map_mul, fitProj_idem]
  symm
  refine Cut.project_eq _ _ (φ f).fit_isCompl ⟨he, ?_⟩ ?_
  · rw [← hr, range_fitProj, h₁]
  · rw [← hk, ker_fitProj, h₂]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.BSD.C08.Split.Spectral

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} {X : C.Obj} {m n : ℕ}

/-- Encoding two digits. The operators need not commute. -/
def pair (n : ℕ) (f g : X ⟶ₒ X) : X ⟶ₒ X :=
  g + n * f

theorem commute_pair {f g h : X ⟶ₒ X} (n : ℕ) (hf : Commute h f) (hg : Commute h g) :
    Commute h (pair n f g) :=
  hg.add_right ((Nat.cast_commute n h).symm.mul_right hf)

theorem map_pair {Y : C.Obj} (φ : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (n : ℕ) (f g : X ⟶ₒ X) :
    φ (pair n f g) = pair n (φ f) (φ g) := by simp [pair]

/-- Approximate eigenspaces intersect with at most additive loss. -/
theorem gap_pair (f g : X ⟶ₒ X) (a : Fin m) (b : Fin n) (U V : X.Cut) :
    gap (U ⊓ V) (pair n f g - (finProdFinEquiv (a,b)).val).ker ≤
      gap U (f - a.val).ker + gap V (g - b.val).ker := by
  refine le_trans (gap_anti_right _ ?_) (gap_inf_le ..)
  intro x hx
  simp only [Cut.mem_inf, Hom.mem_ker, Hom.sub_apply, sub_eq_zero] at hx
  simp only [Hom.mem_ker, Hom.sub_apply, pair, sub_eq_zero]
  change _ = ((↑(b.val + n*a.val) : X ⟶ₒ X) x)
  rw [Nat.cast_add, Nat.cast_mul, Hom.add_apply, Hom.mul_apply, hx.1, hx.2]
  rfl

/-- Add a residual outcome to an orthogonal family of projectors. -/
def residual {ι : Type*} [Fintype ι] (p : ι → X ⟶ₒ X) : Option ι → X ⟶ₒ X
  | some i => p i
  | none => 1 - ∑ i, p i

variable {ι : Type*} [Fintype ι] {p : ι → X ⟶ₒ X}

theorem sum_residual : ∑ j, residual p j = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem commute_residual {f : X ⟶ₒ X} (h : ∀ i, Commute f (p i)) (j) :
    Commute f (residual p j) := by
  cases j with
  | some i => exact h i
  | none =>
    change Commute f (1 - ∑ i, p i)
    exact (Commute.one_right f).sub_right (Commute.sum_right _ _ _ (fun i _ => h i))

theorem map_residual {Y : C.Obj} (φ : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (j) :
    φ (residual p j) = residual (fun i => φ (p i)) j := by
  cases j <;> simp [residual]

theorem ortho_residual (h : Ortho p) : Ortho (residual p) := by
  have h₀ (i : ι) : residual p none * p i = 0 := by
    rw [residual, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hj => h.mul hj), h.sq, sub_self]
  constructor
  · rintro (_ | i)
    · change residual p none * (1 - ∑ i, p i) = _
      rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero (fun i _ => h₀ i), sub_zero]
    · exact h.sq _
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact h₀ _
    · exact (commute_residual (h.commute i) none).eq.trans (h₀ _)
    · exact h.mul (fun e => hij (congrArg some e))

/-! ### Reading integer tags -/

variable [C.Full]

/-- Read a finite set of natural-number tags. Forms an honest measurement
under injectivity hypotheses; see `ortho_detect`. -/
def detect (f : X ⟶ₒ X) (code : ι → ℕ) : Option ι → (X ⟶ₒ X) :=
  residual fun i => (f - code i).fitProj

theorem ker_le_detect (f : X ⟶ₒ X) (code : ι → ℕ) (i) :
    (f - code i).ker ≤ (detect f code (some i)).range :=
  Hom.ker_le_range_fitProj ..

theorem sum_detect (f : X ⟶ₒ X) (code : ι → ℕ) :
    ∑ j, detect f code j = 1 :=
  sum_residual

theorem commute_detect {g f : X ⟶ₒ X} (h : Commute g f) (code : ι → ℕ) (j) :
    Commute g (detect f code j) :=
  commute_residual (fun _ => Hom.commute_fitProj (h.sub_right (Nat.cast_commute ..).symm)) j

theorem map_detect {Y : C.Obj} (φ : (X ⟶ₒ X) →+* (Y ⟶ₒ Y)) (ψ : X.Cut → Y.Cut)
    (hc : Continuous ψ)
    (hk : ∀ (t : X ⟶ₒ X), ψ t.ker = (φ t).ker) (hr : ∀ (t : X ⟶ₒ X), ψ t.range = (φ t).range)
    (f : X ⟶ₒ X) (code : ι → ℕ) (j) :
    φ (detect f code j) = detect (φ f) code j := by
  unfold detect
  simp_rw [map_residual, Hom.map_fitProj φ ψ hc hk hr, map_sub, map_natCast]

theorem ortho_detect (hi : ∀ z : ℤ, z ≠ 0 → Function.Injective (z : X ⟶ₒ X))
    (f : X ⟶ₒ X) (code : ι → ℕ) (hz : Function.Injective code) :
    Ortho (detect f code) := by
  apply ortho_residual
  constructor
  · intro i
    exact Hom.fitProj_idem _
  · intro i j hij
    apply Hom.fitProj_mul_eq_zero
    · exact ((Commute.refl f).sub_right (Nat.cast_commute ..).symm).sub_left (Nat.cast_commute ..)
    · have h : (code i : ℤ) - code j ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hz.ne hij)
      rw [sub_sub_sub_cancel_left, ← Int.cast_natCast, ← Int.cast_natCast (code j),
        ← Int.cast_sub]
      exact hi _ h

end OAI.NumberTheory.BSD.C08.Split.Spectral
