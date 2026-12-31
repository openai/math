module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairSmoothAPI

/-!
# Smooth corrections for pair transport

Cf. Rf7, natural covariance. We will use a basis of smooth pairs
along the background (no rough low field).

* A corrected covariance, accurate under linear transport.
* First and second order **coefficients**, to correct principal
  transport in response to nonzero low fields. Think of expanding
  in frozen lower arguments. We retain these coefficients separately
  so that only (macroscopically) smooth symbolic calculus is needed
  for them.

This file sets up the notation and stress contract `TargetStressAPI`.
See `Venue` for `CovBasisAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Applying a vertex to normalized pairs -/

section

variable {I J K : Type}

/-- Eliminate a finite pair by checking a linear identity on outers. -/
@[elab_as_elim]
theorem viaOuter {motive : Arr (I × J) → Prop}
    (T : Arr (I × J)) (h : FinSupp T)
    (outer : ∀ u v, FinSupp u → FinSupp v → motive (outer u v))
    (zero : motive 0)
    (add : ∀ P Q, motive P → motive Q → motive (P + Q)) :
    motive T := by
  rw [← h.sum_unit]
  refine Finset.sum_induction _ _ add zero ?_
  rintro ⟨i, j⟩ -
  rw [← outer_unit_unit]
  rw [← map_smul]
  exact outer _ _ (FinSupp.unit _) ((FinSupp.unit _).smul _)

/-- Turn a bilinear map into a vertex, including also the factor
to undo normalization. -/
def imprint (n : ℝ) : FireMap I J K →ₗ[ℂ] Vertex I J K :=
  (((n ^ 3)⁻¹ : ℝ) : ℂ) • joint

theorem imprint_def (n : ℝ) (F : FireMap I J K) :
    imprint n F = (((n ^ 3)⁻¹ : ℝ) : ℂ) • joint F := rfl

attribute [irreducible] imprint

theorem imprint_outer (n : ℝ) (F : FireMap I J K) {u : Arr I} {v : Arr J}
    (hu : FinSupp u) (hv : FinSupp v) :
    imprint n F (outer u v) = (((n ^ 3)⁻¹ : ℝ) : ℂ) • F u v := by
  rw [imprint_def, ← fire_joint_finSupp F hu hv, fire_def]
  rfl

theorem imprint_flip (n : ℝ) (F : FireMap I J K) {T : Arr (J × I)}
    (h : FinSupp T) :
    imprint n F.flip T = imprint n F (swapPair T) := by
  refine viaOuter T h ?_ ?_ ?_
  · intro u v hu hv
    rw [swapPair_outer, imprint_outer _ _ hu hv, imprint_outer _ _ hv hu]
    rfl
  · simp only [map_zero]
  · intro _ _ h₁ h₂; simp only [map_add, h₁, h₂]

theorem imprint_sym₂ (n : ℝ) (F : FireMap I I K) {T : Arr (I × I)}
    (h : FinSupp T) :
    imprint n (sym₂ F) T = (2 : ℂ)⁻¹ •
      (imprint n F T + imprint n F (swapPair T)) := by
  rw [sym₂, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, imprint_flip _ _ h]

theorem imprint_ports {I' J' K' : Type} (n : ℝ) (A : Op I' I) (B : Op J' J) (C : Op K K')
    (hA : ∀ u, FinSupp u → FinSupp (A u)) (hB : ∀ v, FinSupp v → FinSupp (B v))
    (F : FireMap I J K) {T : Arr (I' × J')} (h : FinSupp T) :
    imprint n (ports A (ports B C) F) T = C (imprint n F (crossOp A B T)) := by
  refine viaOuter T h ?_ ?_ ?_
  · intro u v hu hv
    rw [crossOp_outer, imprint_outer _ _ hu hv, imprint_outer _ _ (hA _ hu) (hB _ hv),
      ports_apply, ports_apply, map_smul]
  · simp only [map_zero]
  · intro _ _ h₁ h₂; simp only [map_add, h₁, h₂]

theorem imprint_pairing {L : Type} [Fintype L] {n : ℝ} (hn : n ≠ 0)
    (F : FireMap I J K) {a : L → Arr I} {b : L → Arr J}
    (ha : ∀ l, FinSupp (a l)) (hb : ∀ l, FinSupp (b l)) :
    imprint n F (pairing n a b) = ∑ l, F (a l) (b l) := by
  rw [pairing_def, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [imprint_outer _ _ (ha l) (hb l), smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hn), Complex.ofReal_one, one_smul]

/-- Pair formula for an atomic quadratic term. -/
theorem imprint_atom₂ [PairBoundsAPI] [Fintype J] [Fintype K] {L : Type}
    (n : ℝ) (A : FOp 3 I J) (B : FOp 3 I K)
    (a : V 3 → Matrix L (J × K) ℂ) (W : FOp 3 L I)
    (hA : ∀ u, FinSupp u → Fits (vsob 2) (A u))
    (hB : ∀ v, FinSupp v → Fits (vsob 2) (B v))
    {T : FPair I I} (h : FinSupp T) :
    imprint n (atom₂ A B a W) T =
      W (vanalyze (fieldMul a (vsynth (pairDiag n (crossOp A B T))))) := by
  refine viaOuter T h ?_ ?_ ?_
  · intro u v hu hv
    rw [imprint_outer _ _ hu hv, atom₂_apply, crossOp_outer]
    have hd : vsynth (pairDiag n (outer (A u) (B v))) =
        (((n ^ 3)⁻¹ : ℝ) : ℂ) • fieldBox (vsynth (A u)) (vsynth (B v)) :=
      PairBoundsAPI.diag_outer n (hA u hu) (hB v hv)
    rw [hd, map_smul, map_smul, map_smul]
    rfl
  · simp only [map_zero]
  · intro _ _ h₁ h₂; simp only [map_add, h₁, h₂]

end

variable {I : Type} {X : Indices}

section

/-- Input slot after Galerkin cutoff. -/
abbrev Slot.inGal {J : Type} (A : Slot I J) (N t : ℝ) : FOp 3 I J :=
  A.op t ∘ₗ lpLow (N ^ 2)

/-- Output slot before Galerkin cutoff, with that cutoff. -/
abbrev Slot.outGal {J : Type} (A : Slot J I) (N t : ℝ) : FOp 3 J I :=
  lpLow (N ^ 2) ∘ₗ A.op t

variable (s : Sys I X)

variable {J K L M : Type}

theorem ports_sym₂ (F : FireMap I I J) (A : Op K I) (B : Op J L) :
    ports A (ports A B) (sym₂ F) = sym₂ (ports A (ports A B) F) := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  simp only [ports_apply, sym₂_apply, map_smul, map_add]

theorem ports_atom₂ [Fintype J] [Fintype K] (A : FOp 3 I J) (B : FOp 3 I K)
    (a : V 3 → Matrix M (J × K) ℂ) (W : FOp 3 M I)
    (D E : FOp 3 L I) (F : FOp 3 I L) :
    ports D (ports E F) (atom₂ A B a W) = atom₂ (A ∘ₗ D) (B ∘ₗ E) a (F ∘ₗ W) := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  simp only [ports_apply, atom₂_apply, LinearMap.comp_apply]

theorem ports_sym₃ (G : Arr I →ₗ[ℂ] FireMap I I J) (A : Op K I) (B : Op J L) :
    ports A (ports A (ports A B)) (sym₃ G) = sym₃ (ports A (ports A (ports A B)) G) := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  simp only [ports_apply, sym₃_apply, map_smul, map_add]

theorem ports_atom₃ {R : Type} [Fintype J] [Fintype K] [Fintype L]
    (A : FOp 3 I J) (B : FOp 3 I K) (C : FOp 3 I L)
    (a : V 3 → Matrix M (J × K × L) ℂ) (W : FOp 3 M I)
    (D E F : FOp 3 R I) (G : FOp 3 I R) :
    ports D (ports E (ports F G)) (atom₃ A B C a W) =
      atom₃ (A ∘ₗ D) (B ∘ₗ E) (C ∘ₗ F) a (G ∘ₗ W) := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  simp only [ports_apply, atom₃_apply, LinearMap.comp_apply]

/-! ## Presentation by slots

Usually we just use the slots of the system. More generally, allow
one extra pair of slots in place of `L` and of *one occurrence*
of `U₀` (in the two terms with `c₂`). Use this distinction to
control *where* spatial weights go when multiplying windowed fields.

The smooth expansions in pair transport are still encoded using
a system `base` **without** this replacement.
-/

structure PairSheet (I : Type) (X Y : Indices) where
  sys : Sys I Y
  base : Sys I X
  L : Slot I X.L
  U : Slot I X.U₀
  d : sys.d = base.d
  H : sys.H = base.H
  rawQ (t) : sys.rawQ t =
    atom₂ (L.op t) (base.U₀.op t) (base.q₀ t) (base.V₁.op t) +
    atom₂ (L.op t) (base.U₁.op t) (base.q₁ t) (base.V₀.op t) +
    atom₂ (U.op t) (base.U₀.op t) (base.q₂ t) (base.V₀.op t)
  rawT (t) : sys.rawT t =
    atom₃ (L.op t) (L.op t) (base.U₀.op t) (base.t₀ t) (base.V₁.op t) +
    atom₃ (L.op t) (L.op t) (base.U₁.op t) (base.t₁ t) (base.V₀.op t) +
    atom₃ (L.op t) (U.op t) (base.U₀.op t) (base.t₂ t) (base.V₀.op t)

def Sys.sheet : PairSheet I X X :=
  ⟨s, s, s.L, s.U₀, rfl, rfl, fun _ => by rw [Sys.rawQ], fun _ => by rw [Sys.rawT]⟩

namespace PairSheet

variable {Y : Indices} (s : PairSheet I X Y)

theorem lin : s.sys.lin = s.base.lin := by unfold Sys.lin; rw [s.H]
theorem src : s.sys.src = s.base.src := by unfold Sys.src; rw [s.d]

theorem q_atoms (N t : ℝ) :
    s.sys.q N t = sym₂ (
      atom₂ (s.L.inGal N t) (s.base.U₀.inGal N t) (s.base.q₀ t) (s.base.V₁.outGal N t) +
      atom₂ (s.L.inGal N t) (s.base.U₁.inGal N t) (s.base.q₁ t) (s.base.V₀.outGal N t) +
      atom₂ (s.U.inGal N t) (s.base.U₀.inGal N t) (s.base.q₂ t) (s.base.V₀.outGal N t)) := by
  rw [Sys.q, Sys.Q, ports_sym₂, s.rawQ, map_add, map_add, ports_atom₂, ports_atom₂, ports_atom₂]

theorem c_atoms (N t : ℝ) :
    s.sys.c N t = sym₃ (
      atom₃ (s.L.inGal N t) (s.L.inGal N t) (s.base.U₀.inGal N t)
        (s.base.t₀ t) (s.base.V₁.outGal N t) +
      atom₃ (s.L.inGal N t) (s.L.inGal N t) (s.base.U₁.inGal N t)
        (s.base.t₁ t) (s.base.V₀.outGal N t) +
      atom₃ (s.L.inGal N t) (s.U.inGal N t) (s.base.U₀.inGal N t)
        (s.base.t₂ t) (s.base.V₀.outGal N t)) := by
  rw [Sys.c, Sys.T, ports_sym₃, s.rawT, map_add, map_add,
      ports_atom₃, ports_atom₃, ports_atom₃]

end PairSheet

end

/-- Stress estimate, including mean cancellation at the smooth target.
The spectrum contributes through `Model`. -/
class TargetStressAPI [Engine] [Spectral] : Prop where
  estimate [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {s : Hy (Sys I X)} (hs : Good s) {q : Hy (Spectrum I)} (hq : Model s q)
      {t : Hy ℝ} (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    OBall sharp (vsob 1)
      (s.src Freq.N t + imprint Freq.N (s.q Freq.N t) (target Freq.N (qsum q t))) Freq.N⁻¹

/-! ## Frozen operators

Taylor coefficients, in the lower arguments, of the leading operator with
just those arguments frozen (retaining slot compositions).
-/

section
variable {J K L : Type}

/-- Pick out a column-block. -/
def sliceCol (A : Matrix J (K × L) ℂ) (k : K) : Matrix J L ℂ :=
  Matrix.of fun j l => A j (k, l)

variable (s : Sys I X)

/-- Operator with prescribed coefficients. -/
def Sys.frozenOp (N t : ℝ)
    (a : V 3 → Matrix X.V₁ X.U₀ ℂ)
    (b : V 3 → Matrix X.V₀ X.U₁ ℂ) : FOp 3 I I :=
  (s.V₁.outGal N t ∘ₗ vmulOp a ∘ₗ s.U₀.inGal N t) +
  (s.V₀.outGal N t ∘ₗ vmulOp b ∘ₗ s.U₁.inGal N t)

attribute [irreducible] Sys.frozenOp

def Sys.prefOne (N t : ℝ) (j : X.L) : FOp 3 I I :=
  s.frozenOp N t (fun x => sliceCol (s.q₀ t x) j) (fun x => sliceCol (s.q₁ t x) j)

def Sys.prefTwo (N t : ℝ) (j k : X.L) : FOp 3 I I :=
  s.frozenOp N t
    (fun x => sliceCol (sliceCol (s.t₀ t x) j) k)
    (fun x => sliceCol (sliceCol (s.t₁ t x) j) k)

end

/-! ## Pair trajectories -/

/-- Generator action on pairs. -/
def lyap : Op I I →ₗ[ℂ] Op (I × I) (I × I) :=
  onFst I + onSnd I

theorem lyap_def (L : Op I I) : lyap L = onFst I L + onSnd I L := rfl

theorem lyap_apply (L : Op I I) (T) : lyap L T = onFst I L T + onSnd I L T := rfl

attribute [irreducible] lyap

/-- Pair trajectory and derivative. -/
abbrev PairPath (I : Type) := (ℝ → FPair I I) × (ℝ → FPair I I)

/-- Capped C¹ pair trajectory. -/
structure PairCOne (N : ℝ) (D : Set ℝ) (w : PairPath I) : Prop where
  deriv : PathDerivOn D w.1 w.2
  cont' : ContinuousOn w.2 D
  cap (t : ℝ) : t ∈ D → PairCapped N (w.1 t)
  cap' (t : ℝ) : t ∈ D → PairCapped N (w.2 t)

/-- Derivative minus generator action. -/
def PairPath.resid (w : PairPath I) (L : FOp 3 I I) (t : ℝ) : FPair I I :=
  w.2 t - lyap L (w.1 t)

namespace PairCOne
variable {N : ℝ} {D : Set ℝ} {w y : PairPath I}

theorem cont (h : PairCOne N D w) : ContinuousOn w.1 D := h.deriv.continuousOn

theorem mono (h : PairCOne N D w) {D' : Set ℝ} (hd : D' ⊆ D) : PairCOne N D' w :=
  ⟨h.deriv.mono hd, h.cont'.mono hd, fun t ht => h.cap t (hd ht), fun t ht => h.cap' t (hd ht)⟩

theorem zero : PairCOne N D (0 : PairPath I) :=
  ⟨.zero _, continuousOn_const, fun _ _ => supported_zero, fun _ _ => supported_zero⟩

theorem add (h : PairCOne N D w) (g : PairCOne N D y) : PairCOne N D (w + y) :=
  ⟨h.deriv.add g.deriv, h.cont'.add g.cont', fun t ht => (h.cap t ht).add (g.cap t ht),
   fun t ht => (h.cap' t ht).add (g.cap' t ht)⟩

theorem sub (h : PairCOne N D w) (g : PairCOne N D y) : PairCOne N D (w - y) :=
  ⟨h.deriv.sub g.deriv, h.cont'.sub g.cont', fun t ht => (h.cap t ht).sub (g.cap t ht),
   fun t ht => (h.cap' t ht).sub (g.cap' t ht)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → PairPath I}
    (h : ∀ i ∈ s, PairCOne N D (f i)) : PairCOne N D (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end PairCOne

/-! ## The basis -/

/-- Three orders of basis coefficients. -/
structure CovBasis (I J : Type) where
  base : PairPath I
  lin : J → PairPath I
  quad : J → J → PairPath I

/-- Second-order frozen transport mismatch (to be symmetrized in j,k). -/
def CovBasis.second (c : CovBasis I X.L) (s : Sys I X) (N t : ℝ) (j k : X.L) :
    FPair I I :=
  lyap (s.lin N t) ((c.quad j k).1 t) +
  lyap (s.prefOne N t j) ((c.lin k).1 t) +
  lyap (s.prefTwo N t j k) (c.base.1 t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
