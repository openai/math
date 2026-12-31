module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Wiring slot computations into epochs

Slot inputs, slot supplies, and single-epoch unknowns all have the **same
shape** `ZPort w K J B`. Here

* `K` is an inward-field segment
* `J` is an outward-field and clock-rate segment
* `B` is the packet symbol at an issue

Each segment is for one epoch only. At an interface both segment indices
are measured from the younger site: ages `0, …, w`. Thus:
* the coupled epochs track sites through age `w + 1`
* oldest has no parent interface inputs/outputs
* a slot receives K for ages `0, …, w`, J for ages `1, …, w + 1`, B at entrance
* a slot supplies J for ages `0, …, w`, K for ages `1, …, w + 1`, B at issue

The convention for the missing parent input at age `w + 1` (e.g., prescribe
reference) is internal to the slot. There is no clock cap convention needed.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

namespace StableCascade

abbrev ZPort (w : ℕ) (K J B : Type*) :=
  (Fin (w + 1) → K) × (Fin (w + 1) → J) × B

namespace ZPort

variable {w : ℕ} {K J B : Type*}

local notation "Z" => ZPort w K J B
local notation "A" => Fin (w + 1)
local notation "I" => Fin (w + 1 + 1)

abbrev mk (k : A → K) (j : A → J) (b : B) : Z := (k, j, b)

abbrev k (z : Z) : A → K := z.1
abbrev j (z : Z) : A → J := z.2.1
abbrev b (z : Z) : B := z.2.2

theorem ext {x y : Z} (hk : ∀ a, x.k a = y.k a) (hj : ∀ a, x.j a = y.j a)
    (hb : x.b = y.b) : x = y :=
  Prod.ext (funext hk) (Prod.ext (funext hj) hb)

/-- Index a lag. Truncated subtraction, not modular. -/
abbrev lag (i : I) (a : ℕ) : I := ⟨i.val - a, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩

/-- Form the slot input for site of age i from an epoch window (newest first).
Future inputs are zero-filled. -/
def take [Zero K] [Zero J] (i : I) (h : I → Z) : Z := mk
  (fun a => if a.val ≤ i.val then (h (lag i a.val)).k a else 0)
  (fun a => if a.val < i.val then (h (lag i (a.val + 1))).j a else 0)
  (h i).b

/-- From slot outputs (indexed by site age), gather all supplies due for
this epoch, including packets computed by end of previous epoch. -/
def give (f : I → Z) : Z := mk
  (fun a => (f a.succ).k a)
  (fun a => (f a.castSucc).j a)
  (f 1).b

/-- Single-epoch supplies assembled from a slot law. -/
def assemble [Zero K] [Zero J] (S : Z → Z) (h : I → Z) : Z :=
  give (fun i => S (take i h))

variable [SeminormedAddCommGroup K] [SeminormedAddCommGroup J] [SeminormedAddCommGroup B]

/-- One-sided coercivity on bounded histories (newest first). -/
def Coercive (S : Z → Z) (C : ℝ) : Prop :=
  ∀ z : ℕ → Z, (∃ M, ∀ i, ‖z i‖ ≤ M) → ∀ δ : ℝ,
    (∀ i, ‖z i - assemble S (fun t => z (i + t.val))‖ ≤ δ) →
    ‖z 0‖ ≤ C * δ

theorem norm_le (x : Z) {c : ℝ} :
    ‖x‖ ≤ c ↔ (∀ a, ‖x.k a‖ ≤ c) ∧ (∀ a, ‖x.j a‖ ≤ c) ∧ ‖x.b‖ ≤ c := by
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonempty]

theorem norm_k (x : Z) (a : A) : ‖x.k a‖ ≤ ‖x‖ := ((norm_le x).mp le_rfl).1 a
theorem norm_j (x : Z) (a : A) : ‖x.j a‖ ≤ ‖x‖ := ((norm_le x).mp le_rfl).2.1 a
theorem norm_b (x : Z) : ‖x.b‖ ≤ ‖x‖ := ((norm_le x).mp le_rfl).2.2

theorem norm_take (i : I) (h : I → Z) : ‖take i h‖ ≤ ‖h‖ := by
  rw [norm_le]
  simp only [take, mk, k, j, b]
  refine ⟨fun a => ?_, fun a => ?_, (norm_b _).trans (norm_le_pi_norm h i)⟩
  · split
    · exact (norm_k _ _).trans (norm_le_pi_norm h _)
    · simp
  · split
    · exact (norm_j _ _).trans (norm_le_pi_norm h _)
    · simp

theorem norm_give (f : I → Z) : ‖give f‖ ≤ ‖f‖ :=
  (norm_le _).mpr
    ⟨fun a => (norm_k (f a.succ) a).trans (norm_le_pi_norm f a.succ),
     fun a => (norm_j (f a.castSucc) a).trans (norm_le_pi_norm f a.castSucc),
     (norm_b (f 1)).trans (norm_le_pi_norm f 1)⟩

theorem take_add (i : I) (v u : I → Z) : take i (v + u) = take i v + take i u := by
  refine ext (fun a => ?_) (fun a => ?_) rfl <;>
    simp only [take, k, j, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    split <;> simp

theorem take_zero (i : I) : take i (fun _ => 0) = (0 : Z) := by
  change take i 0 = (0 : Z)
  have h := take_add i (0 : I → Z) 0
  rw [zero_add] at h
  exact add_eq_left.mp h.symm

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  [NormedSpace 𝕜 K] [NormedSpace 𝕜 J] [NormedSpace 𝕜 B]

def giveL : (I → Z) →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := give
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun f => (norm_give f).trans (one_mul _).symm.le

def takeL (i : I) : (I → Z) →L[𝕜] Z :=
  LinearMap.mkContinuous
    { toFun := take i
      map_add' := take_add i
      map_smul' c x := by
        refine ext (fun a => ?_) (fun a => ?_) rfl <;>
          simp only [take, k, j, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;>
          split <;> simp }
    1 fun f => (norm_take i f).trans (one_mul _).symm.le

variable {𝕜}

def assembleL (S : Z →L[𝕜] Z) : (I → Z) →L[𝕜] Z :=
  (giveL 𝕜).comp (ContinuousLinearMap.pi (fun i => S.comp (takeL 𝕜 i)))

end ZPort
end StableCascade

end

end

end OAI.MathematicalPhysics.NavierStokes
