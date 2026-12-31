module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra

/-!
# Nonstandard Fourier estimates

Wrappers for asymptotic estimates using `GBound`. The relation `R` can be
`b.Bound` (big-O with budget `b`) or `b.Little`. For example
`RBall b.Bound w x r`, abbreviated `OBall b w x r`, says `x` fits weight `w`
eventually and `wnorm w x ≲[b] r`.

The API uses dot notation e.g. `hx.trans`, `hx.add`, `hx.wmono`,
`hx.coord`; similarly `hT.ap`, `hT.comp`. Search in namespaces
`RBall`, `RBd`. To rewrite with an `RBall` lemma at an `OBall`
expression you may have to unfold `OBall` first.

The types of indices can themselves vary. To test a condition on
all hyper-indices we sometimes need `[Testable I]`. This technical
condition is automatic when using the API with fixed index types,
or with types guaranteed nonempty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Filter
open scoped Topology ComplexConjugate

open Ultra

variable {I J : Hy Type} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable (R : Hy ℝ → Hy ℝ → Prop)

def RBall (w : [UIdx] → Wt I) (x : [UIdx] → Arr I) (r : Hy ℝ) : Prop :=
  GBound R (wg w) x r

def RBd (w : [UIdx] → Wt I) (z : [UIdx] → Wt J) (T : [UIdx] → Op I J) (c : Hy ℝ) : Prop :=
  GBound R (opGauge w z) T c

end

abbrev OBall (b : Budget) := RBall (I := I) b.Bound
abbrev OBd (b : Budget) := RBd (I := I) (J := J) b.Bound

theorem wg_evValid (w : [UIdx] → Wt I) : EvValid (wg w) :=
  Ev.of_forall (wg_valid w)

theorem opGauge_evValid (w : [UIdx] → Wt I) (z : [UIdx] → Wt J) :
    EvValid (opGauge w z) :=
  Ev.of_forall (opGauge_valid w z)

theorem torGauge_evValid (w : Hy (Wt (Λ n))) :
    EvValid (torGauge (E := E) w) :=
  Ev.of_forall (torGauge_valid w)

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

namespace RBall

variable {w : [UIdx] → Wt I} {x y : [UIdx] → Arr I} {r s : Hy ℝ}

theorem congr (hx : RBall R w x r) (h : Ev (x = y)) : RBall R w y r :=
  GBound.congr hx h

theorem mono {b' : Budget} (hx : OBall b w x r) (h : b ≤ b') : OBall b' w x r :=
  GBound.mono hx h

theorem of_ball (h : Ev (Ball w x r)) : OBall b w x r :=
  ⟨_, h, .refl _⟩

theorem fits (hx : RBall R w x r) : Ev (Fits w x) := hx.mem

theorem neg (hx : RBall R w x r) : RBall R w (-x) r :=
  (wg_evValid w).neg hx

variable [rel : GRel R b]
include rel

theorem bound (hx : RBall R w x r) : OBall b w x r :=
  GBound.bound hx

theorem trans (hx : RBall R w x r) (h : r ≲[b] s) : RBall R w x s :=
  GBound.trans hx h

theorem trans_base (hx : RBall R w x r) (h : r ≲ s) : RBall R w x s :=
  hx.trans (b.of_bound h)

theorem trans_rel (hx : OBall b w x r) (h : R r s) : RBall R w x s :=
  GBound.trans_rel hx h

theorem norm (hx : RBall R w x r) : R (wnorm w x) r :=
  (wg_evValid w).norm hx

theorem iff : RBall R w x r ↔ Ev (Fits w x) ∧ R (wnorm w x) r :=
  (wg_evValid w).iff

theorem out (hx : RBall R w x r) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (Ball w x (C * |r|)) :=
  (wg_evValid w).out hx

theorem zero : RBall R w 0 r :=
  (wg_evValid w).zero

theorem add (hx : RBall R w x r) (hy : RBall R w y r) :
    RBall R w (x + y) r :=
  (wg_evValid w).add hx hy

theorem sub (hx : RBall R w x r) (hy : RBall R w y r) :
    RBall R w (x - y) r :=
  (wg_evValid w).sub hx hy

theorem sum {ι : Type*} {t : Finset ι} {f : [UIdx] → ι → Arr I}
    (h : ∀ i ∈ t, RBall R w (f i) r) :
    RBall R w (∑ i ∈ t, f i) r :=
  (wg_evValid w).sum h

theorem rsmul (hx : RBall R w x r) {a : Hy ℝ} (ha : a ≲[b] s) :
    RBall R w (a • x) (s * r) :=
  (wg_evValid w).smul ha hx

theorem smul (hx : RBall R w x r) {a : Hy ℂ} (ha : ‖a‖ ≲[b] s) :
    RBall R w (a • x) (s * r) :=
  let ⟨t, hx, ht⟩ := hx
  ⟨‖a‖ * t, filter_all _i => (¡hx).smul a, GRel.mul_right ha ht⟩

end RBall

namespace RBd

variable {w : [UIdx] → Wt I} {z : [UIdx] → Wt J} {T S : [UIdx] → Op I J} {c d : Hy ℝ}

theorem congr (hT : RBd R w z T c) (h : Ev (T = S)) : RBd R w z S c :=
  GBound.congr hT h

theorem mono {b' : Budget} (hT : OBd b w z T c) (h : b ≤ b') : OBd b' w z T c :=
  GBound.mono hT h

theorem of_ball (h : Ev (Bd w z T c)) : OBd b w z T c :=
  ⟨_, h, .refl _⟩

theorem maps (hT : RBd R w z T c) : Ev (Maps w z T) := hT.mem

theorem neg (hT : RBd R w z T c) : RBd R w z (-T) c :=
  (opGauge_evValid w z).neg hT

variable [rel : GRel R b]
include rel

theorem bound (hT : RBd R w z T c) : OBd b w z T c :=
  GBound.bound hT

theorem trans (hT : RBd R w z T c) (h : c ≲[b] d) : RBd R w z T d :=
  GBound.trans hT h

theorem trans_base (hT : RBd R w z T c) (h : c ≲ d) : RBd R w z T d :=
  hT.trans (b.of_bound h)

theorem trans_rel (hT : OBd b w z T c) (h : R c d) : RBd R w z T d :=
  GBound.trans_rel hT h

theorem norm (hT : RBd R w z T c) : R (bdNorm w z T) c :=
  (opGauge_evValid w z).norm hT

theorem iff : RBd R w z T c ↔ Ev (Maps w z T) ∧ R (bdNorm w z T) c :=
  (opGauge_evValid w z).iff

theorem out (hT : RBd R w z T c) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 < C) ∧ Ev (Bd w z T (C * |c|)) :=
  (opGauge_evValid w z).out hT

theorem zero : RBd R w z 0 c :=
  (opGauge_evValid w z).zero

theorem add (hT : RBd R w z T c) (hS : RBd R w z S c) :
    RBd R w z (T + S) c :=
  (opGauge_evValid w z).add hT hS

theorem sub (hT : RBd R w z T c) (hS : RBd R w z S c) :
    RBd R w z (T - S) c :=
  (opGauge_evValid w z).sub hT hS

theorem sum {ι : Type*} {t : Finset ι} {f : [UIdx] → ι → Op I J}
    (h : ∀ i ∈ t, RBd R w z (f i) c) :
    RBd R w z (∑ i ∈ t, f i) c :=
  (opGauge_evValid w z).sum h

theorem rsmul (hT : RBd R w z T c) {a : Hy ℝ} (ha : a ≲[b] d) :
    RBd R w z (a • T) (d * c) :=
  (opGauge_evValid w z).smul ha hT

theorem smul (hT : RBd R w z T c) {a : Hy ℂ} (ha : ‖a‖ ≲[b] d) :
    RBd R w z (a • T) (d * c) :=
  let ⟨t, hT, ht⟩ := hT
  ⟨‖a‖ * t, filter_all _i => (¡hT).smul a, GRel.mul_right ha ht⟩

/-! ## Applying operators -/

variable {K : Hy Type} {v : [UIdx] → Wt K} {U : [UIdx] → Op J K}
variable {x : [UIdx] → Arr I} {r : Hy ℝ}

theorem ap (hT : RBd R w z T c) (hx : OBall b w x r) :
    RBall R z (T x) (c * r) :=
  let ⟨d, hT, hd⟩ := hT
  let ⟨s, hx, hs⟩ := hx
  ⟨d * s, filter_all _i => (¡hT).ap ¡hx, GRel.mul_left hd hs⟩

theorem ap_right (hT : OBd b w z T c) (hx : RBall R w x r) :
    RBall R z (T x) (c * r) :=
  let ⟨d, hT, hd⟩ := hT
  let ⟨s, hx, hs⟩ := hx
  ⟨d * s, filter_all _i => (¡hT).ap ¡hx, GRel.mul_right hd hs⟩

theorem ap_one (hT : RBd R w z T c) (hx : OBall b w x 1) :
    RBall R z (T x) c := by
  simpa only [mul_one] using hT.ap hx

theorem ap₁ (hT : RBd R w z T 1) (hx : OBall b w x r) :
    RBall R z (T x) r := by
  simpa only [one_mul] using hT.ap hx

/-- Test just on internal inputs in the unit ball. -/
theorem of_unit_ball (h : ∀ x : ([UIdx] → Arr I), Ev (Ball w x 1) → RBall R z (T x) c) :
    RBd R w z T c := by
  obtain ⟨d, hd, _, h'⟩ :=
    (wg_evValid z).uniform_const (fun x => Ball w x 1) (fun x => T x) c h
  exact ⟨d, filter_all _i => Bd.of_unit_ball ¡h', hd⟩

theorem of_ap_one (h : ∀ x : ([UIdx] → Arr I), OBall b w x 1 → RBall R z (T x) c) :
    RBd R w z T c :=
  of_unit_ball fun x hx => h x (.of_ball hx)

theorem comp (hU : RBd R z v U d) (hT : OBd b w z T c) :
    RBd R w v (U ∘ₗ T) (d * c) :=
  .of_ap_one fun _ hx => hU.ap (hT.ap_one hx)

theorem comp_right (hU : OBd b z v U d) (hT : RBd R w z T c) :
    RBd R w v (U ∘ₗ T) (d * c) :=
  .of_ap_one fun _ hx => hU.ap_right (hT.ap_one hx)

theorem congr_ap (hT : RBd R w z T c)
    (h : ∀ x : ([UIdx] → Arr I), OBall b w x 1 → Ev (T x = S x)) :
    RBd R w z S c :=
  .of_ap_one fun _ hx => (hT.ap_one hx).congr (h _ hx)

end RBd

/-! ## Quantifying over indices -/

/-- A technical side condition when allowing index types themselves to vary.
To test on all indices we want either to be able to choose an index
everywhere, or the type to be eventually empty. Automatic for fixed types
(including empty ones). -/
class Testable (ι : Hy (Type*)) : Prop where
  cases' : (∀ [UIdx], Nonempty ι) ∨ Ev (IsEmpty ι)

instance (ι : Type*) : Testable ι :=
  ⟨(isEmpty_or_nonempty ι).elim (fun h => .inr (.of_forall h)) fun h => .inl h⟩

instance (priority := low) (ι : Hy (Type*)) [h : ∀ [UIdx], Nonempty ι] : Testable ι :=
  ⟨.inl h⟩

namespace Testable

variable {ι : Hy (Type*)} [Testable ι]

instance (priority := 500) {κ : Hy (Type*)} [Testable κ] : Testable (ι × κ) := by
  constructor
  rcases cases' (ι := ι) with h | h
  · rcases cases' (ι := κ) with g | g
    · exact .inl (by intro; infer_instance)
    · exact .inr (g.mono fun _ => by infer_instance)
  · exact .inr (h.mono fun _ => by infer_instance)

theorem ev_all {p : [UIdx] → ι → Prop} (h : ∀ i : ([UIdx] → ι), Ev (p i)) :
    Ev (∀ i, p i) := by
  rcases cases' (ι := ι) with g | g
  · exact ev_forall'.mpr h
  · exact g.mono fun _ i => isEmptyElim i

theorem uniform [GRel R b] (f g : [UIdx] → ι → ℝ)
    (h : ∀ i : ([UIdx] → ι), R (f i) (g i)) :
    ∃ C : Hy ℝ, R C 1 ∧ Ev (0 ≤ C) ∧ Ev (∀ i, |f i| ≤ C * |g i|) := by
  rcases cases' (ι := ι) with hι | hι
  · obtain ⟨C, hC, hc, h⟩ := GRel.uniform (fun _ => True) f g fun i _ => h i
    exact ⟨C, hC, hc.mono fun hc => hc.le, h.mono fun h i => h i trivial⟩
  · exact ⟨0, GRel.zero, .of_forall le_rfl, hι.mono fun _ i => isEmptyElim i⟩

theorem uniform_mul [GRel R b] (f g : [UIdx] → ι → ℝ) (c : Hy ℝ)
    (h : ∀ i : ([UIdx] → ι), R (f i) (c * g i))
    (hg : Ev (∀ i, 0 ≤ g i)) :
    ∃ C : Hy ℝ, R C c ∧ Ev (0 ≤ C) ∧ Ev (∀ i, f i ≤ C * g i) := by
  obtain ⟨d, hd, hd', h⟩ := uniform f (fun i => c * g i) h
  refine ⟨d * |c|, GRel.scale hd c,
    filter_all _j => mul_nonneg ¡hd' (abs_nonneg _), ?_⟩
  filter_upwards [h, hg] with j h hg
  intro i
  have h := (le_abs_self _).trans (h i)
  rwa [abs_mul, abs_of_nonneg (hg i), ← mul_assoc] at h

end Testable

/-! ## Comparing weights -/

variable {w w' : [UIdx] → Wt I} {x y : [UIdx] → Arr I} {r c : Hy ℝ}
variable [rel : GRel R b]
include rel

theorem RBall.coord (hx : RBall R w x r) (i : [UIdx] → I) : R (w i * ‖x i‖) r :=
  let ⟨_, hx, h⟩ := hx
  GRel.pre (b.of_bound (.of_le
    (.of_forall <| mul_nonneg (w.nonneg i) (norm_nonneg _))
    (filter_all _j => (¡hx).coord i))) h

variable [Testable I]

theorem RBall.dom_mul (hx : RBall R w x r)
    (h : ∀ i : ([UIdx] → I), w' i * ‖y i‖ ≲[b] c * (w i * ‖x i‖)) :
    RBall R w' y (c * r) := by
  obtain ⟨d, hd, hd', h⟩ :=
    Testable.uniform_mul (fun i => w' i * ‖y i‖) (fun i => w i * ‖x i‖) c h
      (.of_forall fun i => mul_nonneg (w.nonneg i) (norm_nonneg _))
  obtain ⟨s, hx, hs⟩ := hx
  exact ⟨d * s, filter_all _j => (¡hx).dom_mul ¡hd' ¡h, GRel.mul_right hd hs⟩

theorem RBall.dom_mul_left (hx : OBall b w x r)
    (h : ∀ i : ([UIdx] → I), R (w' i * ‖y i‖) (c * (w i * ‖x i‖))) :
    RBall R w' y (c * r) := by
  obtain ⟨d, hd, hd', h⟩ :=
    Testable.uniform_mul (fun i => w' i * ‖y i‖) (fun i => w i * ‖x i‖) c h
      (.of_forall fun i => mul_nonneg (w.nonneg i) (norm_nonneg _))
  obtain ⟨s, hx, hs⟩ := hx
  exact ⟨d * s, filter_all _j => (¡hx).dom_mul ¡hd' ¡h, GRel.mul_left hd hs⟩

theorem RBall.dom (hx : RBall R w x r)
    (h : ∀ i : ([UIdx] → I), w' i * ‖y i‖ ≲[b] w i * ‖x i‖) :
    RBall R w' y r := by
  rw [show RBall R w' y r = RBall R w' y (1 * r) by simp]
  exact hx.dom_mul fun i => by simpa only [one_mul] using h i

theorem RBall.wmono (hx : RBall R w x r)
    (h : ∀ i : ([UIdx] → I), w' i ≲[b] w i) :
    RBall R w' x r :=
  hx.dom fun i => (h i).mul (.refl _)

theorem RBall.wmono_mul (hx : RBall R w x r)
    (h : ∀ i : ([UIdx] → I), w' i ≲[b] c * w i) :
    RBall R w' x (c * r) :=
  hx.dom_mul fun i => by simpa only [mul_assoc] using (h i).mul (.refl ‖x i‖)

theorem RBd.wmono [Testable J] {z z' : [UIdx] → Wt J} {T : [UIdx] → Op I J}
    (hT : RBd R w z T c)
    (hw : ∀ i : ([UIdx] → I), w i ≲[b] w' i)
    (hz : ∀ j : ([UIdx] → J), z' j ≲[b] z j) :
    RBd R w' z' T c :=
  .of_ap_one fun _ hx => (hT.ap_one (hx.wmono hw)).wmono hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
