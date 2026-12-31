module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Work
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Tube

/-!
# Carrying the veil through a surjective presentation

With proper edges, think of H realized by restoration on Mill sections with edge
discrepancies in the sum-range. The `Unveiled` proof means we can
divide out a veil on each Mill section module to see a genuine
incidence-kernel description: with a certain darkness allowed for the
edge discrepancies, the resulting tuples still restore to H, and give
zero only on veiled tuples.

Pass to vertex quotients surjectively covered by sections; suppose the
given edge relations pull back to the sum-range condition, and release
too descends (`CutsThrough`). This gives blurred incidence on these vertex
modules realizing H: we blur each module by the image of the veil; even
then all tuples with edges modulo blur release to H, and with zero
release fall within the blur.

The direction "all of H realized" (even before blurring) is to come
from elsewhere; not part of the lemma here. As with H, we take the blurred
description in the transfer; the `CutsThrough` input is before transfer.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open Tower FIN Mikado Filter Function
open scoped ENNReal

namespace Shade

section

variable {P : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    (T : Point.Transfer (fun _ => P) u s κ)
    {V E : Type} {x y : E → V}
    (Z : ℕ → V → Ob P.R)
    (X : ℕ → V → Ob P.R)
    (release : ∀ n i, X n i →ₗ[P.R] Z n i)
    (edge : ∀ n e, Submodule P.R (X n (x e) × X n (y e)))

abbrev Cell (i) := T.Obj (fun n => X n i)
abbrev Line := T.Obj fun n => ∀ i, X n i

def pr (i) : Line T X →ₗ[T.target.R] Cell T X i := T.lin fun _ => LinearMap.proj i
def out (i) : Cell T X i →ₗ[T.target.R] Cell T Z i := T.lin fun n => release n i
def restore : Line T X →ₗ[T.target.R] Line T Z :=
  T.lin fun n => LinearMap.piMap (release n)

def Pass (e : E) (a : Cell T X (x e)) (b : Cell T X (y e)) : Prop :=
  ∀ᶠ ω in T.env, (T.rep a ω, T.rep b ω) ∈ edge (T.idx ω) e

-- Like Tube.IncK; more general shape lets us isolate a definitional equality.
def Criterion (H : Submodule T.target.R (Line T Z)) : Prop :=
  ∃ N : ∀ i, Submodule T.target.R (Cell T X i),
    (∀ i, T.target.Compact (N i : Set (Cell T X i))) ∧
    (∀ i, N i ≤ (out T Z X release i).ker) ∧
    ∀ a : Line T X,
      (∀ e, ∃ v ∈ N (x e), ∃ w ∈ N (y e),
        Pass T X edge e (pr T X (x e) a + v) (pr T X (y e) a + w)) →
      restore T Z X release a ∈ H ∧
      (restore T Z X release a = 0 → ∀ i, pr T X i a ∈ N i)

end

variable {P : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    (T : Point.Transfer (fun _ => P) u s κ) (k : ℕ → ℕ)
    {V E : Type} {x y : E → V} (M : Mill P.R x y)
    (H : Submodule T.target.R (scan T k (pi M.T)))
    (X : ℕ → V → Ob P.R)
    (release : ∀ n i, X n i →ₗ[P.R] (M.T i).X (k n))
    (edge : ∀ n e, Submodule P.R (X n (x e) × X n (y e)))

abbrev Target (n i) := (M.T i).X (k n)

section Map

variable (f : ∀ n i, (M.A i).X (k n) →ₗ[P.R] X n i)

def mv (i) : scan T k (M.A i) →ₗ[T.target.R] Cell T X i := T.lin fun n => f n i
def send : scan T k (pi M.A) →ₗ[T.target.R] Line T X := T.lin fun n => LinearMap.piMap (f n)

variable {T k M H X release edge f}

theorem send_surj (surj : ∀ n i, Surjective (f n i)) : Surjective (send T k M X f) := by
  intro a
  suffices a ∈ LinearMap.range (send T k M X f) from this
  rw [send, ← T.submodule_range, T.mem_submodule]
  refine .of_forall fun ω => ?_
  choose z hz using fun i => surj _ i (T.rep a ω i)
  exact ⟨z, funext hz⟩

theorem pr_send (a) (i) :
    pr T X i (send T k M X f a) = mv T k M X f i (scanned T k (proj M.A i) a) := by
  unfold pr send mv scanned
  simp only [← LinearMap.comp_apply, ← lin_comp]
  rfl

variable {g : ∀ i, (M.t i).Cart}
  (cuts : ∀ n i a, (M.cut g i).f (k n) a = release n i (f n i a))
include cuts

theorem out_mv (i) (a) :
    out T (Target k M) X release i (mv T k M X f i a) = scanned T k (M.cut g i) a := by
  unfold out mv scanned
  rw [← LinearMap.comp_apply, ← lin_comp]
  congr 1
  exact congrArg T.lin (funext fun n => LinearMap.ext fun z => (cuts n i z).symm)

theorem restore_send (a) :
    restore T (Target k M) X release (send T k M X f a) = scanned T k (M.blade g).o a := by
  unfold restore send scanned
  rw [← LinearMap.comp_apply, ← lin_comp]
  congr 1
  refine congrArg T.lin (funext fun n => LinearMap.ext fun z => funext fun i => ?_)
  exact (cuts n i (z i)).symm

omit cuts

theorem of_pass
    (relation : ∀ n e a b, (f n _ a, f n _ b) ∈ edge n e →
      (M.evy e).f (k n) b - (M.evx e).f (k n) a ∈ LinearMap.range ((M.sum e).f (k n)))
    (e) {a b}
    (passed : Pass T X edge e (mv T k M X f _ a) (mv T k M X f _ b)) :
    scanned T k (M.evy e) b - scanned T k (M.evx e) a ∈ LinearMap.range (scanned T k (M.sum e)) := by
  unfold mv Pass at passed
  unfold scanned
  rw [← T.submodule_range, T.mem_submodule]
  filter_upwards [passed, T.rep_lin (fun n => f n _) a, T.rep_lin (fun n => f n _) b,
      T.rep_sub (T.lin (fun n => (M.evy e).f (k n)) b) (T.lin (fun n => (M.evx e).f (k n)) a),
      T.rep_lin (fun n => (M.evy e).f (k n)) b, T.rep_lin (fun n => (M.evx e).f (k n)) a]
    with ω h fa fb sub yb xa
  rw [fa, fb] at h
  rw [sub, yb, xa]
  exact relation _ _ _ _ h

theorem gap (e) (z) :
    scanned T k (proj M.B e) (scanned T k (M.blade g).d z) =
      scanned T k (M.evy e) (scanned T k (proj M.A _) z) -
        scanned T k (M.evx e) (scanned T k (proj M.A _) z) := by
  rw [eq_sub_iff_add_eq]
  unfold scanned
  simp only [← LinearMap.comp_apply, ← lin_comp]
  rw [← LinearMap.add_apply, ← lin_add]
  congr 1
  exact congrArg T.lin (funext fun n => LinearMap.ext fun a =>
    sub_add_cancel ((M.evy e).f (k n) (a _)) ((M.evx e).f (k n) (a _)))

end Map

/-- Blurred incidence criterion, with blur the image of the vertex veil. -/
theorem criterion
    (ne : ∀ e, x e ≠ y e)
    (desc : ∀ n, CutsThrough M (k n) (X n) (release n) (edge n))
    (unveil : Unveiled T k M H) :
    Criterion T (Target k M) X release edge H := by
  obtain ⟨g, ν, h⟩ := unveil
  unfold CutsThrough at desc
  choose f surj cuts relates using desc
  have hc := fun n => cuts n g
  let r i := mv T k M X f i
  refine ⟨fun i => (ν.v i).map (r i), ?_, ?_, ?_⟩
  · intro i
    have k := (h.stone i).linear_range ((r i).comp (ν.v i).subtype)
    rwa [LinearMap.range_comp, Submodule.range_subtype] at k
  · rintro i _ ⟨u, hu, rfl⟩
    change out _ _ _ _ _ (mv _ _ _ _ _ _ u) = 0
    rw [out_mv hc]
    exact h.forget i hu
  · intro a
    obtain ⟨z, rfl⟩ := send_surj surj a
    intro blurs
    have dark : ν.dark (scanned T k (M.blade g).d z) := by
      intro e
      obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, pass⟩ := blurs e
      dsimp only [r] at pass
      rw [pr_send, pr_send, ← map_add, ← map_add] at pass
      have eh := h.ample e (of_pass (fun n e a b => (relates n e a b).mp) e pass)
      have dv := h.send e (ne e) u hu v hv
      rw [map_add, map_add, add_sub_add_comm] at eh
      rw [gap]
      exact (ν.e e).add_mem_iff_left dv |>.mp eh
    rw [restore_send hc]
    refine ⟨h.lands _ dark, fun zero i => ?_⟩
    rw [pr_send]
    exact ⟨_, h.uniq _ dark zero i, rfl⟩

open Capstone.Projection

theorem tube {J} (b : Tube T J) (f : b.Stamps)
    (h : Criterion T (fun n => (b.seat n).twig) (fun n => (b.seat n).root)
      (fun n => (b.seat n).restore) (fun n => (f n).edge) (b.test f)) :
    b.IncK f := h

end Shade

public section

namespace Yard

open CMP Studio Capstone.Projection
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}

/-- Incidence criterion on measured edges via the Mill. -/
theorem incK (Y : Yard A p I)
    (T : Point.Transfer (fun _ => A.E) u s κ) (k : ℕ → ℕ)
    (D) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')
    (edge : ∀ n, Y.Judgments (k n) D)
    (desc : ∀ n, Y.Descends D w t t' le (k n) (edge n))
    (unveil : Unveiled T k ((Y.q D).mill w t t' le)
      (T.submodule fun n => (Y.q D).band w t t' le (k n))) :
    (⟨fun n => Y.seat (k n) D⟩ : Tube T Y.J).IncK
      (fun n => Y.stamp D w t t' le (k n) (edge n)) := by
  apply Shade.tube
  have h := Shade.criterion T k ((Y.q D).mill w t t' le)
    (T.submodule fun n => (Y.q D).band w t t' le (k n)) (fun n => (Y.seat (k n) D).root)
    (fun n => (Y.seat (k n) D).restore) edge Edge.ne desc unveil
  exact h

end Yard

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
