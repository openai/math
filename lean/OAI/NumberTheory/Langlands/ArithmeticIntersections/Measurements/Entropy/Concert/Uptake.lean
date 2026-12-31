module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Unison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
How to certify a Y-cost bound Δ in N:pf without using the standard
formula based on wall records. This allows record extension across the book,
smaller alphabets, paying for records jointly or in any order, exploiting
e.g. holdings contributed by other requests, sensors or play.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

set_option autoImplicit false

open PF Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral NNReal
open Real (log)

variable {N : Type}


lemma norm_width {C : Ac.{0}} [Tensor C] {good : C → Prop}
    {p : Price C (RayStar N)} (law : p.Law good) (hom : p.Homogeneous good)
    [DecidableEq (Book N)] {s : Finset (Book N)} (hs : s.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    p.width (s.image (Book.dilate t)) = t * p.width s := by
  have a : Allowed good .one .one (.diag s hs) 0 (fun _ : Fin 2 => aid (tUnit C)) :=
    ⟨fun i => i.elim, fun i => i.elim, .const 0, fun _ => .rewire (.refl _)⟩
  have h := hom.eq a ⟨t,ht.le⟩ ht
  change p.val .one .one _ (fun _ => t * 0) _ = _ at h
  rw [Tensor.Format.map_diag, show (fun _ : Fin 2 => t * 0) = 0 by ext; simp,
    law.diag, law.diag, ← WithBot.coe_mul, WithBot.coe_eq_coe, ← mul_assoc,
    Nat.card_fin] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' h


variable {L : Type} [Finite L]

section Pack

variable {B : Samples N}

/-- Scaled record-creation cost. -/
def Credit (a b : ℝ → B.Pack L) (d : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → b t ≤ B.shift (a t) (t * d : ℝ)

variable {a b c : ℝ → B.Pack L} {d e : ℝ}

lemma Credit.zero (h : ∀ t : ℝ, 0 < t → b t ≤ a t) : Credit a b 0 := by
  intro t ht p i
  simpa [Samples.shift] using! h t ht p i

lemma Credit.trans (h : Credit a b d) (g : Credit b c e) : Credit a c (d + e) := by
  intro t ht p i
  unfold Samples.shift
  rw [add_comm, mul_add, EReal.coe_add]
  exact Probe.le_shift_trans (g t ht p i) (h t ht p i)

lemma Credit.mono (h : Credit a b d)
    {a' b' : ℝ → B.Pack L} (ha : ∀ t : ℝ, 0 < t → a t ≤ a' t)
    (hb : ∀ t : ℝ, 0 < t → b' t ≤ b t) (hd : d ≤ e) :
    Credit a' b' e :=
  fun t ht p i => (hb t ht p i).trans ((h t ht p i).trans (Probe.shift_mono
    (ha t ht p i) (EReal.coe_le_coe (mul_le_mul_of_nonneg_left hd ht.le))))

lemma Credit.mul (h : Credit a b d) {a' b' : ℝ → B.Pack L}
    (g : Credit a' b' e) :
    Credit (a * a') (b * b') (d + e) := by
  intro t ht p i
  unfold Samples.shift
  rw [mul_add, EReal.coe_add]
  exact Probe.le_shift_mul (h t ht p i) (g t ht p i)


lemma Credit.with_left (h : Credit a b d) (c : ℝ → B.Pack L) :
    Credit (c * a) (c * b) d := by
  have hc : Credit c c 0 := .zero (fun _ _ => le_rfl)
  simpa using hc.mul h

open Thin

theorem Credit.tolerates {I : Type} {r : I → Request} {x : ∀ i, Signal (r i) L}
    {apt : Apt N} (h : Credit (a * walls B apt x) (a * extensions B apt x) d) :
    Tolerates B apt x a d := .inr h

end Pack

open Classical in
def pile (B : Samples N) {M : Type} [Finite M] (s : Finset (Book N)) (x : L → M)
    (t : ℝ) : B.Pack L :=
  fun p i => ((B.loc p i).D.records (s.image (Book.dilate t)) x).val

lemma pile_singleton (B : Samples N) {M : Type} [Finite M] (s : Book N) (x : L → M)
    (t : ℝ) :
    pile B {s} x t = B.record (Book.dilate t s) x := by
  classical
  funext p i
  rw [pile, Finset.image_singleton, Scene.records_singleton]
  rfl

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {X : Roster B N} (S : Station X)
    {M : Type} [Finite M] [Nonempty M]

theorem pile_credit {s s' : Finset (Book N)} (hs : s.Nonempty) (hs' : s ⊆ s')
    (x : L → M) :
    Credit (pile S.samples s x) (pile S.samples s' x)
      ((X.Q.gen.width s' - X.Q.gen.width s) * log (Nat.card M)) := by
  classical
  intro t ht p i

  let C := S.samples.loc p i
  have g := records (p := C.D) C.cheap (hs.image (Book.dilate t))
    (Finset.image_subset_image hs') x
  have hw : C.D.width = X.Q.gen.width := X.law.width (post B p) i
  rw [hw, norm_width X.law.gen.toLaw X.law.homogeneous (hs.mono hs') ht,
    norm_width X.law.gen.toLaw X.law.homogeneous hs ht,
    ← mul_sub, mul_assoc] at g
  exact g

/-- Charging new records in context `a`, given holdings on the old sites.
Combine these along a chain (`Credit.trans`). -/
theorem pile_extend {a : ℝ → S.samples.Pack L}
    {s s' : Finset (Book N)} (hs : s.Nonempty) (hs' : s ⊆ s')
    (x : L → M) (ha : ∀ t, 0 < t → a t * pile S.samples s x t ≤ a t) :
    Credit a (a * pile S.samples s' x)
      ((X.Q.gen.width s' - X.Q.gen.width s) * log (Nat.card M)) :=
  ((pile_credit S hs hs' x).with_left a).mono ha (fun _ _ => le_rfl) le_rfl

end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
