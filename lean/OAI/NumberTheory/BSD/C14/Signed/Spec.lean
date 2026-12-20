module

public import OAI.NumberTheory.BSD.C14.Separate.Separator
public import OAI.NumberTheory.BSD.C14.Collision.Spec
public import OAI.NumberTheory.BSD.C14.Cost.Purse
public import OAI.NumberTheory.BSD.C14.Signed.Key
public import OAI.NumberTheory.BSD.C14.Signed.Gauge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Signed
open ShaFiniteness HeckeWeil.AR
open scoped BigOperators

universe v
variable {σ : Type v} {B : Bank σ} {p : Param}
variable (s : Separator p B)

/-- Gate for shifting by key dot product. -/
def glide (x : Reg p.Box) (r : Key p) : Gate :=
  s.y.subGate (fun a => horiz r (x a))

/-- Flag used for the movement estimate. -/
def guardFlag (H : B.X) : B.X :=
  cadd (dil p.X H) (indic s.X)

structure Shield where
  H : Reg p.Box → Key p → B.X
  split (x : Reg p.Box) (r) : B.Split (bits x.bits) (H x r)
  center (x r) : len (H x r) = 0
  cap (x r) : InCap (-p.X) p.X (H x r)
  twins (x) {r r'} : Twins r r' → H x r = H x r'
  act (x : Reg p.Box) (r) (g : Gate) : (∀ w, x (g w) = x w) → B.act g (H x r) = H x r
  movement (x : Reg p.Box) : Disjoint x.bits s.I →
    (𝔼 r : Key p,
      d1 (B.act (glide s x r) (guardFlag s (H x r))) (guardFlag s (H x r)))
      ≤ p.X ^ (-1/8 : ℝ)

variable (Z : Finset (Addr σ)) (q : Purse B) (b : Blocks B.L (Key p))

open Collision in
def Simultaneous (scale : ℝ) : Prop :=
  ∀ S : Shield s,
  ∀ w : Finset ℕ, Disjoint (bits w) Z → Disjoint w s.I →
  ∀ n : ℕ, (∀ a, Addr.slot a n ∉ Z) →
  ∀ menu : Finset ℝ, menu.Nonempty → (∀ c ∈ menu, 0 < c) →
  ∀ D : ℝ, 0 < D →
  ∃ P : Comparison B (Twins (u := p)) (w ∪ s.I) n,
    (∀ f, Inputs B Twins (w ∪ s.I) f → B.Neutral (P.lam f)) ∧
    ∀ c ∈ menu, ∀ x : Reg p.Box, x.bits ⊆ w →
    ∀ u : Finset ℕ, u ⊆ w → Disjoint x.bits u →
    ∀ f, Inputs B Twins u f → (∀ r, len (f r) = 0) →
      (∀ r, InCap (-D) D (f r)) →
      q.turn b (glide s x)
        (cadd (dil (scale / c)
          (P.lam (fun r => cadd (dil c (S.H x r)) (f r)))) (indic s.X))
        ≤ p.X ^ (-1/16 : ℝ)

/-- Low price in the whole test range. -/
def Price {m : ℕ} (probe : Reg (Fin m)) (e : Fin p.d → ℤ) : Prop :=
  ∀ k : ℤ, |(k : ℝ)| ≤ p.L →
    q.weigh (b.glue (fun r => s.translate
      (fun w => (k * (probe w).val) • (∑ i, e i • r i))))
    ≤ p.X ^ (-1/32 : ℝ)

class Theorem : Prop where
  signed {σ : Type 2} {B : Bank σ} {p : Param} (s : Separator p B)
    (Z : Finset (Addr σ)) (q : Purse B) (b : Blocks B.L (Key p)) (scale : ℝ)
    (M : Gauge B) {m : ℕ} (probe : Reg (Fin m)) :
    Simultaneous s Z q b scale → 0 ≤ scale → scale ≤ p.P ^ 2 →
    s.Absorbs M.toMeter →
    q.Sound → q.Sector Z b → Disjoint (bits s.I) Z →
    8 ≤ m → (m : ℝ) ≤ p.L →
    Disjoint probe.bits s.I → Disjoint (bits probe.bits) Z →
    ∃ e, IsEdge e ∧ Price s q b probe e

/-! ## Glides -/

lemma glide_on (x : Reg p.Box) (r : Key p) :
    (glide s x r).On (x.bits ∪ s.I : Finset ℕ) :=
  Reg.subGate_on (fun _ h => Finset.mem_union_right _ (s.sub h))
    (fun _ _ h => congrArg _ (x.dep (fun _ a => h _ (Finset.mem_union_left _ a))))

lemma glide_translate (x : Reg p.Box) (r : Key p) :
    B.gate (glide s x r) s.X = s.translate (fun a => horiz r (x a)) := rfl

lemma glide_zero (x : Reg p.Box) : glide s x 0 = 1 := by
  unfold glide
  simp [horiz]
  exact s.y.subGate_zero

variable {s} {x : Reg p.Box}

lemma x_glide (d : Disjoint x.bits s.I) (r : Key p) (w) :
    x (glide s x r w) = x w :=
  (Reg.control_reg (d.symm.mono_left s.sub)).eq_subGate _ _

lemma glide_control (d : Disjoint x.bits s.I) (r : Key p) :
    s.y.Control (fun a => horiz r (x a)) :=
  (Reg.control_reg (d.symm.mono_left s.sub)).map _

lemma glide_add (d : Disjoint x.bits s.I) (r t : Key p) :
    glide s x (r+t) = glide s x r * glide s x t := by
  unfold glide
  rw [← (glide_control d r).subGate_add (glide_control d t)]
  congr 1
  funext
  simp [horiz, Finset.sum_add_distrib]

lemma glide_neg (d : Disjoint x.bits s.I) (r : Key p) :
    glide s x (-r) = (glide s x r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← glide_add d, neg_add_cancel, glide_zero])

lemma glide_sub (d : Disjoint x.bits s.I) (r t : Key p) :
    glide s x (r-t) = glide s x r * (glide s x t)⁻¹ := by
  rw [sub_eq_add_neg, glide_add d, glide_neg d]

variable (S : Shield s)

lemma Shield.inputs (x : Reg p.Box) : Collision.Inputs B Twins x.bits (S.H x) :=
  ⟨fun r => (S.split x r).toStep, S.twins x⟩

lemma Shield.act_glide (d : Disjoint x.bits s.I) (r t : Key p) :
    B.act (glide s x t) (S.H x r) = S.H x r :=
  S.act x r _ (x_glide d t)

lemma Shield.act_guard (d : Disjoint x.bits s.I) (r t : Key p) :
    B.act (glide s x t) (guardFlag s (S.H x r)) =
      cadd (dil p.X (S.H x r)) (indic (s.translate (fun a => horiz t (x a)))) := by
  rw [guardFlag, B.act_cadd, B.act_dil, S.act_glide d, B.act_indic, glide_translate]

end OAI.NumberTheory.BSD.C14.Signed
