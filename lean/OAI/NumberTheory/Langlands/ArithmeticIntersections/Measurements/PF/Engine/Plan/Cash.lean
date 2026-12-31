module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Nodes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Split.Interpolate
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Literal balance between nodes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

open Filter Meters Mask

variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)

def Cash (f : Node K → ℝ) : Prop :=
  f .mid + p.δ * favg (fun σ => f (.arch σ)) =
    (1 - p.w) * f .left + p.δ * ∑ q ∈ p.r.E, f (.meas q)

namespace Cash

lemma zero : p.Cash (fun _ => 0) := by simp [Cash]

variable {p} {f g : Node K → ℝ}

lemma add (h : p.Cash f) (k : p.Cash g) : p.Cash (fun x => f x + g x) := by
  unfold Cash at *
  rw [favg_add, Finset.sum_add_distrib]
  linarith

lemma mul (h : p.Cash f) (c : ℝ) : p.Cash (fun x => c * f x) := by
  unfold Cash at *
  rw [favg_mul, ← Finset.mul_sum]
  linear_combination c * h

lemma mulR (h : p.Cash f) (c : ℝ) : p.Cash (fun x => f x * c) := by
  simpa only [mul_comm c] using h.mul c

lemma neg (h : p.Cash f) : p.Cash (fun x => -f x) := by simpa using h.mul (-1)

lemma sub (h : p.Cash f) (k : p.Cash g) : p.Cash (fun x => f x - g x) :=
  h.add k.neg

lemma sum {ι : Type} [Fintype ι] {f : ι → Node K → ℝ} (h : ∀ i, p.Cash (f i)) :
    p.Cash (fun x => ∑ i, f i x) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using zero p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Cash

lemma cash_offset (i : I) : p.Cash (fun x => p.offset x i) := by
  simp only [Cash, offset, shift, θ, Pi.zero_apply, Finset.sum_const_zero]
  ring

lemma cash_surcharge (k i j) : p.Cash (fun x => p.surcharge k x i j) := by
  simp only [Cash, surcharge, penalty, Pi.zero_apply, Finset.sum_const_zero]
  have h (f : (K →+* ℂ) → ℝ) : favg (fun σ => -f σ) = -favg f := by
    simpa using favg_mul (-1) f
  rw [h]
  ring

lemma cash_letterScore [Fintype I] (l) : p.Cash (fun x => p.letterScore x l) := by
  have h (f : I → (K →+* ℂ) → ℝ) :
      favg (fun σ => ∑ i, f i σ) = ∑ i, favg (f i) := by
    let := Fintype.ofFinite (K →+* ℂ)
    simp only [favg_eq]
    rw [Finset.sum_comm, Finset.sum_div]
  simp only [Cash, letterScore, ticket, Wide.Quote.levy, Pi.zero_apply, Finset.sum_const_zero]
  rw [h (fun i σ => p.o.A i * p.o.b i σ l)]
  simp only [favg_mul]
  ring

variable [Fintype I] [Fintype J]
namespace Valid
variable {p} (hp : p.Valid)
include hp

lemma cash_scale : p.Cash p.scale := by
  simp only [Cash, scale, favg_const, hp.total, w]
  ring

lemma cash_tilt : p.Cash p.tilt := by
  simp only [Cash, tilt, favg_const, Finset.sum_const_zero, hp.mul_ρ]
  ring

private lemma baseCash (i : I) : p.Cash (fun x => p.scale x * p.m.h i + p.offset x i) :=
  (hp.cash_scale.mulR _).add (p.cash_offset i)

variable (B : Band) (k n : ℕ)

private lemma strip (i s j) : p.Cash (fun x => (p.config B x).d i s j) :=
  ((hp.cash_scale.mulR _).add (p.cash_offset i)).sub (hp.cash_tilt.mulR _)

lemma cash_row (w) : p.Cash (fun x => (p.price B k n x).row w) := by
  rcases w with ⟨i,s,_|j⟩
  · exact ((hp.baseCash i).neg.sub ((hp.cash_scale.mul _).mulR _)).add (hp.cash_tilt.mulR _)
  · exact (hp.strip B i s j).neg.sub ((hp.cash_scale.mul _).mulR _)

lemma cash_pow (w) : p.Cash (fun x => (p.price B k n x).pow w) := by
  rcases w with ⟨i,s,_|j⟩
  · exact ((hp.baseCash i).sub ((hp.cash_scale.mul _).mulR _)).add (hp.cash_tilt.mulR _)
  · exact (hp.strip B i s j).sub ((hp.cash_scale.mul _).mulR _)

lemma cash_ask (z) : p.Cash (fun x => (p.price B k n x).ask z) := by
  rcases z with i|⟨i,s,j,_|(_|_)⟩
  · exact (hp.baseCash i).mul _
  · exact hp.strip B i s j
  · exact ((hp.cash_scale.mulR _).add (p.cash_offset i)).sub (hp.cash_tilt.mulR _)
  · exact hp.strip B i s j

lemma cash_charge [Fintype W] (z) : p.Cash (fun x => (p.price B k n x).charge z) := by
  unfold Price.charge
  refine Cash.add (Cash.add ?_ ?_) ?_
  · apply Cash.sum
    exact fun _ => (hp.cash_row B k n _).mulR _
  · apply Cash.sum
    exact fun _ => (hp.cash_pow B k n _).mulR _
  · apply Cash.sum
    exact fun _ => (hp.cash_ask B k n _).mulR _

variable [Fintype W] [Finite L] {s : OC.Scale}

lemma cash_total (f : Oscillator.Frame s) (d : Layout I J W) :
    ∀ᶠ z in s.U, ∀ i b a, p.Cash (fun x => (p.place f B k n d x).total i z b a) := by
  filter_upwards [d.total_eventually (L := L) f (step k)] with z hz
  intro i b a
  change p.Cash (fun x => d.total f (step k) (p.price B k n x) i z b a)
  simp only [hz, div_eq_mul_inv]
  refine Cash.add (Cash.add ?_ (p.cash_letterScore i.1)) ?_
  · exact (hp.cash_charge B k n _).mulR _
  · apply Cash.sum
    exact fun _ => (p.cash_surcharge k _ _).neg

end Valid

omit [Fintype I] [Fintype J] in
lemma site_scale (B : Band) (z : Symbol I J W) :
    ∃ v : Plane, ∀ x, (p.config B x).sites z = p.scale x • v := by
  rcases z with _|(w | (i | ⟨i,s,j,_|(w|w)⟩))
  · exact ⟨0, fun _ => (smul_zero _).symm⟩
  · exact ⟨p.m.w w, fun _ => rfl⟩
  · exact ⟨p.m.point, fun _ => rfl⟩
  · exact ⟨0, fun _ => (smul_zero _).symm⟩
  · exact ⟨(p.m.side i j w).1, fun _ => rfl⟩
  · exact ⟨p.m.w w, fun _ => rfl⟩

namespace Valid
variable [Fintype W] [Finite L] {s : OC.Scale}

variable {p}

lemma split (hp : p.Valid)
    (f : Oscillator.Frame s) (B : Band) (k n : ℕ) (d : Layout I J W) :
    Split p.r K p.δ (d.matrix f (step k) p.tape) (p.bill f B k n d)
      (p.place f B k n d .mid) (p.place f B k n d .left)
      (fun q => p.place f B k n d (.meas q)) where
  forward := neg_le_self (show 0 ≤ (n:ℝ) * p.t by exact mul_nonneg (by positivity) hp.t_pos.le)
  tin_eq := rfl
  tout_eq := rfl
  coord_eq := by
    funext z
    obtain ⟨v,h⟩ := p.site_scale B z
    exact (h .left).trans (h .mid).symm
  measured q hq := neg_le_self
    (show 0 ≤ (n:ℝ) * p.γ q from mul_nonneg (by positivity) (hp.γ_nonneg q hq))

  tin := by
    change p.r.rate * -(n * p.t) = ∑ q ∈ p.r.E, -(n * p.γ q)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hp.total]; ring
  tout := by
    change p.r.rate * (n * p.t) = ∑ q ∈ p.r.E, n * p.γ q
    rw [← Finset.mul_sum, hp.total]; ring
  coord z := by
    obtain ⟨v,h⟩ := p.site_scale B z
    change p.r.rate • (p.config B .mid).sites z =
      ∑ q ∈ p.r.E, (p.config B (.meas q)).sites z
    simp only [h,scale, ← Finset.sum_smul, hp.total, mul_smul]
  total := by
    filter_upwards [hp.cash_total B k n f d] with z hz
    intro _ i b a _
    exact le_of_eq (hz i b a)

/-- Credits for literal interpolation imply an exact blend of the raw
implementations. -/
lemma raw_blend {N : Type} {f : Oscillator.Frame s} {X : Framed f N}
    {R : Regulator X.samples} [R.Law] (hp : p.Valid) (tr : Transfer X R)
    (a : Apt N) (B : Band) (k n : ℕ) {q : Nat.Primes}
    (hc : ∀ d : Layout I J W,
      Credits f p.r.E q K (d.matrix f (step k) p.tape) (p.bill f B k n d))
    (i : X.sample q) :
    (X.fixed q i).D.Blend (.pair p.w ⟨hp.w_pos.le,hp.w_lt.le⟩)
      (p.raw X a B k n .mid q i)
      (fun b => if b then R.draw p.r (X.samples.mix fun z =>
        p.raw X a B k n (.meas z)) q i else p.raw X a B k n .left q i) := by
  rw [p.raw_eq]
  apply Scene.Blend.iSup_left

  intro d
  refine ((hp.split f B k n d).blend hp.δ_pos _ tr (hc d) i a).mono le_rfl ?_
  rintro (_|_)
  · exact p.cap_le X a B k n d .left q i
  · simp only [↓reduceIte]
    refine R.draw_mono p.r (fun z _ => ?_) q i
    exact p.cap_le X a B k n d (.meas z) z

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
