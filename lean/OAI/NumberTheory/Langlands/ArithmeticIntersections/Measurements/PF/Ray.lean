module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
import OAI.NumberTheory.Langlands.Tensor.Dilate

/-!
# Homogeneity of the generic sensor price, extended by suprema
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

variable {N L I : Type} [Finite L]

namespace Samples

lemma mul_iSup {S : Samples N} (x : S.Pack L) (y : I → S.Pack L) :
    x * (⨆ i, y i) = ⨆ i, x * y i := by
  funext p j
  simp only [Pi.mul_apply, iSup_apply, Probe.mul_iSup]

lemma iSup_mul {S : Samples N} (x : I → S.Pack L) (y : S.Pack L) :
    (⨆ i, x i) * y = ⨆ i, x i * y := by
  simp_rw [mul_comm _ y, mul_iSup]

lemma price_iSup (S : Samples N) (x : I → S.Pack L) :
    S.price (⨆ i, x i) = ⨆ i, S.price (x i) := by
  simp only [price, iSup_apply, Probe.price_iSup]
  conv_lhs =>
    enter [1, p]
    rw [iSup_comm]
  rw [iSup_comm]

end Samples

namespace Wide

variable [VerticalSystem] [Nontrivial N]

/-- Families of packs represented at all positive scales by a supremum of batches. -/
def Ray (S : Samples N) (f : ℝ → S.Pack L) :=
  ∃ (I : Type) (b : I → Batch N L), (∀ i, (b i).Valid) ∧
    ∀ t, 0 < t → f t = ⨆ i, ∏ g, ((b i).r g).grow S t

namespace Ray
variable {S : Samples N} {f g : ℝ → S.Pack L}

lemma of_cluster {r : Cluster N L} (hr : r.Valid) : Ray S (r.grow S) :=
  ⟨Unit, fun _ => { G := Unit, r := fun _ => r },
    fun _ _ => hr, by simp⟩

lemma one : Ray S (fun _ => (1 : S.Pack L)) :=
  ⟨Unit, fun _ => { G := Empty, r := Empty.elim },
    fun _ i => Empty.elim i, by simp⟩

lemma congr (hf : Ray S f) (h : ∀ t, 0 < t → f t = g t) : Ray S g := by
  obtain ⟨J, b, hb, he⟩ := hf
  exact ⟨J, b, hb, fun t ht => (h t ht).symm.trans (he t ht)⟩

lemma mul (hf : Ray S f) (hg : Ray S g) : Ray S (fun t => f t * g t) := by
  obtain ⟨J, b, hb, he⟩ := hf
  obtain ⟨K, c, hc, he'⟩ := hg
  refine ⟨J × K, fun i =>
    { G := (b i.1).G ⊕ (c i.2).G, r := Sum.elim (b i.1).r (c i.2).r },
      fun i => Sum.rec (hb i.1) (hc i.2), fun t ht => ?_⟩
  change f t * g t = _
  rw [he t ht, he' t ht, Samples.iSup_mul]
  simp only [Samples.mul_iSup, iSup_prod,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma prod (A : Finset I) {p : I → ℝ → S.Pack L}
    (hp : ∀ i, Ray S (p i)) :
    Ray S (fun t => ∏ i ∈ A, p i t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using one
  | insert i _ hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hp i).mul ih

lemma iSup {p : I → ℝ → S.Pack L}
    (hp : ∀ i, Ray S (p i)) :
    Ray S (fun t => ⨆ i, p i t) := by
  choose J b hb he using hp
  exact ⟨Sigma J, fun i => b i.1 i.2, fun i => hb i.1 i.2, fun t ht => by
    simp only [he _ t ht, iSup_sigma]⟩

open Arith

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {X : Roster B N} {T : Station X}

/-- Scaling the whole configuration: background and any family of sensor readings
in the ray hull. -/
theorem homogeneous (h : Results T) {x : Play B N L} (hx : x.Integral)
    {z : ℝ → T.samples.Pack L} (hz : Ray T.samples z) {t : ℝ} (ht : 0 < t) :
    T.samples.price (T.play x t * z t) =
      (t : EReal) * T.samples.price (T.render x * z 1) := by
  obtain ⟨J, b, hb, he⟩ := hz
  rw [he _ ht, he _ zero_lt_one, Samples.mul_iSup, Samples.mul_iSup, Samples.price_iSup,
    Samples.price_iSup, Tensor.ereal_mul_iSup ht]
  refine iSup_congr fun i => ((h.comparison _ _ (hb i) hx).homogeneous ht).trans ?_
  simp [Batch.P, Batch.here, Batch.support, Cluster.support, Cluster.grow]

end Ray
end Wide
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
