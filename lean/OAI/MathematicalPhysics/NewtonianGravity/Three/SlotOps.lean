module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotSpec
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge

/-!
# Changing the exponent in a slot spec; padding with empty slots
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two.Final Filter Asymptotics

variable {D : Dim}

namespace Slot

variable {I : D.Idx} {K : D.Env}

private lemma Valid.false_of_empty {m : Move D.d} {a : D.Args} {r : ℝ}
    (h : Valid I K r m a) (he : m.dom = ∅) : False := by
  have := h.loc
  rw [he, Metric.thickening_empty] at this
  exact this

end Slot

namespace SlotSpec

section Helpers

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter ι} {x : ι → E} {b : ι → ℝ} {f : ι → E → F}

private lemma lpow {u v : ℝ} (h : u ≤ v) {n : ℕ} :
    scaleL n ^ u ≤ scaleL n ^ v :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) h

private lemma order {u v : ℝ} (hu : u ≤ v) {n : ι → ℕ} :
    (fun i => scaleL (n i) ^ u) =O[l] (fun i => scaleL (n i) ^ v) :=
  isBigO_of_le _ fun _ => by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact lpow hu

private lemma vac {w} (hf : ∀ᶠ _ in l, False) : AEst l x b f w :=
  ⟨hf.mono (fun _ => False.elim), 1, zero_lt_one, 1, zero_lt_one,
   hf.mono (fun _ => False.elim)⟩

private lemma test {u v : ℝ} {I : D.Idx} {K m n} {a : ι → E → D.Args}
    (h : Slot.Test v I K m l n x b a) (hu : u ≤ v) : Slot.Test u I K m l n x b a where
  tendsto := h.tendsto
  valid := h.valid.mono fun _ hi => hi.mono (lpow (neg_le_neg hu))
  env := h.env
  field := h.field.mono (order (neg_le_neg hu))
  loc := h.loc.mono (order (neg_le_neg hu))

end Helpers

variable {k : Knobs} {u : ℝ} {I : D.Idx} {src dst : ℕ → Crossing D}
  {m : ℕ → Move D.d} {r : ℕ → Realization D}

/-- A larger exponent gives narrower tubes and looser bounds. -/
public lemma weaken {v : ℝ} (h : SlotSpec k u I src dst m r) (hu : u ≤ v) :
    SlotSpec k v I src dst m r where
  good hK := (h.good hK).mono fun _ hn => hn.weaken (lpow (neg_le_neg hu)) (lpow hu)
  est hK := fun ha => by
    have w := h.est hK (test ha hu)
    exact ⟨w.1.mono (order hu), w.2.mono (order hu)⟩
  error hK := fun ha hp => (h.error hK (test ha hu) hp).mono (order (sub_le_sub hu le_rfl))
  emb hK := fun ha hp => (h.emb hK (test ha hu) hp).mono (order (add_le_add hu le_rfl))
  harmonic j hj :=
    (h.harmonic j hj).mono fun _ hn x hx =>
      ((hn x (Metric.thickening_mono (lpow (neg_le_neg hu)) _ hx)).shrink
        (lpow (neg_le_neg hu))).mono
        (lpow (mul_le_mul_of_nonneg_right hu (add_nonneg (Nat.cast_nonneg _) zero_le_one)))
  predict hK :=
    (h.predict hK).restrict <| .of_forall fun _ _ _ _ hq => ⟨hq.1.mono (lpow (neg_le_neg hu)), hq.2⟩

/-- For padding an interface with unused slots. -/
public lemma empty (h : SlotSpec k u I src dst m r) {p : ℕ → Move D.d}
    (he : ∀ n, (p n).dom = ∅) : SlotSpec k u I src dst p r where
  good _ := Eventually.of_forall fun n => {
    point := fun ha => (ha.false_of_empty (he n)).elim
    equivariant := fun _ => fun ha _ => (ha.false_of_empty (he n)).elim
  }
  est _ := fun ha => by
    have hf := ha.valid.mono fun _ hi => hi.false_of_empty (he _)
    exact ⟨vac hf, vac hf⟩
  error _ := fun ha _ => vac (ha.valid.mono fun _ hi => hi.false_of_empty (he _))
  emb _ := fun ha _ => vac (ha.valid.mono fun _ hi => hi.false_of_empty (he _))
  harmonic _ _ := Eventually.of_forall fun n _ hx => by
    rw [he, Metric.thickening_empty] at hx
    exact hx.elim
  predict hK := (h.predict hK).restrict <| .of_forall fun _ _ _ _ hq => (hq.1.false_of_empty (he _)).elim

end SlotSpec
end OAI.MathematicalPhysics.NewtonianGravity.Three
