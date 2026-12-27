module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Paddle

/-!
# Long relays at nominal width

On a shared basin, the sequence of ordinary axes used by the
recurrence does not depend on horizon. The auxiliary axes used
here are also shared across horizons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Basin
open P5.Long

variable (B : Basin)

/-- Extra live axes. -/
def relayExtras := B.model.axes \ insert B.spare (Set.range B.axis)

lemma not_countable_relayExtras : ¬ B.relayExtras.Countable := by
  classical
  intro c
  let w := insert B.spare (Set.range B.axis)
  have d : w.Countable := (Set.countable_range B.axis).insert B.spare
  apply B.model.not_countable_axes
  exact (c.union d).mono fun x hx =>
    if h : x ∈ w then Or.inr h else Or.inl ⟨hx,h⟩

def additional : ℕ ↪ B.relayExtras :=
  ⟨_,(increasing B.not_countable_relayExtras).choose_spec.injective⟩

lemma additional_ne (n i : ℕ) : (B.additional n).val ≠ B.axis i :=
  fun h => (B.additional n).property.2 (Set.mem_insert_of_mem _ ⟨i,h.symm⟩)


@[instance_reducible] def longFrame : Frame where
  axes := B.model.axes
  ordinary := B.axis
  probe := B.additional 0
  aux := ⟨fun j => B.additional (j+1),
    fun _ _ e => Nat.succ.inj (B.additional.injective (Subtype.ext e))⟩
  live := B.live
  live_probe := (B.additional 0).property.1
  live_aux j := (B.additional (j+1)).property.1
  ordinary_probe _ := (B.additional_ne _ _).symm
  aux_probe _ e := Nat.succ_ne_zero _ (B.additional.injective (Subtype.ext e))
  aux_ordinary _ _ := B.additional_ne _ _

@[instance_reducible] def long (h : Horizon) : Setting :=
  ⟨B.longFrame,h⟩

variable (h : Horizon)

lemma long_domain : (B.long h).domain = B.stars.Short (5*h.T) := rfl

lemma long_route : (B.long h).route =
    B.route (ℓ := 5*h.T) (q := B.stars.Short (5*h.T)) le_rfl :=
  rfl

@[simp] lemma long_toHorizon : (B.long h).toHorizon = h := rfl
@[simp] lemma long_toFrame : (B.long h).toFrame = B.longFrame := rfl
@[simp] lemma longFrame_axes : B.longFrame.axes = B.model.axes := rfl
@[simp] lemma longFrame_ordinary : B.longFrame.ordinary = B.axis := rfl

end BSD.P4.Basin


namespace BSD.P5.Long.Horizon

open P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

def prime : Nat.Primes := ⟨2,Nat.prime_two⟩

lemma log_prime : Real.log (prime.val : ℝ) ≤ 1 := by
  have eq : (prime.val : ℝ) = 2 := by norm_num [prime]
  rw [eq]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

variable {b : ℝ}

@[instance_reducible] def paddleAt (h : Horizon) (hb : b = b₀) (j : Job) : Paddle b :=
  ⟨h.W j, .finite prime, hb ▸ h.W_gap j⟩

abbrev paddle (h : Horizon) := h.paddleAt rfl

lemma paddle_allowed (h : Horizon) (hb : b = b₀) (j : Job)
    {S} (hs : Spaced (5*h.T) S) : (h.paddleAt hb j).Allowed S := by
  intro q eq
  have e : prime = q :=
    @Place.finite.inj ℚ _ _ _ prime q eq
  subst q
  exact hs.mem (log_prime.trans (by linarith [h.one_le]))

variable {I : Type} {v : I → ℝ} {H : I → Horizon}

lemma paddle_control (hb : b = b₀) (h : Lin v (fun i => (H i).T))
    (j : I → Job) :
    Paddle.Control v (fun i => (H i).paddleAt hb (j i)) where
  window := (W_controls H j).mono h
  size := ExpLin.const _ ((Place.finite prime : Place ℚ).size : ℝ)
  gap := (h.expLin.mul h.expLin).of_le' (by
    intro i
    change |(((H i).W (j i)).mass - b)⁻¹| ≤ _
    rw [hb,abs_of_pos (inv_pos.mpr (sub_pos.mpr ((H i).W_gap _)))]
    simpa [sq] using (H i).W_gap_inv (j i))


lemma paddle_priced (hb : b = b₀) (h : Lin v (fun i => (H i).T))
    (j : I → Option Job) :
    Paddle.Priced v (fun i => (j i).map ((H i).paddleAt hb)) := by
  refine Paddle.Priced.of_control (paddle_control hb h (fun i => (j i).getD .exit)) ?_
  intro i x hx
  cases e : j i <;> simp_all

end BSD.P5.Long.Horizon

end OAI.NumberTheory.BirchSwinnertonDyer
