module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
# Event schedule (`Drum`) and ramification budget (`Toll`)

Two accounting devices. The first clocks reductions at each event
place, spending a cost θ for each of two event types. The second
gives a ramification-friendly budget of credit with rules for what
it licenses, for exact or crude branch transfer.

Also some lemmas on rarity of bad sets on branches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2


variable {k : Knob} {s : Stage k} {K₀ K K' : Level} {p : Nat.Primes}

/-! ## Event schedule -/

/-- Some of the places of `K'` over `p` are event places, each of one of two types. -/
structure Drum (s : Stage k) (p : Nat.Primes) (K' : Level) where
  side : Pins K' p → Option Bool
  enough (b : Bool) : s.θ / s.P ≤ ∑ u with side u = some b, u.mass

namespace Drum

variable (d : Drum s p K')

/-- Event places. -/
abbrev Point := {u : Pins K' p // (d.side u).isSome}

def bit (i : d.Point) : Bool := (d.side i.1).get i.2

lemma side_val (i : d.Point) : d.side i.1 = some (d.bit i) :=
  (Option.some_get i.2).symm

def point (u : Pins K' p) {b : Bool} (h : d.side u = some b) : d.Point :=
  ⟨u, by simp [h]⟩

@[simp] lemma val_point (u : Pins K' p) {b : Bool} (h : d.side u = some b) :
    (d.point u h).1 = u := rfl

@[simp] lemma bit_point (u : Pins K' p) {b : Bool} (h : d.side u = some b) :
    d.bit (d.point u h) = b := by rw [← Option.some_inj, ← side_val, val_point, h]

def prob (b : Bool) : ℝ := ∑ u with d.side u = some b, u.mass

lemma enough' (b : Bool) : s.θ / s.P ≤ d.prob b := d.enough b

lemma prob_pos (b : Bool) : 0 < d.prob b :=
  lt_of_lt_of_le (by positivity) (d.enough' b)

lemma sum_mass (b : Bool) : ∑ i with d.bit i = b, i.1.mass = d.prob b := by
  unfold prob
  refine Finset.sum_bij (fun i _ => i.1) (fun i hi => ?_)
    (fun _ _ _ _ => Subtype.ext) (fun u hu => ?_) (fun _ _ => rfl)
  · simpa [side_val] using hi
  · let h := (Finset.mem_filter.mp hu).2
    exact ⟨d.point u h, by simp, rfl⟩

def len (i : d.Point) : ℝ := s.θ / d.prob (d.bit i)

lemma len_pos (i : d.Point) : 0 < d.len i :=
  div_pos s.θ_pos (d.prob_pos _)

lemma len_le (i : d.Point) : d.len i ≤ s.P := by
  rw [len, div_le_iff₀ (d.prob_pos _), mul_comm, ← div_le_iff₀ s.P_pos]
  exact d.enough' _

lemma sum_len (b : Bool) : ∑ i with d.bit i = b, i.1.mass * d.len i = s.θ := by
  calc
    _ = ∑ i with d.bit i = b, i.1.mass * (s.θ / d.prob b) :=
      Finset.sum_congr rfl fun i hi => by rw [len, (Finset.mem_filter.mp hi).2]
    _ = _ := by rw [← Finset.sum_mul, sum_mass, mul_div_cancel₀ _ (d.prob_pos _).ne']

end Drum

/-! ## Toll -/

/-- Credit for paying for branch transfer. `R u` is the ramification
depth at `u` (against the ordinary field), not yet multiplied by mass. -/
structure Toll (s : Stage k) (K' : Level) (R : Place K' → ℝ) (ι : Type) where
  credit : Place K' → ι → ℝ
  nonneg (u σ) : 0 ≤ credit u σ
  budget (σ : ι) (t : Finset (Place K')) :
    ∑ u ∈ t, K'.mass u * R u * credit u σ ≤ s.P ^ (1.05 : ℝ)

namespace Toll

variable {R : Place K' → ℝ} {ι : Type} (B : Toll s K' R ι)

/-- Active places: where we're not fully paying any issue. -/
def Active (u : Place K') (σ : ι) : Prop :=
  0 < R u ∧ B.credit u σ < 1

/-- Can transfer with an arc at speed depth `κ`. Two cases: rough
(control waste by huge `κ`; no orbit restriction) and precise. -/
def License (u : Place K') (σ : ι) (κ : ℝ) (small : Prop) : Prop :=
  (s.P ^ (-200 : ℝ) ≤ B.credit u σ ∧ κ = s.P ^ (900 : ℝ) ∧ R u ≤ s.P ^ (120 : ℝ)) ∨
  (s.P ^ (-4 * (k.u : ℝ)) ≤ B.credit u σ ∧ R u ≤ κ ∧ small)

variable {B} {u : Place K'} {σ : ι} {κ : ℝ} {small : Prop}

lemma License.depth (h : B.License u σ κ small) : R u ≤ κ := by
  rcases h with ⟨_, rfl, hr⟩ | ⟨_, hr, _⟩
  · exact hr.trans (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num))
  · exact hr

lemma License.pos (h : B.License u σ κ small) (ha : B.Active u σ) : 0 < κ :=
  ha.1.trans_le h.depth

lemma License.le_credit (h : B.License u σ κ small) :
    s.P ^ (-4 * (k.u : ℝ)) ≤ B.credit u σ := by
  rcases h with ⟨hc, _⟩ | ⟨hc, _⟩
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le ?_) hc
    have : (100 : ℝ) ≤ k.u := by exact_mod_cast le_trans (by decide) k.umin
    linarith
  · exact hc

lemma License.small_or (h : B.License u σ κ small) :
    small ∨ R u / κ ≤ s.P ^ (-500 : ℝ) * B.credit u σ := by
  rcases h with ⟨hc, rfl, hr⟩ | ⟨_, _, h⟩
  · right
    calc
      _ ≤ s.P ^ (120 : ℝ) / s.P ^ (900 : ℝ) :=
        div_le_div_of_nonneg_right hr (by positivity)
      _ ≤ s.P ^ (-500 : ℝ) * s.P ^ (-200 : ℝ) := by
        rw [← Real.rpow_sub s.P_pos, ← Real.rpow_add s.P_pos]
        exact Real.rpow_le_rpow_of_exponent_le s.one_lt_P.le (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  · exact .inl h

end Toll

/-! ## Rarity on branches -/

variable {b : Place ℚ}

namespace Fiber

lemma exists_move (v w : Fiber K b) : ∃ g : K.G, v.move g = w :=
  let ⟨g, hg⟩ := Place.exists_smul_eq (v.2.trans w.2.symm)
  ⟨g, Subtype.ext hg⟩

lemma sum_move_G (u : Fiber K b) (f : Fiber K b → ℝ) :
    ∑ g : K.G, f (u.move g) = K.degree * ∑ v, v.mass * f v := by
  have h (v : Fiber K b) : ∑ g : K.G, f (u.move g) = ∑ g : K.G, f (v.move g) := by
    obtain ⟨g₀, rfl⟩ := u.exists_move v
    simpa [← move_mul] using (Equiv.sum_comp (Equiv.mulRight g₀) (fun g => f (u.move g))).symm
  calc
    _ = ∑ v : Fiber K b, v.mass * ∑ g : K.G, f (u.move g) := by
      rw [← Finset.sum_mul, sum_mass, one_mul]
    _ = ∑ v : Fiber K b, v.mass * ∑ g : K.G, f (v.move g) :=
      Finset.sum_congr rfl fun v _ => by rw [h v]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_mass_move]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          K.card_G, nsmul_eq_mul, Finset.mul_sum]

end Fiber

namespace Branch

variable (h : K₀ ≤ K) [Fintype (Branch h)]

/-- The expectation over branches is at most `K₀.degree` × uniform expectation. -/
lemma sum_target_le (u : Fiber K b) (f : Fiber K b → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ σ : Branch h, f (σ.target u) ≤ Nat.card (Branch h) * (K₀.degree * ∑ v, v.mass * f v) := by
  let ι : Branch h ↪ K.G := ⟨color, fun _ _ h => Subtype.ext (inv_injective h)⟩
  calc
    _ = ∑ g ∈ Finset.univ.map ι, f (u.move g) := (Finset.sum_map _ ι _).symm
    _ ≤ ∑ g : K.G, f (u.move g) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hf _)
    _ = _ := by rw [Fiber.sum_move_G, ← card_mul_degree h, Nat.cast_mul, mul_assoc]

lemma count_target_le (u : Fiber K b) (bad : Fiber K b → Prop) [DecidablePred bad] :
    ((Finset.univ.filter (fun σ : Branch h => bad (σ.target u))).card : ℝ) ≤
      Nat.card (Branch h) * (K₀.degree * ∑ v with bad v, v.mass) := by
  simpa [mul_ite, ← Finset.sum_filter] using
    sum_target_le h u (fun v => if bad v then 1 else 0) (fun _ => by split <;> norm_num)

end Branch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
