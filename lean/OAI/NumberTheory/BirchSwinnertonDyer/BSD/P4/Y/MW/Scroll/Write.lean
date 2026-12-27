module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Scroll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues

/-!
# Writing a global section column
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter
open scoped Classical

variable {M : Dyad} {g : Pipe M} {I : Type} {R : Grid M Ω I}
variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

namespace Scroll

variable (s : Scroll g R) (F : Level)

def extra (g : Pipe M) (R : Grid M Ω I) (S : ℕ) (i : I) : g.P.HMon S → Ω :=
  g.P.taylor (g.pts (R.p i + rest Ω)) S 1 0

/-- `F` contains all the data for the linear equations, at all powers. -/
structure Ink : Prop where
  row_mem (S i j u) : s.row S i j u ∈ F.toIntermediateField
  extra_mem (S i u) : extra g R S i u ∈ F.toIntermediateField

lemma hasInk [Fintype I] : ∃ F, s.Ink F := by
  have h : ∀ᶠ F : Level in atTop, ∀ i S u, extra g R S i u ∈ F.toIntermediateField := by
    refine eventually_all.mpr fun i => ?_
    let p := g.pts (R.p i + rest Ω)
    filter_upwards [Level.eventually_mem (g.P.tX p).constantCoeff,
      Level.eventually_mem (g.P.tY p).constantCoeff,
      Level.eventually_mem_all (fun k => (g.P.tGen p k).constantCoeff)] with F x y t S u
    change PowerSeries.coeff 0 (g.P.term p u.val) ∈ _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PencilData.term, map_mul, map_mul,
        map_pow, map_pow]
    exact mul_mem (mul_mem (t _) (pow_mem x _)) (pow_mem y _)
  obtain ⟨F, row, h⟩ := (s.field.and h).exists
  exact ⟨F, row, fun S i => h i S⟩

variable (S : ℕ) (w : I → ℕ)

/-- The system (square in use) defining the output column for input `i, j`.
At `i` we make **no** requirement on the very last reading. -/
structure Writes {L : Type} [Field L] (e : Ω →+* L)
    (i : I) (j : ℕ) (y : g.P.HMon S → L) : Prop where
  own (k) : k < 2*w i - 1 →
    ∑ u, e (s.row S i k u) * y u = if k = j then 1 else 0
  other (i') : i' ≠ i → ∀ k, k < 2*w i' →
    ∑ u, e (s.row S i' k u) * y u = 0
  rest : ∑ u, e (extra g R S i u) * y u = 0

/-- The global output column. We can use this definition everywhere;
where local data is available, it solves the system. -/
def column (i : I) (j : ℕ) : g.P.HMon S → Ω :=
  Classical.epsilon (fun y =>
    s.Writes S w (RingHom.id Ω) i j y ∧ ∀ u, y u ∈ F.toIntermediateField)

variable {s F S w}
section
variable {L : Type} [Field L] {i : I} {j : ℕ}

lemma Writes.map {y} (h : s.Writes S w (RingHom.id Ω) i j y)
    (e : Ω →+* L) : s.Writes S w e i j (e ∘ y) where
  own k hk := by simpa [apply_ite e] using congrArg e (h.own k hk)
  other a ne k hk := by simpa using congrArg e (h.other a ne k hk)
  rest := by simpa using congrArg e h.rest

private lemma projection (e : Ω →+* L) (F : Level) :
    ∃ ρ : L →+ Ω, (∀ z, ρ z ∈ F.toIntermediateField) ∧ ρ 1 = 1 ∧
      ∀ a ∈ F.toIntermediateField, ∀ z, ρ (e a * z) = a * ρ z := by
  let := (e.comp (algebraMap F Ω)).toAlgebra
  obtain ⟨p, hp⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  refine ⟨(algebraMap F Ω).toAddMonoidHom.comp p.toAddMonoidHom,
    fun z => (p z).property, ?_, ?_⟩
  · change (p 1 : Ω) = 1
    have : p 1 = 1 := by simpa using LinearMap.congr_fun hp 1
    rw [this]
    rfl
  · intro a ha z
    let x : F := ⟨a, ha⟩
    change (p (algebraMap F L x * z) : Ω) = _
    rw [← Algebra.smul_def, map_smul]
    rfl

lemma Writes.descends {e : Ω →+* L} {y} (h : s.Writes S w e i j y)
    (ink : s.Ink F) :
    s.Writes S w (RingHom.id Ω) i j (s.column F S w i j) ∧
    ∀ u, s.column F S w i j u ∈ F.toIntermediateField := by
  obtain ⟨ρ, mem, one, mul⟩ := projection e F
  refine Classical.epsilon_spec (p := fun y' =>
    s.Writes S w (RingHom.id Ω) i j y' ∧ ∀ u, y' u ∈ F.toIntermediateField) ?_
  refine ⟨ρ ∘ y, ⟨?_, ?_, ?_⟩, fun _ => mem _⟩
  · intro k hk
    simpa [mul _ (ink.row_mem ..), apply_ite ρ, one] using congrArg ρ (h.own k hk)
  · intro a ha k hk
    simpa [mul _ (ink.row_mem ..)] using congrArg ρ (h.other a ha k hk)
  · simpa [mul _ (ink.extra_mem ..)] using congrArg ρ h.rest

end

/-! ## A local snapshot -/

variable [Fintype I]

/-- A disc with budgets including change from disc coordinate to global coordinate. -/
structure Ticket (M : Dyad) (D : Bud K) (b C : ℝ) : Prop where
  disc : D.Disc M b
  bc : b ≤ C
  low : C⁻¹ ≤ ‖M.m * D.δ‖
  high : ‖M.m * D.δ‖ ≤ C

variable (s S w)

/-- All data in force at one power and venue.
This is the configuration where the global scroll plays. -/
structure Live (e : Ω →+* K) (C : ℝ) where
  D : Bud K
  b : ℝ
  ticket : Ticket M D b C
  tall : ‖D.δ‖⁻¹ ≤ C^S
  room : IsUltrametricDist K ∨ 8 * (S:ℝ) ≤ C^S
  positive (i) : 0 < w i
  stable : (R.map e).Stable D b C S w
  lens : g.Lens e C S
  scale (i : I) (j : ℕ) : K
  norm (i j) : ‖scale i j‖ = ‖M.m * D.δ‖^j
  read (i j f) :
    Pad.note D (R.map e) i j (lens.view f) =
      scale i j * ∑ u, e (s.row S i j u) * f u

variable {s S w} {e : Ω →+* K} {C : ℝ}

namespace Live

lemma obtain {D : Bud K} {b} (ticket : Ticket M D b C)
    (tall : ‖D.δ‖⁻¹ ≤ C^S) (room : IsUltrametricDist K ∨ 8 * (S:ℝ) ≤ C^S)
    (vis : s.Visible e C S)
    (positive : ∀ i, 0 < w i)
    (stable : (R.map e).Stable D b C S w) :
    Nonempty (s.Live S w e C) := by
  obtain ⟨l, h⟩ := vis
  choose γ η hγ hη read using h D
  exact ⟨D, b, ticket, tall, room, positive, stable, l, fun i j => γ i * η i ^ j,
    fun i j => by rw [norm_mul, norm_pow, hγ, hη, one_mul], read⟩

variable (H : s.Live S w e C)
include H

lemma one : 1 < C := H.ticket.disc.one_lt.trans_le H.ticket.bc
lemma pos : 0 < C := zero_lt_one.trans H.one
lemma depth (i) : 2*w i ≤ 8*S := by have := H.stable.bound i; omega

lemma ne (i j) : H.scale i j ≠ 0 :=
  norm_pos_iff.mp (H.norm i j ▸ pow_pos ((inv_pos.mpr H.pos).trans_le H.ticket.low) _)

lemma loud (i j) (hj : j < 2*w i) : ‖H.scale i j‖ ≤ (C^S)^8 := by
  rw [H.norm, ← pow_mul, mul_comm S]
  exact (pow_le_pow_left₀ (norm_nonneg _) H.ticket.high _).trans
    (pow_le_pow_right₀ H.one.le (hj.le.trans (H.depth i)))

lemma loud_inv (i j) (hj : j < 2*w i) : ‖H.scale i j‖⁻¹ ≤ (C^S)^8 := by
  rw [H.norm, ← inv_pow, ← pow_mul, mul_comm S]
  exact (pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ H.pos H.ticket.low) _).trans
    (pow_le_pow_right₀ H.one.le (hj.le.trans (H.depth i)))

lemma at_rest (i : I) (y) :
    1 ≤ (H.lens.view y).order ((R.map e).p i + rest K) ↔
      ∑ u, e (extra g R S i u) * y u = 0 := by
  have h := H.lens.order (R.p i + rest Ω) 1 y
  rw [Nat.cast_one, map_add, lift_rest] at h
  refine h.trans ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  exact h

variable {i : I} {j : ℕ}

lemma own (y) :
    (∀ k, k < 2*w i - 1 →
      ∑ u, e (s.row S i k u) * y u = if k = j then 1 else 0) ↔
    ∀ k, k < 2*w i - 1 →
      Pad.note H.D (R.map e) i k (H.lens.view y) = if k = j then H.scale i k else 0 := by
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [H.read]
  split <;> simp [H.ne]

lemma at_point (y) (i) (n : ℕ) :
    (n : ℕ∞) ≤ (H.lens.view y).order ((R.map e).p i) ↔
    ∀ k, k < n → ∑ u, e (s.row S i k u) * y u = 0 := by
  rw [Pad.order_iff H.D]
  simp [H.read, H.ne]

lemma unique {y z} (hy : s.Writes S w e i j y) (hz : s.Writes S w e i j z) :
    y = z := by
  rw [← sub_eq_zero]
  apply H.lens.view.injective
  rw [map_zero]
  refine Pad.quietRest H.stable i (H.positive _) _ ((H.at_point ..).mpr ?_)
    (fun a ha => (H.at_point ..).mpr ?_) ((H.at_rest ..).mpr ?_)
  · intro k hk
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hy.own k hk, hz.own k hk, sub_self]
  · intro k hk
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hy.other a ha k hk, hz.other a ha k hk, sub_self]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hy.rest, hz.rest, sub_self]

lemma fill (i j) : ∃ y, s.Writes S w e i j y ∧ ‖y‖ ≤ (C^S)^60 := by
  obtain ⟨f, own, other, rest, cost⟩ :=
    Pad.fill H.ticket.disc H.ticket.bc H.stable H.tall H.room i (2*w i - 1)
      (by have := H.positive i; omega)
  let x (k : Fin (2*w i - 1)) := if k.val = j then H.scale i k.val else 0
  obtain ⟨y, ey⟩ := H.lens.view.surjective (f x)
  refine ⟨y, ⟨(H.own y).mpr ?_, fun a ha => (H.at_point ..).mp ?_, (H.at_rest ..).mp ?_⟩, ?_⟩
  · rw [ey]; exact fun k hk => own x ⟨k, hk⟩
  · rw [ey]; exact other x a ha
  · rw [ey]; exact rest x
  · have := H.pos
    have bound k : ‖x k‖ ≤ (C^S)^8 := by
      unfold x
      split
      · exact H.loud _ _ (by omega)
      · rw [norm_zero]; positivity
    have h := cost x _ (by positivity) bound
    rw [← ey] at h
    exact (H.lens.back h).trans (le_of_eq (by ring))

lemma written (ink : s.Ink F) (i j) :
    s.Writes S w (RingHom.id Ω) i j (s.column F S w i j) ∧
    ∀ u, s.column F S w i j u ∈ F.toIntermediateField := by
  obtain ⟨_, h, -⟩ := H.fill i j
  exact h.descends ink

lemma column_price (ink : s.Ink F) (i j u) :
    ‖e (s.column F S w i j u)‖ ≤ (C^S)^60 := by
  obtain ⟨y, h, bound⟩ := H.fill i j
  rw [H.unique h ((H.written ink i j).1.map e)] at bound
  exact (norm_le_pi_norm _ u).trans bound

lemma row_price (i j) (hj : j < 2*w i) (u) :
    ‖e (s.row S i j u)‖ ≤ (C^S)^13 := by
  have := H.pos
  let f : g.P.HMon S → K := Pi.single u 1
  have n : ‖f‖ = 1 := (Pi.norm_single _).trans (norm_one)
  have h := Pad.note_cost (R := R.map e) (i := i) H.ticket.disc
    (q := 1) (by simp) (fun _ _ => H.lens.forward f _) j
  rw [norm_one, one_pow, mul_one, H.read, norm_mul, n, mul_one] at h
  have ef : ∑ v, e (s.row S i j v) * f v = e (s.row S i j u) := by
    simp [f, Pi.single_apply]
  rw [ef] at h
  calc
    _ ≤ ‖H.scale i j‖⁻¹ * ((C^4)^S * H.b^S) :=
      (le_inv_mul_iff₀ (norm_pos_iff.mpr (H.ne i j))).mpr h
    _ ≤ (C^S)^8 * ((C^4)^S * C^S) := by
      have := H.ticket.bc
      have := zero_lt_one.trans H.ticket.disc.one_lt
      gcongr
      exact H.loud_inv i j hj
    _ = _ := by ring

end Live
end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
