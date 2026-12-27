module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Excision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.TesterAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Pulse.API


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Common Raw P4 Filter Real Topology
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes} {M : FRep (GalS ℚ S)}

section

variable {q : Place ℚ}

/-- Test with a pulse that fits the horizon, and take ε to zero. -/
lemma cap (k : ℕ) (hk : 3 ≤ k) (mem : q ∈ Splaces ℚ S)
    (h : LaurentOK C M q (k-1 : ℤ))
    (P : Pulse) (fit : 2*P.U < Node.reach S) :
    extra C M k ≤ log (Nat.card M.obj) * (if k = 3 then P.error else 0) := by
  obtain ⟨J, j⟩ := exists_room C k
  obtain ⟨T, b⟩ := price C M ⟨q, mem⟩ P fit J j.live k (by have := j.le; omega)
  refine ge_of_tendsto ((P.limit_bill k hk T).const_mul _) ?_
  filter_upwards [b] with ε b
  obtain ⟨D, X, ρ, fin, le, test⟩ := b
  have w : Wide C J (↑k-1+1) := by
    exact ⟨j.live, by have := j.le; omega⟩
  have a := (ticket D ⟨q, mem⟩ h w ρ test fin).trans le
  rw [sub_add_cancel,mul_assoc,mul_comm _ D.volume] at a
  exact (le_of_mul_le_mul_left a D.volume_pos)

/-- Above degree three, with Laurent comparison at one place,
comparison cokernel in this degree vanishes. -/
theorem cap_high {k : ℤ} (hk : 3 < k) (mem : q ∈ Splaces ℚ S)
    (h : LaurentOK C M q (k-1)) : extra C M k = 0 := by
  lift k to ℕ using (by omega)
  obtain ⟨P, fit⟩ := Pulse.small _ (Node.reach_pos S)
  have a := cap k (by omega) mem h P fit
  rw [ite_eq_right (by omega),mul_zero] at a
  exact le_antisymm a (extra_nonneg ..)


/-- `Fee L t`: in degree three the normalized cokernel length is at
most that factor t times log-cardinality, whenever we have Laurent
comparison at one place and include enough primes to pass L. -/
def Fee (L t : ℝ) : Prop :=
  ∀ {C S} {M : FRep (GalS ℚ S)} {q : Place ℚ}, q ∈ Splaces ℚ S →
    LaurentOK C M q 2 → L < Node.reach S → extra C M 3 ≤ log (Nat.card M.obj) * t

lemma fee {L t : ℝ} (P : Pulse) (fit : 2*P.U = L) (b : P.error ≤ t) : Fee L t := by
  intro C S M q mem h s
  have a := cap 3 le_rfl mem h P (fit.trans_lt s)
  rw [ite_eq_left rfl] at a
  exact a.trans (mul_le_mul_of_nonneg_left b (Real.log_nonneg (by
    exact_mod_cast Nat.card_pos (α := M.obj))))

theorem fee_rate : ∃ B : ℝ, ∀ᶠ Y : ℝ in atTop,
    Fee (log Y) (exp (-2*π*Y+B*log Y)) := by
  obtain ⟨B, h⟩ := Pulse.rate
  exact ⟨B, h.mono fun _ ⟨P,fit,b⟩ => fee P fit b⟩

theorem fee_tolerance : ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    Fee (log (B*(1+log (1/δ)))) δ := by
  obtain ⟨B,pos,h⟩ := Pulse.tolerance
  exact ⟨B,pos,fun δ a b => let ⟨P,f,t⟩ := h δ a b; fee P f t⟩

private lemma fades (B : ℝ) : Tendsto (fun Y => exp (-2*π*Y+B*log Y)) atTop (𝓝 0) := by
  refine tendsto_exp_atBot.comp ?_
  have r : Tendsto (fun Y : ℝ => B * (log Y / Y)) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul B
  refine tendsto_atBot_mono' _ ?_ (tendsto_id.atTop_mul_const_of_neg
    (neg_neg_of_pos Real.pi_pos))
  filter_upwards [r.eventually_lt_const pi_pos, eventually_gt_atTop (0:ℝ)] with Y h y
  rw [← mul_div_assoc, div_lt_iff₀ y] at h
  simp only [id_eq]
  linarith

variable {U : Finset Nat.Primes} {k : ℤ}

lemma Discs.weigh (h : Discs C M) (e : S ⊆ U) (hk : 3 ≤ k) :
    score C M k = extra C (inflateRep e M) k := by
  obtain ⟨_,w⟩ := h.enlarge e
  rw [← w.same]
  exact score_eq C (h.inflate e).adm hk

theorem Discs.silent (h : Discs C M) (hk : 3 ≤ k)
    (g : LaurentOK C M q (k-1)) : score C M k = 0 := by
  obtain ⟨T,e,mem⟩ : ∃ T, S ⊆ T ∧ q ∈ Splaces ℚ T := by
    cases q with
    | finite q => exact ⟨_,Finset.subset_insert q.p S, Finset.mem_insert_self ..⟩
    | infinite q => exact ⟨S,le_rfl,trivial⟩
  rcases lt_or_eq_of_le hk with hk'|rfl
  · exact (h.weigh e hk).trans (cap_high hk' mem (g.inflate e))
  refine le_antisymm ?_ (add_nonneg (extra_nonneg ..) (SharedCat.flen_nonneg _))
  obtain ⟨B,b⟩ := fee_rate
  have lim := (fades B).const_mul (log (Nat.card M.obj))
  rw [mul_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [b] with Y charge
  obtain ⟨U,s,r⟩ := Node.exists_reach T (log Y+1)
  rw [h.weigh (e.trans s) hk]
  exact charge (Splaces_mono s mem) (g.inflate _) (lt_of_lt_of_le (lt_add_one _) r)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
