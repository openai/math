module

public import OAI.NumberTheory.EllipticRank.LEX.Entropy

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow LEX LEX.Env Filter
variable {E : LEX.Env}

private lemma rows (s : List E.Row) (κ : Clock) (h : ∀ i < s.length, κ i = 0) :
    (tapsAt s κ).stamp 0 = tapsAt s κ ∧ feesAt s κ = 0 := by
  induction s generalizing κ with
  | nil => exact ⟨rfl,rfl⟩
  | cons r s ih =>
    specialize ih κ.rest fun i l => h (i+1) (by simpa using l)
    rw [tapsAt,feesAt,show κ.now = 0 from h 0 (by simp), Test.add_stamp,ih.1,ih.2]
    simp

private lemma stamp (c : E.Chart) (A T : Exact E.Ω) :
    c.q none 0 (T + A.stamp 0) ≤ c.q none 0 T := by
  induction A using Test.induction with
  | zero => simp
  | step r S ih =>
    rw [add_comm _ S,Test.add_stamp,← add_assoc]
    apply le_trans _ ih
    rcases r with ⟨d,(_|⟨⟨⟩⟩),f⟩
    simpa using! c.cap none 0 f (T + S.stamp 0) le_rfl

lemma recede {α : Type} {f : E.Ω → α} {b : ℝ}
    (q : ∀ᶠ c in E.charts, ∃ z : ℝ, c.inc none 0 z (tap f 1) ≤ b)
    {τ : E.Trace} {X : Exact E.Ω}
    (g : τ.Good X) (h : τ.Live X f) :
    τ.H X f ≤ b := by
  let T := X.stamp 0 + tap f 1
  have m : τ.Good T := g.read h 1
  obtain ⟨c,⟨z,u⟩,lim,base⟩ := (q.and (m.cold.limit.and m.cold.base)).exists
  let κ : Clock := fun i => if i = τ.rows.length + 1 then z else 0
  have step : τ.bill c none T κ ≤ b := by
    obtain ⟨a,d⟩ := rows τ.rows κ (fun _ l => ite_eq_right (by omega))
    rw [Trace.bill,Trace.fee,Trace.credit,show τ.w κ = 0 from ite_eq_right (by omega),
      show τ.z κ = z from ite_eq_left rfl, d, zero_mul, zero_add, sub_zero, add_zero]
    apply le_trans _ u
    simp only [Chart.inc,T,mul_zero,neg_zero,Trace.frozen]
    have v := stamp c (tapsAt τ.rows κ + X) (c.lead 0 z + tap f 1)
    rw [Test.add_stamp,a] at v
    simpa [add_assoc,add_comm,add_left_comm] using v

  suffices τ.q none T ≤ 0 + b by simpa using! this
  apply le_of_tendsto_of_tendsto lim ((base.comp (τ.far_sub κ)).add_const b)
  refine .of_forall fun y => ?_
  have k : (T.stamp 0).Stitch T T := by simpa using T.stitch_dil 0 1
  exact (sub_add_cancel y κ ▸ τ.bill_stitch c none k (y-κ) κ).trans (add_le_add le_rfl step)

variable {c : E.Chart} {z : ℝ}

private lemma recede_spot (g : c.Sound) (hz : 0 ≤ z)
    (T : Exact E.Ω) (s : Finset E.Spot) (m : s ⊆ c) :
    c.q none 0 (T + ∑ p ∈ s, p.lead 0 z) ≤ c.q none 0 T + ∑ p ∈ s, p.tax 0 z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s n ih =>
    have hp : p ∈ c := m (by simp)
    let X := T + ∑ a ∈ s, a.lead 0 z
    rw [Finset.sum_insert n,Finset.sum_insert n,
      add_comm (p.lead ..),add_comm (p.tax ..),← add_assoc,← add_assoc]
    refine le_trans ?_ (add_le_add (ih ((Finset.subset_insert ..).trans m)) le_rfl)
    change c.q none 0 (X + p.lead 0 z) ≤ c.q none 0 X + p.tax 0 z
    cases p with
    | root r => simpa [Spot.lead,Spot.tax] using c.cap none 0 r.sym X le_rfl
    | key a =>
      obtain ⟨l,u⟩ := g a hp
      have cap : c.e a.res ≤ a.e :=
        mul_le_mul_of_nonneg_right (l.capacity c u hp) (div_pos E.D_pos E.Z_pos).le
      apply (c.cap none 0 a.res X hz).trans
      simpa [Spot.tax] using mul_le_mul_of_nonneg_left cap hz

lemma recede_key {α : Type} {f : E.Ω → α} {b : ℝ}
    (q : ∀ᶠ c in E.charts, ∃ a : E.Key, Spot.key a ∈ c ∧ ∃ z : ℝ, 0 ≤ z ∧
      c.ctx.Q none 0 (Test.exact 1 (f ∘ c.emb) + Test.exact z (a.res ∘ c.emb)) ≤
        b + z * (E.pad a.kind).reel.e)
    {τ : E.Trace} {X : Exact E.Ω}
    (g : τ.Good X) (h : τ.Live X f) :
    τ.H X f ≤ b * (E.D / E.Z) := by
  classical
  refine recede ?_ g h
  filter_upwards [q, eventually_sound] with c hc m
  obtain ⟨a,n,z,hz,j⟩ := hc
  have cost : c.q none 0 (tap f 1 + tap a.res z) ≤
      b * (E.D / E.Z) + (Spot.key a).tax 0 z := by
    rw [Chart.q, mul_zero, ← Test.pull_dil]
    have e := Kit.cold_scale c.ctx 0 ((tap f 1 + tap a.res z).pull c.emb) E.D_pos.le
    rw [smul_zero] at e
    rw [← Test.dil] at e
    change c.ctx.Q none 0 _ / _ ≤ _
    rw [e,Test.add_pull,Test.exact_pull,Test.exact_pull]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j E.D_pos.le) E.Z_pos.le).trans ?_
    change _ ≤ _ + (z + 2 * 0) * ((E.pad a.kind).reel.e * (E.D/E.Z))
    exact le_of_eq (by ring)
  refine ⟨z,?_⟩
  have k := (recede_spot m hz (tap f 1 + (Spot.key a).lead 0 z)
    _ (Finset.erase_subset (Spot.key a) c)).trans (add_le_add cost le_rfl)
  rw [add_assoc, Finset.add_sum_erase _ _ n, add_assoc, Finset.add_sum_erase _ _ n,
    add_comm (tap f 1)] at k
  simpa [Chart.inc, Chart.lead, Chart.tax, sub_le_iff_le_add] using k

end OAI.NumberTheory.EllipticRank.ANG
