module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Spent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Deep

/-! Fill a paid meter. Its price is its weight. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
open ArithmeticIntersections Arith Filter MeasureTheory
open scoped Ac Topology

variable {R S : Arith}

structure Captured (a : R.C → ℝ) (c : ℝ) : Prop extends Paid a c where
  cheap (ε : ℝ) : 0 < ε → ∃ f : Gauge R, f.Spent a ∧ f.mass ≤ c + ε

/-- An ideal realizing a meter. -/
structure Plug (i : Map R S) (a : R.C → ℝ) (c : ℝ) (I : S.Ideal) : Prop where
  mass : I.mass = c
  bill (X) : S.deg (i.c X ⊗ₒ I.quot) = a X

variable {a : R.C → ℝ} {c : ℝ} {i : Map R S}
variable (h : Captured a c)

lemma Plug.below {I : S.Ideal} (p : Plug i a c I) (m : Meter a c)
    {f g} (s : f.Spent a) (t : Sent i.c f g) :
    g.Below (ofIdeal I) := by
  rw [below_iff_gap, gap, pair_bill, bill_ideal, ideal_mass, p.mass, t.rank,
    ← S.deg_iso (t.iso.some.tensor (IsoA.refl I.quot)), p.bill, (spent_iff m).mp s,
    mul_div_cancel_right₀ _ f.pos.ne', sub_self]

lemma Plug.lands {I : S.Ideal} (p : Plug i a c I) (m : Meter a c)
    {f : ℕ → Gauge R} {g} (s : ∀ n, Spent (f n) a) (cheap : Tendsto (fun n => (f n).mass) atTop (𝓝 c))
    (t : ∀ n, Sent i.c (f n) (g n)) :
    Lands g I := by
  apply (tendsto_sub_nhds_zero_iff.mpr cheap).congr'
  filter_upwards with n
  rw [(p.below m (s n) (t n)).delta, (unitFare i).mass (t n), one_mul, ideal_mass, p.mass]

include h

lemma Captured.ladder : ∃ f : ℕ → Gauge R, (∀ n, (f n).Spent a) ∧
    Tendsto (fun n => (f n).mass) atTop (𝓝 c) := by
  obtain ⟨u,_,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f s b using fun n => h.cheap _ (pos n)
  refine ⟨f,s,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => h.mass (s n)) b⟩
  simpa using t.const_add c

omit h in
lemma Lands.bill {f : ℕ → Gauge R} {I} (l : Lands f I) (X) :
    Tendsto (fun n => (f n).bill X) atTop (𝓝 (R.deg (X ⊗ₒ I.quot))) := by
  rw [← bill_ideal]
  obtain ⟨A,q,b,p⟩ := R.cover' X
  have : IsBundle A := ⟨b⟩
  let C := Bundle.of A
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have t : Tendsto (fun n => C.rank * (f n).delta (ofIdeal I)) atTop (𝓝 0) := by
    unfold Lands Equivalent at l
    simpa using l.const_mul C.rank
  apply squeeze_zero (fun _ => norm_nonneg _) _ t
  intro n
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have k (a b : Gauge R) : a.bill X - b.bill X ≤ C.rank * b.delta a :=
    (sub_le_iff_le_add'.mpr (b.bill_triangle a (A := C) p)).trans
      (mul_le_mul_of_nonneg_left (gap_le_delta ..) ((len _).nonneg C.gen))
  exact ⟨(k ..).trans_eq (congrArg _ (delta_comm ..)), k ..⟩

lemma Captured.plug (i : Map R S) [CompleteReplica S] : ∃ I, Plug i a c I := by
  obtain ⟨f,s,w⟩ := h.ladder
  have eff : Effective f := by
    have l := ((w.comp fst_limit).add (w.comp snd_limit)).sub_const (2*c)
    rw [show c + c - 2*c = 0 by ring] at l
    apply squeeze_zero (fun _ => delta_nonneg ..) _ l
    rintro ⟨n,m⟩
    rw [delta_mass]
    exact sub_le_sub le_rfl (by gcongr; exact h.pair (s n) (s m))
  choose g t using fun n => (unitFare i).sends (f n)
  obtain ⟨I,l⟩ := CompleteReplica.complete ((unitFare i).effective eff t)
  refine ⟨I, tendsto_nhds_unique l.mass ?_, fun X => tendsto_nhds_unique (l.bill _) ?_⟩
  · simpa only [(unitFare i).mass (t _), one_mul] using w
  obtain ⟨A,q,b,p⟩ := R.cover' X
  have : IsBundle A := ⟨b⟩
  let C := Bundle.of A
  apply tendsto_sub_nhds_zero_iff.mp
  have u := (tendsto_sub_nhds_zero_iff.mpr w).const_mul C.rank
  rw [mul_zero] at u
  apply squeeze_zero _ _ u <;> intro n <;> rw [(unitFare i).bill (t n) (IsoA.refl _), one_mul]
  · exact sub_nonneg.mpr (h.bill (s _) _)
  · exact h.excess (A := C) p (s _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
