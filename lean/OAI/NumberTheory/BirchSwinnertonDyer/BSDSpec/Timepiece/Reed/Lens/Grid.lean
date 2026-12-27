module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens.Trim

/-!
# Global tuning

Replace each tuple's ultrafilter by a tuning, then take an ultralimit over tuples.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens

open CategoryTheory BSD BSD.Common.Hodge BSD.SharedCat
open Filter Topology
open scoped Classical

variable {p : Nat.Primes} {M I : Type} [Fintype I]
variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
variable {L : Levels} {W : Windows p (len : C → ℝ) L}
variable {S : Stack (Cp p) M W}
variable {a : I → M} {w : M → ℝ}

/-- Choose a divisible, slightly larger scale paired with the given one.
At fixed n we can afford a factor 1 + 1/(n+1), thus the floor degrees
will dominate, and we can further round up for divisibility by n!.
Then let n tend to infinity. -/
private theorem pair_grid (u : Ultrafilter (Scale I)) (hk : Tendsto Scale.k u.toFilter atTop)
    (hw : ∀ j, 0 < w (a j))
    (hn : ∀ j, Tendsto (fun σ : Scale I => (σ.n j : ℝ) / σ.k) u.toFilter (𝓝 (w (a j)))) :
    ∃ v : Ultrafilter (Scale I × ℕ),
      Tendsto Prod.fst v.toFilter u.toFilter ∧
      (∀ d, 0 < d → ∀ᶠ i in v.toFilter, d ∣ i.2) ∧
      Tendsto (fun i => (i.2 : ℝ) / i.1.k) v.toFilter (𝓝 1) ∧
      (∀ᶠ i in v.toFilter, i.1.n ≤ deg w a i.2) := by
  let s (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  let r n (σ : Scale I) := ⌈s n * σ.k / (n.factorial : ℝ)⌉₊ * n.factorial
  let v := (Ultrafilter.of atTop).bind fun n => u.map (fun σ => (σ, r n σ))
  have ev {P : Scale I × ℕ → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ σ in u.toFilter, P (σ, r n σ)) :
      ∀ᶠ i in v.toFilter, P i := h.filter_mono (Ultrafilter.of_le _)
  have fp n : 0 < ((n : ℕ).factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have sp n : 1 < s n := lt_add_of_pos_right _ (by positivity)
  have low n σ : s n * σ.k ≤ (r n σ : ℝ) := by
    unfold r; rw [Nat.cast_mul]
    exact (div_le_iff₀ (fp n)).mp (Nat.le_ceil _)
  refine ⟨v, ?_, ?_, tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun _ hx => ev (Eventually.of_forall fun _ => hx)
  · exact fun d hd => ev ((eventually_ge_atTop d).mono fun _ h =>
      Eventually.of_forall fun _ => dvd_mul_of_dvd_right (Nat.dvd_factorial hd h) _)
  · exact fun x hx => ev (Eventually.of_forall fun n => Eventually.of_forall fun σ =>
      (hx.trans (sp n)).trans_le ((le_div_iff₀ σ.pos).mpr (low n σ)))
  · intro x hx
    have t : Tendsto s atTop (𝓝 1) := by
      simpa only [s, add_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    apply ev
    filter_upwards [t.eventually (gt_mem_nhds hx)] with n hn
    filter_upwards [(hk.const_div_atTop n.factorial).eventually (gt_mem_nhds (sub_pos.mpr hn))]
      with σ hσ
    change (r n σ : ℝ) / σ.k < x
    unfold r; rw [Nat.cast_mul, div_lt_iff₀ σ.pos]
    have h := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (one_pos.trans (sp n)).le σ.pos.le) (fp n).le)
    refine (mul_lt_mul_of_pos_right h (fp n)).trans ?_
    rw [add_mul, div_mul_cancel₀ _ (fp n).ne']
    linarith [(div_lt_iff₀ σ.pos).mp hσ]
  · apply ev
    refine Eventually.of_forall fun n => eventually_all.mpr fun j => ?_
    have sj : w (a j) < s n * w (a j) := lt_mul_of_one_lt_left (hw j) (sp n)
    filter_upwards [(hn j).eventually (gt_mem_nhds sj)] with σ hσ
    refine Nat.le_floor (((div_lt_iff₀ σ.pos).mp hσ).le.trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (low n σ) (hw j).le

/-- Billing identity for one family of tests, at windows sufficiently long. -/
@[expose] def Paid (S : Stack (Cp p) M W) (τ : Tuning) (F : Finset (Test (Cp p) M)) : Prop :=
  ∀ i : L.Index, (∀ T ∈ F, T.cost ≤ i.dur) →
    colen len (S.strict i F) = W.weight * i.m * bill τ S.width F

private theorem tune_tuple (h : Gauss S) (a : I → M) (ha : Function.Injective a) :
    ∃ τ, ∀ F, (∀ T ∈ F, T.Rational ∧ T.On a) → Paid S τ F := by
  obtain ⟨u, hk, hn, lengths⟩ := h.lengths I a ha
  have hw := fun j => S.width_pos (a j)
  obtain ⟨v, hv, dvd, ratio, bound⟩ := pair_grid u hk hw hn
  have tall : Tendsto (fun i => i.1.k) v.toFilter atTop := hk.comp hv
  have tall' : Tendsto (fun i => (i.2 : ℝ)) v.toFilter atTop :=
    (ratio.pos_mul_atTop one_pos tall).congr fun i => div_mul_cancel₀ _ i.1.pos.ne'
  have high := tendsto_natCast_atTop_iff.mp tall'
  have pos := tall'.eventually (eventually_gt_atTop 0)
  let τ : Tuning := ⟨v.map Prod.snd, high, dvd⟩
  refine ⟨τ, fun F hF i hi => tendsto_nhds_unique ((lengths F hF i hi).comp hv) ?_⟩
  apply Tendsto.const_mul
  apply round_charge tall
  apply trim_back tall bound hw (fun j => (hn j).comp hv)
  · intro j
    have t := ((deg_limit a j (hw j).le).comp high).mul ratio
    rw [mul_one] at t
    apply t.congr'
    filter_upwards [pos] with i hi
    exact div_mul_div_cancel₀ hi.ne'
  · apply stretch (tall.eventually (eventually_gt_atTop 0)) pos ratio
    exact tendsto_map'_iff.mp (tendsto_fee τ S.width a ha fun T ht => (hF T ht).2)

theorem global_tuning (h : Gauss S) :
    ∃ τ, ∀ F, (∀ T ∈ F, T.Rational) → Paid S τ F := by
  have local_tuning (B : Finset (Test (Cp p) M)) :
      ∃ τ, ∀ F ⊆ B, (∀ T ∈ F, T.Rational) → Paid S τ F := by
    obtain ⟨_, _, a, ha, hc⟩ := cover_exists B
    obtain ⟨τ, ht⟩ := tune_tuple h a ha
    exact ⟨τ, fun F hf hr => ht F (fun T hT => ⟨hr T hT, hc T (hf hT)⟩)⟩
  choose t ht using local_tuning
  let u := (Ultrafilter.of atTop).bind fun B => (t B).u
  have ev {P : ℕ → Prop} (h : ∀ᶠ B in atTop, ∀ᶠ k in (t B).u.toFilter, P k) :
      ∀ᶠ k in u.toFilter, P k := h.filter_mono (Ultrafilter.of_le _)
  let τ : Tuning :=
    ⟨u, fun _ h => ev (Eventually.of_forall fun B => (t B).large h),
      fun d hd => ev (Eventually.of_forall fun B => (t B).dvd d hd)⟩
  refine ⟨τ, fun F hr i hi => ?_⟩
  obtain ⟨_, _, a, ha, hc⟩ := cover_exists F
  refine tendsto_nhds_unique ?_ ((tendsto_fee τ S.width a ha hc).const_mul _)
  intro X hx
  apply ev
  filter_upwards [eventually_ge_atTop F] with B hb
  rw [ht B F hb hr i hi] at hx
  exact ((tendsto_fee (t B) S.width a ha hc).const_mul _) hx

/-- Conversely a tuned system already gives determinant limits. -/
theorem back {τ : Tuning} (h : Tuned τ S) (hw : Wide S.width Set.univ) : Gauss S := by
  refine ⟨hw, fun T _ => h.cut T, h.tail, fun I _ a ha => ?_⟩
  let σ (k : ℕ) : Scale I :=
    ⟨if 0 < (k : ℝ) then k else 1, by split <;> positivity,
      deg S.width a k⟩
  have e : (fun k : ℕ => (k : ℝ)) =ᶠ[τ.u.toFilter] fun k => (σ k).k :=
    τ.pos.mono fun k hk => by simp only [σ, _root_.ite_eq_left hk]
  have tall := τ.tall.congr' e
  refine ⟨τ.u.map σ, tendsto_map' tall, fun j => tendsto_map' ?_, fun F hF i hi => tendsto_map' ?_⟩
  · apply ((deg_limit a j (S.width_pos _).le).mono_left τ.large).congr'
    filter_upwards [e] with k hk
    change (k : ℝ) = _ at hk
    rw [hk]; rfl
  · rw [h.lengths i F hi]
    apply Tendsto.const_mul
    apply round_charge tall
    apply (tendsto_fee τ S.width a ha (fun T ht => (hF T ht).2)).congr'
    filter_upwards [e] with k hk
    change (k : ℝ) = _ at hk
    rw [hk]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens
