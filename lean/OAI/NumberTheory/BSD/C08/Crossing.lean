module

import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.BSD.C09.Wave.Profile

namespace OAI.NumberTheory.BSD.Profile

open Set Filter Real Topology

/-- Parameters for a test:
`b`: input duration, `c`: target duration, `L`: bound on log-band length,
`w`: tape width. Band `(x,y)`, inputs `a,t`, output `s`. -/
private def Valid (b c L w x y a t s : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ t ∧ 0 < s ∧
  x < y ∧ y - x < L ∧ (a + t) * (y - x) < w ∧
  exp y * (a + t) < b ∧ c < exp x * (a + t - s)

private lemma approxLower (u ε : ℝ) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∃ a : ℚ, 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ u ∧ (0 < u → (a : ℝ) < u) ∧ u - ε < (a : ℝ) := by
  rcases hu.eq_or_lt with hu | hu
  · exact ⟨0, by simp [← hu, hε]⟩
  obtain ⟨a, ha₀, hau⟩ := exists_rat_btwn (show max 0 (u - ε) < u by cash)
  exact ⟨a, by cash, hau.le, fun _ ↦ hau, by cash⟩

private theorem exists_valid {b c L w z p q u r : ℝ}
    (hL : 0 < L) (hw : 0 < w) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hlong : exp z * (p + q) ≤ b) (hshort : c ≤ exp z * (p + q - u))
    (hu : 0 < u) (hr : r < u) :
    ∃ (x y a t s : ℚ), Valid b c L w x y a t s ∧ z ∈ Ioo (x : ℝ) y ∧
        (a : ℝ) ≤ p ∧ (t : ℝ) ≤ q ∧ (s : ℝ) ≤ u ∧ r < (s : ℝ) := by
  -- Lower the thicknesses for slack, lowering the output by more in total
  obtain ⟨s, hrs, hsu⟩ := exists_rat_btwn (show max 0 r < u from max_lt hu hr)
  have hε : 0 < (u - (s : ℝ)) / 2 := by cash only [hsu]
  obtain ⟨a, ha, hap, hap', hpa⟩ := approxLower p _ hp hε
  obtain ⟨t, ht, htq, htq', hqt⟩ := approxLower q _ hq hε
  have hat : (a : ℝ) + t < p + q := by
    rcases hp.eq_or_lt with hp | hp
    · exact add_lt_add_of_le_of_lt hap (htq' (by cash only [hc, hshort, hu, hp, exp_pos z]))
    · exact add_lt_add_of_lt_of_le (hap' hp) htq
  have hlong' : exp z * ((a : ℝ) + t) < b := by cash only [hat, hlong, exp_pos z]
  have hshort' : c < exp z * ((a : ℝ) + t - s) := by cash only [hpa, hqt, hshort, exp_pos z]
  -- Choose a sufficiently small band by continuity
  have : ∀ᶠ xy : ℝ × ℝ in 𝓝 (z, z),
      xy.2 - xy.1 < L ∧ ((a : ℝ) + t) * (xy.2 - xy.1) < w ∧
      exp xy.2 * ((a : ℝ) + t) < b ∧ c < exp xy.1 * ((a : ℝ) + t - s) := by
    rw [eventually_and, eventually_and, eventually_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simp [hL, hw, hlong', hshort']
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp this
  obtain ⟨x, hx, hxz⟩ := exists_rat_btwn (sub_lt_self z hδ)
  obtain ⟨y, hzy, hy⟩ := exists_rat_btwn (lt_add_of_pos_right z hδ)
  exact ⟨x, y, a, t, s, ⟨ha, ht, (max_lt_iff.mp hrs).1, hxz.trans hzy,
    @h (x, y) (by rw [Prod.dist_eq]; simp only [Real.dist_eq]; cash only [hx, hxz, hzy, hy])⟩,
    ⟨hxz, hzy⟩, hap, htq, hsu.le, (max_lt_iff.mp hrs).2⟩

open MeasureTheory
variable {G : PhaseGroup}

private theorem extend {ι : Type} [Countable ι]
    (H : Profile G → Prop) (zero : H 0)
    (sup : ∀ A B, H A → H B → H (A ⊔ B)) (closed : IsClosed {A | H A})
    (S : Profile G) (T : ι → Profile G)
    (each : ∀ i, H (T i) ∧ T i ≤ S)
    (approx : ∀ z, 0 < S z → ∀ r < S z, ∃ i, r < T i z) : H S := by
  classical
  let U (s : Finset ι) := s.sup T
  have le (s) : U s ≤ S := Finset.sup_le (fun i _ => (each i).2)
  have pointwise (z) : Tendsto (fun s => U s z) atTop (𝓝 (S z)) := by
    refine tendsto_order.2 ⟨?_, fun r hr => .of_forall fun s => (le s z).trans_lt hr⟩
    intro r hr
    rcases (S.nonneg z).eq_or_lt with hz | hz
    · exact .of_forall fun s => (hr.trans_eq hz.symm).trans_le ((U s).nonneg z)
    obtain ⟨i,hi⟩ := approx z hz r hr
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact hi.trans_le (Finset.le_sup (f := T) hs z)
  have hmass : Tendsto (fun s => (U s).mass) atTop (𝓝 S.mass) :=
    tendsto_integral_filter_of_dominated_convergence S
      (.of_forall fun s => (U s).measurable.aestronglyMeasurable)
      (.of_forall fun s => .of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((U s).nonneg z)]
        exact le s z)
      S.integrable (.of_forall pointwise)
  have hlim : Tendsto U atTop (𝓝 S) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_of_le (le _), sub_self] using hmass.const_sub S.mass
  exact closed.mem_of_tendsto hlim (.of_forall fun s =>
    Finset.sup_induction zero (fun _ ha _ hb => sup _ _ ha hb) fun i _ => (each i).1)

/-- A closed, max-stable family containing all valid test outputs contains
the requested output `S` under the pointwise crossing inequalities. -/
public theorem crossing
    (H : Profile G → Prop) (zero : H 0)
    (sup : ∀ A B, H A → H B → H (A ⊔ B)) (closed : IsClosed {A | H A})
    (P Q S : Profile G) {b c L w : ℝ} (hc : 0 ≤ c) (hL : 0 < L) (hw : 0 < w)
    (cross : ∀ z, 0 < S z →
      z.freq * (P z + Q z) ≤ b ∧ c ≤ z.freq * (P z + Q z - S z))
    (seed : ∀ (x y a t s : ℝ), 0 ≤ a → 0 ≤ t → 0 < s →
      x < y → y - x < L → (a + t) * (y - x) < w →
      exp y * (a + t) < b → c < exp x * (a + t - s) →
      ∀ (U : Set (Z G)), MeasurableSet U → Bornology.IsBounded U →
        (∀ z ∈ U, z.t ∈ Ioo x y) →
        box U a ≤ P → box U t ≤ Q → box U s ≤ S → H (box U s)) : H S := by
  let T : Set (ℚ × ℚ × ℚ × ℚ × ℚ) := {⟨x,y,a,t,s⟩ | Valid b c L w x y a t s}
  have each (x y a t s : ℝ) (v : Valid b c L w x y a t s) :
      ∃ A, (H A ∧ A ≤ S) ∧ ∀ z, z.t ∈ Ioo x y →
        a ≤ P z → t ≤ Q z → s ≤ S z → A z = s := by
    obtain ⟨ha,ht,hs,hxy,hyx,hwl,hb,hc⟩ := v
    let U := {z : Z G | z.t ∈ Ioo x y ∧ a ≤ P z ∧ t ≤ Q z ∧ s ≤ S z}
    have hm : MeasurableSet U :=
      (Z.continuous_t.measurable measurableSet_Ioo).inter
        ((P.measurable measurableSet_Ici).inter
          ((Q.measurable measurableSet_Ici).inter (S.measurable measurableSet_Ici)))
    have hbd : Bornology.IsBounded U :=
      S.support_isBounded.subset fun _ hz => (hs.trans_le hz.2.2.2).ne'
    have le {a : ℝ} {P : Profile G} (h : ∀ z ∈ U, a ≤ P z) : box U a ≤ P := by
      intro z
      rw [box_apply _ _ hm hbd]
      exact indicator_apply_le' (fun hz => max_le (h z hz) (P.nonneg z)) (fun _ => P.nonneg z)
    have hl : box U s ≤ S := le fun _ h => h.2.2.2
    refine ⟨box U s, ⟨seed x y a t s ha ht hs hxy hyx hwl hb hc U hm hbd (fun _ h => h.1)
      (le fun _ h => h.2.1) (le fun _ h => h.2.2.1) hl, hl⟩, ?_⟩
    intro z hz hp hq hu
    rw [box_apply _ _ hm hbd, indicator_of_mem (show z ∈ U from ⟨hz,hp,hq,hu⟩),
      max_eq_left hs.le]
  choose A hA h using fun i : T =>
    each i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2 i.2
  refine extend H zero sup closed S A hA ?_
  intro z hz r hr
  obtain ⟨x,y,a,t,s,v,hz',hp,hq,hu,hrs⟩ :=
    exists_valid hL hw (P.nonneg z) (Q.nonneg z) hc (cross z hz).1 (cross z hz).2 hz hr
  exact ⟨⟨⟨x,y,a,t,s⟩,v⟩, by rw [h _ z hz' hp hq hu]; exact hrs⟩

end OAI.NumberTheory.BSD.Profile
