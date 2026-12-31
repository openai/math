module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Stairs

/-!
# Recurrence packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

abbrev Pulse := ℕ × ℕ

variable (t : Trial n)

def offset (p : Pulse) : ℝ := p.2 * t.P - p.1 * t.Q

structure Beat (L : Filter Pulse) : Prop where
  fst : Tendsto Prod.fst L atTop
  snd : Tendsto Prod.snd L atTop
  close : Tendsto t.offset L (𝓝 0)

private def U := Ultrafilter.of (atTop : Filter ℕ)
private def ladder : Filter (ℕ × ℕ) := (U : Filter ℕ).curry U

private def countQ (k : ℕ) := ⌊k * t.P / t.Q⌋₊

private def diff (f : ℕ → ℕ) (p : ℕ × ℕ) := f p.2 - f p.1

@[no_expose] def rhythm : Filter Pulse := map (fun p => (diff t.countQ p, diff id p)) ladder

private instance : ladder.NeBot := by
  constructor
  intro h
  obtain ⟨_, hx⟩ :=
    (eventually_curry_iff.mp (show ∀ᶠ _ in ladder, False by rw [h]; exact eventually_bot)).exists
  exact hx.exists.choose_spec

instance : t.rhythm.NeBot := by unfold rhythm; infer_instance

private lemma high : Tendsto id (U : Filter ℕ) atTop := tendsto_id.mono_left (Ultrafilter.of_le _)

private lemma count_high : Tendsto t.countQ U atTop :=
  tendsto_nat_floor_atTop.comp
   (((tendsto_natCast_atTop_atTop.comp high).atTop_mul_const t.P_pos).atTop_div_const t.Q_pos)

private lemma gap_event {f : ℕ → ℕ} (h : Tendsto f U atTop) (m : ℕ) :
    ∀ᶠ p in ladder, f p.1 + m ≤ f p.2 :=
  eventually_curry_iff.mpr <| Eventually.of_forall fun x =>
    h.eventually (eventually_ge_atTop (f x + m))

private lemma diff_high {f : ℕ → ℕ} (h : Tendsto f U atTop) :
    Tendsto (diff f) ladder atTop :=
  tendsto_atTop.2 fun m => (gap_event h m).mono fun p hp => by unfold diff; omega

private lemma edge1 : Tendsto Prod.fst ladder U := tendsto_fst.mono_left curry_le_prod
private lemma edge2 : Tendsto Prod.snd ladder U := tendsto_snd.mono_left curry_le_prod

lemma beat : t.Beat t.rhythm where
  fst := tendsto_map' (diff_high t.count_high)
  snd := tendsto_map' (diff_high high)
  close := by
    let g k := t.offset (t.countQ k, k)
    obtain ⟨z, conv⟩ : ∃ z, Tendsto g U (𝓝 z) := by
      have b k : g k ∈ Set.Icc 0 t.Q := by
        have hp := t.P_pos
        have hq := t.Q_pos
        constructor
        · exact sub_nonneg.mpr <| (le_div_iff₀ hq).mp <| Nat.floor_le (by positivity)
        · have h := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one (k * t.P / t.Q))
          dsimp [g, offset, countQ]
          linarith
      obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map g)
        (le_principal_iff.mpr (show ∀ᶠ k in (U : Filter ℕ), _ from Eventually.of_forall b))
      exact ⟨z, hz⟩
    have c := (conv.comp edge2).sub (conv.comp edge1)
    rw [sub_self] at c
    refine tendsto_map' (c.congr' ?_)
    filter_upwards [gap_event high 0, gap_event t.count_high 0] with p hp hq
    simp only [Nat.add_zero, id_eq] at hp hq
    simp only [Function.comp_apply, g, offset, diff, id_eq, Nat.cast_sub hp, Nat.cast_sub hq]
    ring

section Recurrence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma echo {f : ℕ → ℕ} (h : Tendsto f U atTop) (g : G) :
    Tendsto (fun p => g ^ diff f p) ladder (𝓝 1) := by
  obtain ⟨z, conv⟩ : ∃ z, Tendsto (fun k => g ^ f k) U (𝓝 z) :=
    ⟨_, (U.map (fun k => g ^ f k)).le_nhds_lim⟩
  have c := (conv.comp edge2).mul (conv.comp edge1).inv
  rw [mul_inv_cancel] at c
  refine c.congr' ((gap_event h 0).mono ?_)
  intro p hp
  exact (pow_sub _ (show f p.1 ≤ f p.2 by omega)).symm

lemma echo_q (g : G) : Tendsto (fun p => g ^ p.1) t.rhythm (𝓝 1) :=
  tendsto_map' (echo t.count_high g)

lemma echo_p (g : G) : Tendsto (fun p => g ^ p.2) t.rhythm (𝓝 1) :=
  tendsto_map' (echo high g)

end Recurrence

/-- One simultaneous pulse along a fixed integer direction. -/
def ray (k : Lag n) (p : Pulse) : Stop n :=
  (p.1 • k, p.2 • k)

lemma ray_neg (k : Lag n) (p : Pulse) :
    ray (-k) p = -ray k p := by ext <;> simp [ray]

lemma ray_close (k : Lag n) (i) :
    Tendsto (fun p => t.δ (ray k p) i) t.rhythm (𝓝 0) := by
  have eqn p : t.δ (ray k p) i = t.offset p * k i := by
    simp [δ, time, ray, offset]
    ring
  simp_rw [eqn]
  simpa using t.beat.close.mul_const (k i : ℝ)

lemma ray_ready (k : Lag n) :
    ∀ᶠ p in t.rhythm, ∀ i, |t.δ (ray k p) i| < t.ε :=
  eventually_all.mpr fun i => (t.ray_close k i).abs.eventually
    (gt_mem_nhds (by simpa using t.ε_pos))

lemma ray_tail (j : Fin n) :
    ∀ᶠ p in t.rhythm, t.Station (ray (tailLag j) p) := by
  have nn (m : ℕ) : 0 ≤ m • tailLag j := by
    intro i
    exact smul_nonneg (Nat.zero_le m) (show 0 ≤ tailLag j i by unfold tailLag; split <;> simp)
  have mono (m : ℕ) : Monotone (m • tailLag j) := by
    intro i k h
    exact nsmul_le_nsmul_right (show tailLag j i ≤ tailLag j k by
      unfold tailLag; split <;> split <;> omega) _
  filter_upwards [t.ray_ready (tailLag j)] with p hp
  exact ⟨nn _, mono _, nn _, mono _, hp⟩

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
