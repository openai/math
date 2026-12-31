module

public import OAI.NumberTheory.Langlands.Degree.DegreeRaw
public import OAI.NumberTheory.Langlands.FlagChain

/-!
# Recovery sequences through finite chains

A dense domain for a degree, closed under binary joins, also contains
chains approximating any finite chain through regular cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open scoped RankMetric
open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [MetricSpace L] [RankMetric L]
variable {n : ℕ} (D : Degree L)

theorem eventually_rawD_lt {u : ℕ → L} {x}
    (h : Tendsto u atTop (𝓝 x)) (hx : D.rawP x) (hu : ∀ i, D.rawP (u i))
    {b} (hb : D.rawD x < b) :
    ∀ᶠ i in atTop, D.rawD (u i) < b := by
  rw [← EReal.coe_lt_coe_iff, D.coe_rawD hx] at hb
  filter_upwards [h.eventually (D.upperSemicontinuous x _ hb)] with i hi
  rw [← EReal.coe_lt_coe_iff, D.coe_rawD (hu i)]
  exact hi

theorem tendsto_rawD_sup {u v : ℕ → L} {x y}
    (hx : D.rawP x) (hy : D.rawP y) (hle : x ≤ y)
    (hu : ∀ i, D.rawP (u i)) (hv : ∀ i, D.rawP (v i))
    (tu : Tendsto u atTop (𝓝 x)) (tv : Tendsto v atTop (𝓝 y))
    (du : Tendsto (fun i => D.rawD (u i)) atTop (𝓝 (D.rawD x)))
    (dv : Tendsto (fun i => D.rawD (v i)) atTop (𝓝 (D.rawD y))) :
    Tendsto (fun i => D.rawD (u i ⊔ v i)) atTop (𝓝 (D.rawD y)) := by
  have su := tu.sup_nhds tv
  have inf := tu.inf_nhds tv
  rw [sup_eq_right.mpr hle] at su
  rw [inf_eq_left.mpr hle] at inf
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun _ =>
    D.eventually_rawD_lt su hy (fun i => D.goodRaw.sup (hu i) (hv i))⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (show D.rawD x < D.rawD x + D.rawD y - a by linarith)
  filter_upwards [D.eventually_rawD_lt inf hx (fun i => D.goodRaw.inf (hu i) (hv i)) hb,
    ((du.add dv).sub_const a).eventually (lt_mem_nhds hb')] with i hi h
  linarith [D.goodRaw.supermod (hu i) (hv i)]

variable {p : L → Prop}
variable (hdense : ∀ x, D x ≠ ⊥ → ∀ ε : ℝ, 0 < ε →
  ∃ y, p y ∧ rdist y x < ε ∧ D x ≤ D y + ↑ε)
include hdense

private def Recovers (p : L → Prop) (u : ℕ → L) (x : L) : Prop :=
  (∀ i, p (u i)) ∧ (∀ i, D.rawP (u i)) ∧ Tendsto u atTop (𝓝 x) ∧
    Tendsto (fun i => D.rawD (u i)) atTop (𝓝 (D.rawD x))

private theorem exists_recovers {x} (hx : D.rawP x) :
    ∃ u, D.Recovers p u x ∧ (p x → ∀ i, u i = x) := by
  by_cases hp : p x
  · exact ⟨fun _ => x, ⟨fun _ => hp, fun _ => hx, tendsto_const_nhds, tendsto_const_nhds⟩,
      fun _ _ => rfl⟩
  let ε := fun i : ℕ => 1 / (i + 1 : ℝ)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hd hb using fun i => hdense _ hx (ε i) (by dsimp [ε]; positivity)
  have hr (i) : D.rawP (u i) := by
    intro he
    apply hx
    apply bot_unique
    simpa [he] using hb i
  have t : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) lim
    rw [dist_eq_rdist]; exact (hd i).le
  refine ⟨u, ⟨hu, hr, t, ?_⟩, fun h => (hp h).elim⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun _ => D.eventually_rawD_lt t hx hr⟩
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr ha))] with i hi
  specialize hb i
  rw [← D.coe_rawD hx, ← D.coe_rawD (hr i), ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
  linarith

theorem chain_recovery (hb : p ⊥) (ht : p ⊤)
    (hsup : ∀ {x y}, p x → p y → p (x ⊔ y))
    (C : FlagChain L n) (hc : ∀ k, D.rawP (C.cut k)) :
    ∃ B : ℕ → FlagChain L n,
      (∀ i k, p ((B i).cut k)) ∧ (∀ i k, D.rawP ((B i).cut k)) ∧
      (∀ k, Tendsto (fun i => (B i).cut k) atTop (𝓝 (C.cut k))) ∧
      ∀ k, Tendsto (fun i => D.rawD ((B i).cut k)) atTop (𝓝 (D.rawD (C.cut k))) := by
  choose u hu hfix using fun k => D.exists_recovers hdense (hc k)
  let v : Fin (n+1) → ℕ → L := Fin.induction (motive := fun _ => ℕ → L) (u 0)
    (fun j w i => w i ⊔ u j.succ i)
  have hz : v 0 = u 0 := rfl
  have hs (j : Fin n) : v j.succ = fun i => v j.castSucc i ⊔ u j.succ i :=
    Fin.induction_succ ..
  have hv (k) : D.Recovers p (v k) (C.cut k) := by
    induction k using Fin.induction with
    | zero => exact hu 0
    | succ j ih =>
      rw [hs]
      obtain ⟨p₁, d₁, t₁, g₁⟩ := ih
      obtain ⟨p₂, d₂, t₂, g₂⟩ := hu j.succ
      exact ⟨fun i => hsup (p₁ i) (p₂ i), fun i => D.goodRaw.sup (d₁ i) (d₂ i),
        by simpa only [sup_eq_right.mpr (show C.cut _ ≤ C.cut _ from C.le j)] using t₁.sup_nhds t₂,
        D.tendsto_rawD_sup (hc _) (hc _) (C.le j) d₁ d₂ t₁ t₂ g₁ g₂⟩
  have le (k) (i) : u k i ≤ v k i := by
    cases k using Fin.cases
    · rw [hz]
    · rw [hs]
      exact le_sup_right
  let B (i : ℕ) : FlagChain L n :=
    ⟨fun k => v k i, Fin.monotone_iff_le_succ.mpr fun j => by
       rw [hs]
       exact le_sup_left,
     by rw [hz, hfix _ (by simpa), C.cut_zero],
     top_unique ((show ⊤ ≤ u _ i from by rw [hfix _ (by simpa), C.cut_last]).trans
       (le (Fin.last n) i))⟩
  exact ⟨B, fun i k => (hv k).1 i, fun i k => (hv k).2.1 i,
    fun k => (hv k).2.2.1, fun k => (hv k).2.2.2⟩

end OAI.NumberTheory.Langlands.Degree
