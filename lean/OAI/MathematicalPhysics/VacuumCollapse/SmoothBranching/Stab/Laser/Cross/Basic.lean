module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Smooth travel; lowering shard orders
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped Extensions.Matrix

open _root_.Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open WJ Port.HJ Wedge

variable {ι : Type} [Fintype ι]
variable {ω : Scale} {P : Passage} {τ : Bool} {L L' : Set ℕ}
variable {F : Hy (Set (V 4))} {e : Hy (V 4 → LC ι ℂ)} {b : Hy ℝ}
variable {ξ : Hy (V 4 → ℝ)} {c : Hy (V 4 → ι → ℂ)} {w : Hy (Wavelet ι)} {m n : ℕ}

section
open scoped Ultra.Grow
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (E → G)} {x : Hy E}

theorem TinyJet.lower (h : TinyJet ω n f x) (hm : m ≤ n) : TinyJet ω m f x := by
  have hle : jnorm m f x ≲[ω.poly] jnorm n f x :=
    ω.poly.of_bound (Bound.of_le (.of_forall (jnorm_nonneg ..))
      (.of_forall (jnorm_mono hm)))
  exact ⟨h.cd.mono fun h => h.of_le (Nat.cast_le.mpr hm), by ugrow [hle, h.tiny]⟩

end

theorem Shard.down (hw : Shard ω P τ L F e b ξ c w)
    (hl : ∀ m ∈ L', ∃ n ∈ L, m ≤ n) :
    Shard ω P τ L' F e b ξ c w where
  launch := hw.launch
  supp := hw.supp
  tracks := hw.tracks
  supp_u := hw.supp_u
  jet_r m hm z hz := by
    obtain ⟨n, hn, h⟩ := hl m hm
    exact (hw.jet_r n hn z hz).of_le (.of_forall (Nat.add_le_add_right h 2))
  jet_q m hm z hz := by
    obtain ⟨n, hn, h⟩ := hl m hm
    exact (hw.jet_q n hn z hz).of_le (.of_forall (Nat.add_le_add_right h 2))
  jet_φ m hm z hz h' := by
    obtain ⟨n, hn, h⟩ := hl m hm
    exact (hw.jet_φ n hn z hz h').of_le (.of_forall (Nat.add_le_add_right h 2))
  jet_u m hm x := by
    obtain ⟨n, hn, h⟩ := hl m hm
    exact (hw.jet_u n hn x).of_le (.of_forall (Nat.add_le_add_right h 2))
  error m hm x hx := by
    obtain ⟨n, hn, h⟩ := hl m hm
    exact (hw.error n hn x hx).lower h

theorem Shard.lower (hw : Shard ω P τ {n} F e b ξ c w)
    (hm : m ≤ n) : Shard ω P τ {m} F e b ξ c w :=
  hw.down (by simpa only [Set.mem_singleton_iff, exists_eq_left, forall_eq] using hm)

theorem Gentle.lower {z : Hy (ℝ → V 5)} {t : Hy ℝ}
    (h : Gentle ω n w z t) (hm : m ≤ n) : Gentle ω m w z t :=
  ⟨fun l hl => h.r l (hl.trans hm), fun l hl => h.φ l (hl.trans hm)⟩

variable {A : Principal} {dirty : Set (V 4)} {k : V 4 → V 4} {y : V 4}
  {Z₀ : V 4 → V 4} {Z : Hy (V 4 → V 4)} {S : Sector} {quiet : Bool}

theorem RegularCriterion.lower (h : RegularCriterion ω A dirty k n e y)
    (hm : m ≤ n) : RegularCriterion ω A dirty k m e y := by
  intro p
  obtain ⟨δ, hδ, h⟩ := h p
  refine ⟨δ, hδ, ?_⟩
  intro P g T t d i r τ b q c B Q C
  obtain ⟨w, hw, h⟩ := h P g T t d i r τ b q c B Q C
  exact ⟨w, hw.lower hm, h⟩

theorem QuietExtras.lower (h : QuietExtras ω P n Z S y w)
    (hm : m ≤ n) : QuietExtras ω P m Z S y w := by
  intro z hz
  rcases h z hz with h|⟨h₁, h₂, h₃⟩
  · exact .inl h
  · exact .inr ⟨h₁, h₂, fun a t f g k => (h₃ a t f g k).lower (Nat.add_le_add_right hm 2)⟩

theorem RedCriterion.lower (h : RedCriterion ω A n F e y Z₀ Z S quiet)
    (hm : m ≤ n) : RedCriterion ω A m F e y Z₀ Z S quiet := by
  intro p σ s v δ d
  filter_upwards [h p σ s v δ d] with H
  rintro ⟨P, g, T, s, t, x, v, e, l, o, h⟩
  refine ⟨P, g, T, s, t, x, v, e, l, o, ?_⟩
  intro b q c B Q C
  obtain ⟨w, hw, hc, hq⟩ := h b q c B Q C
  exact ⟨w, hw.lower hm, hc, fun a => (hq a).lower hm⟩

/-! ## Useful basic tools -/

theorem near_zero_of_small {x : Hy ℝ} (h : x ≺ 1) : Near (𝓝 0) x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hx : Ev (|x| < ε) := by simpa only [abs_one, mul_one] using h.lt_mul hε
  simpa only [Real.dist_eq, sub_zero] using! hx

theorem near_of_sub {E : Type*} [SeminormedAddCommGroup E] {x : Hy E} {a : E}
    (h : ‖x - a‖ ≺ 1) : Near (𝓝 a) x :=
  (Near.const _).trans_dist (near_zero_of_small
    (by simp only [dist_comm a, dist_eq_norm]; exact h))

theorem Passage.Halo.near {z : Hy (V 5)} (h : P.Halo z) (hp : P.Good) :
    ∃ s ∈ Set.Icc 0 P.H, Near (𝓝 s) (z 0) ∧ Near (𝓝 (P.x s)) (sp z) := by
  obtain ⟨s, hs, hz⟩ := isCompact_Icc.exists_near (x := z 0) h.1
  exact ⟨s, hs, hz, (hz.map_nhds (hp.cont s hs)).trans_dist
    (near_zero_of_small (by simp only [dist_comm (P.x _), dist_eq_norm]; exact h.2))⟩

theorem tends_jet {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (E → G)}
    {g : E → G} {x : E} {u : Hy E}
    (h : TendsCAt n uf (@f) g x) (hu : Near (𝓝 x) u) :
    JetAt .base n 1 f u := by
  refine JetAt.of_iter (h.ev_contDiffAt hu (by simp)) fun i hi => ?_
  obtain ⟨j, hj, e⟩ := (Set.finite_le_nat n).isCompact.exists_near (x := i) hi
  have e' : Ev (i = j) := e.ev (p := fun k => k = j) (by simp)
  obtain ⟨r, hr, h⟩ := (h.near_jet hu (k := j) (Nat.cast_le.mpr hj)).bounded
  refine Budget.base.of_bound ⟨r, hr, ?_⟩
  simp only [abs_norm, abs_one, mul_one]
  filter_upwards [h, e'] with k hk he
  exact he.symm ▸ hk.le

theorem grad_linear (p : V 4) : Port.HJ.grad (fun x => p ⬝ᵥ x) = fun _ => p := by
  funext x i
  exact (pd_clm (dotProductBilin ℝ ℝ p).toContinuousLinearMap).trans
    ((dotProduct_single p 1 i).trans (mul_one _))

theorem tends_linear {p : V 4} {q : Hy (V 4)} (hq : Near (𝓝 p) q)
    (x : V 4) (k : WithTop ℕ∞) :
    TendsCAt k uf (fun i y => @q i ⬝ᵥ y) (fun y => p ⬝ᵥ y) x := by
  have hm : ContDiffAt ℝ k (fun v : V 4 × V 4 => v.1 ⬝ᵥ v.2) (p, x) := by
    unfold dotProduct
    fun_prop
  exact ((tendsCAt_const (x := x) hq.tendsto).prodMk contDiffAt_id.tendsCAt).andThen
    hm.tendsCAt

theorem launch_linear {p : V 4} {q : Hy (V 4)} (hq : ‖q - p‖ ≺ 1) (x : V 4) :
    Launch 0 x p (fun y => q ⬝ᵥ y) := by
  have h := tends_linear (near_of_sub hq) x
  refine ⟨⟨_, h 2, congrFun (grad_linear p) x, ?_⟩, fun y hy k =>
    tends_jet (h k) (near_of_sub hy)⟩
  rw [grad_linear]
  simp

/-! ## Smooth coefficients -/

/-- Smoothly varying local coefficients give regular travel (without even needing
to avoid the dirty set). -/
theorem RegularCriterion.smooth [Crossing] [FlatAPI] {e₀ : V 4 → LC ι ℂ}
    (h : ∀ᶠ x in 𝓝 y, (∀ n : ℕ, TendsCAt n uf (@e) e₀ x) ∧
      ∀ᶠ z in uf ×ˢ 𝓝 x, (@e z.1 z.2).a.IsSymm)
    (ω : Scale) (dirty : Set (V 4)) (k : V 4 → V 4) (n : ℕ) :
    RegularCriterion ω (fun x => (e₀ x).a) dirty k n e y := by
  have hm : Matches (fun x => (e x).a) (fun x => (e₀ x).a) y :=
    h.mono fun _ hx => ⟨(hx.1 2).andThen contDiffAt_fst.tendsCAt, hx.2⟩
  intro p
  obtain ⟨δ, hδ, hready⟩ := FlatAPI.flat hm p 0
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro P hp ht hshort hdist _ _ τ b q c hb hq hc
  have he (z : Hy (V 5)) (hz : P.Halo z) : AllJetAt .base 1 e (sp z) ∧
      Ev (∀ᶠ x in 𝓝 (sp z), (e x).a.IsSymm) := by
    obtain ⟨s, hs, _, hx⟩ := hz.near hp
    have hy := h (lt_min_iff.mp (hdist s hs).1).2
    refine ⟨fun n => tends_jet (hy.1 n) hx, ?_⟩
    obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp hy.2
    filter_upwards [hs, hx.ev (eventually_eventually_nhds.mpr ht)] with i hi hz
    exact hz.mono fun x hx => hst (a := (i, x)) ⟨hi, hx⟩
  have h0 := hdist 0 (Set.left_mem_Icc.mpr hp.pos.le)
  have hg := hready P hp ht (lt_min_iff.mp h0.1).1 (lt_min_iff.mp h0.2).1
    (le_min_iff.mp hshort).1 (fun z hz => (he z hz).1.fst)
  have ho : Ordinary P (flatWindow P) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨w, hw, hc⟩ := Crossing.simple τ hb hc hp ho he
    (hg _ (launch_linear hq _) _ _ hc)
  exact ⟨w, hw.down (fun m _ => ⟨m, trivial, le_rfl⟩), fun _ _ _ z hz _ => hc z hz⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
