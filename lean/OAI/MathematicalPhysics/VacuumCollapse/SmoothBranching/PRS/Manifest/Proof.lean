module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Make
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Tooling

/-!
# Preparing the outward route

Chamber operator choices and legwise reserves for the station solves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest

set_option autoImplicit false

noncomputable section

section

open Filter Set Ultra Cyl House
open scoped ContDiff Topology unitInterval FastInstances FastInstances.Normed

/-- Compact selection robust under a halo shift of the leg parameter.
Also gives a uniform clearance (lower bound for `r`) per leg. -/
private theorem select {B : Type} (P : ℕ → I → B → Prop) (r : B → ℝ)
    (h : ∀ n t, ∃ b, 0 < r b ∧ ∀ᶠ s in 𝓝 t, P n s b) :
    ∃ (b : ℕ → I → B) (δ : ℕ → ℝ), (∀ n, 0 < δ n) ∧ (∀ n t, δ n ≤ r (b n t)) ∧
      ∀ {n : Hy ℕ} {t t₀ : Hy I}, Std 1 n → dist t t₀ ≺[Budget.level 1] 1 →
        Std 1 (b n t) ∧ Ev (P n t₀ (b n t)) := by
  have single (n : ℕ) : ∃ (b : I → B) (d ε : ℝ), 0 < d ∧ (∀ t, d ≤ r (b t)) ∧
      (range b).Finite ∧ 0 < ε ∧ ∀ s t, dist t s < ε → P n s (b t) := by
    choose f hf hp using h n
    let U t := interior {s | P n s (f t)}
    obtain ⟨S, _, hS⟩ := isCompact_univ.elim_nhds_subcover U fun t _ =>
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hp t))
    obtain ⟨ε, hε, he⟩ := lebesgue_number_lemma_of_metric (c := fun t : S => U t)
      isCompact_univ (fun _ => isOpen_interior) (by rw [iUnion_subtype]; exact hS)
    choose g hg using fun t => he t trivial
    let b t := f (g t)
    have hb : (range b).Finite := (finite_range (fun t : S => f t)).subset
      (range_comp_subset_range g (fun t => f t))
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Set.exists_min_image _ r hb (range_nonempty _)
    exact ⟨b, r (b t), ε, hf _, fun _ => ht _ (mem_range_self _), hb, hε, fun s u hsu =>
      show s ∈ {s | P n s (b u)} from interior_subset (hg u (Metric.mem_ball'.mpr hsu))⟩
  choose b δ ε hδ hle hb hε he using single
  refine ⟨b, δ, hδ, hle, ?_⟩
  intro n t t₀ hn ht
  refine ⟨Std.of_mem_finite (s := range (b n)) (by ustd [hn])
    (.of_forall (hb _)) (.of_forall (mem_range_self _)), ?_⟩
  exact (Budget.infinitesimal_level_iff.mp ht (ε n) (by ustd [hn])
    (.of_forall (hε _))).mono fun h => he _ _ _ (lt_of_abs_lt h)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem small_cd {f : Hy (V 4 → E)} {j : ℕ} :
    f ≺₀g[Budget.level 1, cdGauge j] 1 ↔
      ∀ ε : Hy ℝ, Std 1 ε → Ev (0 < ε) → Ev (cdGauge j f ε) := by
  constructor
  · rintro ⟨A, hA, h⟩ ε he hp
    have ha : Ev (A ≤ ε) := by
      rcases h with h|h
      · filter_upwards [h, hp] with _ h hp using h.trans_le hp.le
      · exact (Budget.infinitesimal_level_iff.mp h ε he hp).mono fun h => (lt_of_abs_lt h).le
    filter_upwards [hA, ha] with _ hA ha using CdBall.mono hA ha
  · intro h
    refine (cdGauge_valid j).evValid.iff.mpr ⟨?_, .inr (Budget.infinitesimal_level_iff.mpr ?_)⟩
    · exact (h 1 (.const _) (.of_forall zero_lt_one)).mono fun h => ⟨_, h⟩
    · intro ε he hp
      filter_upwards [hp, h (ε / 2) (by ustd [he]) (hp.mono half_pos)] with _ hp h
      rw [abs_of_nonneg ((cdGauge_valid j).norm_nonneg _)]
      exact ((cdGauge_valid j).norm_le h).trans_lt (half_lt_self hp)

/-- Continuity along an ordinary leg controls the difference from the
anchor, even if the level-one leg is nonstandard. -/
private theorem small_leg {k : ℕ} {f : ℕ → I → V 4 → E}
    (hc : ∀ n t, (cdGauge (k + n)).Tendsto (f n) (𝓝 t) (f n t))
    {n : Hy ℕ} {t t₀ : Hy I} (hi : ¬ Std 0 n) (hn : Std 1 n) (hs : Std 1 t₀)
    (ht : dist t t₀ ≺[Budget.level 1] 1) (j : ℕ) :
    f n t - f n t₀ ≺₀g[Budget.level 1, cdGauge j] 1 := by
  refine small_cd.mpr fun ε he hp => ?_
  apply ((nearAt_nhds_iff hs).mpr ht).ev
    (p := fun t => cdGauge j (f n t - f n t₀) ε) (by ustd [hn, hs, he])
  filter_upwards [hp, not_std_iff.mp hi j (.const _)] with _ hp hj
  exact (hc n t₀ ε hp).mono fun _ h => CdBall.lower h (by omega)

end

private theorem level_subpow {K : Hy ℝ} (h : Huge 1 K) :
    Budget.level 1 ≤ Budget.subpow 0 K :=
  le_trans (fun _ ⟨_, hc, h⟩ => (Budget.subpow 1 K).down
    (h.mono fun h => h.trans (le_abs_self _)) (hc.subpow_ok K)) (h.subpow_anti le_add_self)

/-! ## Reacquiring a physical solver at the working point

At the actual leg parameter the backing fabric solves vacuum.
To provision the split mechanism we need the physical solver
there with a *subpower* estimate. Its finite-order version would
not suffice if constants or derivative loss could depend on
higher scales.

Order is handled by uniform loss in `Station.API.twist` then
overspill. To control constants, use `twist` at the anchor and
stay in the coordinatewise validity neighborhood.
-/

open PRS.Cone (VacGood)
open Render (gravLin)

private theorem acquire [Cone.Station.API] {D : Desk}
    (h : D.RawOK)
    (hraw : ∀ k, Ev (VacGood k k D.p D.raw))
    (hact : ∀ k, Ev (VacGood k k D.p D.exact)) :
    D.RawSolver := by
  intro z f ht hb hd
  have hK := h.huge.of_level (Nat.zero_le 1)
  let price (K : ℝ) (s : ℕ) := K ^ ((s : ℝ) + 1)⁻¹
  let test : Hy (ℕ → Prop) := fun s =>
    ∃ u, Twists D.p z u ∧ (∀ i, gravLin D.exact (u i) = f i) ∧
      ∀ i, cdGauge s (u i) (price D.K s)
  have low (s : ℕ) : Ev (test s) := by
    obtain ⟨k, _, hk⟩ := Cone.Station.API.twist s
    choose! ε he hx using @hk
    choose! C _ hC using @hx
    have near := small_cd.mp (h.exact_near k) (id (@ε D.p D.raw))
      (by ustd [h.p_std, h.raw_std]) ((hraw k).mono he)

    let l := 2 * s + 1
    have cost : Ev (@C D.p D.raw < price D.K l) :=
      h.huge.rpow (.const _) (.of_forall (show 0 < ((l : ℝ) + 1)⁻¹ from by positivity)) _
        (by ustd [h.p_std, h.raw_std])
    have hf : Ev (∀ i, cdGauge k (f i) (price D.K l)) :=
      eventually_all.mpr fun i => (Brick.slow_iff hK (cdGauge_valid k)).mp (hb i k) l
    filter_upwards [hraw k, hact k, near, ht, hd, cost, hf, hK.pos]
      with _ hr ha hn ht hd hc hf hp
    obtain ⟨u, hu, hg, hb⟩ := hC hr ha hn z f _ ht hd hf
    refine ⟨u, hu, hg, fun i => CdBall.mono (hb i) ?_⟩
    apply (mul_le_mul_of_nonneg_right hc.le (Real.rpow_nonneg hp.le _)).trans
    unfold price
    rw [← Real.rpow_add hp, show ((l : ℝ) + 1)⁻¹ + ((l : ℝ) + 1)⁻¹ = ((s : ℝ) + 1)⁻¹ by
      simp only [l, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      ring]

  obtain ⟨s, hs, hx⟩ := overspill test low
  obtain ⟨u, hu⟩ := ev_exists.mp hx
  refine ⟨u, hu.left, fun i j => (Brick.slow_iff hK (cdGauge_valid j)).mpr fun m => ?_, hu.right.left⟩
  filter_upwards [hs (eventually_ge_atTop j), hs (eventually_ge_atTop m), hu, hK.one_lt]
    with _ hj hm hu hp
  refine (CdBall.lower (hu.2.2 i) hj).mono (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add_left (Nat.cast_le.mpr hm) _)

/-! ## Equipping ordinary legs -/

open Boiler

variable {k : ℕ} {a : Road}

/-- A rate allowance at half order suffices because course control
gives frequency exponent twice the course cap. -/
private theorem start [Flight.ReverseAPI] (ha : a.Ready k) (n t) :
    BaseHyp ((k + n) / 2) (a.pitch n) (a.raw n t) := by
  have hc := ha.course n t
  have hg := (ha.clean n t).station
  refine {
    ticks := a.schedule.two n
    echo := hc.echo
    good := hg.good
    slice := fun b _ h => Flight.ReverseAPI.sliced (hc.base b) (h.trans (by norm_num))
    cd := hg.cd.of_le (by exact_mod_cast Nat.div_le_self _ _)
    inward := fun b _ h => Flight.ReverseAPI.inward (hc.base b)
      (Icc_subset_Icc (by norm_num) (by norm_num) h)
    freq := fun b => ?_ }
  refine ((Flight.ReverseAPI.freq hc.toBasic b).subset ?_).mono ?_
  · intro x hx
    exact le_trans (show rad x ≤ 0.138 from hx) (by norm_num [Flight.radius])
  unfold step Flight.cap
  generalize k + n = m
  have h : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem knobs (A : ℕ → ℝ) : ∃ α : ℕ → I → ℝ,
    (∀ n, Continuous (α n)) ∧ (∀ n t, A n ≤ α n t) ∧ ∀ n, α n 1 = α (n+1) 0 := by
  let c n := max (A n) (A (n - 1))
  refine ⟨fun n t => (1 - (t : ℝ)) • c n + (t : ℝ) • c (n+1),
    fun _ => by fun_prop, ?_, by simp⟩
  intro n t
  exact convex_Ici (A n) (le_max_left ..)
    (show A n ≤ c (n+1) from by simp [c]) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel ..)

private theorem dial [Flight.ReverseAPI] (ha : a.Ready k) (n : ℕ)
    (α : I → ℝ) (hα : Continuous α) :
    let d := fun t => amp (a.raw n t) (α t)
    ∀ t, Echo (a.pitch n) (d t) ∧ IsCd (k + n : ℕ) (d t) ∧
      (cdGauge (k + n)).Tendsto d (𝓝 t) (d t) := by
  intro d
  have hk : ((k + n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hs (t) := (start ha n t).slice
  have hg (t) := (ha.clean n t).station
  have he (t) := amp_echo (hg t).echo (α t)
  have hd (t) := amp_isCd hk (hs t) (hg t).cd (α t)
  intro t
  refine ⟨he t, hd t, (cdGauge_tendsto_iff_echo (a.schedule.pos n)
    (.of_forall fun t => ⟨(hd t).at_zero, he t⟩) (hd t) (he t)).mpr ?_⟩
  intro x hx
  exact tendsCAt_amp hk hx (hs t)
    (of_cdGauge_tendsto (hg t).cd (ha.cont n t) x hx) (hα.tendsto t)

/-- Prepare everything in the manifest except the clearance, using the
outward damping result leg-by-leg and making both settings and smooth
approximations agree at the joins. -/
private theorem pack [Flight.ReverseAPI] [BayAPI] (ha : a.Ready k) (hk : 800000 ≤ k) :
    ∃ M : Manifest, M.Edges k a ∧ ∀ n t,
      BayL ((k + n) / 2) (a.pitch n) (a.raw n t) (M.d n t) (M.toll n) := by
  have prep (n) := BayAPI.prepare (by omega) _ (start ha n)
    (fun t => (Render.cdGauge_drop (Nat.div_le_self ..)).tendsto (ha.cont n t))
    (by
      intro α hα d t
      obtain ⟨he, hd, hc⟩ := dial ha n α hα t
      exact ⟨he, hd.of_le (by exact_mod_cast Nat.div_le_self _ _),
        (Render.cdGauge_drop (Nat.div_le_self ..)).tendsto hc⟩)
  choose A hA using prep
  obtain ⟨α, hc, hl, hj⟩ := knobs A
  choose toll ht hb using fun n => hA n (α n) (hc n) (hl n)
  let d n t := amp (a.raw n t) (α n t)
  have join (n) : d n 1 = d (n+1) 0 := by simp only [d, ha.join, hj]
  have echo (n t) := (hb n t).echoD
  have mem (n t) := Echo.cd_mem (echo n t) (a.schedule.pos n) (dial ha n _ (hc n) t).2.1
  have cont (n t) := (dial ha n _ (hc n) t).2.2

  obtain ⟨G, hG⟩ := SprayAPI.exists_spray k a.pitch a.raw a.schedule.pos
    a.schedule.dvd_succ ha.join (fun n t => (ha.course n t).echo) ha.mem ha.cont
  obtain ⟨T, hT⟩ := SprayAPI.exists_spray k a.pitch d a.schedule.pos
    a.schedule.dvd_succ join echo mem cont
  exact ⟨⟨d, fun _ => 1, toll, G, T⟩,
    ⟨fun _ => zero_lt_one, ht, join, echo, mem, cont, hG, hT⟩, hb⟩

private theorem finish [Cone.Station.API] [Brick.API] (ha : a.Ready k) (hk : 800000 ≤ k)
    {M : Manifest} (hM : M.Edges k a)
    (hb : ∀ n t, BayL ((k + n) / 2) (a.pitch n) (a.raw n t) (M.d n t) (M.toll n)) :
    ∃ M box, OK k a M box := by
  obtain ⟨P, hp⟩ := Brick.API.rule
  obtain ⟨box, δ, hδ, hle, hit⟩ := select
    (fun n t => P (a.pitch n) (a.raw n t) (M.d n t)) House.Box.δ fun n t => by
      obtain ⟨B, ε, hB, hε, _, works⟩ := hp.craft (by omega) (hb n t)
        ((ha.ward n t).shields (hb n t).good
          ((hb n t).cd.of_le (by exact_mod_cast show 2 ≤ (k+n)/2 by omega)))
      refine ⟨B, hB, ?_⟩
      filter_upwards [ha.cont n t ε hε, hM.d_cont n t ε hε] with s hg hd
      exact works (hb n s) (CdBall.lower hg (Nat.div_le_self ..))
        (CdBall.lower hd (Nat.div_le_self ..))

  refine ⟨{ M with δ := δ }, box, ⟨{ hM with δ_pos := hδ }, hle, ?_⟩⟩
  intro n K t t₀ p base d hi hn hK h₀ ht he heB hed hcB hcd hng hnd D
  have high (j : ℕ) : Ev (j ≤ (k + n) / 2) :=
    (not_std_iff.mp hi (2*j) (.const _)).mono fun h => by omega
  have stock : D.Stock := by
    intro j
    filter_upwards [he, high j] with _ he hj
    change BayL j p _ _ _
    rw [he]
    exact (hb n t₀).mono hj
  have cl (s : Hy I) (j : ℕ) : Ev (Clean j p (a.raw n s)) := by
    filter_upwards [he, high j] with _ he hj
    rw [he]
    exact (ha.clean n s).mono (by omega)
  have vr (j) := (cl t₀ j).mono fun h => h.station
  have va (j) := (cl t j).mono fun h => h.station
  have raw : D.RawOK :=
    { huge := hK
      p_std := (hn.map a.pitch).congr (he.mono Eq.symm)
      raw_std := hn.map₂ h₀ a.raw
      dRaw_std := hn.map₂ h₀ M.d
      toll_std := hn.map M.toll
      two_le_p := (stock 0).mono fun h => h.ticks
      one_le_toll := (stock 0).mono fun h => h.one
      echo_raw := (vr 0).mono fun h => h.echo
      echo_exact := (va 0).mono fun h => h.echo
      echo_base := heB
      echo_dRaw := (stock 0).mono fun h => h.echoD
      echo_d := hed
      cd_raw j := (vr j).mono fun h => h.cd
      cd_exact j := (va j).mono fun h => h.cd
      cd_base := hcB
      cd_dRaw j := (stock j).mono fun h => h.cdD
      cd_d := hcd
      good_raw := (vr 0).mono fun h => h.good
      good_exact := (va 0).mono fun h => h.good
      slice_raw := (stock 0).mono fun h => h.slice
      vac_raw := (vr 0).mono fun h => h.vac
      vac_exact := (va 0).mono fun h => h.vac
      exact_near := small_leg ha.cont hi hn h₀ ht
      base_negl := hng
      d_near j := ((cdGauge_valid j).evValid.add
        ((hnd j).little_mono ((level_subpow hK).trans (Budget.subpow_le_poly ..)))
        (small_leg hM.d_cont hi hn h₀ ht j)).congr (.of_forall (sub_add_sub_cancel ..)) }
  obtain ⟨hs, hP⟩ := hit hn ht
  have boxed := hp.box D _ raw stock (acquire raw vr va) hs (by
    filter_upwards [he, hP] with _ he hP
    rwa [← he] at hP)
  exact ⟨{ raw, boxed with stock := stock },
    cl t₀, fun b => .of_forall ((ha.course n t₀).base b), .of_forall (ha.ward n t₀)⟩

public theorem make [Flight.ReverseAPI] [BayAPI] [Cone.Station.API] [Brick.API] :
    API where
  ok := by
    refine ⟨800000, fun _ hk _ ha => ?_⟩
    obtain ⟨_, hM, hb⟩ := pack ha hk
    exact finish ha hk hM hb

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Manifest.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest
