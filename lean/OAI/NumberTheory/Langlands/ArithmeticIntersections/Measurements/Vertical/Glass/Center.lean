module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Add
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex

/-!
Supply at the transition time of a cut oscillator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

open scoped Topology

theorem line_row (r : Port) : cutLine r r.row = r.bRow := by simp [cutLine]

theorem line_power {r : Port} (h : r.Good) : cutLine r r.power = r.bPower := by
  rw [cutLine,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne.symm)]
  ring

private def point (r : Port) (w : ℝ) := (1-w) * r.cut + w * r.power

private theorem point_back {r : Port} (h : r.Good) {w} (hw : 0 ≤ w) :
    ∃ j ∈ Set.Icc (0:ℝ) 1, (1-j)*point r w + j*r.row = r.cut := by
  suffices r.cut ∈ segment ℝ (point r w) r.row by
    rw [segment_eq_image] at this; exact this
  rw [segment_eq_uIcc]
  have h' : r.cut ∈ Set.uIcc r.row r.power := ⟨h.active.1.le,h.active.2.le⟩
  rw [Set.mem_uIcc] at h' ⊢
  rcases h' with ⟨ha,hb⟩|⟨ha,hb⟩
  · right
    exact ⟨ha,by unfold point; linarith [mul_le_mul_of_nonneg_left hb hw]⟩
  · left
    exact ⟨by unfold point; linarith [mul_le_mul_of_nonneg_left ha hw],hb⟩

variable [Process] [Helpers] [Nontrivial N] {P : Probe c.D.data L}

private theorem blend {r : Port} {Z} {a b d e θ : ℝ}
    (ha : Supply c P K (0,a) Z (cutLine r a - d))
    (hb : Supply c P K (0,b) Z (cutLine r b - e))
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Supply c P K (0,(1-θ)*a+θ*b) Z
      (cutLine r ((1-θ)*a+θ*b) - ((1-θ)*d+θ*e)) :=
  (ha.vertical_interp hb hθ).lower (by unfold cutLine; exact le_of_eq (by ring))

omit [Nontrivial N] in
private theorem contract {Z t b d}
    (start : ∃ a, Supply c P K (0,t) Z a)
    (step : ∀ e, d < e → Supply c P K (0,t) Z (b-e) →
      ∃ e' < e, Supply c P K (0,t) Z (b-e')) :
    Supply c P K (0,t) Z (b-d) := by
  by_contra h
  let s := {a | Supply c P K (0,t) Z a}
  have ub : BddAbove s := ⟨b-d, fun a ha =>
    le_of_not_gt fun hh => h (Supply.lower ha hh.le)⟩
  have hs : Supply c P K (0,t) Z (sSup s) := Supply.of_all_lt fun a ha => by
    obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup (s := s) start ha
    exact Supply.lower hx hax.le
  have lt : sSup s < b-d := lt_of_not_ge fun hh => h (hs.lower hh)
  obtain ⟨e,he,h'⟩ := step (b-sSup s) (by linarith) (by simpa)
  linarith [le_csSup ub (show b-e ∈ s from h')]

variable [GateStartAPI] {o : Var}

local notation "X" => K.osc.row o
local notation "Y" => K.osc.power o
local notation "Z" => K.osc.delta o
local notation "R" => K.osc.port o

omit [Process] [Helpers] in
private theorem start {t A} (hK : K.Good) (live : K.Live t A) :
    ∃ d, Supply c P K (0,t) A d := by
  obtain ⟨d, hd⟩ := exists_gauss_all K.osc.base A
  exact ⟨d,(GateStartAPI.law ..).supply_default hK live hd⟩

private theorem fixed (hK : K.Good) (ho : o ∈ K.osc.dom)
    (hz : Supply c P K (0,(R).cut) Z (cutLine R (R).cut))
    {w} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (ly : K.Live (point R w) Y) (lz : K.Live (point R w) Z)
    {d} (hd : 0 < d)
    (vz : Supply c P K (0,point R w) Z (cutLine R (point R w)-d)) :
    Supply c P K (0,(R).cut) X (cutLine R (R).cut-d) := by
  have hr := hK.good o ho
  have lx := (hK.live_cut ho).1
  refine contract (start hK lx) fun e he hx => ?_
  have pos := hd.trans he
  have hy : Supply c P K (0,(R).cut) Y (cutLine R (R).cut - e) :=
    hx.add (hz.lower (sub_le_self _ pos.le)) lx (hK.delta_live o)
  have pow : Supply c P K (0,(R).power) Y (cutLine R (R).power - 0) := by
    rw [sub_zero,line_power hr]
    exact (GateStartAPI.law ..).supply_power hK ho
  let e' := max ((1-w)*e) d
  have pe : 0 < e' := lt_max_of_lt_right hd
  refine ⟨e', max_lt (by linarith [mul_pos hw.1 pos]) he, ?_⟩
  have vy : Supply c P K (0,point R w) Y (cutLine R (point R w)-e') := by
    have h := blend hy pow (θ := w) ⟨hw.1.le,hw.2⟩
    rw [mul_zero, add_zero] at h
    exact h.lower (sub_le_sub_left (le_max_left _ _) _)
  have vx := vy.sub (vz.lower (sub_le_sub_left (le_max_right _ _) _)) ly lz
  rw [Osc.power_eq, add_sub_cancel_right] at vx
  obtain ⟨j,hj,eq⟩ := point_back hr hw.1.le
  have row : Supply c P K (0,(R).row) X (cutLine R (R).row - e') := by
    rw [line_row]
    exact ((GateStartAPI.law ..).supply_row hK ho).lower (sub_le_self _ pe.le)
  simpa only [eq, show (1-j)*e'+j*e' = e' by ring] using blend vx row hj

private theorem close (hK : K.Good) (ho : o ∈ K.osc.dom)
    (hz : Supply c P K (0,(R).cut) Z (cutLine R (R).cut))
    {d} (hd : 0 < d) :
    Supply c P K (0,(R).cut) X (cutLine R (R).cut-d) := by
  refine Charge.of_forall_pos fun ε he => ?_
  have ic : Set.Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have lim : Tendsto (point R) (𝓝 0) (𝓝 (R).cut) := by
    simpa [point] using
      (show Continuous (point R) by unfold point; fun_prop).tendsto 0
  obtain ⟨w,⟨S, hc, hl⟩, hw⟩ :=
    (((lim.mono_left nhdsWithin_le_nhds).eventually (near P hK _ (half_pos he))).and ic).exists
  obtain ⟨a, ha⟩ := start (P := P) hc.target (hl _ (hK.delta_live o))
  let e := cutLine R (point R w) - a
  have sm : ∀ᶠ θ in 𝓝 (0:ℝ), θ*e < d :=
    (show Continuous (· * e) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd))
  have lim' : Tendsto (fun θ => point R (θ*w)) (𝓝 0) (𝓝 (R).cut) :=
    lim.comp (by simpa using (show Continuous (· * w) by fun_prop).tendsto 0)
  have ev := (lim'.eventually (near P hc.target _ (half_pos he))).and sm
  obtain ⟨θ, ⟨⟨U, hu, hl'⟩, sm⟩, hp, hq⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and ic).exists
  have hz' := hz.extend Kit.sub_add hc.target
  have vz : Supply c P (K.add S) (0,point R (θ*w)) Z (cutLine R (point R (θ*w))-d) := by
    have h := blend (r := R) («Z» := Z) (K := K.add S) (P := P)
      (a := (R).cut) (d := 0) (b := point R w) (e := e) (by rw [sub_zero]; exact hz')
      (by simpa [e] using ha) (θ := θ) ⟨hp.le,hq⟩
    rw [show (1-θ)*(R).cut+θ*point R w = point R (θ*w) by unfold point; ring,
      mul_zero, zero_add] at h
    exact h.lower (sub_le_sub_left sm.le _)
  have result := fixed hu.target ho (hz'.extend Kit.sub_add hu.target)
    (w := θ*w) ⟨mul_pos hp hw.1,(mul_le_of_le_one_left hw.1.le hq).trans hw.2⟩
    (hl' _ (hc.target.live_cut ho).2) (hl' _ (hc.target.delta_live o))
    hd (vz.extend Kit.sub_add hu.target)
  have h := (result.charge.reflect_add hu).reflect_add hc
  rw [add_zero, add_halves] at h
  rw [zero_add]; exact h

theorem center (hK : K.Good) (ho : o ∈ K.osc.dom)
    (hz : Supply c P K (0,(R).cut) Z (cutLine R (R).cut)) :
    Supply c P K (0,(R).cut) X (cutLine R (R).cut) ∧
    Supply c P K (0,(R).cut) Y (cutLine R (R).cut) := by
  have hx : Supply c P K (0,(R).cut) X (cutLine R (R).cut) :=
    Supply.of_all_lt fun _ h => by simpa using close hK ho hz (sub_pos.mpr h)
  exact ⟨hx, hx.add hz (hK.live_cut ho).1 (hK.delta_live o)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
