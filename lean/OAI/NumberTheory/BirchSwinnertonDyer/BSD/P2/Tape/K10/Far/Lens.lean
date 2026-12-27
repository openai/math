module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell

/-!
# Focus filter

A lens is the datum of one profile, positive but small mass, at fixed width.
Forward to any focus sequence via `Lens.pass`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

def cheap (T : Tape A) (w : ℝ) (p : Profile) (δ : ℝ) : Prop :=
  -cutDeg (T.kernel w p) ≤ w * p.nu + δ * p.mu

structure Lens (T : Tape A) (w : ℝ) (z : TimeAxis) where
  p : Profile
  lsc : p.Lsc
  pos : 0 < p.mu
  bound : p.mu ≤ w
  k_rat : Rational (T.kernel w p)

namespace Lens

variable {T : Tape A} {w : ℝ} {z : TimeAxis} {F : Level}

private lemma small (F : Level) (z : TimeAxis) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ p : Profile, p.Within F z δ → p.mu ≤ ε := by
  let c : TimeCell := ⟨F,F.res z.g,z.t-1,z.t+1,by linarith⟩
  obtain ⟨d,hd,h⟩ := shrink c.closedProfile.mu he
  refine ⟨_,lt_min hd one_pos,fun p hp => ?_⟩
  rw [← Profile.mu_smul] at h
  refine (Profile.mu_mono ?_).trans h
  intro x
  rw [Profile.smul_apply]
  by_cases hx : p x = 0
  · rw [hx]
    exact mul_nonneg hd.le (c.closedProfile_nonneg _)
  · have h1 := abs_le.mp ((hp.radius _ hx).trans (min_le_right ..))
    have mem : x ∈ closure c.set := by
      rw [TimeCell.closure_set]
      exact ⟨⟨sub_le_comm.mp (by linarith only [h1]), by dsimp [c]; linarith only [h1]⟩,hp.colour _ hx⟩
    simpa [c.closedProfile_apply,mem] using (hp.height _).trans (min_le_left ..)

section
variable (q : Lens T w z)

abbrev k := T.kernel w q.p
abbrev m := q.p.mu
abbrev ξ := q.p.nu
def height := ⨆ x, q.p x

lemma ξpos : 0 < q.ξ :=
  (Profile.nu_nonneg q.lsc.nonneg).lt_of_ne' (fun h =>
    q.pos.ne' ((Profile.mu_eq_zero_iff q.lsc.nonneg).mpr ((Profile.nu_eq_zero_iff q.lsc.nonneg).mp h)))

include q in
lemma wp : 0 < w := q.pos.trans_le q.bound

include q in
lemma mass_obj [T.Base] : mass (T.obj w) = w := by rw [T.mass_obj, posPart_eq_self.mpr q.wp.le]

lemma sz [T.Base] : size q.k = w - q.m := by
  rw [k,T.size_kernel _ q.lsc.nonneg,posPart_eq_self.mpr (sub_nonneg.mpr q.bound)]

lemma codim [T.Base] : mass (T.obj w) - size q.k = q.m := by rw [q.mass_obj,q.sz,sub_sub_cancel]

lemma le_height (x) : q.p x ≤ q.height :=
  le_ciSup (by
    obtain ⟨c,h⟩ := q.p.bounded
    exact ⟨c, by rintro _ ⟨y,rfl⟩; exact (le_abs_self _).trans (h y)⟩) x

end

def band (F : Level) (δ : ℝ) : Set (Lens T w z) :=
  {q | q.p.Within F z δ ∧ cheap T w q.p δ}

private lemma band_sub {E} {a b : ℝ} (h : E ≤ F) (d : a ≤ b) :
    (band F a : Set (Lens T w z)) ⊆ band E b := by
  rintro q ⟨near,c⟩
  refine ⟨⟨(near.mono d).height, (near.mono d).radius,fun x hx => ?_⟩,
    c.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right d q.pos.le))⟩
  simpa using congrArg (Level.restr h) (near.colour x hx)

variable (T w z) in
def focus (F : Level) : Filter (Lens T w z) :=
  ⨅ δ ∈ Set.Ioi (0 : ℝ), 𝓟 (band F δ)

variable (T w z) in
def deep : Filter (Lens T w z) := ⨅ F : Level, focus T w z F

lemma basis : (focus T w z F).HasBasis (0 < ·) (band F) :=
  hasBasis_biInf_principal (S := Set.Ioi 0)
    (fun _ hd _ he => ⟨_,show (0 : ℝ) < _ from lt_min hd he,band_sub le_rfl (min_le_left ..),
      band_sub le_rfl (min_le_right ..)⟩)
    Set.nonempty_Ioi

lemma focus_anti : Antitone (focus T w z) := fun _ _ h =>
  iInf_mono fun _ => iInf_mono fun _ => principal_mono.mpr (band_sub h le_rfl)

lemma deeper (F) : deep T w z ≤ focus T w z F := iInf_le _ _

lemma band_mem {δ} (hd : 0 < δ) : band F δ ∈ focus T w z F :=
  basis.mem_of_mem hd

lemma near {δ} (hd : 0 < δ) : ∀ᶠ q in focus T w z F, q.p.Within F z δ :=
  mem_of_superset (band_mem hd) (fun _ h => h.1)

variable (T w z F)

lemma tendsto_m : Tendsto m (focus T w z F) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun q => h.trans q.pos, fun ε he => ?_⟩
  obtain ⟨δ,hd,h⟩ := small F z (half_pos he)
  exact (near hd).mono fun q hq => (h _ hq).trans_lt (half_lt_self he)

lemma ratio : Tendsto (fun q => q.ξ / q.m) (focus T w z F) (𝓝 z.R) := by
  have t : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · have h : Tendsto (fun d => Real.exp (z.t - d)) (𝓝[>] (0 : ℝ)) (𝓝 z.R) := by
      simpa [TimeType.R] using (t.const_sub z.t).rexp
    obtain ⟨d,hd,lt⟩ := (eventually_mem_nhdsWithin.and (h.eventually_const_lt ha)).exists
    filter_upwards [near hd] with q hq
    refine lt.trans_le ((le_div_iff₀ q.pos).mpr ?_)
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, mul_comm q.ξ, ← Real.exp_neg]
    exact Profile.mu_le_of_support q.lsc.nonneg
      (fun x hx => by linarith only [abs_le.mp (hq.radius _ hx)])
  · have h : Tendsto (fun d => Real.exp (z.t + d)) (𝓝[>] (0 : ℝ)) (𝓝 z.R) := by
      simpa [TimeType.R] using (t.const_add z.t).rexp
    obtain ⟨d,hd,lt⟩ := (eventually_mem_nhdsWithin.and (h.eventually_lt_const ha)).exists
    filter_upwards [near hd] with q hq
    exact ((div_le_iff₀ q.pos).mpr (Profile.nu_le_of_support q.lsc.nonneg
      (fun x hx => by linarith only [abs_le.mp (hq.radius _ hx)]))).trans_lt lt

lemma tendsto_height : Tendsto height (focus T w z F) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun q => h.trans_le
    ((q.lsc.nonneg _).trans (q.le_height 1)), fun ε he => ?_⟩
  exact (near (half_pos he)).mono fun q hq =>
    (ciSup_le hq.height).trans_lt (half_lt_self he)

variable {T w z F}

lemma pass {ι : Type*} {l : Filter ι} {p : ι → Profile} {P : Profile → Prop}
    (h : ∀ᶠ q in focus T w z F, P q.p)
    (hw : 0 < w) (ok : ∀ᶠ i in l, (p i).Lsc ∧ 0 < (p i).mu ∧ Rational (T.kernel w (p i)))
    (near' : ∀ δ > 0, ∀ᶠ i in l, (p i).Within F z δ)
    (cost : ∀ δ > 0, ∀ᶠ i in l, cheap T w (p i) δ) :
    ∀ᶠ i in l, P (p i) := by
  obtain ⟨δ,hd,H⟩ := basis.mem_iff.mp h
  obtain ⟨η,he,hle⟩ := small F z hw
  filter_upwards [ok,near' δ hd,near' η he,cost δ hd] with i hi nd ne c
  exact @H ⟨_,hi.1,hi.2.1,hle _ ne,hi.2.2⟩ ⟨nd,c⟩

variable [Shifts A] [T.Good]

lemma pass_pulse {P : Profile → Prop} {B : ℕ → FreqBox}
    (h : ∀ᶠ q in focus T w z F, P q.p) (hw : 0 < w) (hb : ThinBox z.t B) :
    ∀ᶠ n in atTop, P ((B n).pulse F (F.res z.g)) := by
  let p n := (B n).pulse F (F.res z.g)
  refine pass h hw (.of_forall fun n => ⟨(B n).lsc_pulse .., (B n).mu_pulse_pos ..,
    T.rational_kernel_pulse ..⟩) (fun δ hd => hb.within_pulse F hd) fun δ hd => ?_
  let c := T.rates (some F)
  have t : Tendsto (fun n => ((p n).nu / (p n).mu) * (c * ((B n).h * (B n).len⁻¹))) atTop (𝓝 0) := by
    simpa using (hb.tendsto_nu_div_mu_pulse F (F.res z.g)).mul
      (hb.tendsto_h_mul_inv.const_mul c)
  filter_upwards [t.eventually_le_const hd, hb.tendsto_μ.eventually_le_const hw] with n hn hw
  rw [div_mul_eq_mul_div, div_le_iff₀ ((B n).mu_pulse_pos ..)] at hn
  refine (T.cost_bound_pulse hw ..).trans ?_
  unfold p c at *
  linarith only [hn]

variable (T z F)

lemma focus_ne (hw : 0 < w) : (focus T w z F).NeBot := by
  refine ⟨fun e => ?_⟩
  exact (pass_pulse (P := fun _ => False)
    (show ∀ᶠ _ in focus T w z F, False by simp [e])
    hw (FreqBox.testBox_thin z.t)).exists.choose_spec

lemma deep_ne (hw : 0 < w) : (deep T w z).NeBot := by
  have := focus_ne T z Classical.ofNonempty hw
  have := Filter.NeBot.nonempty (focus T w z Classical.ofNonempty)
  exact iInf_neBot_of_directed (fun F E =>
    ⟨F ⊔ E,focus_anti le_sup_left,focus_anti le_sup_right⟩) (fun F => focus_ne T z F hw)

end Lens

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
