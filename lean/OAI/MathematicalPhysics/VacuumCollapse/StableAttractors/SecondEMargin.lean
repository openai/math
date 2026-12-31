module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowSettingsCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- end internal

/-!
# Margins to the horizon in support restrictions

* Stability as we update the horizon. Channels can remain fixed through
  small uniform perturbations of the graph: our placement regions require
  a strict gap, and the channel patch is compact. For prescribed exterior
  stress we use a margin condition, automatic by periodicity for an
  individual background.
* Other tools for perturbations: some Cv (jet convergence) APIs.

Used in the deformation in V E4.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology Cyl ER

/-! ## Stability of margins -/

section
variable {k : ℕ∞} {s : Side} {g : GField} {h : Horizon} {L : ℝ}

namespace Cyl

/-- Establish periodic property by testing at converging points. -/
theorem PeriodCompact.ev_all {S} (D : PeriodCompact L S) {P : ℋ (X 4 → Prop)}
    (hp : Ev (Periodic P L))
    (step : ∀ (x : ℋ (X 4)), Ev (x ∈ S) → ∀ y ∈ S, Cv x y → Ev (P x)) :
    Ev (∀ x ∈ S, P x) := /-impl-/ by
  have he : Ev (∀ x ∈ S ∩ {x | x 0 ∈ Icc 0 L}, P x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hc⟩ := exists_cv_mem D.compact hx
    exact step x (hx.mono fun hx => hx.1) y hy.1 hc
  evt [hp, he]
  exact D.all_of_block (fun x _ => hp x) he

theorem ev_tube {P : ℋ (X 4 → Prop)} (hl : 0 < L) (hp : Ev (Periodic P L))
    (step : ∀ (x : ℋ (X 4)), Ev (x ∈ tube 1) → ∀ y ∈ tube 1, Cv x y → Ev (P x)) :
    Ev (∀ x ∈ tube 1, P x) := /-impl-/
  (PeriodCompact.tube hl 1).ev_all hp step

/-- Uniform convergence of radial horizons. -/
theorem IsHorizon.ev_close {h' : ℋ Horizon} {k' : ℕ∞}
    (hh : IsHorizon k s g univ h) (hl : 0 < L) (hp : Periodic h L)
    (hh' : Ev (∃ g', IsHorizon k' s g' univ h'))
    (hp' : Ev (Periodic h' L))
    (hc : ∀ (x : ℋ (X 4)) y, Cv x y → 0 < rad y → Cv (h' x) (h y))
    {ε : ℝ} (he : 0 < ε) :
    Ev (∀ x, |h' x - h x| ≤ ε) := /-impl-/ by
  have sphere : Ev (∀ x ∈ tube 1, rad x = 1 → |h' x - h x| ≤ ε) := by
    refine ev_tube hl ?_ ?_
    · evt [hp']
      intro x
      beta_reduce
      rw [hp, hp', periodic_rad_add (L := L)]
    intro x _ y _ cx
    rw [Ev.imp_iff]
    intro hx
    have ry : rad y = 1 :=
      isClosed_singleton.mem_of_tendsto (cx.post continuous_rad.continuousAt) hx
    have yp : 0 < rad y := ry.symm ▸ zero_lt_one
    have hd := ((hc x y cx yp).sub (cx.post (hh.reg y trivial yp).continuousAt)).abs
    rw [sub_self, abs_zero] at hd
    exact hd.eventually (ge_mem_nhds he)
  evt [hh', sphere]
  obtain ⟨_, hh'⟩ := hh'
  intro x
  rw [hh'.radial x, hh.radial x]
  by_cases hx : x.tail = 0
  · simpa only [hx, ang_zero, hh.axis, hh'.axis, sub_self, abs_zero] using he.le
  have heq : rad (X.cons (x 0) (ang x.tail)) = 1 := by rw [rad_cons, len_ang hx]
  exact sphere _ (tube_mem.mpr heq.le) heq

end Cyl

theorem ER.SameChannels.channels {p q : Settings} (h : SameChannels p q) {D}
    (hs : ∃ d > 0, q.Channels k D d) : ∃ d > 0, p.Channels k D d := /-impl-/ by
  obtain ⟨d, hd, hg, hc, hp, hsc⟩ := hs
  rw [← h.gauge] at hg
  rw [← h.constraint] at hc
  rw [← h.cap] at hp
  rw [← h.scale] at hsc
  exact ⟨d, hd, hg, hc, hp, hsc⟩

namespace ER.Settings

variable {a : ℝ} {p : Settings}

theorem Cap.patch_f (cp : p.Cap a L h) (hh : IsHorizon k s g univ h) (hl : 0 < L) :
    PeriodCompact L (tsupport p.f) := /-impl-/ by
  refine (PeriodCompact.tube hl 1).subset
    (fun _ hx => hh.tube_of_gap (cp.supported hx).le)
    (isClosed_tsupport _) (Cyl.Periodic.closure_mem ?_)
  exact fun x => congrArg (· ≠ 0) (congrFun cp.periodic.f x)

/-- The prescribed exterior stress has uniform strict clearance. -/
theorem Cap.margin (cp : p.Cap a L h)
    (hh : IsHorizon k s g univ h) (hl : 0 < L) (hp : Cyl.Periodic h L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ tsupport p.f, gap h x ≤ -δ := /-impl-/ by
  have D := cp.patch_f hh hl
  obtain ⟨δ, hδ, hs⟩ := hh.margin D.compact (fun _ hx => cp.supported hx.1)
  exact ⟨δ, hδ, D.all_of_block (fun x _ => by rw [gap_periodic hp]) hs⟩

-- begin internal

private theorem persists {h' : Horizon} {x : X 4} {ε δ : ℝ} (he : ε < δ)
    (hn : |h' x - h x| ≤ ε) (hm : gap h x ≤ -δ) :
    gap h' x < 0 := by
  unfold gap at hm ⊢
  linarith only [hm, he, (abs_le.mp hn).1]

private theorem stable_channels {W : Horizon → Set (X 4)} {δ : ℝ}
    (hh : IsHorizon k s g univ h)
    (hgap : ∀ x ∈ W h, gap h x < 0)
    (change_room : ∀ h' x, x ∈ W h → gap h' x < 0 → x ∈ W h')
    (hc : ∃ d > 0, p.Channels ⊤ (W h) d)
    (hδ : 0 < δ) :
    ∃ ε > 0, ε < δ ∧ ∀ h' : Horizon, (∀ x, |h' x - h x| ≤ ε) →
      ∀ p' : Settings, SameChannels p' p → ∃ d > 0, p'.Channels ⊤ (W h') d := by
  obtain ⟨d, hd, hc⟩ := hc
  obtain ⟨μ, hμ, hm⟩ := hh.margin hc.patch_compact (fun _ hx => hgap _ (hc.patch_subset hx))
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min hδ hμ)
  obtain ⟨hεδ, hεμ⟩ := lt_min_iff.mp he'
  refine ⟨ε, he, hεδ, fun h' hn p' hs => hs.channels ⟨d, hd, hc.of_patch ?_⟩⟩
  exact fun x hx => change_room h' x (hc.patch_subset hx) (persists hεμ (hn x) (hm x hx))

-- end internal

theorem Inner.near (cp : p.Inner a L h) (hh : IsHorizon k s g univ h) :
    ∃ ε > 0, ∀ h' : Horizon, (∀ x, |h' x - h x| ≤ ε) →
      ∀ p' : Settings, SameChannels p' p → p'.Inner a L h → p'.Inner a L h' := /-impl-/ by
  obtain ⟨ε, he, _, hc⟩ := stable_channels (W := room a L)
    hh (fun _ hx => hx.2.1) (fun _ _ hx hg => ⟨hx.1, hg, hx.2.2⟩) cp.channels zero_lt_one
  exact ⟨ε, he, fun h' hn p' hs cp' => { cp' with channels := hc h' hn p' hs }⟩

/-- Update horizon on the `Cap` side. Uniformity in settings as long as the
channels are fixed and the prescribed stress maintains a margin. -/
theorem Cap.near (cp : p.Cap a L h) (hh : IsHorizon k s g univ h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ h' : Horizon, (∀ x, |h' x - h x| ≤ ε) →
      ∀ p' : Settings, SameChannels p' p → p'.Cap a L h →
      (∀ x ∈ tsupport p'.f, gap h x ≤ -δ) →
      p'.Cap a L h' := /-impl-/ by
  obtain ⟨ε, he, he', hc⟩ := stable_channels (W := tailRoom a L)
    hh (fun _ hx => hx.2) (fun _ _ hx hg => ⟨hx.1, hg⟩) cp.channels hδ
  refine ⟨ε, he, fun h' hn p' hs cp' hf => {
    cp' with channels := hc h' hn p' hs, supported := ?_ }⟩
  exact fun x hx => persists he' (hn x) (hf x hx)

end ER.Settings

end

/-! ## Cv wrappers -/

section Cv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ∞}
  {u : ℋ (X 4 → E)} {v : X 4 → E} {D D' : Set (X 4)}

theorem Wave.JetsCv.sub_low (h : Wave.JetsCv k D u v) (hj : j ≤ k) (hs : D' ⊆ D) :
    Wave.JetsCv j D' u v := /-impl-/
  fun x hx y hy hc => (h x (hx.mono fun hz => hs hz) y (hs hy) hc).lower hj

theorem ER.SettingsCv.mono {p : ℋ Settings} {q : Settings}
    (h : SettingsCv k D p q) (hj : j ≤ k) (hs : D' ⊆ D) : SettingsCv j D' p q := /-impl-/
  ⟨h.same, h.Lambda, h.ell.sub_low (add_le_add_left hj 1) hs, h.conn.sub_low hj hs,
   h.T.sub_low hj hs, h.b.sub_low hj hs, h.f.sub_low hj hs⟩

theorem Cyl.TubeCv.jets (h : TubeCv k u v) : Wave.JetsCv k (tube 1) u v := /-impl-/
  fun x hx y _ hc => h x y hc hx

theorem Wave.JetsCv.tubeCv (h : Wave.JetsCv k (tube 1) u v) : TubeCv k u v := /-impl-/
  fun x y hc hx => h x hx y ((tube_closed (R := 1)).mem_of_tendsto hc hx) hc

theorem Cyl.TubeCv.fixed (h : COn k v (tube 1)) : TubeCv k v v := /-impl-/
  Wave.JetsCv.tubeCv fun _ _ y hy hc => CvJet.fixed (h y hy) hc

theorem Cyl.TubeCv.congr {w : ℋ (X 4 → E)} (h : TubeCv k u v)
    (he : Ev (w = u)) : TubeCv k w v := /-impl-/
  fun x y hc hx => (h x y hc hx).congr (he.mono fun e => e ▸ .rfl) .rfl

theorem Cyl.TubeCv.tensorCv {g : ℋ TenF} {g₀ : TenF}
    (h : TubeCv k g g₀) : TubeCv k (tensor g) (tensor g₀) := /-impl-/ by
  intro x y hc hx
  exact CvJet.pi fun i => CvJet.pi fun j => (h x y hc hx).apply s(i, j)

theorem Cyl.TubeCv.met {g : ℋ TenF} {g₀ : TenF}
    (h : TubeCv k g g₀) : MetCmp k (tensor g) 0 (tensor g₀) := /-impl-/ by
  intro t s x y ht hx hb
  simp only [sub_zero] at ht
  exact h.tensorCv _ _ (Cv.post (ht.prodMk_nhds hx) (X.consEquiv 3).continuous.continuousAt)
    (hb.mono fun h => tube_mem_cons.mpr h)

theorem Cyl.HorCmp.cv {u : ℋ Horizon} {v : Horizon} (h : HorCmp k u 0 v)
    (x : ℋ (X 4)) (y : X 4) (hc : Cv x y) (hy : 0 < rad y) :
    Cv (u x) (v y) := /-impl-/ by
  have ht : Cv (x 0 - 0) (y 0) := by
    simpa only [sub_zero] using hc.post (continuous_apply 0).continuousAt
  have hs : Cv (X.tail x) y.tail := hc.post (X.tailL 3).continuous.continuousAt
  simpa using (h ht hs (rad_pos.mp hy)).val

end Cv

variable {k : ℕ∞} {L : ℝ}

namespace ER
open Wave

theorem SameChannels.eq_auxCh {s t : Settings} (h : SameChannels s t) :
    s.auxCh = t.auxCh := /-impl-/ by
  unfold Settings.auxCh
  rw [h.gauge, h.scale]

namespace SettingsCv

variable {D W : Set (X 4)} {s : ℋ Settings} {t : Settings}

theorem base_a (h : SettingsCv k D s t) :
    JetsCv k D s.base.a t.base.a := /-impl-/ by
  intro x hx y hy hc
  refine CvJet.pi ?_
  intro i
  cases i with
  | z i => exact (h.ell x hx y hy hc).pd i le_rfl
  | conn i jk => exact ((h.conn x hx y hy hc).apply i).apply jk
  | T i => exact (h.T x hx y hy hc).apply i
  | b i => exact (h.b x hx y hy hc).apply i

/-- Cv for effective auxiliaries of the repeated law, in
regularity `k` (regardless of the regularity `j` for the input field). -/
theorem rep_a {j l : ℕ∞} {d a : ℝ} {v : ℋ TenF} {u : TenF}
    (h : SettingsCv k D s t)
    (hr : RepeatOn l W d a L t.auxCh)
    (hs : repeatSet L W ⊆ D)
    (hv : JetsCv j D v u)
    (hl : k ≤ l) :
    JetsCv k D ((s.repeated a L).freeze v).a ((t.repeated a L).freeze u).a := /-impl-/ by
  intro x hx y hy hc
  refine CvJet.add (h.base_a x hx y hy hc) ?_
  refine ((hr.cvJet (hv.sub_low le_rfl hs) hc).lower hl).congr ?_ .rfl
  evt [h.same] with hs'
  change responseRep _ _ s.auxCh v =ᶠ[_] _
  rw [hs'.eq_auxCh]

end SettingsCv
end ER

namespace Background

variable {b : Background} {p : ℋ (Side → Settings)}

theorem cvSettings (hr : b.RegPar k)
    (hfix : Ev (∀ s, p s = { b.par s with b := (p s).b, f := (p s).f }))
    (hb : ∀ s, TubeCv k (p s).b (b.par s).b)
    (hf : ∀ s, TubeCv k (p s).f (b.par s).f)
    (s : Side) :
    SettingsCv k (tube 1) (p s) (b.par s) := /-impl-/
  { same := by
      evt [hfix]
      rw [hfix]
      exact ⟨rfl, rfl, rfl, rfl⟩
    Lambda := by
      apply tendsto_const_nhds.congr'
      exact (show Ev ((b.par s).Lambda = (p s).Lambda) from hfix.mono fun h => by rw [h])
    ell := ((TubeCv.fixed (hr s).ell).congr (hfix.mono fun h => by rw [h])).jets
    conn := ((TubeCv.fixed (hr s).conn).congr (hfix.mono fun h => by rw [h])).jets
    T := ((TubeCv.fixed (hr s).T).congr (hfix.mono fun h => by rw [h])).jets
    b := (hb s).jets
    f := (hf s).jets }

theorem SmoothMove.cvSettings (h : b.SmoothMove k p) (hr : b.RegPar k) (s : Side) :
    SettingsCv k (tube 1) (p s) (b.par s) := /-impl-/
  Background.cvSettings hr h.fixed h.cv_b h.cv_f s

end Background

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
