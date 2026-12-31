module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round

/-!
# Liftability of ray families

We often vary the launch phase and time and need to use ordinary
finite inequalities (in K) via the mean value theorem. Liftability
of the endpoint family is thus useful. A uniform analytic width on the
metrics and safety through all the flights gives this using
`TravelAPI`. For the round services we can obtain all three of these
facts (uniform fee, safety, liftability) from the profile hypothesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Set ZoomCalc
open scoped Matrix

variable [Zoom]

theorem exists_fine (h : ℝ) : ∃ τ, Fine h τ := by
  let p := max 1 h
  obtain ⟨τ,hτ⟩ := exists_reads (mon p)
  exact ⟨τ,p,_,hτ,.mon p, lt_of_lt_of_le zero_lt_one (le_max_left ..),le_max_right ..⟩

/-- Render a whole family of safe flights, with uniform fee and a metric lift
through the corresponding discs. Units are even allowed to vary. -/
theorem lifts_endpoint [TravelAPI] {h : ℝ} {g : Background K} {U : Set K4}
    (hg : LiftsOn g U) {S : Set (Phase K × K)}
    (safe : ∀ b ∈ S, ∃ w, Safe h w g b.1 b.2)
    (dom : ∀ b ∈ S, ∀ t ∈ Icc (0 : K) 1, disc h (track g b.1 b.2 t).1 ⊆ U) :
    LiftsOn (endpoint g) S := by
  obtain ⟨g',hg'⟩ := hg
  obtain ⟨τ,hτ⟩ := exists_fine h
  refine ⟨fun b => Raw.sail τ g' b.1 b.2, ?_⟩
  intro b hb x hx
  obtain ⟨w,hs⟩ := safe b hb
  exact hs.reads (fun t ht => hg'.mono (dom b hb t ht)) hτ hx.fst hx.snd

namespace Round

variable {m s E C : K} {g : Background K}

/-- All launch data in the round service. -/
def domain (s : K) (g : Background K) : Set (Phase K × K) :=
  {p | Seed s g p.1 ∧ |p.2| ≤ 4}

theorem Service.in_band (r : Service C m s E g) {z : Phase K}
    (hz : Seed s g z) {t : K} (ht : |t| ≤ 4) : (sail g z t).1 ∈ band :=
  (r.read hz ht).frame.band.trans (by norm_num)

theorem Service.paid (r : Service C m s E g) {h : ℝ} (hh : 0 ≤ h)
    (hr : Low h (1e-5*s))
    (hg : ∀ x ∈ band, Hol g (disc h x)) {z : Phase K}
    (hz : Seed s g z) {t : K} (ht : |t| ≤ 4) :
    Safe h (scale 1) g z t := by
  have hw : (scale 1).Pays h := by
    simp only [scale, abs_one]
    exact ⟨Price.one.mono (neg_nonpos.mpr hh), Price.one.mono (neg_nonpos.mpr hh),
      ExactPrice.one.low.mono hh, ExactPrice.one.low.mono hh⟩
  have hu (u : K) (hu : u ∈ uIcc 0 t) : Hol g (disc h (sail g z u).1) := by
    apply hg
    refine r.in_band hz (abs_le.mpr ?_)
    exact uIcc_subset_Icc (by constructor <;> norm_num) (abs_le.mp ht) hu
  simpa only [rescale, one_smul, Prod.mk.eta, div_one]
    using (r.fuel hz ht).1.paid 1 h one_ne_zero hw hh hr hu

theorem Service.uniform_fee (r : Service C m s E g) (hp : Profile m s E g) :
    ∃ h, 0 ≤ h ∧
      LiftsOn g {y | ∃ x ∈ band, y ∈ disc h x} ∧
      ∀ b ∈ domain s g, Safe h (scale 1) g b.1 b.2 := by
  obtain ⟨e,hl,hg⟩ := hp.breathes
  have hn : 0 < 1e-5*s :=
    mul_pos (by norm_num) ((pow_pos hp.m_pos _).trans_le hp.s_lo)
  obtain ⟨p,hr⟩ := exists_exact hn.ne'
  let h := max (max 0 e) p
  have he : e ≤ h := (le_max_right ..).trans (le_max_left ..)
  have hh : 0 ≤ h := (le_max_left ..).trans (le_max_left ..)
  exact ⟨h,hh,
    hl.mono (by rintro y ⟨x,hx,hy⟩; exact ⟨x,hx,disc_anti he hy⟩),
    fun _ hb => r.paid hh (hr.low.mono (le_max_right ..))
      (fun x hx => (hg x hx).mono (disc_anti he)) hb.1 hb.2⟩

/-- Liftability on the full seed family. -/
theorem Service.lifts [TravelAPI] (r : Service C m s E g) (hp : Profile m s E g) :
    LiftsOn (endpoint g) (domain s g) := by
  obtain ⟨h,_,hl,safe⟩ := r.uniform_fee hp
  refine lifts_endpoint hl (fun b hb => ⟨_,safe b hb⟩) ?_
  intro b hb t ht y hy
  have hx : |b.2*t| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hb.2
  exact ⟨_,r.in_band hb.1 hx,hy⟩

end Round

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
