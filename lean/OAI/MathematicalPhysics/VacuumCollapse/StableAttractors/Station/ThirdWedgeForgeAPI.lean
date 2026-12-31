module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPolyCost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeStoveDraft -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Construction of drums for a station ([V] H1)

We put a station with `Winds` through the construction of
`Stove`. Obtain
a `Forge`: matched drums with adjustable upper width and radial
thickness; strict nesting off the axis and cavity control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Dominance Price

open Cyl Wedge Set Filter Topology

variable {c : Source.Config} {S : Station c} {D : Drum} {F : Forge}

-- begin internal

open Stove Gauge

/-- To prove a positive-small threshold assertion with other
hyperparameters in play, we may assume some gauge in which
the new variable is tiny, with given x still bounded. -/
private theorem smaller (x : ℋ ℝ) {P : ℋ (ℝ → Prop)}
    (h : ∀ y : ℋ ℝ, ∀ G : Gauge, Ev (0 < y) → G.Dom x 1 →
      ¬ G.Dom (1 : ℋ ℝ) y → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝[>] 0, P y) := by
  let L := PolyCost.scale x
  have b : L.g.Dom x 1 := PolyCost.subpower x
  have m : Ev (∀ y ∈ Ioc 0 L.val⁻¹, P y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro y hy
    have p := hy.mono fun i => i.1
    exact h y _ p b (by dominance only [p, hy.mono fun i => i.2])
  exact m.mono fun i => eventually_of_mem (Ioc_mem_nhdsGT (inv_pos.mpr L.pos)) fun _ => i _

-- end internal

/-- Use a prescribed radial certificate. -/
theorem Winds.forge (h : S.Winds) {f : X 4 → ℝ} {c₀ : ℝ}
    (hf : Cert 1 .inner (S.G .inner) univ (S.H .inner) f c₀)
    (hp : Periodic f S.L) :
    ∀ᶠ upper in atTop, ∀ lower : ℝ, lower < -1 →
      ∀ᶠ patch in 𝓝[>] (0 : ℝ), ∀ᶠ top in 𝓝[>] (0 : ℝ),
        S.Engine { b := S.v, radial := fun x => f (S.orbit.phi x) - 0.25,
                   patch := patch, lower := lower, upper := upper, top := top } := /-impl-/ by
  -- Successively test the thresholds: upper width u infinite; lower l < -1;
  -- patch p tiny relative to the widths; rim threshold t tiny relative to p.
  refine eventually_of_follows fun u utop => Ev.forall_iff.mpr fun l => Ev.imp_iff.mpr fun wl =>
    smaller (|l| + |u|) fun p G pp bwidth tinyP => smaller p⁻¹ fun t K pt bpatch tinyT => ?_
  have wu : Blow u := tendsto_atTop.mp utop

  -- Set up the shared construction with an exactly constant family.
  let A : Stove S S := {
    mild := ⟨h, Ev.all h, fun _ q => Ev.all ((soft.refl S).mono q.le)⟩
    uniform := h.uniform
    f := f
    f₀ := f
    q := c₀
    cert := Ev.all hf
    cert₀ := hf
    cv := fun n {x} {_} hx cx => (Wrap.cv (fun _ y c h =>
      CvJet.fixed (hf.reg y trivial (c.mem_closed (tube_closed 1) h)) c)
      (Ev.all hp) hx cx).2
  }
  let F : ℋ Forge := ⟨S.v, (fun x => f (S.orbit.phi x)-0.25), p, l, u, t⟩
  change Ev (S.Engine F)
  -- For each actual upper width a & rim thickness d. Use u as slack constant.
  suffices m : Ev (∀ a ∈ Icc u (2*u), ∀ d ∈ Ioc 0 t,
      let D := F.drum a d
      S.Nest D ∧ ∀ x ∈ D.full, ‖D.rel x‖ ≤ p →
        D.v x ≤ D.hi (D.θ x) - D.ρ x + u*d) by
    evt [m, wu.pos, pt] with m pu pt
    refine ⟨pu, pt, ?_, fun a v d r => (m a v d r).1, u, pu, fun a v d r => (m a v d r).2⟩
    intro x hx
    dsimp [F]
    rw [sub_nonpos, ← not_lt, hf.gt trivial (h.phi_tube.mpr hx), not_lt]
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a ha d hd
  let D : ℋ Drum := F.drum a d

  -- A flame, since we're using the exact certificate.
  have g : A.Flame D d := by
    have pd := hd.mono fun z => z.1
    refine {
      upper := fun b => by evt [ha, wu b] with ha w; exact w.trans ha.1
      lower := wl
      patch := pp
      gauge := ⟨G, ?_, tinyP⟩
      level := pd
      thin := ⟨K, ?_, ?_⟩
      tail := pd.mono fun z => pow_pos z 2
      square := Dom.refl
      center := Ev.all rfl
      rate := Ev.all rfl
      error := by
        intro x hx
        change ordinary.Sym 1 (fun y => D.r y - D.r y) x _ _
        simp only [sub_self]
        exact Sym.zero
    }
    · have pa := (wu.pos.and ha).mono fun i => i.1.trans_le i.2.1
      change G.Dom (a-l) 1
      dominance only [bwidth, pa, ha.mono fun z => z.2]
    · change K.Dom _ p
      dominance only [bpatch, pp]
    · dominance only [tinyT, pd, hd.mono fun z => z.2]

  -- Hence a nest with the claimed slack.
  apply Ev.and
  · have r : Ev (∀ x ∈ D.full, D.GuardsAt (c₀*d/4) (S.orbit.aligned x) x) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hx => g.guard (hx.mono fun z => z.1)
    evt [g.sturdy wu, g.inward wu A.print_station, g.inside, g.level, r] with s i j pd r
    exact ⟨rfl, ⟨_, s⟩, ⟨_, s.pos, i⟩, ⟨_, by have := hf.pos; positivity, r⟩,
      fun x => by
        have e : S.orbit.phi (x + X.cons S.L 0) = _ := h.echo.chart x
        change _ = S.orbit.phi x + _ at e
        simp only [F, Forge.drum, e, hp _],
      fun x b => (j x b).1, fun x b => (j x b).2⟩
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx hz
  obtain ⟨C, _, m⟩ := g.slack hx hz
  evt [m, g.high hz (C+1), wu C, g.level] with m l b i
  change D.v x ≤ D.hi (D.θ x) - D.ρ x + u*d
  price only [m, l, b, i]

/-- Find a forge with prescribed widths and patch. -/
theorem Winds.engine (h : S.Winds) :
    ∀ᶠ upper in atTop, ∀ lower : ℝ, lower < -1 →
      ∀ᶠ patch in 𝓝[>] (0 : ℝ),
        ∃ F : Forge, F.upper = upper ∧ F.lower = lower ∧ F.patch = patch ∧ S.Engine F := /-impl-/ by
  obtain ⟨f, _, q, p⟩ := h.opt.cert .inner
  have m : 1 ≤ (↑(c.M-10) : ℕ∞) := by norm_cast; have := h.many; omega
  filter_upwards [h.forge (q.mono m .rfl) p] with u hu l hl
  filter_upwards [hu l hl] with b hb
  obtain ⟨t, ht⟩ := hb.exists
  exact ⟨_, rfl, rfl, rfl, ht⟩

theorem Nest.sound (h : S.Nest D) : D.Sound := /-impl-/ h.sturdy.choose_spec.toSound

theorem Engine.standard (h : S.Engine F) :
    S.Nest (F.drum F.upper F.top) := /-impl-/
  h.nest _ ⟨le_rfl, by price [h.upper]⟩ _ ⟨h.top, le_rfl⟩

theorem Engine.rates (h : S.Engine F) : F.b = S.v := /-impl-/ h.standard.rates

/-- Nesting of two drums in a family. -/
theorem Engine.shrink (h : S.Engine F) {a b d e : ℝ}
    (ha : F.upper ≤ a) (hab : a < b) (hb : b ≤ 2 * F.upper)
    (hd : 0 < d) (hde : d < e) (he : e ≤ F.top) :
    let D := F.drum a d
    let E := F.drum b e
    D.wedge ⊆ E.wedge ∧ D.full ⊆ interior E.full ∧
      D.wedge ∩ D.punct ⊆ interior E.wedge := /-impl-/ by
  intro D E
  have s : E.Sound := (h.nest b ⟨ha.trans hab.le, hb⟩ e ⟨hd.trans hde, he⟩).sound
  have f : D.full ⊆ interior E.full := by
    rintro x ⟨t, r⟩
    have l : E.r x < 0 := sub_neg.mpr ((sub_nonpos.mp r).trans_lt hde)
    exact s.mem_interior_full ⟨t, l.le⟩ l
  have w : Weights F.b := s.weights
  refine ⟨fun x hx => ⟨interior_subset (f hx.1), fun hp => (hx.2 hp).trans (w.barrier_mono _ hab.le)⟩,
    f, fun x hx => s.mem_interior_wedge (f hx.1.1) fun hp => ?_⟩
  rcases (hx.1.2 hp).lt_or_eq with v | v
  · exact v.trans_le (w.barrier_mono _ hab.le)
  · change D.v x < E.hi (D.θ x)
    exact v.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) (s.ρ_hit hx.2 v))

/-- The cavity outside the wedge can be localized to any desired neighborhood
of the axis by shrinking the radial thickness. -/
theorem Engine.cavity (h : S.Engine F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a ∈ Icc F.upper (2 * F.upper),
      let D := F.drum a d
      ∀ x ∈ D.full \ D.wedge, ‖D.rel x‖ < ε := /-impl-/ by
  have w : Weights F.b := h.standard.sound.weights
  obtain ⟨C, c, l⟩ := h.slack
  have v : Tendsto (fun d => C*d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul C
  have ang (i : Fin 2) := v.rpow_const (Or.inr (w i).1.le)
  simp only [Real.zero_rpow (w _).1.ne'] at ang
  have pad : ∀ᶠ d in 𝓝[>] (0:ℝ), C*d * (2*F.upper+1) < ε :=
    (v.mul_const _).eventually (gt_mem_nhds (by simpa))
  filter_upwards [Ioc_mem_nhdsGT h.top, pad,
    v.eventually (ge_mem_nhds zero_lt_one),
    eventually_all.mpr (fun i => (ang i).eventually (gt_mem_nhds hε))] with d hd e o ad a ha D x hx
  have s : D.Sound := (h.nest a ha d hd).sound
  have p := Classical.not_imp.mp (fun q => hx.2 ⟨hx.1, q⟩)
  have j : D.v x ≤ D.hi (D.θ x) - D.ρ x + C*d := l a ha d hd x hx.1 p.1.le
  have n := s.ρ_nonneg x
  have lo := lt_of_not_ge p.2
  have le : D.ρ x ≤ C*d := by price only [lo, j]
  refine (pi_norm_lt_iff hε).mpr (Fin.cases ?_ (fun i => (w.coord_le (D.θ x) i).trans_lt
    ((Real.rpow_le_rpow n le (w i).1.le).trans_lt (ad i))))
  have pos := s.hi_nonneg (le.trans o)
  have b : D.hi (D.θ x) ≤ 2 * F.upper * D.ρ x := w.barrier_le_mul _ ha.2
  change ‖D.v x‖ < ε
  price only [pos, lo, b, j, le, e, n, h.upper]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
