module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Threshold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondRawPolishDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyHost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondThinFill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Preparing the upper wedge face for the thin extension

V N1, passage of jet closeness to actual Eulerian face data. Do this
even for arbitrarily small nonzero angular coordinates.

Key estimates:
* `normal` for Eulerian estimates away from negligibly small coordinates:
  extract from K in alignment and transfer from approximate to exact
  solution. To leave alignment, see `aligned`: **translate** the lab
  input of the base metric instead of crossing potentially rough sectors.
* `upper_all`: propagate down to the whole punctured face via
  polynomial Lipschitz control of the mismatch.
* `Provision.intake`, `Provision.patch`: hand over to thin-domain extension
  and get a patch (carries a rim and a filled-in solution).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open scoped Dominance Price Source.Config

open Set Filter
open scoped Topology

open Cyl ER Wedge Focus Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}

namespace Provision
variable (h : Provision j v K a p)
include h

omit h in
/-- Near axis (but off it), on or above upper face. -/
def crown (D : Drum) := {x | x ∈ D.punct ∧ ‖D.rel x‖ ≤ 0.01 ∧ D.hi (D.θ x) ≤ D.v x}

omit [c.Ready] in
lemma dark (q : Play c) (hb : q.rates = j.root.v) (hf : tsupport q.profile ⊆ j.box)
    {x} (hx : x ∈ crown j.D) : q.cusp =ᶠ[𝓝 x] 0 := by
  have fit : Tail.Fits j.D q.profile := fun x hx => (h.guard.packed _ (hf hx)).2
  refine Tail.Fits.cusp_hi h.sound.center h.sound.weights fit
    (h.deck.nest.rates.trans hb.symm) hx.1 ?_ hx.2.2
  exact (h.sound.ρ_le_rel (hx.2.1.trans (by norm_num))).trans (hx.2.1.trans (by norm_num))

lemma crown_bounded :
    ∃ C : ℝ, ∀ x ∈ crown j.D,
      CAt ((prep c : ℕ∞)+1) j.base.g (j.base.phi x) ∧
      ∀ w : List (Fin 4), w.length ≤ prep c + 1 →
        ‖pds w j.base.g (j.base.phi x)‖ ≤ C := by
  obtain ⟨C, dark⟩ := h.deck.good.dark
  refine ⟨C, fun x hx => ?_⟩
  have rd : rad (j.base.phi x) < 1 := by
    by_contra! hr
    have ht : 0.33 ≤ rad (j.base.phi x) := le_trans (by norm_num) hr
    have eq := (h.chart.psi_fixed ht).symm.trans (h.chart.psi_phi x)
    rw [eq] at ht
    have hfar := Play.Charts.far ht
    have hnear := hx.2.1
    rw [Drum.rel, h.sound.center] at hnear
    exact (not_le_of_gt (by norm_num)) (hfar.trans hnear)
  have di : j.root.orbit.cusp =ᶠ[𝓝 x] 0 := h.dark j.root.orbit rfl h.cover hx
  rw [← h.chart.psi_phi x] at di
  obtain ⟨r, b⟩ := dark _ rd di
  exact ⟨r.lower (by budget c [] [prep]), fun w hw => b w (by budget c [hw] [prep])⟩

/-- Use `polish` as the off-domain extension. Near axis there is
no actuation (compact modulo period support avoids base marked ray). -/
lemma trim :
    ∃ δ > 0, Ev (Trim j.root j.D p δ p.polish) := by
  have geo := h.deck.good.bg.geometry.geo
  obtain ⟨B, hb, hc, contact⟩ := (Contact.inner h.deck.good.bg.setup.inner geo.pos).compact
  let f (x) := ‖j.D.rel x‖
  have hf : Continuous f := by unfold f Drum.rel; fun_prop
  have hg := hf.comp (continuous_iff_continuousAt.mpr fun x => (h.chart.psi_reg x).continuousAt)
  have hp (x) (hx : x ∈ B) : 0 < f (j.base.psi x) :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (h.off_mark (hb hx).2.1.ne))
  obtain ⟨ε, he, gapB⟩ := hc.exists_forall_le' hg.continuousOn hp
  obtain ⟨δ, hd, hde⟩ := exists_between he
  have sep : Ev (∀ x ∈ B, δ < f (p.psi x)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x hx
    obtain ⟨y, hy, hcv⟩ := exists_cv_mem hc hx
    exact (h.cv_psi hcv).val.ev ((isOpen_lt continuous_const hf).mem_nhds
      (hde.trans_le (gapB y hy)))
  refine ⟨δ, hd, ?_⟩
  evt [sep, h.audit, h.correction.host.polish] with sep t u
  have reg := u.2.2.1.lower (show (mid c : ℕ∞) ≤ _ by norm_cast; unfold mid; omega)
  refine ⟨u.1, t.period ▸ u.2.1, reg, u.2.2.2.lower (by budget c [] [prep]), ?_⟩
  intro y hy hd
  have miss : p.phi y ∉ repeatSet j.root.L B := by
    rintro ⟨n, z, hz, eq⟩
    rw [← t.period] at eq
    rw [← t.psi_phi y, eq, t.psi_shift, Drum.rel, X.tail_add, X.tail_cons, add_zero] at hd
    exact (sep z hz).not_ge hd
  have hm : p.phi y ∈ p.domain := ⟨y, t.domain.symm ▸ hy, rfl⟩
  refine ((contact.bare_any miss _ _).trans (contact.bare_any miss p.g _).symm).trans ?_
  exact t.frozen_wave hm (reg _ hm) (Eventually.of_forall (fun _ hz => u.1 hz))

omit h in
/-- Compare Eulerian jets at `φ x` and `χ x` using alignment,
under slow jet bounds at the respective points. -/
lemma aligned {G : Gauge} {k : ℕ∞} {x : ℋ (X 4)}
    {φ ψ χ : ℋ VecF} {f g : ℋ TenF} {s : ℋ ℝ}
    (hφ : G.Drift ⊤ φ x 1 1) (hχ : G.Drift ⊤ χ x 1 1)
    (hd : G.Sym ⊤ (φ-χ) x 1 s)
    (hg : G.Sym (k+1) g (χ x) 1 1)
    (hp : G.Sym k (pullTen φ f - pullTen χ g) x 1 s)
    (hψ : G.Drift ⊤ ψ (φ x) 1 1)
    (hr : Ev (Differentiable ℝ φ))
    (hl : Ev (Function.LeftInverse ψ φ))
    (hu : Ev (Function.RightInverse ψ φ)) :
    G.Sym k (f - fun y => g (y - (φ x - χ x))) (φ x) 1 s := by
  let v : ℋ (X 4) := (φ-χ) x
  let r : ℋ VecF := fun y => φ y - v
  have er : Ev (r x = χ x) := by evt []; exact sub_sub_cancel _ _
  have df : G.Sym k (r-χ) x 1 s := by
    apply ((hd.sub (.const hd.val)).lower le_top).congr
    evt []
    filter_upwards with y
    exact sub_right_comm (φ y) v (χ y)
  let q : ℋ TenF := fun y => g (y-v)
  have dg : G.Sym k (q ∘ φ - g ∘ χ) x 1 s := by
    change G.Sym k (fun y => g (r y)-g (χ y)) x 1 s
    apply Gauge.Sym.comp_sub_one df ((hφ.lower le_top).sub (.const v)) (hχ.lower le_top)
    intro y hy
    refine (hg.along_move ?_).drift
    evt [hy, er]
    rw [er] at hy
    simpa [eq_comm] using hy
  have cg := (hg.lower (show k ≤ k+1 from le_self_add)).comp (hχ.lower le_top).fits_one
  exact hp.along_transfer dg cg hφ hχ hd.drift hψ hr hl hu le_top (by dominance only)

omit h in
lemma paired {f g : TenF} {x y : X 4} (w : List (Fin 4))
    (hf : CAt w.length (f - fun z => g (z - (x-y))) x)
    (hg : CAt w.length g y) :
    CAt w.length f x ∧
    pds w (f - fun z => g (z - (x-y))) x = pds w f x - pds w g y := by
  have hu : CAt w.length (fun z => g (z - (x-y))) x :=
    ContDiffAt.comp (f := fun z => z - (x-y)) x (by simpa [CAt] using hg) (by fun_prop)
  have ff : CAt w.length f x := by simpa [CAt] using hf.add hu
  have e (v : X 4) : pds w (fun z => g (z - v)) = fun z => pds w g (z - v) := by
    simp only [sub_eq_add_neg, pds_comp_add_right]
  exact ⟨ff, (pds_sub w ff hu).trans (by simp only [e, sub_sub_cancel])⟩

lemma crown_sym (hx : Ev (x ∈ crown j.D)) :
    K.g.Sym ((prep c : ℕ∞)+1) j.base.g (j.base.phi x) 1 1 := by
  obtain ⟨C, hb⟩ := h.crown_bounded
  refine Gauge.Sym.along_mk ?_ ?_
  · intro k hk
    evt [hx]
    exact (hb _ hx).1.lower hk
  · intro w hw
    refine Gauge.Dom.trans (Gauge.Dom.of_le ?_) (.const C)
    evt [hx]
    exact ((hb _ hx).2 w (by exact_mod_cast hw)).trans (le_abs_self _)

omit h in
def face (D : Drum) (δ : ℝ) :=
  {x | x ∈ D.wedge ∧ x ∈ D.punct ∧ D.v x = D.hi (D.θ x) ∧ ‖D.rel x‖ ≤ δ}

def mismatch (p : Play c) (j : Job c) (w : List (Fin 4)) :=
  (pds w p.polish ∘ p.phi) - (pds w j.base.g ∘ j.base.phi)

omit [c.Ready] in
lemma maps_away {q : ℋ (Play c)} (hq : PolyHost K j.base.toStage q)
    (hx : Ev (x ∈ j.arena)) : Ev (q.phi x ∈ q.domain \ range q.ray) := by
  evt [hq.stage, hq.candidate, hx] with st can hx
  refine ⟨⟨x, (congrArg Stage.D st).symm ▸ hx.1, rfl⟩, ?_⟩
  rintro ⟨t, he⟩
  have eq : X.cons t focus = x :=
    can.solves.charts.homeo.injective he
  exact hx.2 (by rw [← eq, X.tail_cons, h.sound.center])

lemma polish_gain (q : PolyHost K j.base.toStage a)
    (hx : Ev (x ∈ j.arena))
    (hc : Ev (x ∈ crown j.D))
    (hp : K.g.Sym (prep c) (a.pull-j.base.pull) x 1 (j.drift K.val))
    (w : List (Fin 4)) (hw : w.length ≤ prep c) :
    K.Bd (-gain j) (pds w a.polish (a.phi x) - pds w j.base.g (j.base.phi x)) := by
  let b := h.toPresented
  have ch : Ev (a.Charts (mid c)) := by
    evt [q.candidate] with can
    exact can.solves.charts
  have diff : Ev (Differentiable ℝ a.phi) := by
    evt [ch]
    exact fun _ => (ch.phi_reg _).differentiableAt (by budget c [])
  let hg := h.crown_sym hc
  have he := aligned (f := a.g) (b.full x).phi (b.base_ordinary x).of_ordinary (b.full x).sub
    hg hp (b.full _).psi diff
    (by evt [ch]; exact ch.psi_phi)
    (by evt [ch]; exact ch.phi_psi)
  have hh : (w.length : ℕ∞) ≤ prep c := by exact_mod_cast hw
  have at1 := he.uc _ hh
  have at2 := hg.uc _ (hh.trans le_self_add)
  have hm := h.maps_away q hx
  have eq : Ev (pds w a.polish (a.phi x) = pds w a.g (a.phi x)) := by
    apply q.polish_eq (by evt [hm]; exact hm.1)
    evt [at1, at2, hm, q.polish] with at1 at2 hm pol
    exact ⟨(paired w at1 at2).1, (pol.2.2.2 _ hm).lower (by budget c [hw] [prep])⟩
  apply (drift_pds he w hh).congr
  evt [at1, at2, eq]
  rw [eq]
  exact (paired w at1 at2).2

omit h [c.Ready] in
lemma crown_face {D : Drum} {δ : ℝ} (hd : δ ≤ 0.01) : face D δ ⊆ crown D :=
  fun _ hx => ⟨hx.2.1, hx.2.2.2.trans hd, hx.2.2.1.ge⟩

lemma normal (q : PolyHost K j.base.toStage a) :
    ∃ δ ∈ Ioc 0 0.01, ∀ x : ℋ (X 4), Ev (x ∈ face j.D δ) → ¬ K.Negl (j.D.θ x) →
      ∀ w : List (Fin 4), w.length ≤ prep c → K.Bd (-gain j) (mismatch p j w x) := by
  obtain ⟨u, hu, d, hd, bound⟩ := h.upper
  refine ⟨min d 0.01, ⟨by positivity, min_le_right ..⟩, ?_⟩
  intro x hx ho w hw
  have ha : Ev (x ∈ j.arena) := by evt [hx]; exact ⟨hx.1, hx.2.1⟩
  have hc : Ev (x ∈ crown j.D) := by
    evt [hx]
    exact crown_face (min_le_right ..) hx
  have hn : ¬ K.Negl (X.tail x - focus) := by
    intro ht
    apply ho (ht.mono_left ?_)
    evt []
    unfold Drum.θ Drum.rel
    rw [h.sound.center]
    exact X.norm_tail_le _
  have h1 := q.polish_negl h.correction.host h.correction.close
    (by evt [ha]; exact ha.1) hn (w := w) (by budget c [hw] [prep])
  have h2 := bound x (by
    evt [ha, hx]
    exact ⟨ha, hx.2.2.2.trans (min_le_left ..),
      (Weights.barrier_mono h.sound.weights _ hu.le).trans hx.2.2.1.ge, hx.2.2.1.le⟩)
  have h3 := h.polish_gain q ha hc (h2.lower (by budget c [] [prep])) w hw
  apply ((h1 _).add h3).congr
  evt []
  exact sub_add_sub_cancel ..

end Provision

/-! ## Propagation across negligible distances -/

/-- Work on a punctured infinitesimal neighborhood. Given polynomial
Lipschitz control there, an estimate away from the negligible points
extends to those points too: move radially out to an inverse power. -/
lemma propagate {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] [Fintype ι]
    {f : ℋ (E → F)} {z : ℋ E} {a b : ℝ}
    (diff : ∀ y : ℋ E, Cv y 0 → Ev (y ≠ 0) → K.g.Drift 1 f y 1 (K.val ^ b))
    (good : ∀ y : ℋ E, Cv y 0 → Ev (y ≠ 0) → ¬ K.Negl y → K.Bd a (f y))
    (hz : K.Negl z) (hne : Ev (z ≠ 0)) : K.Bd a (f z) := by
  obtain ⟨d, hd, hda⟩ : ∃ d : ℝ, d < 0 ∧ b+d ≤ a :=
    ⟨min (-1) (a-b), by price, by price⟩
  let s : ℋ ℝ := K.val ^ d / ‖z‖
  let y : ℋ E := s • z
  have pos : Ev (0 < s) :=
    hne.mono fun n => div_pos (Real.rpow_pos_of_pos K.pos _) (norm_pos_iff.mpr n)
  have size : Ev (‖y‖ = K.val ^ d) := by
    evt [hne, pos]
    unfold y
    rw [norm_smul, Real.norm_of_nonneg pos.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)
  have lo : K.Lo d y := .of_ge (size.mono fun t => t.ge)
  have hi : K.Bd d y := .of_le (size.mono fun t => t.le)
  have n : Ev (y ≠ 0) := by evt [hne, pos]; exact smul_ne_zero pos.ne' hne
  have cv := hi.cv_of_neg hd
  have h₁ := good y cv n (fun hy => (show d-1 < d by price).not_ge (lo.le (hy _)))
  have h₂ : K.g.Dom (f z - f y) (K.val^b * K.val^d) := by
    refine Gauge.drift_segment (c := 1) (fun w hw => diff _
      (cv_segment cv ((hz d).cv_of_neg hd) hw) ?_) (fun i => ?_)
    · evt [hne, pos, hw]
      rcases hw with ⟨u, v, hu, hv, e, eq⟩
      rw [← eq]
      unfold y
      rw [smul_smul, ← add_smul]
      exact smul_ne_zero (show 0 < u*s+v by price).ne' hne
    · simpa only [Pi.one_apply, one_mul] using ((hz d).sub hi).dom.clm (Axes.coord i)
  dominance only [h₁, h₂, hda]

namespace Provision

variable (h : Provision j v K a p)
include h

lemma polynomial :
    ∃ b ≥ (0:ℝ), ∀ x : ℋ (X 4), Ev (x ∈ j.arena ∩ crown j.D) →
      K.g.Sym ((prep c:ℕ∞)+1) p.polish (p.phi x) 1 (K.val^b) := by
  let hh := h.correction.host
  -- Take a uniform exponent in the dark sector.
  let A := X 4 × TapeIdx (Fin 4) (prep c+1)
  let test (v : A) := v.1 ∈ j.arena ∩ crown j.D
  let g : ℋ (A → Ten ℝ) := fun v => pds v.2.val p.polish (p.phi v.1)
  have modt (v : ℋ A) (hv : Ev (test v)) : K.Modt (g v) := by
    obtain ⟨i, e⟩ := Ev.exists_const v.2
    apply (hh.polish_dark (x := v.1) (w := i.val) ?_ ?_ (by budget c [i.property] [prep])).congr
    · evt [e]; rw [← e]
    · evt [hv]
      exact ⟨hv.1.1, h.sound.center ▸ hv.1.2⟩
    · evt [hv, h.rates, h.box] with hv hr hb
      exact h.dark p hr hb hv.2
  obtain ⟨b, bd⟩ := Scale.Modt.uniform (Sat.ev test) modt
  refine ⟨max b 0, le_max_right .., fun x hx => Gauge.Sym.along_mk ?_ ?_⟩
  · intro k hk
    evt [h.maps_away hh (hx.mono (·.1)), hh.polish] with ha pol
    exact (pol.2.2.2 _ ha).lower (hk.trans (by budget c [] [prep]))
  · intro w hw
    exact ((Scale.Bd.of_le (bd (x, ⟨w, by exact_mod_cast hw⟩) hx)).mono (le_max_left ..)).dom

lemma mismatch_drift (w : List (Fin 4)) (hw : w.length ≤ prep c) :
    ∃ b : ℝ, ∀ x : ℋ (X 4), Ev (x ∈ j.arena ∩ crown j.D) →
      K.g.Drift 1 (mismatch p j w) x 1 (K.val^b) := by
  obtain ⟨b, hb, hsym⟩ := h.polynomial
  refine ⟨b, fun x hx => ?_⟩
  have m : (1 : ℕ∞) + w.length ≤ (prep c:ℕ∞)+1 := by norm_cast; omega
  have d := h.crown_sym (x := x) (hx.mono (·.2))
  have d' := d.mono (show K.g.Dom (1 : ℋ ℝ) (K.val^b) by dominance only [hb])
  have phi := (h.companion.chart x).phi.lower (show 1 ≤ (watch c : ℕ∞) by budget c [])
  have one := ((hsym _ hx).pds w m).comp phi.fits_one
  have two := (d'.pds w m).comp
    (((h.toPresented.base_ordinary x).lower le_top).of_ordinary).fits_one
  simpa [Pi.one_def] using! (one.sub two).drift

omit h in
def surf (D : Drum) (t : ℝ) (y : X 2) := D.pt t (D.hi y) y

omit h [c.Ready] in
lemma surf_drift {D : Drum} (d : D.Sound) (t : ℋ ℝ) {z : ℋ (X 2)} (hz : Cv z 0) :
    K.g.Drift 1 (surf D t) z 1 1 := by
  have reg (t) : ContDiff ℝ 1 (surf D t) := by
    have hi : ContDiff ℝ 1 D.hi := Weights.barrier_reg d.weights _
    unfold surf Drum.pt
    fun_prop
  have h0 := (CvJet.fixed (show CAt 1 (surf D 0) 0 from (reg 0).contDiffAt) hz).sym
  apply (h0.drift.of_ordinary.add (.const (X.cons t 0))).congr
  evt []
  filter_upwards with y
  simp [surf, Drum.pt, ← X.cons_add]

omit h [c.Ready] in
lemma surf_face {D : Drum} (d : D.Sound) (t : ℋ ℝ) {δ : ℝ} (hd : 0 < δ)
    {z : ℋ (X 2)} (hz : Cv z 0) (hn : Ev (z ≠ 0)) : Ev (surf D t z ∈ face D δ) := by
  have c1 := (Weights.rho_reg d.weights).continuous
  have c2 : Continuous D.hi := (Weights.barrier_reg d.weights _).continuous
  have h1 : Ev (rho D.b z < 20*D.tail) :=
    hz.ev <| (isOpen_lt c1 continuous_const).mem_nhds
      (show rho D.b 0 < _ by simpa using d.tail_pos)
  have h2 : Ev (‖X.cons (D.hi z) z‖ < δ) :=
    hz.ev <| (isOpen_lt (show Continuous (fun z => ‖X.cons (D.hi z) z‖) by fun_prop)
      continuous_const).mem_nhds (show ‖X.cons (D.hi 0) 0‖ < δ by simpa [Drum.hi])
  evt [hn, h1, h2]
  unfold surf
  refine ⟨d.band_subset_wedge le_rfl ?_, ?_, by simp, by simpa using h2.le⟩
  · exact ⟨by simpa using h1.le, by simpa using d.lo_le_hi z⟩
  · intro eq
    simp only [Drum.pt, Nat.reduceAdd, X.tail_cons, add_eq_left] at eq
    exact hn (by simpa using congrArg X.tail eq)

lemma upper_all (host : PolyHost K j.base.toStage a) :
    ∃ δ > 0, ∀ x : ℋ (X 4), Ev (x ∈ face j.D δ) →
      ∀ w : List (Fin 4), w.length ≤ prep c →
      K.Bd (-gain j) (mismatch p j w x) := by
  obtain ⟨δ, hd, norm⟩ := h.normal host
  refine ⟨_, hd.1, fun x hx w hw => ?_⟩
  by_cases hn : K.Negl (j.D.θ x)
  · let r : ℋ (X 2 → X 4) := surf j.D (x 0)
    have eq : Ev (r (j.D.θ x) = x) := by
      evt [hx]
      unfold r surf
      rw [← hx.2.2.1, Drum.pt_proj]
    suffices hg : K.Bd (-gain j) ((mismatch p j w ∘ r) (j.D.θ x)) by
      apply hg.congr
      evt [eq]; simp only [Function.comp_apply, eq]
    obtain ⟨b, drift⟩ := h.mismatch_drift w hw
    -- Apply propagation at θ x to mismatch along the punctured graph.
    have ne : Ev (j.D.θ x ≠ 0) := by
      evt [eq, hx]
      intro he
      have hy := hx.2.1
      rw [← eq, he] at hy
      simp [r, surf, Drum.punct, Drum.pt, Drum.hi] at hy
    refine propagate (b := b) ?_ ?_ hn ne
    · intro y hy hne
      have he : Ev (r y ∈ face j.D δ) := surf_face h.sound _ hd.1 hy hne
      refine (drift _ ?_).comp (surf_drift h.sound _ hy).fits_one
      evt [he]; exact ⟨⟨he.1, he.2.1⟩, crown_face hd.2 he⟩
    · intro y hy hne hop
      refine norm (r y) (surf_face h.sound _ hd.1 hy hne) ?_ w hw
      intro hn
      apply hop
      apply hn.congr
      evt []
      exact j.D.θ_pt ..
  · exact norm x hx hn w hw

lemma intake (hs : j.order = 1 → Robust.required ≤ c.r) :
    Intake j.root j.D K (reserve j) p := by
  let g := h.deck.good
  have cmp : reserve j ≤ gain j := by
    unfold reserve gain
    rcases h.order with ho | ho
    · rw [ho]; norm_num
    · have : (8:ℝ) ≤ j.order := by exact_mod_cast ho
      split <;> price
  refine ⟨⟨g.bg, g.smooth, g.host.settings, g.solves⟩, ?_, ?_, ?_, ?_, ?_, h.placed cmp, ?_⟩
  · intro x hx
    exact (g.high_inner _ ⟨hx.1, fun he => hx.2 ⟨_, he.symm⟩⟩).lower
      (by budget c [] [prep])
  · obtain ⟨C, hb⟩ := h.crown_bounded
    exact ⟨0.01, by norm_num, C, fun y hy hd he w hw =>
      (hb y ⟨hy, hd, he⟩).2 w (hw.trans le_self_add)⟩
  · unfold reserve; split <;> norm_num
  · evt [h.audit] with a; exact a.toFits
  · evt [h.audit] with a; exact a.finish
  · obtain ⟨δ, hd, ht⟩ := h.trim
    obtain ⟨ε, he, hu⟩ := h.upper_all (h.polyHost hs)
    refine ⟨min δ ε, p.polish, by positivity, ?_, ?_⟩
    · evt [ht]
      exact { ht with wave := fun y hy hd => ht.wave y hy (hd.trans (min_le_left ..)) }
    · intro w hw y hy
      refine (hu y ?_ w hw).mono (neg_le_neg cmp)
      evt [hy]
      exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans (min_le_right ..)⟩

/-- Wedge input from K–M is enough to prepare fill data and obtain a
rim and filled-in solution; `η` controls both base gap and angular extent
of cavity. Assumes also the standard extra regularity margin at order one. -/
public lemma patch (hs : j.order = 1 → Robust.required ≤ c.r) {η : ℝ} (he : 0 < η) :
    ∃ r f, Patch j v K a p η r f := by
  obtain ⟨r, f, hc⟩ := fill_collar (h.intake hs) h.deck.good.source h.forge h.rates h.cv_pose he
  exact ⟨r, f, h, hc⟩

end Provision

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
