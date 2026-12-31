module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Sail
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.Analysis.NormEstimates.Triangle

/-!
# Cruise

Starting with a real estimated trajectory after Purify. The high
bounds through Purify were from a fairly large disk. Compatibility
of the complex chamber at real parameters is exact, so we can pass
to a tiny disk by the LP stability estimate, with ample room.

On the tiny disk we have high spatial estimates, so can purchase
`Line` estimates (including jets jointly in parameter and space).
Finally expose the high regularity and variation equations needed
in the bootstrap.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Metric
open scoped Topology ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys

open LP Chamber

variable {d : Rigging} {k : ℕ}

namespace Tour

/-! ## The tiny disk -/

variable {w : Tour d k} {p : TierBudgets} {r u b : ℝ}

section tiny

/-- Parameter radius for analytic bootstrap. -/
def tiny (p : TierBudgets) := (p.tierBudget 265000)⁻¹

private lemma tiny_sub (u p) : ball (u : ℂ) (tiny p) ⊆ ball (u : ℂ) (p.D ^ (0.00001 : ℝ)) :=
  ball_subset_ball (by unfold tiny; payfund [])

private lemma close {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hu : |u| ≤ 0.87) {f : ℂ → E} (df : DifferentiableOn ℂ f (halo d.p))
    (bf : ∀ z ∈ halo d.p, ‖f z‖ ≤ d.p.tierBudget 260700)
    {z : ℂ} (hz : z ∈ ball (u : ℂ) (tiny d.p)) :
    ‖f z - f (u : ℂ)‖ ≤ (d.p.tierBudget 264000)⁻¹ := by
  rw [← dist_eq_norm]
  exact (Holo.dist_le (by payfund []) (df.mono (halo_spread hu))
    (fun _ hw => bf _ (halo_spread hu hw)) (tiny_sub _ _ hz)).trans
      (by have hd : dist z (u : ℂ) < (d.p.tierBudget 265000)⁻¹ := hz; payfund [hd])

private lemma closeJet [Chamber.HolTheory] (hu : |u| ≤ 0.87) {f : ℂ → R3 → C3}
    (hl : 0 < d.L) (df : HP (halo d.p) f)
    (rf : ∀ z ∈ halo d.p, SpatiallyPeriodic 1 d.L (f z))
    (bf : ∀ z ∈ halo d.p, bcNorm 1 (f z) ≤ d.p.tierBudget 260700)
    {z : ℂ} (hz : z ∈ ball (u : ℂ) (tiny d.p)) :
    JetBoundOn 1 1 1 (f z - f (u : ℂ)) univ (d.p.tierBudget 264000)⁻¹ := by
  have b := close hu (HolTheory.hol_toBUC (k := 1) Taper.isOpen_disk hl rf bf df)
    (fun w hw => ?_) hz
  have h w hw := (rf w hw).coe_toBUC hl
  rw [← h z (halo_spread hu (tiny_sub _ _ hz)),
    ← h u (halo_spread hu (mem_ball_self (by payfund [])))]
  exact (BUC.jetOn _).weaken b
  change bcNorm 1 ⇑(toBUC 1 (f w)) ≤ _
  rw [(rf w hw).coe_toBUC hl]; exact bf w hw

variable [Chamber.ViscousTheory] [KernelTheory] [Chamber.HolTheory]

lemma Harbor.cast_field (h : w.Harbor u) (i σ) :
    ((w.post (u : ℂ)).stack.get i).field σ release =
      Chamber.complexify (((w.post u).stack.get i).field σ release) := by
  cases i
  · exact h.trace.1.field σ _ h.time
  · exact h.trace.2.1.field σ _ ⟨Phys.before, le_rfl⟩
  · exact h.trace.2.2.field σ _ h.time

lemma Harbor.match_land (h : w.Harbor u) (b : ℝ) :
    (w.land u).Match (w.land (u : ℂ)) b := by
  refine ⟨(w.match_feed u b).ν, ?_, fun t ht => (w.match_feed u b).q _
    ⟨Phys.before.trans ht.1, ht.2⟩⟩
  have tc i := h.cast_field i false
  simp only [Tour.land, Stack.m, Pi.add_apply]
  rw [show (w.post (u : ℂ)).stack.A.m release = _ from tc .A,
    show (w.post (u : ℂ)).stack.S.m release = _ from tc .S,
    show (w.post (u : ℂ)).stack.P.m release = _ from tc .P]
  funext x; simp [Chamber.complexify, Stack.get, Cargo.field]

lemma Sail.cast (s : w.Sail u b) (h : w.Harbor (u : ℂ)) : w.Sail (u : ℂ) b :=
  ⟨h, s.bound, h.land ⟨s.land.le, s.bound⟩, ((s.harbor.match_land b).eq s.land).1⟩

lemma Released.seedHP (rel : w.Released) (σ i) :
    HP (halo d.p) (fun z => ((w.post z).stack.get i).field σ release) := by
  have h := (rel.chord (u := 0) (by norm_num)).time
  cases i
  · exact rel.holo.1.field σ _ h
  · exact rel.holo.2.1.field σ _ ⟨Phys.before, le_rfl⟩
  · exact rel.holo.2.2.field σ _ h

lemma Released.landHol (rel : w.Released) {D} (sub : D ⊆ halo d.p) (b : ℝ) :
    Feed.Holo w.land D b :=
  have m := rel.seedHP false
  ⟨fun x => (((m .A x).add (m .S x)).add (m .P x)).mono sub,
    fun _ ht => (w.holo_feed D b).q _ ⟨Phys.before.trans ht.1, ht.2⟩, (w.holo_feed D b).ν⟩

private lemma Released.nearby (h : w.Released) (hu : |u| ≤ 0.87)
    {z} (hz : z ∈ ball (u : ℂ) (tiny d.p)) (hb : b ∈ Icc release d.f) :
    Nearby d.p (arena d) ⟨release, b⟩ (w.land (u : ℂ)).νt (w.land (u : ℂ)).q
      (w.land (u : ℂ)).seed (w.land z).νt (w.land z).q (w.land z).seed ∧
      ∀ t ∈ Icc release b, JetBoundOn 1 1 1 ((w.land z).q t - (w.land (u : ℂ)).q t)
        univ (d.p.tierBudget 264000)⁻¹ := by
  have g y hy := (h.disk (z := y) hy).land hb
  have da := h.landHol (fun _ => id) b
  have r := g z (halo_spread hu (tiny_sub _ _ hz))
  have cj t ht := closeJet hu r.pos (da.q t ht)
    (fun _ hy => ((g _ hy).air.down 1).slice ht)
    (fun _ hy => ((g _ hy).air.down 1).bc ht) hz
  refine ⟨⟨r.visc.cont, fun _ _ => r.wet, fun _ _ => ?_, fun _ ht x =>
    (cj _ ht x trivial).norm_le, ?_, ?_, ?_, ?_⟩, cj⟩
  · exact close hu da.ν (fun _ hy => ((g _ hy).wet.upper).trans (by payfund [])) hz
  · exact (closeJet hu r.pos da.seed
      (fun _ hy => ((g _ hy).seed.down 1).slice (mem_univ 0))
      (fun _ hy => ((g _ hy).seed.down 1).bc (mem_univ 0)) hz).sup_le univ_nonempty
  · exact (r.seed.down 4).slice (mem_univ 0)
  · exact fun _ ht => ((r.air.down 2).bc ht).trans (by payfund [])
  · exact ((r.seed.down 3).bc (mem_univ 0)).trans (by payfund [])

lemma Sail.trace (s : w.Sail u b) (h : w.Sail (u : ℂ) b) :
    Trace (Icc release b) (w.sea u).w (w.sea (u : ℂ)).w ∧
    Trace (Icc release b) (w.drift u) (w.drift (u : ℂ)) := by
  obtain ⟨-, a, v⟩ := (s.harbor.match_land b).eq s.land
  constructor
  · intro t ht; rw [s.recombine ht, h.recombine ht]; exact a _ ht
  · intro t ht; rw [s.drift ht, h.drift ht]; exact v _ ht

lemma Coast.cast (s : w.Coast u b) (h : w.Harbor (u : ℂ)) : w.Coast (u : ℂ) b := by
  have t := s.toSail.cast h
  obtain ⟨a, v⟩ := s.trace t
  refine ⟨t, s.price, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · simpa only [a _ hr, Chamber.complexify, Function.comp_apply, norm_ofRealVec] using
      (s.smooth _ hr).vort
  · have e : error d (w.drift (u : ℂ)) r = Chamber.complexify (error d (w.drift u) r) := by
      simp [error, v _ hr, Chamber.complexify, Function.comp_def]
      rfl
    rw [e]
    exact fun _ hx => ((s.smooth _ hr).err _ hx).map_of_le_one _ norm_ofRealVec_le_one
  · simp [v _ hr, Chamber.complexify]; payfund []

omit [Chamber.HolTheory] in
lemma Coast.stable [Stock d.p k ℂ] {z} (s : w.Coast z b) :
    Stable d.p (arena d) ⟨release, b⟩ (w.land z).νt
      (w.land z).q (w.sea z).w (w.land z).seed where
  regν := s.land.visc.cont
  regq := (s.land.air.down 4).reg
  regw := ((s.high s.low).1.down 4).cont
  regm := (s.land.seed.down 4).slice (mem_univ 0)
  divq := s.land.div
  vorts := s.total.w
  init := (s.harbor.tied_w le_rfl).trans (s.harbor.total.curl _ s.harbor.time).symm
  small _ ht x := ((s.smooth _ ht).vort x).trans (by payfund [])
  crude _ ht := (((s.high s.low).1.down 1).bc ht).trans (by payfund [])
  mild _ ht := ((s.smooth _ ht).err.sup_le univ_nonempty).trans (by payfund [])
  imag _ ht := (s.smooth _ ht).imag

/-- Continue solely by proximity to a single successful real parameter. -/
lemma Released.tiny_disk [Stock d.p k ℂ] [TinyLaw d.p] (h : w.Released)
    (s : w.Coast u b) (hu : |u| ≤ 0.87) {z} (hz : z ∈ ball (u : ℂ) (tiny d.p)) :
    w.Coast z b 118000 := by
  have base := s.cast (h.disk (halo_spread hu (mem_ball_self (by payfund []))))
  have cp := h.disk (halo_spread hu (tiny_sub _ _ hz))
  have g := cp.land ⟨s.land.le, s.bound⟩
  obtain ⟨n, e⟩ := h.nearby hu hz ⟨s.land.le, s.bound⟩
  obtain ⟨run, ew, eb⟩ := TinyLaw.stable s.runway.ground (w.ok.arena _) s.runway.good
    base.stable n (by tierfee) g.air.reg (g.initField.slice (mem_univ 0))
  have sl : w.Sail z b := ⟨cp, s.bound, g, run⟩
  refine ⟨sl, le_rfl, fun t ht => ?_⟩
  let f := w.sea z
  let c := w.sea (u : ℂ)
  let g₀ := biotSavart d.L (f.w t) - biotSavart d.L (c.w t)
  have pin : SpatiallyPeriodic 1 d.L g₀ :=
    SpatiallyPeriodic.sub (((sl.regular.w.of_le (by tierfee)).slice t ht).biotSavart g.pos)
      (((base.regular.w.of_le (by tierfee)).slice t ht).biotSavart g.pos)
  have jb : JetBoundOn 1 1 1 g₀ univ (d.p.tierBudget 252000)⁻¹ :=
    (pin.jetOn g.pos).weaken (by dsimp only [g₀, f]; rw [sl.recombine ht]; exact eb t ht)
  have dv : JetBoundOn 1 1 1 (w.drift z t - w.drift (u : ℂ) t) univ (d.p.tierBudget 251990)⁻¹ := by
    rw [show w.drift z t - w.drift (u : ℂ) t = ((w.land z).q t - (w.land (u : ℂ)).q t) + g₀
      from add_sub_add_comm ..]
    exact ((e t ht).add jb).weaken (by payfund [])
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine (norm_le_norm_sub_add _ (c.w t x)).trans
      (le_trans (add_le_add (b := (d.p.tierBudget 252000)⁻¹) ?_ ((base.smooth t ht).vort x)) ?_)
    · rw [sl.recombine ht]; exact ew t ht x
    · payfund []
  · rw [show error d (w.drift z) t =
          (w.drift z t - w.drift (u : ℂ) t) + error d (w.drift (u : ℂ)) t from
        (sub_add_sub_cancel ..).symm]
    exact (dv.add (base.smooth t ht).err).weaken (by payfund [])
  · intro x
    have low := (dv x trivial).norm_le
    rw [(s.trace base.toSail).2 t ht] at low
    simpa [Chamber.complexify] using (norm_imVec_le _).trans (low.trans (by payfund []))

end tiny

/-!
## Physical shots during unwinding

Real success is on a slightly larger interval than needed. Thus
the complex germs from tiny disks, agreeing with successful real
trajectories, suffice for parameter derivatives here.
-/

/-- Intermediate estimates. -/
abbrev lensCourse (d : Rigging) (k : ℕ) (r : ℝ) : Course :=
  ⟨true, tier k 240, d.p.tierBudget 265500, r⟩

/-- Cloud of tiny disks around a chord. -/
def cloud (p : TierBudgets) (r : ℝ) :=
  ⋃ (u : ℝ) (_ : |u| ≤ r), ball (u : ℂ) (tiny p)

lemma cloud_ball (hu : |u| ≤ r) : ball (u : ℂ) (tiny p) ⊆ cloud p r :=
  subset_iUnion₂ (s := fun (u : ℝ) (_ : |u| ≤ r) => ball (u : ℂ) (tiny p)) u hu

lemma cloud_ofReal (hu : |u| ≤ r) : (u : ℂ) ∈ cloud p r :=
  cloud_ball hu (mem_ball_self (by unfold tiny; pay []))

lemma cloud_open : IsOpen (cloud p r) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

/-- Real success strictly beyond endpoints. -/
structure Cruise (w : Tour d k) (r b : ℝ) : Prop where
  active : 0 ≤ r
  range : r ≤ 0.87
  released : w.Released
  near (u : ℝ) : |u| ≤ r → ∀ᶠ y in 𝓝 u, w.Coast y b

/-- Package of disk estimates; a priori holomorphic in the parameter
only at fixed time and space points. -/
structure Cinema (d : Rigging) (k : ℕ) (r : ℝ) (I : Set ℝ) (c : Bool)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (f : Fam E) (g : ℂ → ℝ → R3 → F) : Prop where
  band (u : ℝ) : |u| ≤ r → Band c d.L I (tier k 250) (f u) (d.p.tierBudget 264900)
  disk (z) : z ∈ cloud d.p r → Band c d.L I (tier k 250) (g z) (d.p.tierBudget 264900)
  hol : Hol (cloud d.p r) I g
  link : ∃ L : F →L[ℝ] E, ‖L‖ ≤ 1 ∧ ∀ u, |u| ≤ r →
    ∀ᶠ y in 𝓝 u, ∀ t ∈ I, ∀ x, f y t x = L (g y t x)

lemma Cinema.line {I c} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : Fam E} {g : ℂ → ℝ → R3 → F} (h : Cinema d k r I c f g)
    (w : Tour d k) : Line d.L (lensCourse d k r) I c f := by
  have o : (lensCourse d k r).k + 2 ≤ tier k 250 := by unfold lensCourse; tierfee
  have wt := w.weight.down ((lensCourse d k r).k + 2) (o.trans (by tierfee))
  refine ⟨fun _ hu => (h.band _ hu).trim
    (show _ ≤ d.p.tierBudget 265500 by payfund []), fun t ht => ?_⟩
  refine Shot.of_joint (A := d.p.tierBudget 265300) (fun u hu x _ => ?_) ?_
  · have sub : closedBall (u : ℂ) (tiny d.p / 2) ⊆ cloud d.p r :=
      (closedBall_subset_ball (by unfold tiny; pay [])).trans (cloud_ball hu)
    obtain ⟨L, hL, e⟩ := h.link
    have jr := reel L hL ((e u hu).mono fun _ he => funext (he _ ht))
      (g := fun y => f y t) (by unfold tiny; pay []) (fun y => (h.hol _ ht y).mono sub)
      (fun z hz => (((h.disk z (sub hz)).jet ht).order o).shrink (by unfold tiny; pay [])) x
    exact ((jr.scale
      (show 1 ≤ d.p.tierBudget 265100 by pay [])).shrink (by unfold tiny; payfund [])).weaken
      (by payfund [wt.lift 265100 265200 (by decide)])
  · have en := wt.order
    push_cast at en
    change _ ≤ d.p.tierBudget 265500
    payfund [show ((lensCourse d k r).k : ℝ) + 2 ≤ d.p.tierBudget 0 by simp [tier]; linarith]

private lemma shadow (r) {I} {f : Fam R3} {g : ℂ → VF ℂ}
    (h : ∀ u, |u| ≤ r → ∀ᶠ y in 𝓝 u, Trace I (f y) (g y)) :
    ∃ L : C3 →L[ℝ] R3, ‖L‖ ≤ 1 ∧ ∀ u, |u| ≤ r →
      ∀ᶠ y in 𝓝 u, ∀ t ∈ I, ∀ x, f y t x = L (g y t x) :=
  ⟨reVec ℂ, opNorm_le_one_iff.mpr norm_reVec_le,
    fun u hu => (h u hu).mono fun y hy _ ht x => by simp [hy _ ht, Chamber.complexify]⟩

lemma vect_line (w : Tour d k) {I} {c} {f : Fam R3} {g : ℂ → VF ℂ}
    (h : ∀ u, |u| ≤ r → Band c d.L I (tier k 269) (f u) (d.p.tierBudget 261200))
    (j : ∀ z ∈ cloud d.p r, Band c d.L I (tier k 269) (g z) (d.p.tierBudget 261200))
    (hol : Hol (cloud d.p r) I g)
    (e : ∀ u, |u| ≤ r → ∀ᶠ y in 𝓝 u, Trace I (f y) (g y)) :
    Line d.L (lensCourse d k r) I c f :=
  Cinema.line ⟨fun _ hy => (h _ hy).trim (by payfund []),
    fun _ hz => (j _ hz).trim (by payfund []), hol, shadow r e⟩ w

lemma cloud_clear (d : Rigging) (hu : |u| ≤ r) : ∀ᶠ y : ℝ in 𝓝 u, (y : ℂ) ∈ cloud d.p r :=
  Complex.continuous_ofReal.continuousAt.eventually (cloud_open.mem_nhds (cloud_ofReal hu))

namespace Cruise
variable (h : w.Cruise r b)
include h

lemma base (hu : |u| ≤ r) : w.Coast u b :=
  (h.near u hu).self_of_nhds

lemma center : w.Coast (0 : ℝ) b := h.base (by simpa using h.active)

lemma runway : Runway d ⟨release, b⟩ := h.center.runway

lemma mono {t} (ht : t ∈ Icc release b) : w.Cruise r t :=
  ⟨h.active, h.range, h.released, fun _ hu => (h.near _ hu).mono fun _ s => s.mono ht⟩

lemma disk_nonempty : (cloud d.p r).Nonempty :=
  ⟨_, cloud_ofReal (by simpa using h.active : |(0 : ℝ)| ≤ r)⟩

lemma halo_sub : cloud d.p r ⊆ halo d.p := by
  intro z hz
  obtain ⟨u, hz⟩ := mem_iUnion.mp hz
  obtain ⟨hu, hz⟩ := mem_iUnion.mp hz
  exact halo_spread (hu.trans h.range) (tiny_sub _ _ hz)

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Stock d.p k ℂ] [TinyLaw d.p]

lemma disk {z} (hz : z ∈ cloud d.p r) : w.Coast z b 118000 := by
  obtain ⟨u, hz⟩ := mem_iUnion.mp hz
  obtain ⟨hu, hz⟩ := mem_iUnion.mp hz
  exact h.released.tiny_disk (h.base hu) (hu.trans h.range) hz

private lemma output :
    (∀ I, Chamber.HolVisc (cloud d.p r) I (fun z => (w.land z).νt)) ∧
    Hol (cloud d.p r) (Icc release b) (fun z => (w.sea z).w) ∧
    Hol (cloud d.p r) (Icc release b) w.drift := by
  obtain ⟨a, c, e⟩ := (h.released.landHol h.halo_sub b).out cloud_open h.disk_nonempty
    (fun _ hz => (h.disk hz).land)
  exact ⟨a, fun t ht x => (c t ht x).congr (fun _ hz => congrFun ((h.disk hz).recombine ht) x),
    fun t ht x => (e t ht x).congr (fun _ hz => congrFun ((h.disk hz).drift ht) x)⟩

lemma visc {I} : Chamber.HolVisc (cloud d.p r) I (fun z => (w.land z).νt) :=
  h.output.1 _

lemma air_trace (u) (hu : |u| ≤ r) :
    ∀ᶠ y in 𝓝 u, Trace (Icc release b) (w.drift y) (w.drift (y : ℂ)) := by
  filter_upwards [h.near u hu, cloud_clear d hu] with y s hy
  exact (s.trace (h.disk hy).toSail).2

lemma air [Stock d.p k ℝ] :
    Cinema d k r (Icc release b) false w.drift w.drift :=
  ⟨fun _ hu => (h.base hu).air.trim (by payfund []),
   fun _ hz => (h.disk hz).air.trim (by payfund []),
   h.output.2.2, shadow r h.air_trace⟩

lemma cargo_trace (u) (hu : |u| ≤ r) :
    ∀ᶠ y in 𝓝 u, ∀ i, ((w.sea y).get i).Match ((w.sea (y : ℂ)).get i) (Icc release b) := by
  filter_upwards [h.near u hu, cloud_clear d hu] with y s hy i
  have q := h.disk hy
  have mt : Trace (Icc release b) ((w.sea y).get i).m ((w.sea (y : ℂ)).get i).m := by
    have m := s.harbor.match_land b
    have e := (m.eq s.land).2.2.impulse .zero (s.harbor.cast_field i false) m.ν s.land.visc s.land.pos
      s.land.le (s.land.regv.of_le (by tierfee)) .zero
      (((s.harbor.level i).m.slice s.harbor.time).of_le (by tierfee))
    intro t ht
    rw [(w.after i ht.1).1, (w.after i ht.1).1]
    exact e _ ht
  exact ⟨mt, fun _ ht => by rw [← (s.reg i).curl_eq _ ht, ← (q.reg i).curl_eq _ ht,
    mt _ ht, curl_cast]⟩

lemma cargo_hol (i) : Cargo.Holo (cloud d.p r) (Icc release b) (fun z => (w.sea z).get i) := by
  have m := passengerHol .lieOne cloud_open h.center.land.pos h.center.land.le h.visc
    (h.output.2.2.field (fun _ hz => (h.disk hz).air.down 2))
    (zeroField (h.center.land.clip.down (by tierfee)))
    (fun _ hz => ((h.disk hz).level i).m.down 2)
    (fun _ hz => ((h.disk hz).lie i).m)
    (fun x => ((h.released.seedHP false i x).mono h.halo_sub).congr
      (fun _ hz => congrFun ((h.disk hz).harbor.moored le_rfl i).1 x))
  have c := m.lin cloud_open .curl (fun _ hz => ((h.disk hz).level i).m.down _)
  exact ⟨m, fun _ ht x => (c _ ht x).congr (fun _ hz => congrFun
    (((h.disk hz).reg i).curl_eq _ ht).symm x)⟩

end Cruise

private lemma affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun y : ℝ => (1 - y) • a + y • b) (b - a) u := by
  simp_rw [← AffineMap.lineMap_apply_module]
  exact AffineMap.hasDerivAt_lineMap

lemma ν_deriv (w : Tour d k) (u : ℝ) :
    HasDerivAt (fun y => (w.feed y).ν)
      (d.p.V⁻¹ ^ 2 * ((w.s.pt 1).ζ - (w.s.pt 0).ζ)) u := by
  exact ((affine _ _).const_add 1).const_mul _

lemma wet_deriv (w : Tour d k) (u : ℝ) :
    |deriv (fun y => (w.feed y).ν) u| ≤ d.p.V⁻¹ ^ 2 / d.p.tierBudget 159000 := by
  rw [(w.ν_deriv u).deriv]
  payfund [(w.input (u := 0) (by norm_num)).ζ, (w.input (u := 1) (by norm_num)).ζ]

lemma Coast.big [KernelTheory] [Chamber.ViscousTheory] {K : Type} [RCLike K] [Stock d.p k K]
    {z : K} {j} (h : w.Coast z b j) :
    (w.sea z).total.Level d.L (Icc release b) (tier k 269) (d.p.tierBudget 261200) :=
  Stack.level h.level (by payfund []) (by tierfee)

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Stock d.p k ℂ] [Stock d.p k ℝ] [TinyLaw d.p]

lemma Cruise.part (h : w.Cruise r b) (i) :
    (w.part i).Ledger d.L (lensCourse d k r) (Icc release b) := by
  refine ⟨by unfold lensCourse; tierfee,
    fun y _ => (w.ν_deriv y).differentiableAt.hasDerivAt, h.air.line w, ?_, ?_,
    fun _ hy => (h.base hy).div, fun _ hy => ((h.base hy).reg i).curl_eq,
    fun _ hy => (h.base hy).lie i⟩
  · exact vect_line w (fun _ hy => ((h.base hy).level i).m.weaken (by payfund []))
      (fun _ hz => ((h.disk hz).level i).m.weaken (by payfund [])) (h.cargo_hol i).m
      (fun _ hu => (h.cargo_trace _ hu).mono fun _ q => (q i).m)
  · exact vect_line w (fun _ hy => ((h.base hy).level i).w.weaken (by payfund []))
      (fun _ hz => ((h.disk hz).level i).w.weaken (by payfund [])) (h.cargo_hol i).w
      (fun _ hu => (h.cargo_trace _ hu).mono fun _ q => (q i).w)

lemma Cruise.book (h : w.Cruise r b) :
    w.pool.Ledger d.L (lensCourse d k r) (Icc release b) := by
  have t := h.part .A
  refine ⟨t.order, t.ν, t.v, ?_, ?_, t.div, fun _ hy => (h.base hy).regular.curl_eq,
    fun _ hy => (h.base hy).total⟩
  · exact vect_line w (fun _ hy => (h.base hy).big.m) (fun _ hz => (h.disk hz).big.m)
      (fun _ ht x => (((h.cargo_hol .A).m _ ht x).add
        ((h.cargo_hol .S).m _ ht x)).add ((h.cargo_hol .P).m _ ht x))
      (fun _ hu => (h.cargo_trace _ hu).mono fun _ q => ((q .A).m.add (q .S).m).add (q .P).m)
  · exact vect_line w (fun _ hy => (h.base hy).big.w) (fun _ hz => (h.disk hz).big.w)
      h.output.2.1
      (fun _ hu => (h.cargo_trace _ hu).mono fun _ q => ((q .A).w.add (q .S).w).add (q .P).w)

end Tour

/-!
## Exposing the physical estimates to the LP bootstrap

We solve the real nonlinear bootstrap twice. First, with zero
variation (the only run responsible for continuation). Second, with
the actual tangent. In either case we have the full high estimates
in hand and can vary the scalar gauge independently.

`Exposure` bundles one choice of parameter and whether to take
tangents. `Day` says the preliminary estimates are available with
this choice.
-/

structure Exposure (d : Rigging) (k : ℕ) where
  w : Tour d k
  u : ℝ
  tan : Bool

namespace Exposure

open Tour Chamber LP

/-- Passenger with variation (or zero variation). -/
def part (x : Exposure d k) (i) := (x.w.part i).pair x.u x.tan

/-- Total with variation. -/
def total (x : Exposure d k) := x.w.pool.pair x.u x.tan

/-- Velocity and viscosity with variation. -/
def r (x : Exposure d k) := x.w.pool.push x.u x.tan

/-- High regularity and both transport equations, with their variations. -/
def Clear (x : Exposure d k) (b : ℝ) (p : Pair) :=
  p.High d.L (Icc release b) (tier k 240) (d.p.tierBudget 265500) ∧ p.Lie x.r (Icc release b)

structure Day (x : Exposure d k) (b : ℝ) : Prop where
  released : x.w.Released
  coast : x.w.Coast x.u b
  small : |x.u| ≤ 0.87
  bend : x.tan = true → ∃ r, (lensCourse d k r).bend x.u ∧ x.w.Cruise r b

variable {x : Exposure d k} {b : ℝ}

lemma Day.mono (h : x.Day b) {t} (ht : t ∈ Icc release b) : x.Day t :=
  ⟨h.released, h.coast.mono ht, h.small, fun e => (h.bend e).imp fun _ p => ⟨p.1, p.2.mono ht⟩⟩

namespace Day

lemma byFog (w : Tour d k) (z : ℝ) :
    w.pool.v z = induced d.L (d.H + w.fog z) (w.pool.w z) := by
  simp [pool, drift, feed, wind, Function.comp_def]

variable (h : x.Day b)
include h

lemma wet : Wet d.p x.r.ν := h.coast.land.wet

lemma wet' : |x.r.ν'| ≤ d.p.V⁻¹ ^ 2 / d.p.tierBudget 159000 := by
  rcases x with ⟨w, u, _ | _⟩
  · change |(0 : ℝ)| ≤ _; pay []
  · exact w.wet_deriv u

lemma runway : Runway d ⟨release, b⟩ := h.coast.runway

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Stock d.p k ℝ] [Stock d.p k ℂ]
  [TinyLaw d.p]

lemma reg : x.r.Reg d.L (Icc release b) (tier k 240) (d.p.tierBudget 265500) := by
  rcases x with ⟨w, u, _ | _⟩
  · exact Push.Reg.base (h.coast.air.trim (by payfund [])) h.coast.div (by pay [])
  · obtain ⟨_, hu, c⟩ := h.bend rfl
    exact c.book.push hu

lemma combined : x.Clear b x.total := by
  rcases x with ⟨w, u, _ | _⟩
  · have f := h.coast.big
    exact ⟨Pair.High.base (f.m.trim (by payfund [])) (f.w.trim (by payfund [])) (by pay []),
      Pair.Lie.base h.coast.total h.coast.regular.curl_eq⟩
  · obtain ⟨_, hu, c⟩ := h.bend rfl
    exact ⟨c.book.high hu, c.book.pair hu⟩

lemma each (i) : x.Clear b (x.part i) := by
  rcases x with ⟨w, u, _ | _⟩
  · have f := h.coast.level i
    exact ⟨Pair.High.base (f.m.trim (by payfund [])) (f.w.trim (by payfund [])) (by pay []),
      Pair.Lie.base (h.coast.lie i) (h.coast.reg i).curl_eq⟩
  · obtain ⟨_, hu, c⟩ := h.bend rfl
    exact ⟨(c.part i).high hu, (c.part i).pair hu⟩

lemma adds {t} (ht : t ∈ Icc release b) :
    x.total.m' t = (x.part .A).m' t + (x.part .S).m' t + (x.part .P).m' t ∧
    x.total.w' t = (x.part .A).w' t + (x.part .S).w' t + (x.part .P).w' t := by
  rcases x with ⟨w, u, _ | _⟩
  · simp [part, total, Pool.pair]
  · obtain ⟨_, hu, c⟩ := h.bend rfl
    have m i := (c.part i).m.echo hu
    have v i := (c.part i).w.echo hu
    exact ⟨(((m .A).add (m .S)).add (m .P)).unique ht,
      (((v .A).add (v .S)).add (v .P)).unique ht⟩

lemma current :
    ∃ a, EqOn x.r.v' (induced d.L a x.total.w') (Icc release b) ∧
      Draft d d.plan.I (LayerGeneration.high k) a (d.p.tierBudget 171000) := by
  rcases x with ⟨w, u, _ | _⟩
  · exact ⟨0, fun t _ => by change 0 = (0 : R3 → R3) + biotSavart d.L 0; simp [biotSavart_zero],
      (w.draft h.coast.harbor.norm).zeroGap⟩
  obtain ⟨_, hu, c⟩ := h.bend rfl
  refine ⟨w.ext 1 + (-1 : ℝ) • w.ext 0, c.book.current hu (byFog w) ?_,
    ((w.ext_draft (by norm_num)).add ((w.ext_draft (by norm_num)).scale _)).weaken
      (by rw [norm_neg]; payfund [])⟩
  intro t _ y
  simp only [Pi.add_apply, Pi.smul_apply]
  apply HasDerivAt.const_add
  rw [neg_one_smul, ← sub_eq_add_neg]
  exact Tour.affine _ _

lemma supply : Supply d x.r x.total (Icc release b) := by
  obtain ⟨_, e, a⟩ := h.current
  have incl : Icc release b ⊆ d.plan.I := Icc_subset_Icc Phys.before h.coast.bound
  exact Supply.from_incident (byFog x.w x.u) e
    (((x.w.draft h.coast.harbor.norm).mono incl).weaken (by payfund [])) (a.mono incl)

/-- Gauges can be freely restarted; crude high bounds persist. -/
lemma startGauge (s : Segment) (le : s.a ≤ s.b) (hs : s.I ⊆ Icc release b)
    {p : Pair} {n} (hp : x.Clear b p)
    (i) {f : R3 → ℝ} (hi : IsPer d.L f)
    (hf : JetBoundOn n 1 1 f univ (d.p.tierBudget i))
    (nlo : 3 ≤ n := by tierfee) (nhi : n ≤ tier k 240 := by tierfee)
    (lo : 265600 ≤ i := by omega) (up : i < 300000 := by omega) :
    let B := p.gauge x.r d.L s.a f
    Band true d.L s.I n B (d.p.tierBudget (i + 2)) ∧ p.Gauged x.r B s.I := by
  have hr := h.runway.mono le hs
  have air := h.reg.mono hs
  have m := hp.1.mono hs
  obtain ⟨g, e⟩ := blanketScalar i hr h.wet (h.coast.calm.mono hs)
    (air.v.trim (cashMono d.p (by omega)))
    ((m.source air).trim (by payfund [cashMono d.p lo])) hi hf (x.w.ovens ℝ n _
      (by omega) (nhi.trans (by tierfee)))
  exact ⟨g, (hp.2.mono hs).gauged m air g e (by tierfee)⟩

end Day
end Exposure
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
