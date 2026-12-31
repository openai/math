module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Ticket

/-!
# Splitting and launch

At the seam, both the old and new placement are well-conditioned
cell charts. Split off the pilot region by a fixed cutoff in the
lab frame. There is enough margin that at every incoming active
site the split is clean (unchanged on a neighborhood or set to
zero there). Exterior errors remain negligible through this split.

We conclude that we can play the final card (`play`), hence entire protocol.
Finally collect output bounds and holomorphicity at the release time. In
particular we have bounds in a neighborhood of the readout strip, in
port coordinates, where the spectator and pilot give negligible tails.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped Topology FastVector Analysis.Calculus.JetBounds.FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open Chamber Purify Purify.Executive Bleaching

/-! ## Port geometry -/
variable {d : Rigging} {x : R3}

lemma hatch_rim (hd : d.OK) (hx : x ∈ rim d.port) : x ∈ (hatch d.port).dom := by
  have h : 0 < d.port.h := by payfund [hd.pitch]
  have δ : 0 < d.port.δ := by payfund [hd.port.size.2]
  have gap := mul_lt_mul_of_pos_right (show (0.11:ℝ) < 0.25 by norm_num) (div_pos δ h)
  exact (mem_hatch h δ).mpr ⟨hx.1.trans_lt gap, hx.2.trans_lt gap⟩

namespace Tour

variable {K : Type} [RCLike K] {k : ℕ}
  {w : Tour d k} {r : Slot d} {C : Set R3}

section play

lemma far_pilot (p : TierBudgets) (hx : ‖x‖ ≤ p.tierBudget 33000) :
    x ∉ closedBall p.pilot (p.tierBudget 32000) := by
  intro h
  have := dist_triangle_left 0 p.pilot x
  rw [dist_zero_left, dist_zero_right, TierBudgets.norm_pilot] at this
  payfund [hx, mem_closedBall.mp h, this]

lemma orb_keep (hd : d.OK) (hx : ‖x‖ ≤ d.p.tierBudget 33000) :
    Flap.orb d =ᶠ[𝓝 x] 0 :=
  have hb := ball_subset_perBox d.L (mem_ball_zero_iff.mpr
    (hx.trans_lt (by payfund [hd.length_lower])))
  (Flap.orb_exact hd hb).2 (fun h =>
    far_pilot d.p hx (closedBall_subset_closedBall (by payfund []) h))

/-- Pilot split invisible near the origin. -/
lemma join (w : Tour d k) (z : K) :
    EqOn ((w.post z).A.m (split d.p)) ((w.pre z).A.m (split d.p))
      (ball 0 (d.p.tierBudget 32000)) := by
  rw [Gale.initA]
  intro x hx
  exact ((w.fork z).keep (orb_keep w.ok
    ((mem_ball_zero_iff.mp hx).le.trans (by payfund [])))).2.eq_of_nhds

namespace Slip
variable (s : w.Slip r C)
include s

lemma loading : r.c.loading = false := by
  by_contra! h
  have := (s.good.card.first (by simpa using h)).2
  rw [s.finish] at this; cases this

lemma price : charge d.p r.c = d.p.D ^ (-0.073 : ℝ) := by simp [charge, s.loading]

lemma time : r.c.I = Icc (split d.p) release :=
  congrArg₂ Icc s.split_time s.release_time

lemma lt : split d.p < release := by
  rw [← s.release_time, ← s.split_time]; exact s.good.lt

lemma place_a : r.place r.a = r.S.label := by
  rw [Slot.place, Screen.place, s.good.last s.finish]; rfl

lemma place_b : r.place release = r.S.label := by
  rw [← s.release_time, Slot.place, Screen.place, s.park]; rfl

lemma stage : StageSet d.p d.h (d.p.tierBudget 33000) r.S := by
  have := s.good.stage
  rwa [s.finish] at this

lemma origin : C ⊆ w.mat.dom := s.seat.origin

lemma carries (hx : x ∈ w.mat.label '' C) :
    x ∈ closedBall d.p.pilot (d.p.tierBudget 31400) ∨ x ∈ r.S.label '' r.A := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [s.screen]; exact s.seat.carries hy

lemma last : release ∈ r.c.I := by
  rw [← s.release_time]; exact s.good.right

lemma id : r.F release = id := by
  rw [← s.release_time]; exact s.park

lemma cell : r.S.label = d.port.cell := by
  rw [s.screen, hatch_eq_cell]

end Slip

/-! ## The finishing stroke -/
/-- Launch conditions at a single parameter. -/
structure Berthed (w : Tour d k) (r : Slot d) (C : Set R3) (z : K) : Prop
    extends w.Slip r C where
  norm : ‖z‖ ≤ 1
  dust : r.ε = dust d.p r.c.i
  ticket : w.Ticket z r.c.i (split d.p) C w.mat.label
  cool : Active d (w.pre z).A (split d.p) C w.mat.label
    (Active.cool d.p) (Taper.err d.p r.c.i)

namespace Berthed

variable {z : K} (h : w.Berthed r C z)
include h

lemma err_le : d.p.tierBudget 256000 * Taper.err d.p r.c.i ≤ r.ε := by
  rw [h.dust]
  unfold Tour.dust
  payfund [Taper.err_pos (p := d.p) (i := r.c.i)]

lemma pos : 0 < r.ε := lt_of_lt_of_le (by pay []) h.good.floor.1

lemma pilot_inside (hx : x ∈ perBox d.L)
    (hp : x ∈ closedBall d.p.pilot (d.p.tierBudget 31400)) :
    (w.fork z).new =ᶠ[𝓝 x] (w.fork z).f ∧ (w.fork z).main =ᶠ[𝓝 x] 0 :=
  (w.fork z).cut ((Flap.orb_exact h.good.ok hx).1 hp)

lemma hatch_inside (hx : x ∈ r.S.label '' r.A) :
    (w.fork z).new =ᶠ[𝓝 x] 0 ∧ (w.fork z).main =ᶠ[𝓝 x] (w.fork z).f := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (w.fork z).keep (orb_keep w.ok (h.stage.size (h.good.inside hy)))

variable [KernelTheory] [Chamber.ViscousTheory]

lemma melt {x a b}
    (hx : (w.pre z).A.Box (split d.p) x a b) :
    Price (w.fork z).f x a b := by
  have g := h.ticket.ready
  change Price ((w.pre z).A.m (split d.p)) ..
  rw [Price, g.actEq.1.curl_eq _ ⟨g.le, le_rfl⟩]
  exact hx

/-- Incoming amplitudes turned back into physical units. -/
lemma inside (hx : x ∈ w.mat.label '' C) :
    Price (w.fork z).f x
      (Active.cool d.p * d.p.a * d.h ^ 2)
      (Active.cool d.p * d.p.a * d.h) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hm := h.cool.m y hy
  have hw := h.cool.w y hy
  rw [w.mat_flat, flat_transp, norm_smul] at hm
  rw [w.mat_flat, flat_w, norm_smul] at hw
  rw [w.mat_flat]
  exact h.melt ⟨by payfund [hm, w.ok.pitch], by payfund [hw, w.ok.pitch]⟩

lemma outside (hx : x ∈ perBox d.L) (hoff : x ∉ w.mat.label '' C) :
    Price (w.fork z).new x r.ε r.ε ∧ Price (w.fork z).main x r.ε r.ε :=
  have j := (fork_good h.ticket.ready).small (h.melt (h.cool.tail x hx hoff))
  ⟨j.1.relax h.err_le h.err_le, j.2.relax h.err_le h.err_le⟩

lemma boxes (hx : x ∈ perBox d.L) :
    let M := Active.cool d.p * d.p.a * d.h ^ 2
    let W := Active.cool d.p * d.p.a * d.h
    Price (w.fork z).new x M W ∧ Price (w.fork z).main x M W := by
  dsimp only
  by_cases hon : x ∈ w.mat.label '' C
  · have a := h.inside hon
    have e : Price (0 : R3 → V 3 K) x (Active.cool d.p * d.p.a * d.h ^ 2)
        (Active.cool d.p * d.p.a * d.h) :=
      Price.zero.relax (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch])
    rcases h.carries hon with hp | hg
    · obtain ⟨i, j⟩ := h.pilot_inside hx hp; exact ⟨a.congr i, e.congr j⟩
    · obtain ⟨i, j⟩ := h.hatch_inside hg; exact ⟨e.congr i, a.congr j⟩
  · obtain ⟨a, b⟩ := h.outside hx hon
    refine ⟨a.relax ?_ ?_, b.relax ?_ ?_⟩ <;>
      payfund [w.ok.pitch, h.pos, h.good.floor.2]

lemma inlet (hx : x ∈ perBox d.L) (hoff : x ∉ r.S.label '' r.A) :
    Price (w.fork z).main x r.ε r.ε := by
  by_cases hon : x ∈ w.mat.label '' C
  · exact (Price.zero.congr (h.pilot_inside hx
      ((h.carries hon).resolve_right hoff)).2).relax h.pos.le h.pos.le
  · exact (h.outside hx hon).2

lemma pilot : Split d (w.post z).P r.a := by
  rw [h.split_time]
  constructor
  · intro x
    rw [Tray, Cargo.Box, Gale.initP, Gale.wP]
    have j := fork_good h.ticket.ready
    exact (j.new.price j.order (fun _ hy => (h.boxes hy).1) x).relax
      (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch])
  · intro x hx hoff
    rw [Cargo.Box, Gale.initP, Gale.wP]
    exact Price.zero.congr ((w.fork z).keep ((Flap.orb_exact w.ok hx).2 hoff)).1

lemma active :
    Active d (w.post z).A r.a r.A (r.place r.a) (charge d.p r.c) r.ε := by
  rw [h.place_a, h.split_time, h.price]
  constructor
  · intro x hx
    rw [Gale.initA]
    have i := h.good.inside hx
    rw [show (w.post z).act = (w.fork z).main from rfl]
    apply (pull_cost ..).trans
    payfund [(h.boxes (h.good.label_mem i)).2.1, h.stage.jac i, w.ok.pitch]
  · intro x hx
    rw [post_anchor h.ticket.ready]
    have i := h.good.inside hx
    apply (act_cost ..).trans
    payfund [(h.boxes (h.good.label_mem i)).2.2, h.stage.inv i, w.ok.pitch]
  · intro x hx hoff
    rw [Cargo.Box, Gale.initA, post_anchor h.ticket.ready]
    exact h.inlet hx hoff

/-- Apply bleaching once more, now with pilot split off and active input framed in the hatch. -/
lemma stroke : (w.post z).Stroke r (tier k 280) 260500 where
  slot := h.good
  len := h.good.lt.le
  stage := h.split_time.ge
  none hn := (hn h.finish).elim
  gale := by rw [h.release_time]; exact post_good h.norm h.lt.le h.ticket.ready
  fee := by decide
  mantle := w.mantle h.norm h.good.sub
  enter :=
    ⟨h.active, w.origin h.norm,
      by rw [h.split_time]; exact w.prior h.ticket, fun _ => h.pilot⟩
  prior := by rw [h.split_time]; exact post_prior h.ticket.ready

lemma exit [Stock d.p k K] : w.Harbor z :=
  have l := Stock.law (p := d.p) (k := k) (K := K)
  { norm := h.norm, before := h.ticket.ready
    clear := by unfold Clear; rw [← h.release_time]; exact h.stroke.sharp l
    entrance := h.ticket.vault
    vault := by
      rw [← h.release_time]; apply h.stroke.vault l
      rw [h.split_time]; intro he; contradiction
    endgame := ⟨r, C, h.toSlip, fun _ ht => h.stroke.leave l ht⟩ }

end Berthed

variable [KernelTheory] [Chamber.ViscousTheory]

/-- The last taper. -/
lemma berth [Chamber.HolTheory] (s : w.Slip r C) (hd : r.ε = dust d.p r.c.i)
    (hp : w.Paid r.c.i (split d.p) C w.mat.label)
    (ha : ∀ u : ℝ, |u| ≤ 1 →
      PairBound (w.mat.pair w.z Motion.refl (w.pre u).A.m (split d.p)) w.mat.dom (warmup d.p)) :
    (∀ u : ℝ, |u| ≤ 1 → w.Berthed r C u) ∧ (∀ z ∈ halo d.p, w.Berthed r C z) := by
  have chord (u) (hu : |u| ≤ 1) :
      Active d (w.pre u).A (split d.p) C w.mat.label (warmup d.p) (Taper.err d.p r.c.i) :=
    Active.by_pair (S := w.mat) (F := Motion.refl) (hp.chord _ hu).ready
      (hp.chord _ hu).active (fun j x hx => ha _ hu j x (s.origin hx))
  have lt := s.good.card.lt.trans_le s.good.card.limit
  refine ⟨fun u hu => ⟨s, hu, hd, hp.chord _ hu, (chord _ hu).relax w.ok
    (by unfold warmup; payfund []) le_rfl⟩, fun z hz =>
    ⟨s, Taper.bounded hz, hd, hp.disk _ (Taper.diskMono lt.le hz), ?_⟩⟩
  exact Active.recover lt (fun u hu => (hp.chord _ hu).ready)
    (fun z hz => (hp.disk _ hz).ready) chord
    (fun z hz => (hp.disk _ hz).active.relax w.ok
      ((limit_range ..).2.trans (by payfund [])) le_rfl) z hz

variable [Chamber.HolTheory] [Stock d.p k ℝ] [Stock d.p k ℂ]

/-- Successful play of any card. -/
theorem play (w : Tour d k) :
    w.party.CanPlay w.z d.port d.n.booth d.pur w.K := by
  refine ⟨w.cartesian, ?_⟩
  intro c C A B hc hs he hf ha hb seat paid hw
  let r := w.slot (hatch d.port) c A B
  have s : w.Slip r C :=
    ⟨w.good_slot hc seat.toWarm (fun hn => (hn hf).elim) (fun _ => ha),
      hs, he, hf, hb, rfl, seat⟩
  rw [hs] at paid hw
  obtain ⟨chord, disk⟩ := berth s rfl paid (fun u hu => hw ⟨u, hu⟩)
  refine ⟨⟨fun hu => (chord _ hu).exit, fun hz => (disk _ hz).exit⟩, ?_,
    fun i => w.join i.val⟩
  intro i
  rw [← s.loading]
  exact (w.observe i.property rfl (chord i i.property).stroke).1

end play

/-!
## At release

The `Harbor` status at a parameter includes through-chamber
estimates, spectator storage and details of the last heating stage.
-/

namespace Harbor
variable {z : K} (h : w.Harbor z)
include h

lemma time : release ∈ Icc (split d.p) release :=
  ⟨h.clear.cut.2, le_rfl⟩

lemma first {t} (ht : t ∈ Ico start (split d.p)) : (w.pre z).Locked t :=
  h.entrance (ht.1.trans_lt ht.2).ne' t ⟨ht.1, ht.2.le⟩

lemma storage {t} (ht : t ∈ Icc start release) :
    Storage d (w.post z).S (w.feed z).v t := by
  rcases lt_or_ge t (split d.p) with l | l
  · exact (h.first ⟨ht.1, l⟩).storage
  · exact (h.vault t ⟨l, ht.2⟩).storage

lemma dock (x) :
    Tray d (w.post z).A release x (d.p.D ^ (-0.08 : ℝ)) ∧
    Tray d (w.post z).P release x (d.p.D ^ (-0.08 : ℝ)) := by
  obtain ⟨r, C, s, g⟩ := h.endgame
  have l := g _ s.last
  exact ⟨(l.parked s.finish s.id x).1, l.pilot x⟩

lemma off_pilot (hx : x ∈ perBox d.L) (hf : x ∉ closedBall d.p.pilot (d.p.tierBudget 32000)) :
    (w.post z).P.Box release x (frost d.p) (frost d.p) := by
  obtain ⟨r, C, s, g⟩ := h.endgame
  exact ((g _ s.last).parked s.finish s.id x).2 hx hf

lemma off_body (hx : x ∈ perBox d.L)
    (hf : x ∉ d.U.F release '' {y | 0.995 ≤ d.n.U.hot y}) :
    (w.post z).A.Box release x (d.p.bond 14000)⁻¹ (d.p.bond 14000)⁻¹ := by
  obtain ⟨r, C, s, g⟩ := h.endgame
  have hoff : x ∉ r.place release '' r.B := by
    rw [s.place_b, s.screen]
    rintro ⟨y, hy, e⟩
    obtain ⟨p, hp, near⟩ := s.seat.near y hy
    rw [w.pitch, e, dist_eq_norm] at near
    apply hf
    have hh := s.good.hpos
    have key : ‖d.h⁻¹ • x - p‖ ≤ 1 := by
      rw [← inv_smul_smul₀ hh.ne' p, ← smul_sub, norm_smul]
      payfund [hh, near]
    have := w.license.dock p hp _ key
    change d.h • (d.h⁻¹ • x) ∈ _ at this
    rwa [smul_inv_smul₀ hh.ne'] at this
  have low : d.p.tierBudget 255000 * r.ε ≤ (d.p.bond 14000)⁻¹ := by
    payfund [s.good.floor.1, s.good.floor.2]
  exact ((g _ s.last).active.tail x hx hoff).relax low low

end Harbor

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]

lemma Harbor.trace {u : ℝ} (h : w.Harbor u) :
    (w.post u).A.Match (w.post (u : ℂ)).A (Icc (split d.p) release) ∧
    (w.post u).S.Match (w.post (u : ℂ)).S (Icc start release) ∧
    (w.post u).P.Match (w.post (u : ℂ)).P (Icc (split d.p) release) :=
  (post_trace h.before).eq h.clear.toOpen

lemma Released.holo (h : w.Released) :
    Cargo.Holo (halo d.p) (Icc (split d.p) release) (fun z => (w.post z).A) ∧
    Cargo.Holo (halo d.p) (Icc start release) (fun z => (w.post z).S) ∧
    Cargo.Holo (halo d.p) (Icc (split d.p) release) (fun z => (w.post z).P) :=
  (post_holo (fun _ hz => (h.disk hz).before)).out Taper.isOpen_disk Taper.nonempty
    (fun _ hz => (h.disk hz).clear)

end Tour

/-! ## The ghost at the port -/

/-- Select impulse or vorticity. -/
def Cargo.field {K} (g : Cargo K) : Bool → VF K
  | false => g.m
  | true => g.w

lemma Cargo.Match.field {g : Cargo ℝ} {c : Cargo ℂ} {I} (h : g.Match c I) (b) :
    Trace I (g.field b) (c.field b) := by
  cases b
  · exact h.m
  · exact h.w

lemma Cargo.Holo.field {g : ℂ → Cargo ℂ} {D I} (h : Cargo.Holo D I g) (b) :
    Hol D I (fun z => (g z).field b) := by
  cases b
  · exact h.m
  · exact h.w

namespace Tour
variable {k : ℕ} {K : Type} [RCLike K] {w : Tour d k}

/-- From lab to cell components at the port. -/
def lens (d : Rigging) (x : R3) : Bool → Mat 3 3
  | false => (d.p.a * d.h ^ 3)⁻¹ • transp (fderiv ℝ d.port.cell x)
  | true => d.p.a⁻¹ • (fderiv ℝ d.port.cell x).inverse

/-- Read a passenger in the cell frame. -/
def view (d : Rigging) (b : Bool) (x : R3) (g : Cargo K) :=
  ofRealMat K (lens d x b) (g.field b release (d.port.cell x))

/-- Read the total. -/
def scopeTotal (w : Tour d k) (b : Bool) (x : R3) (z : K) :=
  view d b x (w.post z).A + view d b x (w.post z).S + view d b x (w.post z).P

lemma Harbor.scope {z : K} (h : w.Harbor z)
    (b : Bool) (hx : x ∈ rim d.port) :
    ‖view d b x (w.post z).A‖ ≤ d.p.E ∧
    ‖view d b x (w.post z).S‖ ≤ (d.p.bond 155800)⁻¹ ∧
    ‖view d b x (w.post z).P‖ ≤ (d.p.bond 155800)⁻¹ := by
  obtain ⟨r, C, s, _⟩ := h.endgame
  have hd : x ∈ r.S.dom := s.screen.symm ▸ hatch_rim w.ok hx
  have near := s.stage.size hd
  have mem := s.good.label_mem hd
  have j := s.stage.jac hd
  have i := s.stage.inv hd
  rw [s.cell] at near mem j i
  have ht := right_mem_Icc.mpr Phys.before
  have focus {g : Cargo K} {M} (pos : 0 < M)
      (low : Tray d g release (d.port.cell x) (M / geo d.p)) : ‖view d b x g‖ ≤ M := by
    apply (act_cost ..).trans
    cases b
    · rw [lens, Cargo.field, norm_smul, norm_transp]
      payfund [j, low.1, w.ok.pitch, pos]
    · rw [lens, Cargo.field, norm_smul]
      payfund [i, low.2, w.ok.pitch, pos]
  have tiny {g : Cargo K} (low : g.Box release (d.port.cell x) (frost d.p) (frost d.p)) :
      ‖view d b x g‖ ≤ (d.p.bond 155800)⁻¹ :=
    focus (by payfund []) (low.relax (by payfund [w.ok.pitch]) (by payfund [w.ok.pitch]))
  exact ⟨focus (by payfund []) ((h.dock _).1.relax (by payfund [w.ok.pitch])
      (by payfund [w.ok.pitch])),
    tiny ((h.storage ht).tail _
      ((spec_remote w.ok ht (near.trans (by payfund []))).trans (by norm_num))),
    tiny (h.off_pilot mem (far_pilot d.p near))⟩

lemma view_trace (b) {g : Cargo ℝ} {c : Cargo ℂ} {I} (h : g.Match c I) (ht : release ∈ I) :
    view d b x c = ofRealVec ℂ (view d b x g) := by
  simp [view, h.field b _ ht, Chamber.complexify]

lemma view_hol (b) {g : ℂ → Cargo ℂ} {D I} (h : Cargo.Holo D I g) (ht : release ∈ I) :
    DifferentiableOn ℂ (fun z => view d b x (g z)) D :=
  (ofRealMat ℂ (lens d x b)).differentiable.comp_differentiableOn (h.field b _ ht _)

lemma Harbor.scope_party [KernelTheory] [Chamber.ViscousTheory] {u : ℝ} (h : w.Harbor u) (b x) :
    (w.party.out w.z d.port (param u)).get b x = view d b x (w.post u).A := by
  rw [param, dite_eq_left (show |u| ≤ 1 from h.norm)]
  change ((hatch d.port).pair w.z Motion.refl (w.post u).A.m release).get b x = _
  rw [view, ofRealMat_real]
  have eq : (hatch d.port).place Motion.refl release = d.port.cell := hatch_eq_cell _
  cases b
  · simp only [Pair.get, Screen.pair, Screen.D, w.pitch, eq]; rfl
  · simp only [Pair.get, Screen.pair, Screen.D, eq, h.clear.actEq.1.curl_eq _ h.time]; rfl

lemma total_dock {f : Pool} {u : ℝ} (hm : f.m u release = (w.post u).stack.m release)
    (hw : f.w u release = (w.post u).stack.w release) (b x) :
    (f.dock d u).get b x = w.scopeTotal b x u := by
  rw [scopeTotal, view, view, view, ofRealMat_real, ← map_add, ← map_add]
  cases b
  · simp only [Pair.get, Pool.dock, hm]; rfl
  · simp only [Pair.get, Pool.dock, hw]; rfl

lemma halo_spread {u : ℝ} (hu : |u| ≤ 0.87) :
    ball (u : ℂ) (d.p.D ^ (0.00001 : ℝ)) ⊆ halo d.p :=
  (ball_subset_ball (le_trans (by payfund []) (Taper.lower le_rfl))).trans
    (Taper.ball_subset (hu.trans (by norm_num)))

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]

/-- Supply leakage and analyticity bounds for the total readout, relative to
the active-field signal on which the executive's game was played. -/
lemma Released.ghost (h : w.Released) (f : Pool)
    (hm : ∀ u : ℝ, |u| ≤ 1 → f.m u release = (w.post u).stack.m release)
    (hw : ∀ u : ℝ, |u| ≤ 1 → f.w u release = (w.post u).stack.w release) :
    Ghost d.p d.port (f.dock d) (w.party.out w.z d.port ∘ param) where
  leak b x hx u hu := by
    have hv := hu.trans (by norm_num : (0.86 : ℝ) ≤ 1)
    have g := h.chord hv
    rw [total_dock (hm u hv) (hw u hv), Function.comp_apply, g.scope_party, scopeTotal,
      add_assoc, add_sub_cancel_left]
    payfund [g.scope b hx]
  holo b x hx u hu := by
    have sub : ball (u : ℂ) (d.p.D ^ (0.0001 : ℝ)) ⊆ halo d.p :=
      (ball_subset_ball (by payfund [])).trans (halo_spread (d := d) (hu.trans (by norm_num)))
    obtain ⟨a, s, p⟩ := h.holo
    have t := (h.chord (u := 0) (by norm_num)).time
    have t' := right_mem_Icc.mpr before
    refine ⟨w.scopeTotal b x, (((view_hol b a t).add (view_hol b s t')).add
      (view_hol b p t)).mono sub, fun z hz => ?_, fun v hv _ => ?_⟩
    · unfold scopeTotal
      payfund [(h.disk (sub hz)).scope b hx]
    · have hi := hv.trans (by norm_num : (0.86 : ℝ) ≤ 1)
      obtain ⟨a, s, p⟩ := (h.chord hi).trace
      rw [total_dock (hm v hi) (hw v hi), scopeTotal, scopeTotal, map_add, map_add,
        view_trace b a t, view_trace b s t', view_trace b p t]

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
