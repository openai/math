module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Rigging
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Model
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# Stories: variations through approximate solutions

Given incoming data as in the stage contract (`Edit`), we normalize
the representatives on the collar by absorbing any evaluation error
into their slow parts. We now have a ticket for the Picard iteration
through the layer. We get a representative for an approximate solution.
The same construction works for variations (using this as the starting
point for a new iteration).

* `Page`: representatives approximately solving WKB in two regions (active and
  collar); on the shared initial strip they agree exactly.
* `Story`: a variation, i.e. two pages with difference estimates
  to scale `δ`. The base solution too is handled as a variation
  (against rest). `Boarding.first` and `.second` apply the Picard
  theorem of `Cruise` to obtain stories.

This file considers stories just at the level of representatives.
We also prove rest properties and coherence at that level.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Knot Branching.Micro SmoothBranching.Micro

variable {ω : Scale} {d : Deck} {n b k j : ℕ} {δ : Hy ℝ}
variable {S : Hy Screen}

/-- An equipped deck with a screen. -/
def Stocked (d : Deck) (ω : Scale) (S : Hy Screen) (n b : ℕ) :=
  1000 * W ≤ n ∧ d.Crew ω S (2 * fuel n) b

/-! ## Normalization

On the collar the jet weights are bounded both ways. We can therefore
pass from the unweighted hypotheses of `Boarding` to a `Ticketed`
condition (see `Boarding.raw`). Then adjust the slow part, making
the representative evaluate exactly to the requested trace and
retaining the ticket (see `Boarding.ticket`). Also for a step of data
(see `Boarding.varied`).
-/

theorem toll_strict (ω : Scale) (hk : 1 ≤ k) : toll ω k ≺ ω.σ :=
  (Kpow_inv_le ω hk).trans_strict (by simpa using Kinv_σ ω)

namespace Ticketed

variable {x y : Hy Cargo} {A : Set Sp} {flag : Prop} {c : Hy Request}

theorem lower_accuracy (h : d.Ticketed ω S flag A j k δ c x y) (hn : n ≤ k) :
    d.Ticketed ω S flag A j n δ c x y :=
  { h with approx := h.approx.mono (.mul .rfl (Kpow_inv_le ω hn)) }

end Ticketed

namespace Passage

/-- Adjustment of the incoming representative (also evaluated outside
any region of estimates). -/
def tune (x : Cargo) (f : TenField) : Cargo :=
  (x.1, (x.2.g + f, x.2.amp, x.2.φ))

def slip (K : ℝ) (p : Request) (r : Rep) := p.2.uncurry - r.eval K

def jig (K : ℝ) (p : Request) (r : Rep) : Cargo :=
  tune (p.1, r) (slip K p r)

def seek (K : ℝ) (x : Cargo) : Request := (x.1, output K x)

theorem seek_jig (K : ℝ) (p : Request) (r : Rep) :
    seek K (jig K p r) = p := by
  refine Prod.ext rfl ?_
  change curry (r.g + (p.2.uncurry - (r.g + _)) + K⁻¹ • (r.amp ∘ angle r.φ K⁻¹)) = p.2
  rw [add_right_comm, add_sub_cancel, curry_uncurry]

theorem tune_zero (x : Cargo) : tune x 0 = x :=
  Prod.ext rfl (Prod.ext (add_zero _) rfl)

theorem tune_diff (x : Cargo) (f) : (tune x f).2 - x.2 = (f, 0) :=
  Prod.ext (add_sub_cancel_left ..) (sub_self _)

variable {x y : Hy Cargo} {A : Set Sp} {a : Hy ℝ} {f g : Hy TenField}
  {c : Hy Request} {flag : Prop}

theorem tune_cost (h : JB A j a f) :
    Weight S A j a ((tune x f).2 - x.2) := by
  simp only [tune_diff]
  exact ⟨h, .zero, .zero⟩

theorem tune_mixed (h : JB A j a (g-f)) :
    Weight S A j a ((tune y g).2 - (tune x f).2 - (y.2 - x.2)) := by
  have he (x y : Cargo) (f g) :
      (tune y g).2 - (tune x f).2 - (y.2-x.2) = (g-f,0) := by
    rw [sub_sub_sub_comm, tune_diff, tune_diff]
    exact Prod.ext rfl (sub_self _)
  simp only [he]
  exact ⟨h, .zero, .zero⟩

theorem tune_g (x y : Cargo) (f g) :
    ((tune y g).2 - (tune x f).2).g = (y.2-x.2).g + (g-f) :=
  add_sub_add_comm ..

theorem tune_periodic {x y : Cargo} {f g} (hp : Rep.Periodic A d.P (y.2-x.2))
    (he : Shifts A d.jump (g-f)) :
    Rep.Periodic A d.P ((tune y g).2 - (tune x f).2) :=
  ⟨by rw [tune_g]; exact hp.g.add he, hp.amp, hp.φ⟩

theorem tune_tip (hk : 0 < k) (ht : Tip ω S A j δ c.2.uncurry (y.2-x.2))
    (h : JB A j (δ * toll ω k) (g-f)) :
    Tip ω S A j δ c.2.uncurry ((tune y g).2 - (tune x f).2) := by
  obtain ⟨μ, floor, low, cost, slow⟩ := ht
  have fee : δ * toll ω k ≲ β ω * μ := by ugrow [floor, toll_short ω hk]
  refine ⟨μ, floor, low, Weight.of_diff (tune_mixed h) cost (by ugrow [fee, β_tiny ω]), ?_⟩
  simpa only [tune_g, add_sub_right_comm] using slow.add (h.mono fee)

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

/-- Tune a ticket at a small cost in differentiability. -/
theorem normalize {q} (hd : d.Crew ω S q b) (room : j+2 < q) (hk : 0 < k)
    (t : d.Ticketed ω S flag d.collar (j+2) k δ c x y)
    (hx : Weight S d.collar (j+2) (β ω) (x.2-(d.calm S).2))
    (hf : JB d.collar (j+2) (toll ω k) f)
    (h : JB d.collar (j+2) (δ * toll ω k) (g-f))
    (hp : flag → Ev (Shifts d.collar d.jump (g-f))) :
    d.Ticketed ω S flag d.collar j k δ c (tune x f) (tune y g) := by
  have le := Nat.le_add_right j 2
  refine ⟨t.small, t.column.lower le, t.dial, tune_tip hk (t.tip.lower le)
    (h.lower le), t.shape, t.periodic, fun p =>
      filter_all _i => tune_periodic ¡(t.echo p) ¡(hp p), t.echo_c, ?_⟩
  have hg : JB d.collar (j+2) (toll ω k) g := by
    simpa only [sub_add_cancel] using (h.mono (by ugrow [t.small])).add hf
  have cost := t.tip.cost
  have hy : Weight S d.collar (j+2) (β ω) (y.2-(d.calm S).2) := by
    simpa only [sub_add_sub_cancel] using (cost.mono (by ugrow [t.small])).add hx
  exact collar_change hd room ((toll_strict ω hk).bound.trans (σ_β ω).bound) hy hx
    (cost.mono (by ugrow [β_tiny ω])) (tune_cost hg) (tune_cost hf) (tune_mixed h)
    (t.approx.lower le)

end Passage

open Passage

abbrev unadjusted (e : Experiment) : Cargo := (e.dial, e.rep)

variable {e : Hy Experiment} {c s : Hy Request}

namespace Crew

variable {q} (hd : d.Crew ω S q b)
include hd

theorem shape {f : Hy Carrier} (h : Ev (Next.Shape d.beam d.collar f)) :
    Ev (Next.Shape S.toBeam d.collar f) :=
  filter_all _i => ((¡hd.same_collar).shape _).mpr ¡h

theorem through {s : Hy Defect} {a : Hy ℝ}
    (del : JB (padded d.collar) j a s.1) (eik : JB (d.beam.core d.collar) j a s.2) :
    Through S d.collar j a s := by
  refine ⟨del, fun _ hx => eik _ ?_⟩
  filter_upwards [hd.same_collar, hx] with _ he hx
  rwa [← he.core]

end Crew

namespace Boarding

variable (h : d.Boarding ω n b e)
include h

theorem slip_cost :
    JB d.collar (fuel n) (toll ω (fuel n)) (slip ω.K e.request e.rep) := by
  have a : JB d.collar (fuel n) (1 * toll ω (fuel n))
      (slip ω.K e.request e.rep - 0) := h.cert.eval
  simpa only [one_mul, sub_zero] using a

variable (ok : d.Stocked ω S n b)
include ok

theorem tip : Tip ω S d.collar (fuel n) 1 e.col.2.uncurry (e.rep - (d.calm S).2) := by
  have t : Tip ω S d.collar (fuel n) 1 e.col.2.uncurry (e.rep - Next.rest d.beam d.u.uncurry) :=
    .of_leads h.cert.leads ok.2.collar_easy (h.column.bound.restrict d.collar_active)
  exact t.change_rest ok.2.open_collar (ok.2.screen.matches'.mono fun m => m.collar.symm)

theorem cost :
    Weight S d.collar (fuel n) (β ω) (e.rep - (d.calm S).2) := by
  simpa only [one_mul] using (h.tip ok).cost

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

omit [CableAPI] in
theorem raw :
    d.Ticketed ω S True d.collar (fuel n) (fuel n) 1 e.col (d.calm S) (unadjusted e) := by
  have hd := ok.2
  refine ⟨.rfl, h.column, ?_, h.tip ok, hd.shape h.cert.shape, fun _ => ?_, fun _ => ?_,
    fun _ => h.echo.mono (·.2.2), ?_⟩
  · exact h.dial.mono fun he => by
      change e.dial-d.ξ = _
      rw [he, add_sub_cancel_left, one_mul]
  · exact h.valid.mono fun hv =>
      ⟨hv.1.sub hd.valid.1, fun n i hi =>
        show e.dial n i - d.ξ n i = 0 by rw [hv.2 n i hi, hd.valid.2 n i hi, sub_self]⟩
  · exact filter_all _i => (¡h.echo).2.1.sub ¡(hd.calm_echo d.collar)
  · have a : Through S d.collar (fuel n) (1 * toll ω (fuel n))
        (d.bill ω.K (unadjusted e) - 0) :=
      hd.through h.cert.del h.cert.eik
    simp only [sub_zero] at a
    exact a.sub (calm_through hd d.collar_active _)

theorem ticket (le : j+2 ≤ fuel n) :
    d.Ticketed ω S True d.collar j (fuel n) 1 e.col (d.calm S) (jig ω.K e.request e.rep) := by
  have he : Ev (Shifts d.collar d.jump (slip ω.K e.request e.rep)) :=
    h.echo.mono fun he =>
      Shifts.sub (fun _ _ => jump_periodic he.1 _) (he.2.1.eval _)
  have t := normalize ok.2 (f := 0) (g := slip ω.K e.request e.rep)
    (by omega) (by omega) ((h.raw ok).lower le)
    (by simpa only [sub_self] using Weight.zero)
    .zero (by simpa only [one_mul, sub_zero] using h.slip_cost.lower le)
    (fun _ => by simpa only [sub_zero] using he)
  simpa only [tune_zero] using! t

theorem varied (le : j+2 ≤ fuel n) (hc : d.Column (fuel n) c)
    (hs : Ev (s.1 = ω.σ • c.1)) (small : δ ≲ 1)
    {r : Hy Rep}
    (cert : Accurate ω d.beam d.collar (fuel n) δ c.2.uncurry
      (d.label ω.K (e.request + δ • s) r - d.label ω.K e.request e.rep)) :
    d.Ticketed ω S False d.collar j (fuel n) δ c
      (jig ω.K e.request e.rep) (jig ω.K (e.request + δ • s) r) := by
  have t : d.Ticketed ω S False d.collar (fuel n) (fuel n) δ c
      (unadjusted e) ((e.request + δ • s).1,r) :=
    ⟨small, hc, hs.mono fun he => by
        change e.request.1 + δ • s.1 - e.request.1 = _
        rw [he, smul_smul, add_sub_cancel_left],
      .of_leads cert.leads ok.2.collar_easy (hc.bound.restrict d.collar_active),
      ok.2.shape cert.shape, False.elim, False.elim, False.elim, ok.2.through cert.del cert.eik⟩
  exact normalize ok.2 (f := slip ω.K e.request e.rep)
    (g := slip ω.K (e.request + δ • s) r)
    (by omega) (by omega) (t.lower le) ((h.cost ok).lower le)
    (h.slip_cost.lower le) (cert.eval.lower le) False.elim

end Boarding

/-! ## Two passages -/

structure Page (d : Deck) (ω : Scale) (S : Hy Screen) (flag : Prop) (j k : ℕ)
    (x : Hy SpanPair) : Prop where
  anchor : d.Anchor ω S flag j x
  through : Through S d.active j (toll ω k) (d.bill ω.K (outside x))
  collar : Through S d.collar j (toll ω k) (d.bill ω.K x.1)

structure Story (d : Deck) (ω : Scale) (S : Hy Screen) (flag : Prop) (j k : ℕ) (δ : Hy ℝ)
    (c : Hy Request) (x y : Hy SpanPair) : Prop where
  left : d.Page ω S flag j k x
  right : d.Page ω S flag j k y
  collar : d.Ticketed ω S flag d.collar j k δ c x.1 y.1
  ticket : d.Ticketed ω S flag d.active j k δ c (outside x) (outside y)

section

variable {x y : Hy SpanPair} {m : ℕ} {flag : Prop}

theorem Page.lower (p : d.Page ω S flag m k x) (le : j ≤ m) : d.Page ω S flag j k x :=
  ⟨p.anchor.lower le, p.through.lower le, p.collar.lower le⟩

theorem Page.weaken (p : d.Page ω S flag j k x) : d.Page ω S False j k x :=
  ⟨p.anchor.weaken, p.through, p.collar⟩

theorem Story.lower (s : d.Story ω S flag m k δ c x y) (le : j ≤ m) :
    d.Story ω S flag j k δ c x y :=
  ⟨s.left.lower le, s.right.lower le, s.collar.lower le, s.ticket.lower le⟩

theorem Ticketed.extend {A} {v w : Hy Cargo} (t : d.Ticketed ω S flag A j k δ c v w)
    (h : Through S A j (toll ω k) (d.bill ω.K v)) :
    Through S A j (toll ω k) (d.bill ω.K w) := by
  simpa only [sub_add_cancel] using (t.approx.mono (by unfold toll; ugrow [t.small])).add h

theorem ReadyToSail.story {h : Hy Helm} (ok : d.ReadyToSail ω S h m j k)
    (p : d.Page ω S flag m k x)
    {v : Hy Cargo} (t : d.Ticketed ω S flag d.collar m k δ c x.1 v) :
    d.Story ω S flag j k δ c x (v, d.sail h ω.K ω.σ k x δ c v) := by
  obtain ⟨a, e⟩ := ok.sail_ok p.anchor t
  have q := p.lower ok.lower
  have tv := t.lower ok.lower
  exact ⟨q, ⟨a, e.extend q.through, tv.extend q.collar⟩, tv, e⟩

end

/-- Accuracy in both passages, final reserve for approximate data. -/
def depthGoal (n : ℕ) := 500 * n

/-- Reserve after one passage. -/
def mid (n : ℕ) := depthGoal n + miles (depthGoal n)

def high (n : ℕ) := mid n + miles (depthGoal n)

abbrev wheel (d : Deck) (S : Screen) := d.helm S (rig d)

def basePage (d : Deck) (S : Screen) (K σ : ℝ) (n : ℕ) (e : Experiment) : SpanPair :=
  let v := jig K e.request e.rep
  (v, d.sail (d.wheel S) K σ (depthGoal n) (d.quiet S) 1 e.col v)

def altPage (d : Deck) (S : Screen) (K σ : ℝ) (n : ℕ) (e : Experiment)
    (s c : Request) (δ : ℝ) (r : Rep) : SpanPair :=
  let v := jig K (e.request + δ • s) r
  (v, d.sail (d.wheel S) K σ (depthGoal n) (d.basePage S K σ n e) δ c v)

/-- The represented request of a page is found just from the collar. -/
abbrev sought (K : ℝ) (x : SpanPair) : Request := seek K x.1

theorem quiet_sought (S : Screen) (K) : sought K (d.quiet S) = (d.ξ,d.u) :=
  Prod.ext rfl (show curry ((d.calm S).2.eval K) = d.u by rw [calm_eval, curry_uncurry])

theorem base_sought (S : Screen) (K σ) (n) (e) : sought K (d.basePage S K σ n e) = e.request :=
  seek_jig ..

theorem alt_sought (S : Screen) (K σ) (n) (e s c δ r) :
    sought K (d.altPage S K σ n e s c δ r) = e.request + δ • s :=
  seek_jig ..

theorem goal_mid : depthGoal n ≤ mid n := Nat.le_add_right ..
theorem mid_high : mid n ≤ high n := Nat.le_add_right ..

namespace Stocked

variable (ok : d.Stocked ω S n b)
include ok

theorem room : high n + 2 ≤ fuel n := by
  have h := ok.1
  unfold high mid miles spend loss depthGoal fuel
  unfold W at *
  linarith only [h]

theorem goal_big : W ≤ depthGoal n := by
  have h := ok.1
  unfold depthGoal
  omega

theorem goal_le : depthGoal n ≤ fuel n :=
  goal_mid.trans (mid_high.trans ((Nat.le_add_right ..).trans ok.room))

theorem goal_room : depthGoal n + 2 < 2 * fuel n := by
  have h := ok.goal_le
  have w := ok.goal_big
  unfold W at *
  omega

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI] [PanelAPI] [RegAPI]
  [ParaPhysAPI] [BulwarkAPI]

theorem sail {m} (hm : m ≤ high n) (jm : j + miles (depthGoal n) ≤ m)
    (hj : depthGoal n ≤ j) :
    d.ReadyToSail ω S (d.wheel S) m j (depthGoal n) := by
  have h := rigged ok.2
  exact ⟨⟨_,_,ok.2⟩, (h.pilot (improves ok.2)).lower (by have := ok.room; omega),
    h.reads, ok.goal_big.trans (hj.trans (by omega)), jm⟩

theorem first : d.ReadyToSail ω S (d.wheel S) (high n) (mid n) (depthGoal n) :=
  ok.sail le_rfl le_rfl goal_mid

theorem second : d.ReadyToSail ω S (d.wheel S) (mid n) (depthGoal n) (depthGoal n) :=
  ok.sail mid_high le_rfl le_rfl

end Stocked

namespace Boarding

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
variable (h : d.Boarding ω n b e) (ok : d.Stocked ω S n b)
include h ok

theorem high_ticket :
    d.Ticketed ω S True d.collar (Deck.high n) (depthGoal n) 1 e.col (d.calm S)
      (jig ω.K e.request e.rep) :=
  (h.ticket ok ok.room).lower_accuracy ok.goal_le

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]

theorem first :
    d.Story ω S True (mid n) (depthGoal n) 1 e.col (d.quiet S) (d.basePage S ω.K ω.σ n e) :=
  ok.first.story ⟨.quiet, calm_through ok.2 subset_rfl _,
    calm_through ok.2 d.collar_active _⟩ (h.high_ticket ok)

theorem second (hc : d.Column (fuel n) c)
    (hs : Ev (s.1 = ω.σ • c.1)) (small : δ ≲ 1) {r : Hy Rep}
    (cert : Accurate ω d.beam d.collar (fuel n) δ c.2.uncurry
      (d.label ω.K (e.request + δ • s) r - d.label ω.K e.request e.rep)) :
    d.Story ω S False (depthGoal n) (depthGoal n) δ c (d.basePage S ω.K ω.σ n e)
      (d.altPage S ω.K ω.σ n e s c δ r) :=
  ok.second.story (h.first ok).right.weaken
    ((h.varied ok ((Nat.add_le_add_right mid_high _).trans ok.room)
      hc hs small cert).lower_accuracy ok.goal_le)

end Boarding

/-! ## Coherence and exact rest -/

variable {e' : Hy Experiment} {A : Set Sp}

theorem Paired.request (h : d.Paired ω n e e') (hj : j < fuel n) :
    Negl ω A j (e'.request.2.uncurry - e.request.2.uncurry) := by
  obtain ⟨a, ha, low⟩ := h.data
  have t : e'.request.2-e.request.2 ≲g[Iso (j+1) univ] a :=
    ⟨a, ha.mono fun h => Iso_of_le h.2 hj, .rfl⟩
  exact ((JB.of_iso t).restrict (subset_univ _)).negl (by ugrow [low])

theorem Paired.dial (h : d.Paired ω n e e') :
    e'.dial-e.dial ≺₀g[ω.poly, slotsGauge] 1 := by
  obtain ⟨a, ha, low⟩ := h.data
  exact ⟨a, ha.mono (·.1), low⟩

theorem Boarding.absolute (h : d.Boarding ω n b e) (ok : d.Stocked ω S n b) :
    Weight S d.collar (fuel n) 1 e.rep :=
  (h.cost ok).of_diff ((calm_cost ok.2 (by have := ok.room; omega)).restrict d.collar_active)
    (β_tiny ω).bound

theorem jig_g (K : ℝ) (e e' : Experiment) :
    ((jig K e'.request e'.rep).2 - (jig K e.request e.rep).2).g =
      (e'.request.2.uncurry - e.request.2.uncurry) -
      (e'.rep.eval K - e.rep.eval K - (e'.rep.g-e.rep.g)) := by
  change (e'.rep.g + (_ - _)) - (e.rep.g + (_ - _)) = _
  abel

theorem Paired.normalized (p : d.Paired ω n e e') (ok : d.Stocked ω S n b)
    (h : d.Boarding ω n b e) (h' : d.Boarding ω n b e') (hj : j < fuel n) :
    RepNegl ω d.collar j ((jig ω.K e'.request e'.rep).2 - (jig ω.K e.request e.rep).2) := by
  have hr := p.rep.lower hj.le
  have hf := (Light.of_negl hr ok.2.collar_easy).fast_negl
    (ok.2.bank.restrict d.collar_active) (by omega)
    ((h.absolute ok).lower hj) ((h'.absolute ok).lower hj.le)
  obtain ⟨_, ha, h₁, h₂⟩ := ((allowance_small _).and
    ((p.request (A := d.collar) hj).allow.and hf.allow)).exists
  exact ⟨by simp only [jig_g]; exact (h₁.sub h₂).negl ha, hr.amp, hr.φ⟩

theorem Grounded.jig_rest {e} (h : d.Grounded e) (K) :
    d.Rested d.collar (jig K e.request e.rep).2 :=
  ⟨fun z hz => by
    change e.rep.g z + (e.request.2.uncurry z - (e.rep.g z + K⁻¹ • e.rep.amp _)) = _
    rw [h.2.2.2 (.inr hz), h.2.2.1.2.1 hz, Pi.zero_apply, smul_zero, add_zero, add_sub_cancel],
    h.2.2.1.2⟩

theorem Boarding.dial_eq (h : d.Boarding ω n b e) (hg : Ev (d.Grounded e)) : Ev (e.dial = d.ξ) :=
  filter_all _i => by rw [¡h.dial, (¡hg).2.1, smul_zero, add_zero]

section
variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI] [PanelAPI] [RegAPI]
  [ParaPhysAPI] [BulwarkAPI]

theorem Paired.coherence (p : d.Paired ω n e e') (ok : d.Stocked ω S n b)
    (h : d.Boarding ω n b e) (h' : d.Boarding ω n b e') :
    Light ω S d.active (mid n) ((d.basePage S ω.K ω.σ n e').2 - (d.basePage S ω.K ω.σ n e).2) := by
  have le : high n < fuel n := by have := ok.room; omega
  exact ok.first.sail_lip Anchor.quiet (h.high_ticket ok) (h'.high_ticket ok)
    p.dial (p.normalized ok h h' le) (p.column.lower le.le)

theorem Boarding.rest (h : d.Boarding ω n b e) (ok : d.Stocked ω S n b) (hg : Ev (d.Grounded e)) :
    Ev (d.Lull S d.active (d.basePage S ω.K ω.σ n e).2) :=
  ok.first.sail_rest (h.high_ticket ok) (filter_all _i =>
    ⟨¡(h.dial_eq hg), (¡hg).jig_rest _, (¡hg).1⟩)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
