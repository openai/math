module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck.Rigging

/-!
# Passage through the layer, at WKB level

Given incoming data as in the stage contract (`Edit`), we normalize
the representatives on the collar by absorbing any evaluation error
into their slow parts. We now have a ticket for the Picard iteration
through the layer. We get a representative for an approximate solution.
The same construction works for variations (using this as the starting
point for a new iteration). We justify the claims of accuracy at the
level of representatives, and coherence estimates. Finally, we invoke correction (`EditAPI`) and finish
the single-stage theorem (`StageAPI`). This is in service of the
continuation steps of Hn and Xo.

Proof objects:
* `Page`: representatives solving WKB in two regions (active and
  collar); on the shared initial strip they agree exactly.
* `Story`: a variation, i.e. two pages with difference estimates
  to scale `δ`. The base solution too is handled as a variation
  (against rest). `Boarding.first` and `.second` apply the Picard
  theorem of `Cruise` to obtain stories.
* `Shows`: the actual field obtained by evaluation in the active
  region. Matching the page there suffices to estimate its equation
  error, even though the environment is nonlocal (`Story.error`).
* `develop`: the field coming from the page through the whole
  layer **and** preserving (in the shadow) the original trace.
  It is a *single* regular field, by agreement on that initial strip.
* `Boarding.negotiate`: recovering the WKB certificate of a
  variation of the corrected solution. The variation of the
  *developed approximate field* incurs equation error suppressed by
  both the variation scale and a high negative power of frequency
  (`Boarding.addendum`), so the linearization must track this
  variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ha WJ EAlg Ground Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Knot Ground Micro

variable {ω : Scale} {d : Deck} {n b k j : ℕ} {δ : Hy ℝ}

/-! ## Normalization -/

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

/-- Adding a term to the slow leading shift. -/
private theorem add_small (hf : Next.Little A j a f) (hg : Next.Little A j a g) :
    Next.Little A j a (f+g) := by
  obtain ⟨_, ha, hx, hy⟩ :=
    ((allowance_small_base).and (hf.allow.and hg.allow)).exists
  exact (hx.add hy).little (by ugrow [ha])

theorem tune_cost (h : JB A j a f) :
    RepCost A j a ((tune x f).2 - x.2) := by
  simp only [tune_diff]
  exact ⟨h, .zero, .zero⟩

theorem tune_mixed (h : JB A j a (g-f)) :
    RepCost A j a ((tune y g).2 - (tune x f).2 - (y.2 - x.2)) := by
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

theorem tune_leads (h : Leads ω A j δ c.2.uncurry (y.2-x.2))
    (hfg : Next.Little A j (δ * ω.σ) (g-f)) :
    Leads ω A j δ c.2.uncurry ((tune y g).2 - (tune x f).2) :=
  ⟨by simpa only [tune_g, add_sub_right_comm] using add_small h.slow hfg, h.amp, h.phase⟩

end Passage

abbrev toll (ω : Scale) (m : ℕ) : Hy ℝ := (ω.K ^ m)⁻¹

theorem toll_strict (ω : Scale) (hk : 1 ≤ k) : toll ω k ≺ ω.σ :=
  (Kpow_inv_le ω hk).trans_strict (by simpa using Kinv_σ ω)

namespace Ticketed
variable {x y : Hy Cargo} {A : Set Sp} {flag : Prop} {c : Hy Request}

theorem lower_accuracy (h : d.Ticketed ω flag A j k δ c x y) (hn : n ≤ k) :
    d.Ticketed ω flag A j n δ c x y :=
  { h with approx := h.approx.mono (by ugrow [Kpow_inv_le ω hn]) }

theorem cost (h : d.Ticketed ω flag A j k δ c x y) (ha : A ⊆ d.active) :
    RepCost A j (δ * β ω) (y.2 - x.2) :=
  h.leads.cost (h.column.bound.restrict ha)

end Ticketed

namespace Passage

section

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
variable {x y : Hy Cargo} {flag : Prop} {c : Hy Request}

/-- Tune a ticket at a small cost in differentiability. -/
theorem normalize {q} (hd : d.Firm q b) {f g : Hy TenField} (room : j+2 < q) (hk : 0 < k)
    (t : d.Ticketed ω flag d.collar (j+2) k δ c x y)
    (hx : RepCost d.collar (j+2) (β ω) (x.2-d.calm.2))
    (hf : JB d.collar (j+2) (toll ω k) f)
    (h : JB d.collar (j+2) (δ * toll ω k) (g-f))
    (hp : flag → Ev (Shifts d.collar d.jump (g-f))) :
    d.Ticketed ω flag d.collar j k δ c (tune x f) (tune y g) := by
  have le := Nat.le_add_right j 2
  refine ⟨t.small, t.column.lower le, t.dial, tune_leads (t.leads.lower le)
    ((h.lower le).little (by ugrow [toll_strict ω hk])), t.shape, t.periodic, fun p =>
      filter_all _i => tune_periodic ¡(t.echo p) ¡(hp p), t.echo_c, ?_⟩
  have hg : JB d.collar (j+2) (toll ω k) g := by
    simpa only [sub_add_cancel] using (h.mono (by ugrow [t.small])).add hf
  have cost := t.cost d.collar_active
  have hy : RepCost d.collar (j+2) (β ω) (y.2-d.calm.2) := by
    simpa only [sub_add_sub_cancel] using (cost.mono (by ugrow [t.small])).add hx
  exact collar_change hd room ((toll_strict ω hk).bound.trans (σ_β ω).bound) hy hx
    (cost.mono (by ugrow [β_tiny ω])) (tune_cost hg) (tune_cost hf) (tune_mixed h)
    (t.approx.lower le)

end

end Passage

open Passage

abbrev unadjusted (e : Experiment) : Cargo := (e.dial, e.rep)

variable {e : Hy Experiment} {c s : Hy Request}

namespace Boarding

variable (h : d.Boarding ω n b e)
include h

theorem cost :
    RepCost d.collar (fuel n) (β ω) (e.rep - d.calm.2) := by
  simpa only [one_mul] using! h.cert.leads.cost (h.column.bound.restrict d.collar_active)

theorem slip_cost :
    JB d.collar (fuel n) (toll ω (fuel n)) (slip ω.K e.request e.rep) := by
  have a : JB d.collar (fuel n) (1 * toll ω (fuel n))
      (slip ω.K e.request e.rep - 0) := h.cert.eval
  simpa only [one_mul, sub_zero] using a

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
variable (ok : d.Equipped n b)
include ok

omit [CableAPI] in
theorem raw :
    d.Ticketed ω True d.collar (fuel n) (fuel n) 1 e.col d.calm (unadjusted e) := by
  have hd := ok.2
  refine ⟨.rfl, h.column, ?_, h.cert.leads, h.cert.shape, fun _ => ?_, fun _ => ?_,
    fun _ => h.echo.mono (·.2.2), ?_⟩
  · exact h.dial.mono fun he => by
      change e.dial-d.ξ = _
      rw [he, add_sub_cancel_left, one_mul]
  · exact h.valid.mono fun hv =>
      ⟨hv.1.sub hd.valid.1, fun n i hi =>
        show e.dial n i - d.ξ n i = 0 by rw [hv.2 n i hi, hd.valid.2 n i hi, sub_self]⟩
  · exact h.echo.mono fun he => he.2.1.sub (hd.calm_echo _)
  · have a : d.Through d.collar (fuel n) (1 * toll ω (fuel n))
        (d.bill ω.K (unadjusted e) - 0) :=
      ⟨h.cert.del, h.cert.eik⟩
    simp only [sub_zero] at a
    exact a.sub (calm_through hd d.collar_active _)

theorem ticket (le : j+2 ≤ fuel n) :
    d.Ticketed ω True d.collar j (fuel n) 1 e.col d.calm (jig ω.K e.request e.rep) := by
  have he : Ev (Shifts d.collar d.jump (slip ω.K e.request e.rep)) :=
    h.echo.mono fun he =>
      Shifts.sub (fun _ _ => jump_periodic he.1 _) (he.2.1.eval _)
  have t := normalize ok.2 (f := 0) (g := slip ω.K e.request e.rep)
    (by omega) (by omega) ((h.raw ok).lower le)
    (by simpa only [sub_self] using RepCost.zero)
    .zero (by simpa only [one_mul, sub_zero] using h.slip_cost.lower le)
    (fun _ => by simpa only [sub_zero] using he)
  simpa only [tune_zero] using! t

theorem varied (le : j+2 ≤ fuel n) (hc : d.Column (fuel n) c)
    (hs : Ev (s.1 = ω.σ • c.1)) (small : δ ≲ 1)
    {r : Hy Rep}
    (cert : Accurate ω d.beam d.collar (fuel n) δ c.2.uncurry
      (d.label ω.K (e.request + δ • s) r - d.label ω.K e.request e.rep)) :
    d.Ticketed ω False d.collar j (fuel n) δ c
      (jig ω.K e.request e.rep) (jig ω.K (e.request + δ • s) r) := by
  have t : d.Ticketed ω False d.collar (fuel n) (fuel n) δ c
      (unadjusted e) ((e.request + δ • s).1,r) :=
    ⟨small, hc, hs.mono fun he => by
        change e.request.1 + δ • s.1 - e.request.1 = _
        rw [he, smul_smul, add_sub_cancel_left],
      cert.leads, cert.shape, False.elim, False.elim, False.elim, ⟨cert.del, cert.eik⟩⟩
  exact normalize ok.2 (f := slip ω.K e.request e.rep)
    (g := slip ω.K (e.request + δ • s) r)
    (by omega) (by omega) (t.lower le) (h.cost.lower le)
    (h.slip_cost.lower le) (cert.eval.lower le) False.elim

end Boarding

/-! ## Two passages -/

structure Page (d : Deck) (ω : Scale) (flag : Prop) (j k : ℕ) (x : Hy SpanPair) : Prop where
  anchor : d.Anchor ω flag j x
  through : d.Through d.active j (toll ω k) (d.bill ω.K (outside x))
  collar : d.Through d.collar j (toll ω k) (d.bill ω.K x.1)

structure Story (d : Deck) (ω : Scale) (flag : Prop) (j k : ℕ) (δ : Hy ℝ)
    (c : Hy Request) (x y : Hy SpanPair) : Prop where
  left : d.Page ω flag j k x
  right : d.Page ω flag j k y
  collar : d.Ticketed ω flag d.collar j k δ c x.1 y.1
  ticket : d.Ticketed ω flag d.active j k δ c (outside x) (outside y)

section

variable {x y : Hy SpanPair} {m : ℕ} {flag : Prop}

theorem Page.lower (p : d.Page ω flag m k x) (le : j ≤ m) : d.Page ω flag j k x :=
  ⟨p.anchor.lower le, p.through.lower le, p.collar.lower le⟩

theorem Page.weaken (p : d.Page ω flag j k x) : d.Page ω False j k x :=
  ⟨p.anchor.weaken, p.through, p.collar⟩

theorem Story.lower (s : d.Story ω flag m k δ c x y) (le : j ≤ m) :
    d.Story ω flag j k δ c x y :=
  ⟨s.left.lower le, s.right.lower le, s.collar.lower le, s.ticket.lower le⟩

theorem Ticketed.extend {A} {v w : Hy Cargo} (t : d.Ticketed ω flag A j k δ c v w)
    (h : d.Through A j (toll ω k) (d.bill ω.K v)) :
    d.Through A j (toll ω k) (d.bill ω.K w) := by
  simpa only [sub_add_cancel] using (t.approx.mono (by unfold toll; ugrow [t.small])).add h

theorem ReadyToSail.story {h : Helm} (ok : d.ReadyToSail ω h m j k)
    (p : d.Page ω flag m k x)
    {v : Hy Cargo} (t : d.Ticketed ω flag d.collar m k δ c x.1 v) :
    d.Story ω flag j k δ c x (v, d.sail h ω.K ω.σ k x δ c v) := by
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

abbrev wheel (d : Deck) := d.helm (rig d)

def basePage (d : Deck) (K σ : ℝ) (n : ℕ) (e : Experiment) : SpanPair :=
  let v := jig K e.request e.rep
  (v, d.sail d.wheel K σ (depthGoal n) d.quiet 1 e.col v)

def altPage (d : Deck) (K σ : ℝ) (n : ℕ) (e : Experiment)
    (s c : Request) (δ : ℝ) (r : Rep) : SpanPair :=
  let v := jig K (e.request + δ • s) r
  (v, d.sail d.wheel K σ (depthGoal n) (d.basePage K σ n e) δ c v)

/-- The represented request of a page is found just from the collar. -/
abbrev sought (K : ℝ) (x : SpanPair) : Request := seek K x.1

theorem quiet_sought (K) : sought K d.quiet = (d.ξ,d.u) :=
  Prod.ext rfl (show curry (d.calm.2.eval K) = d.u by rw [calm_eval, curry_uncurry])

theorem base_sought (K σ) (n) (e) : sought K (d.basePage K σ n e) = e.request :=
  seek_jig ..

theorem alt_sought (K σ) (n) (e s c δ r) :
    sought K (d.altPage K σ n e s c δ r) = e.request + δ • s :=
  seek_jig ..

theorem goal_mid : depthGoal n ≤ mid n := Nat.le_add_right ..
theorem mid_high : mid n ≤ high n := Nat.le_add_right ..

namespace Equipped

variable (ok : d.Equipped n b)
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
    d.ReadyToSail ω d.wheel m j (depthGoal n) := by
  have h := rigged ok.2
  exact ⟨⟨_,_,ok.2⟩, (h.pilot (improves ok.2)).lower (by have := ok.room; omega),
    h.reads, ok.goal_big.trans (hj.trans (by omega)), jm⟩

theorem first : d.ReadyToSail ω d.wheel (high n) (mid n) (depthGoal n) :=
  ok.sail le_rfl le_rfl goal_mid

theorem second : d.ReadyToSail ω d.wheel (mid n) (depthGoal n) (depthGoal n) :=
  ok.sail mid_high le_rfl le_rfl

end Equipped

namespace Boarding

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]
variable (h : d.Boarding ω n b e) (ok : d.Equipped n b)
include h ok

theorem high_ticket :
    d.Ticketed ω True d.collar (Deck.high n) (depthGoal n) 1 e.col d.calm
      (jig ω.K e.request e.rep) :=
  (h.ticket ok ok.room).lower_accuracy ok.goal_le

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]

theorem first :
    d.Story ω True (mid n) (depthGoal n) 1 e.col d.quiet (d.basePage ω.K ω.σ n e) :=
  ok.first.story ⟨.quiet, calm_through ok.2 subset_rfl _,
    calm_through ok.2 d.collar_active _⟩ (h.high_ticket ok)

theorem second (hc : d.Column (fuel n) c)
    (hs : Ev (s.1 = ω.σ • c.1)) (small : δ ≲ 1) {r : Hy Rep}
    (cert : Accurate ω d.beam d.collar (fuel n) δ c.2.uncurry
      (d.label ω.K (e.request + δ • s) r - d.label ω.K e.request e.rep)) :
    d.Story ω False (depthGoal n) (depthGoal n) δ c (d.basePage ω.K ω.σ n e)
      (d.altPage ω.K ω.σ n e s c δ r) :=
  ok.second.story (h.first ok).right.weaken
    ((h.varied ok ((Nat.add_le_add_right mid_high _).trans ok.room)
      hc hs small cert).lower_accuracy ok.goal_le)

end Boarding

/-! ## Coherence and exact rest -/

variable {e' : Hy Experiment} {A : Set Sp}

theorem K_poly (ω : Scale) (j : ℕ) : ω.K ^ j ≐[ω.poly] 1 := by
  constructor
  · simpa only [one_pow] using ω.K_poly.1.pow j
  · simpa only [one_pow] using ω.K_poly.2.pow j

theorem fast_negl {r s : Hy Rep}
    (hr : RepCost A (j+1) 1 r) (hs : RepCost A j 1 s)
    (h : RepNegl ω A j (s-r)) :
    Negl ω A j (s.eval ω.K - r.eval ω.K - (s.g - r.g)) := by
  obtain ⟨a, ha, hd⟩ := ((allowance_small _).and h.allow).exists
  have ht : JB A j (ω.K ^ j * a) (s.eval ω.K - r.eval ω.K - (s.g - r.g)) :=
    fun _ hz => (hs.diff_fast (one_le_K ω) (hr.lower j.le_succ) hr.amp hd
      (by ugrow [one_le_K ω]) (by ugrow []) hz).to_jet (one_le_K ω)
  exact ht.negl (by ugrow [ha, K_poly ω j])

theorem eval_negl {r s : Hy Rep}
    (hr : RepCost A (j+1) 1 r) (hs : RepCost A j 1 s) (h : RepNegl ω A j (s-r)) :
    Negl ω A j (s.eval ω.K - r.eval ω.K) := by
  have hd : Negl ω A j (s.g-r.g) := h.g
  obtain ⟨_, ha, h₁, h₂⟩ := ((allowance_small _).and
    ((fast_negl hr hs h).allow.and hd.allow)).exists
  simpa only [sub_add_cancel] using (h₁.add h₂).negl ha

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

theorem Boarding.absolute (h : d.Boarding ω n b e) (ok : d.Equipped n b) :
    RepCost d.collar (fuel n) 1 e.rep :=
  h.cost.of_diff ((calm_cost ok.2 (by have := ok.room; omega)).restrict d.collar_active)
    (β_tiny ω).bound

theorem jig_g (K : ℝ) (e e' : Experiment) :
    ((jig K e'.request e'.rep).2 - (jig K e.request e.rep).2).g =
      (e'.request.2.uncurry - e.request.2.uncurry) -
      (e'.rep.eval K - e.rep.eval K - (e'.rep.g-e.rep.g)) := by
  change (e'.rep.g + (_ - _)) - (e.rep.g + (_ - _)) = _
  abel

theorem Paired.normalized (p : d.Paired ω n e e') (ok : d.Equipped n b)
    (h : d.Boarding ω n b e) (h' : d.Boarding ω n b e') (hj : j < fuel n) :
    RepNegl ω d.collar j ((jig ω.K e'.request e'.rep).2 - (jig ω.K e.request e.rep).2) := by
  have hr := p.rep.lower hj.le
  have hf := fast_negl ((h.absolute ok).lower hj) ((h'.absolute ok).lower hj.le) hr
  obtain ⟨_, ha, h₁, h₂⟩ := ((allowance_small _).and
    ((p.request (A := d.collar) hj).allow.and hf.allow)).exists
  exact ⟨by simp only [jig_g]; exact (h₁.sub h₂).negl ha, hr.amp, hr.φ⟩

theorem Rested.eval {r} (h : d.Rested A r) (K) : EqOn (r.eval K) d.u.uncurry A := by
  intro z hz
  change r.g z + K⁻¹ • r.amp _ = _
  rw [h.1 hz, h.2.1 hz, Pi.zero_apply, smul_zero, add_zero]

theorem Grounded.jig_rest {e} (h : d.Grounded e) (K) :
    d.Rested d.collar (jig K e.request e.rep).2 :=
  ⟨fun z hz => by
    change e.rep.g z + (e.request.2.uncurry z - e.rep.eval K z) = _
    rw [h.2.2.1.1 hz, h.2.2.2 (.inr hz), h.2.2.1.eval K hz, sub_self, add_zero],
    h.2.2.1.2⟩

theorem Boarding.dial_eq (h : d.Boarding ω n b e) (hg : Ev (d.Grounded e)) : Ev (e.dial = d.ξ) :=
  filter_all _i => by rw [¡h.dial, (¡hg).2.1, smul_zero, add_zero]

section
variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI] [PanelAPI] [RegAPI]
  [ParaPhysAPI] [BulwarkAPI]

theorem Paired.coherence (p : d.Paired ω n e e') (ok : d.Equipped n b)
    (h : d.Boarding ω n b e) (h' : d.Boarding ω n b e') :
    RepNegl ω d.active (mid n) ((d.basePage ω.K ω.σ n e').2 - (d.basePage ω.K ω.σ n e).2) := by
  have le : high n < fuel n := by have := ok.room; omega
  exact ok.first.sail_lip Anchor.quiet (h.high_ticket ok) (h'.high_ticket ok)
    p.dial (p.normalized ok h h' le) (p.column.lower le.le)

theorem Boarding.rest (h : d.Boarding ω n b e) (ok : d.Equipped n b) (hg : Ev (d.Grounded e)) :
    Ev (d.Rested d.active (d.basePage ω.K ω.σ n e).2) :=
  ok.first.sail_rest (h.high_ticket ok) (filter_all _i =>
    ⟨¡(h.dial_eq hg), (¡hg).jig_rest _, (¡hg).1⟩)

end

/-! ## Restoring the deleted term -/

namespace Transit

open Filter

variable {a μ : Hy ℝ} {q : ℕ} {flag : Prop}

theorem twirl_real {f : Carrier} {z} (hf : DifferentiableAt ℝ f z) :
    twirl f z = dTheta f z :=
  congrArg (fun l : Pad →L[ℝ] Ten ℝ => l _) (Dlin_eq hf)

theorem twirl_twice {f : Carrier} {z} (hf : ContDiffAt ℝ 2 f z) :
    twirl (twirl f) z = dTheta (dTheta f) z := by
  have he : twirl f =ᶠ[𝓝 z] dTheta f :=
    (hf.eventually (by decide)).mono fun _ h => twirl_real (h.differentiableAt (by decide))
  rw [twirl_congr he]
  exact twirl_real ((cd_dTheta (m := 1) hf (by decide)).differentiableAt (by decide))

def charge (e : Scalar) (f : Carrier) : Carrier :=
  fun z => e z.1 • twirl (twirl f) z

theorem charge_diff (e g : Scalar) (f h : Carrier) :
    charge g h - charge e f = charge (g-e) h + charge e (h-f) := by
  funext z
  simp only [charge, Pi.add_apply, Pi.sub_apply, map_sub]
  rw [sub_smul, smul_sub, sub_add_sub_cancel]

def restore (d : Deck) (K : ℝ) (x : Cargo) :=
  (d.bill K x).1 - K • charge (d.bill K x).2 x.2.amp

variable (hd : d.Firm q b)
include hd

theorem charge_cost (ha : d.Boxed A) {f : Hy Carrier} {e : Hy Scalar}
    (he : JB (d.beam.core A) j a e) (hf : d.Song flag A (j+2) μ f) :
    JB (padded A) j (a*μ) (charge e f) := by
  have t := (hf.twist hd ha).twist hd ha
  intro z hz
  by_cases h : Ev (z.1 ∈ d.beam.core A)
  · exact (he.pad z h).smul (t.voice.jb z hz) (.const _)
  refine JetAt.zero.congr ?_
  filter_upwards [hz, ev_not.mpr h, t.shape] with _ hz hh hs
  have hl : 1 < d.beam.ρ z.1 :=
    lt_of_lt_of_le (by norm_num) (le_of_not_gt (fun h => hh ⟨hz, h⟩))
  filter_upwards [Shape.flat_near hd ha hs hz hl z.2] with y hy
  exact (congrArg (e y.1 • ·) hy).trans (smul_zero _)

/-- One side of one page: active or collar. -/
structure Line (d : Deck) (ω : Scale) (flag : Prop) (A : Set Sp) (j k : ℕ)
    (x : Hy Cargo) : Prop where
  box : d.Boxed A
  pack : d.Packed flag A j (β ω) (x - d.calm)
  through : d.Through A j (toll ω k) (d.bill ω.K x)

variable {x y : Hy Cargo}

namespace Line

omit hd in
theorem lower (h : Line d ω flag A n k x) (le : j ≤ n) :
    Line d ω flag A j k x :=
  ⟨h.box, h.pack.lower le, h.through.lower le⟩

theorem rep (h : Line d ω flag A j k x) (hj : j < q) : RepCost A j 1 x.2 :=
  RepCost.of_diff h.pack.rep ((calm_cost hd hj).restrict h.box.subset) (β_tiny _).bound

omit hd in
theorem song (h : Line d ω flag A j k x) :
    d.Song flag A j 1 x.2.amp := by
  have t : d.Song flag A j (β ω) (x.2.amp-0) := h.pack.amp_song
  simpa only [sub_zero] using t.mono (β_tiny _).bound

theorem cost (h : Line d ω flag A (j+2) k x) :
    JB (padded A) j (ω.K * toll ω k) (restore d ω.K x) :=
  let t := h.through.lower (Nat.le_add_right j 2)
  (t.del.mono (by ugrow [one_le_K ω])).sub
    (((charge_cost hd h.box t.eik h.song).const_smul .rfl).mono (by ugrow []))

omit hd in
theorem variation (hx : Line d ω flag A j k x) (t : d.Ticketed ω flag A j k δ c x y) :
    RepCost A j δ (y.2 - x.2) :=
  (t.cost hx.box.subset).mono (by ugrow [β_tiny ω])

theorem cost_diff (hx : Line d ω flag A (j+2) k x) (hy : Line d ω flag A (j+2) k y)
    (t : d.Ticketed ω flag A (j+2) k δ c x y) :
    JB (padded A) j (ω.K * (δ * toll ω k)) (restore d ω.K y - restore d ω.K x) := by
  have le := Nat.le_add_right j 2
  have hdif : d.Song flag A (j+2) δ (y.2.amp - x.2.amp) :=
    ⟨⟨(hx.variation t).amp, fun p => (t.echo p).mono (·.amp)⟩, t.shape⟩
  have e := t.approx.lower le
  have hch : JB (padded A) j (δ * toll ω k)
      (charge (d.bill ω.K y).2 y.2.amp - charge (d.bill ω.K x).2 x.2.amp) := by
    simp only [charge_diff]
    exact JB.add ((charge_cost hd hy.box e.eik hy.song).mono (by unfold toll; ugrow []))
      ((charge_cost hd hx.box (hx.through.lower le).eik hdif).mono (by ugrow []))
  refine ((e.del.mono ?_).sub (hch.const_smul .rfl)).congr (.of_forall ?_)
  · unfold toll; ugrow [one_le_K ω]
  · intro _
    rw [restore, restore, sub_sub_sub_comm (d.bill ω.K y).1 _ (d.bill ω.K x).1 _, ← smul_sub]
    rfl

theorem close (hx : Line d ω flag A 1 k x) :
    JB A 1 (β ω) (x.2.eval ω.K - d.u.uncurry) :=
  RepCost.diff_low (one_le_K _) hx.pack.rep
    (hx.rep hd (lt_of_lt_of_le (by decide) hd.large))

variable [ClipAPI] [Reduced.ReducedAPI]

omit [Reduced.ReducedAPI] in
theorem safe (hx : Line d ω flag A 1 k x) :
    Ev (∀ z ∈ A, Safe d.γ ((output ω.K x).uncurry z)) := by
  simp only [output, uncurry_curry]
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨w, hw, e⟩ := (fixed_base hd (show 0 < q from lt_of_lt_of_le (by decide) hd.large)).near
    hd (x := z) (hz.mono fun h => hx.box.subset h)
  have h : Near (𝓝 0) (x.2.eval ω.K z - d.u.uncurry z) := by
    rw [near_nhds_iff]
    simpa only [dist_zero_right, Pi.sub_apply] using ((hx.close hd).val hz).trans_strict (β_tiny _)
  have t : Near (𝓝 (d.u.uncurry w)) (x.2.eval ω.K z) := by
    simpa only [sub_add_cancel, zero_add] using h.add e
  exact t.ev ((ClipAPI.isOpen_safe _).eventually_mem (hd.safe w hw))

end Line

abbrev Fout (d : Deck) (K : ℝ) (x : Cargo) := (d.F x.1 (output K x)).uncurry

variable [ClipAPI] [Reduced.ReducedAPI]

theorem Line.restore_eq (hx : Line d ω flag A 2 k x) :
    Ev (EqOn (restore d ω.K x ∘ angle x.2.φ ω.K⁻¹) (Fout d ω.K x) A) := by
  have t := twice_of_cost (j := 0) (hx.rep hd (lt_of_lt_of_le (by decide) hd.large))
  filter_upwards [(hx.lower (by decide : 1 ≤ 2)).safe hd, t, one_le_K ω] with _ hs ht hk z hz
  have h := ht (angle x.2.φ ω.K⁻¹ z) hz
  rw [Fout, F_restore _ _ (hs z hz)]
  have e : WJ.j2 (output ω.K x).uncurry z = WJ.j2 (x.2.eval ω.K) z := by
    rw [output, uncurry_curry]
  rw [e, Function.comp_apply, restore, Pi.sub_apply, bill_del, sub_eq_iff_eq_add]
  simp only [Pi.smul_apply, charge, bill_eik, twirl_twice h.2.1, smul_smul]
  have r := Reduced.qform.del_eval 1
    (show ω.K⁻¹ ≠ 0 by positivity)
    (d.air ω.K x z) h.1 h.2.2 h.2.1
  rw [inv_inv] at r
  exact r

/-- On reinstating the eikonal term and evaluating, a difference
estimate costs us two frequency powers. -/
theorem Line.restore_cost (hj : j+3 < q) (hx : Line d ω flag A (j+3) k x)
    (hy : Line d ω flag A (j+3) k y)
    (t : d.Ticketed ω flag A (j+3) k δ c x y)
    (rate : δ * (ω.K ^ 2 * toll ω k) ≲ a)
    {z : Hy Sp} (hz : Ev (z ∈ A)) :
    SharpAt ω.K j a (Fout d ω.K y - Fout d ω.K x) z := by
  have le : j ≤ j+3 := by omega
  have lo : 2 ≤ j+3 := by omega
  have f := SharpAt.diff_angle (one_le_K ω) (c := a)
    (((hy.rep hd hj).lower le).φ z hz) (((hx.rep hd hj).lower le).φ z hz)
    (((hx.variation t).lower le).φ z hz) (fun _ =>
      (((hx.lower (show j+2 ≤ j+3 by omega)).cost_diff hd (hy.lower (by omega))
        (t.lower (by omega))).mono (by ugrow [rate, one_le_K ω])) _ hz)
    (fun _ => hx.cost hd _ hz) (by ugrow [rate])
  refine f.germ ?_
  filter_upwards [(hx.lower lo).restore_eq hd, (hy.lower lo).restore_eq hd, hz] with _ ex ey hz
  have h := (hd.open_box hx.box).mem_nhds hz
  exact (ey.eventuallyEq_of_mem h).sub (ex.eventuallyEq_of_mem h)

end Transit

/-! ## Acceptance by the physical operator

Take an actual state matching the page representative on the active
region. The residual considers the physical equation for this state,
and the state in the represented request is only involved on the
collar. No residual estimates are needed for its extension out of
this collar into the rest of the active region.
-/

open Transit Filter

variable {x y : Hy SpanPair} {q : ℕ} {flag : Prop}

theorem Page.outside (p : d.Page ω flag j k x) : Line d ω flag d.active j k (outside x) :=
  ⟨.inl rfl, p.anchor.out, p.through⟩

theorem Page.inside (p : d.Page ω flag j k x) : Line d ω flag d.collar j k x.1 :=
  ⟨.inr rfl, p.anchor.first, p.collar⟩

def Shows (d : Deck) (ω : Scale) (x : Hy SpanPair) (u : Hy State) :=
  Ev (EqOn u.uncurry (x.2.eval ω.K) d.active)

variable {u v : Hy State}

theorem Shows.quiet : d.Shows ω d.quiet d.u :=
  .of_forall fun _ => congrFun (calm_eval d _).symm _

def spray (d : Deck) (K : ℝ) (x : SpanPair) :=
  Fout d K (outside x) - d.veil • Fout d K x.1

namespace Shows

attribute [local irreducible] Doctrine.env

theorem agree [CableAPI] (hd : d.Firm q b) (h : d.Shows ω x u) :
    Ev (EqOn (d.error (sought ω.K x) u).uncurry (d.spray ω.K x) d.active) := by
  filter_upwards [h] with _ he z hz
  have hu : EqOn u.uncurry (output ω.K (outside x)).uncurry d.active := by
    rw [output, uncurry_curry]
    exact he
  have hj := j2_congr (hu.eventuallyEq_of_mem (hd.open_active.mem_nhds hz))
  rw [← uncurry_j2, ← uncurry_j2] at hj

  have hair := congrArg (·.uncurry z) (hd.cable.env_congr (outside x).1 hu)
  have heel := congrArg (clip d.γ).form.resid (congrArg₂ Prod.mk hair hj)
  exact congrArg₂ (· - ·) heel rfl

theorem germ (hd : d.Firm q b) (h : d.Shows ω x u)
    {z : Hy Sp} (hz : Ev (z ∈ d.active)) :
    Ev (u.uncurry =ᶠ[𝓝 z] x.2.eval ω.K) :=
  filter_all _i => (¡h).eventuallyEq_of_mem (hd.open_active.mem_nhds ¡hz)

end Shows

theorem Page.sharp (hd : d.Firm q b) (hj : j+1 < q) (p : d.Page ω flag (j+1) k x)
    (hu : d.Shows ω x u) :
    Sharp ω.K d.active j 1 u.j1 := by
  intro z hz
  refine ((p.outside.rep hd hj).wave (one_le_K ω) hz).germ ?_
  filter_upwards [Shows.germ hd hu hz] with _ h
  rw [uncurry_j1]
  exact (eventually_eventually_nhds.mpr h.symm).mono fun _ => j1_congr

namespace Story

theorem sharp (hd : d.Firm q b) (hj : j+2 < q) (h : d.Story ω flag (j+2) k δ c x y)
    (hu : d.Shows ω x u) (hv : d.Shows ω y v) :
    Sharp ω.K d.active j (δ * ω.K) (v-u).j1 := by
  intro z hz
  have le : j+1 ≤ j+2 := by omega
  have f := RepCost.diff_wave (one_le_K ω) ((h.right.outside.rep hd hj).lower le)
    (h.left.outside.rep hd hj) ((h.left.outside.variation h.ticket).lower le) hz
  refine (f.enlarge (by ugrow [])).germ ?_
  filter_upwards [Shows.germ hd hu hz, Shows.germ hd hv hz] with _ hx hy
  rw [uncurry_j1]
  exact (eventually_eventually_nhds.mpr (hy.sub hx).symm).mono fun _ => j1_congr

private theorem taper (hd : d.Firm q b) {z : Hy Sp} (hz : Ev (z ∈ d.active))
    {f : Hy TenField} {a : Hy ℝ}
    (hf : Ev (z ∈ d.collar) → SharpAt ω.K j a f z) :
    SharpAt ω.K j a (d.veil • f) z := by
  by_cases hc : Ev (z ∈ d.collar)
  · exact ((SharpAt.of_jet (hd.cut.smooth j z hz) (one_le_K ω)).smul (hf hc)
      (.const _)).relax (by ugrow [])
  have he : Ev (d.veil • f =ᶠ[𝓝 z] 0) :=
    filter_all _i => (hd.cut.off z ¡hz ¡(ev_not.mpr hc)).mono fun _ h =>
      (congrArg₂ (fun (a : ℝ) v => a • v) h rfl).trans (zero_smul ..)
  exact SharpAt.of_jet (JetAt.zero.congr he) (one_le_K ω)

variable [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

theorem error (hd : d.Firm q b) (hj : j+3 < q) (h : d.Story ω flag (j+3) k δ c x y)
    (hu : d.Shows ω x u) (hv : d.Shows ω y v)
    {a : Hy ℝ} (rate : δ * (ω.K ^ 2 * toll ω k) ≲ a) :
    Sharp ω.K d.active j a (d.error (sought ω.K y) v - d.error (sought ω.K x) u) := by
  intro z hz
  have ht := taper hd hz (h.left.inside.restore_cost hd hj h.right.inside h.collar rate)
  have ho := h.left.outside.restore_cost hd hj h.right.outside h.ticket rate hz
  refine SharpAt.germ (f := (Fout d ω.K (outside y) - Fout d ω.K (outside x)) -
    d.veil • (Fout d ω.K y.1 - Fout d ω.K x.1)) (ho.sub ht) ?_
  filter_upwards [Shows.agree hd hu, Shows.agree hd hv, hz] with _ hx hy hz
  have e := hd.open_active.mem_nhds hz
  rw [smul_sub, sub_sub_sub_comm]
  exact ((hy.eventuallyEq_of_mem e).sub (hx.eventuallyEq_of_mem e)).symm

end Story

/-! ## Reading accuracy from stories

The label uses the fee from evaluation, irrespective of errors
of representation of a state. Thus label accuracy after correction
amounts only to keeping the evaluation error small.
-/

abbrev labelOf (d : Deck) (K : ℝ) (x : SpanPair) (u : State) :=
  d.label K (x.1.1, u) x.2

/-- Estimate a difference of labels for a movement away from a showing
state towards the target. Only the error in movement, not the full
state error, needs to be small for this conclusion. -/
theorem Story.change (hd : d.Firm q b)
    (h : d.Story ω flag j k δ c x y)
    (hu : d.Shows ω x u) (hv : d.Shows ω y v)
    (hj : n ≤ j) (hk : n ≤ k) {u' v' : Hy State}
    (he : JB d.active n (δ * toll ω n) ((v'-u') - (v-u)).uncurry) :
    Accurate ω d.beam d.active n δ c.2.uncurry
      (d.labelOf ω.K y v' - d.labelOf ω.K x u') := by
  have t := (h.ticket.lower hj).lower_accuracy hk
  refine ⟨t.leads, t.shape, t.approx.del, t.approx.eik, he.eqOn hd.open_active ?_⟩
  filter_upwards [hu, hv] with _ hu hv z hz
  change v'.uncurry z - u'.uncurry z - (v.uncurry z - u.uncurry z) = _
  rw [hu hz, hv hz, sub_sub_sub_comm]
  rfl

theorem Story.label (hd : d.Firm q b)
    (h : d.Story ω flag j k 1 c d.quiet y)
    (hv : d.Shows ω y v) (hj : n ≤ j) (hk : n ≤ k)
    (he : JB d.active n (toll ω n) (u-v).uncurry) :
    Accurate ω d.beam d.active n 1 c.2.uncurry (d.labelOf ω.K y u - d.blank) := by
  have t := h.ticket.lower hj
  have hc := (h.right.through.lower hj).mono (Kpow_inv_le ω hk)
  have hd' : d.Through d.active n (1 * toll ω n) (d.bill ω.K (outside y) - 0) := by
    simpa only [one_mul, sub_zero] using! hc
  refine ⟨t.leads, t.shape, hd'.del, hd'.eik, ?_⟩
  simp only [one_mul]
  refine he.eqOn hd.open_active ?_
  filter_upwards [hv] with _ hv z hz
  change u.uncurry z - v.uncurry z = u.uncurry z - y.2.eval ω.K z - 0
  rw [hv hz, sub_zero]

/-- The mark goes further by using environment from the actual
state; we have it at the low order used for correction. -/
theorem Story.portal [CableAPI] [ClipAPI] [Reduced.ReducedAPI] (hd : d.Firm q b)
    (h : d.Story ω flag j k 1 c d.quiet y)
    (hv : d.Shows ω y v) (hj : 102 ≤ j) (hk : 100 ≤ k)
    (he : JB d.active 100 (toll ω 100) (u-v).uncurry) :
    d.Portal ω y.1.1 u := by
  have ev : JB d.active 100 (toll ω 100) (u.uncurry - (outside y).2.eval ω.K) :=
    he.eqOn hd.open_active (hv.mono fun he _ hz => congrArg₂ (· - ·) rfl (he hz))
  have e' : JB d.active 100 (1 * toll ω 100) (u.uncurry - (outside y).2.eval ω.K - 0) := by
    simpa only [one_mul, sub_zero] using ev
  have hu := ev.lower (by decide : 1 ≤ 100)
  have hc := (h.right.through.lower (show 100 ≤ j by omega)).mono (Kpow_inv_le ω hk)
  have le : 102 < q := lt_of_lt_of_le (by decide) hd.large
  have through := transfer_fee hd le
    ((toll_strict ω (by decide)).bound.trans (σ_β ω).bound)
    (anchored hd le (h.right.outside.pack.lower hj)) hc hu
  have through' : d.Through d.active 100 (1 * toll ω 100)
      ((d.mark ω.K y.1.1 u y.2).2.1 - 0) := by simpa only [one_mul, sub_zero] using! through
  exact ⟨y.2, c.2.uncurry, h.ticket.column.bound.lower (by omega),
    h.ticket.leads.lower (by omega), h.ticket.shape, through'.del, through'.eik, e'⟩

/-! ## Developing pages to canonical fields -/

namespace Crossing

variable {u₀ v₀ : State}

theorem lower (h : d.Ext j u₀) (le : n ≤ j) : d.Ext n u₀ :=
  ⟨h.iso.imp (fun _ ha => Iso_of_le ha le), h.per, h.canon⟩

theorem sub_ext (hu : d.Ext j u₀) (hv : d.Ext j v₀) : d.Ext j (u₀ - v₀) :=
  ⟨Iso_valid.sub_mem hu.iso hv.iso, fun t ht => (hu.per t ht).sub (hv.per t ht),
    fun t => (hu.canon t).sub (hv.canon t)⟩

theorem add_ext (hu : d.Ext j u₀) (hv : d.Ext j v₀) : d.Ext j (u₀ + v₀) :=
  ⟨Iso_valid.add_mem hu.iso hv.iso, fun t ht => (hu.per t ht).add (hv.per t ht),
    fun t => (hu.canon t).add (hv.canon t)⟩

theorem smul_ext (hu : d.Ext j u₀) (r : ℝ) : d.Ext j (r • u₀) :=
  ⟨Iso_valid.smul_mem _ hu.iso,
    fun t ht x k => congrArg (r • ·) (hu.per t ht x k),
    fun t => (hu.canon t).smul _⟩

theorem patch_move {f g : State} (hu : d.Patch j f u₀) (hv : d.Patch j (f+g) v₀) :
    d.Patch j g (v₀-u₀) := by
  refine ⟨sub_ext hv.ext hu.ext, ?_⟩
  rw [show v₀-u₀-g = (v₀-(f+g))-(u₀-f) by abel]
  exact fun t x hx => sub_eq_zero.mpr ((hv.vanishes t x hx).trans (hu.vanishes t x hx).symm)

end Crossing

open Crossing

abbrev view (K : ℝ) (x : SpanPair) := x.2.eval K
abbrev inner (K : ℝ) (x : SpanPair) := (sought K x).2.uncurry

def sceneField (d : Deck) (K : ℝ) (x : SpanPair) :=
  d.stack (view K x, inner K x)

/-- Canonical extension of the field determined by a page. -/
def develop (d : Deck) (K : ℝ) (x : SpanPair) : State := d.walk (d.sceneField K x)

structure Presented (d : Deck) (ω : Scale) (n : ℕ) (x : Hy SpanPair)
    (u : Hy State) : Prop where
  shows : d.Shows ω x u
  patch : Ev (d.Patch n (sought ω.K x).2 u)

namespace Page

theorem joins (p : d.Page ω flag j k x) : Ev (EqOn (view ω.K x) (inner ω.K x) d.row) := by
  filter_upwards [p.anchor.joins] with _ h z hz
  change _ = (curry (x.1.2.eval _)).uncurry _
  rw [uncurry_curry]
  change x.2.g z + ω.K⁻¹ • x.2.amp (z, _ * x.2.φ z) = _
  rw [h.g hz, h.amp hz, h.φ hz]
  rfl

theorem view_cost (hd : d.Firm q b) (hj : j < q) (p : d.Page ω flag j k x) :
    JB d.active j (ω.K ^ j) (view ω.K x) := by
  have r : RepCost d.active j 1 x.2 := p.outside.rep hd hj
  have f : JB d.active j (ω.K ^ j * _) (view ω.K x - x.2.g) :=
    fun _ hz => (r.fast (one_le_K ω) r.amp hz).to_jet (one_le_K ω)
  have hz : 1 ≲ ω.K ^ j := by simpa only [one_pow] using (show 1 ≲ ω.K by ugrow [one_le_K ω]).pow j
  have ht : ω.K ^ j * (ω.K⁻¹ * 1) ≲ ω.K ^ j := by ugrow [one_le_K ω]
  simpa only [sub_add_cancel] using (f.mono ht).add (r.g.mono hz)

theorem scene (hd : d.Firm q b) (hj : j < q) (p : d.Page ω flag j k x)
    {r : Hy ℝ} (hb : Ev (Iso b univ (sought ω.K x).2 r)) :
    JB d.field j (|ω.K ^ j| + |r|) (d.sceneField ω.K x) := by
  refine hd.stack_jb ((p.view_cost hd hj).mono (by ugrow []))
    (JB.mono (a := r) ((JB.of_iso ?_).restrict (subset_univ _)) ?_) p.joins
  · exact ⟨r, hb.mono fun h => Iso_of_le h (hj.trans_le hd.levels), .rfl⟩
  · ugrow []

theorem echo (hd : d.Firm q b) (p : d.Page ω True j k x) :
    Ev (Rep.Periodic d.active d.P x.2) :=
  (p.outside.pack.echo trivial).mono fun
    (h : Rep.Periodic _ _ (x.2-d.calm.2)) => by
      simpa only [sub_add_cancel] using h.add (hd.calm_echo _)

theorem periodic (hd : d.Firm q b) (p : d.Page ω True j k x)
    (hper : Ev (Function.Periodic (sought ω.K x).2 d.P)) :
    Ev (Function.Periodic (d.develop ω.K x) d.P) :=
  filter_all _i => walk_periodic (hd.stack_shifts ((¡(p.echo hd)).eval _) (fun _ _ => jump_periodic ¡hper _))

variable [PanelAPI] [RegAPI] [ParaPhysAPI]

theorem present (hd : d.Firm q b) (hj : j+10 < q) (p : d.Page ω flag (j+10) k x)
    (hb : Ev (d.Ext b (sought ω.K x).2)) :
    d.Presented ω j x (d.develop ω.K x) := by
  obtain ⟨_, hr⟩ := ev_exists.mp (hb.mono (·.iso))
  obtain ⟨_, hv, e⟩ := (p.scene hd hj hr).walk hd.radius
  refine ⟨e.mono (fun e _ hz => (e hz.1).trans (stack_active hz)), ?_⟩
  filter_upwards [hv, hb, e, p.joins] with _ hv hb e h
  refine ⟨hv, hd.of_shadow (fun t ht => (hv.per t ht).sub (hb.per t ht)) ?_⟩
  exact fun _ hz => sub_eq_zero.mpr ((e hz.1).trans (stack_shadow h hz))

theorem poly (hd : d.Firm q b) (hj : j+10 < q) (p : d.Page ω flag (j+10) k x)
    (hb : (sought ω.K x).2 ≲g[ω.poly, Iso b univ] 1) :
    d.develop ω.K x ≲g[ω.poly, Iso j univ] 1 := by
  obtain ⟨_, hr, ht⟩ := hb
  exact (((p.scene hd hj hr).walk hd.radius).1.mono ω.poly.base_le).trans
    (by ugrow [ht, K_poly ω (j+10)])

theorem coherent (hd : d.Firm q b) (hj : j+10+1 < q)
    (px : d.Page ω flag (j+10+1) k x) (py : d.Page ω flag (j+10+1) k y)
    (h : RepNegl ω d.active (j+10) (y.2-x.2))
    (hg : Negl ω d.shadow (j+10) (inner ω.K y-inner ω.K x)) :
    d.develop ω.K y - d.develop ω.K x ≺₀g[ω.poly, Iso j univ] 1 := by
  have f : Negl ω d.active (j+10) (view ω.K y-view ω.K x) :=
    eval_negl (px.outside.rep hd hj) ((py.outside.rep hd hj).lower (by omega)) h
  obtain ⟨_, ha, hf, ht⟩ := ((allowance_small _).and (f.allow.and hg.allow)).exists
  have t := (hd.stack_jb hf ht (filter_all _i => fun _ hz =>
    congrArg₂ (· - ·) ((¡py.joins) hz) ((¡px.joins) hz))).walk hd.radius
  refine ((t.1.mono ω.poly.base_le).trans_rel (R := ω.poly.Little) (.inr ha)).congr (.of_forall ?_)
  intro _
  rw [develop, develop, ← map_sub, sceneField, sceneField, ← map_sub]
  rfl

end Page

theorem Presented.close [PanelAPI] [RegAPI] [CanonLogAPI]
    (hd : d.Firm q b) (p : d.Page ω flag 1 k x) (hp : d.Presented ω j x u)
    (poly : u ≲g[ω.poly, Iso 7 univ] 1)
    (dim : ∀ z : Hy Sp, Ev (z ∈ d.shadow) →
      jnorm 1 ((sought ω.K x).2-d.u).uncurry z ≺[ω.sub] 1) :
    d.Close (sought ω.K x).1 u := by
  have ext : Ev (d.Ext 0 (u-d.u)) := hp.patch.mono fun h =>
    sub_ext (lower h.ext (Nat.zero_le _)) (lower hd.ext (Nat.zero_le _))
  have high : 7 ≤ q := le_trans (by decide) hd.large
  refine ⟨p.outside.pack.dial.trans_rel (.inr (by ugrow [β_tiny ω])),
    (low_canon hd.radius ext (Iso_valid.evValid.sub poly
      ((Iso_valid.bound_const (lower hd.ext high).iso).mono ω.poly.base_le)) ?_).little_mono ω.sub.base_le⟩
  intro z hz
  rcases ev_or.mp (hz.mono fun hx => hd.cover hx) with ha|hs
  · have h : JB d.active 1 (β ω) (u-d.u).uncurry :=
      (p.outside.close hd).eqOn hd.open_active (hp.shows.mono fun h _ hz =>
        congrArg₂ (· - ·) (h hz).symm rfl)
    ugrow [(h z ha).bound, β_sub ω]
  have he : Ev (jnorm 1 (u-d.u).uncurry z = jnorm 1 ((sought ω.K x).2-d.u).uncurry z) :=
    filter_all _i => jnorm_congr ((hd.open_shadow.eventually_mem ¡hs).mono fun _ h =>
      congrArg₂ (· - ·) (sub_eq_zero.mp ((¡hp.patch).vanishes.shadow h)) rfl)
  ugrow [he, dim z hs]

namespace Crossing

variable (hd : d.Firm q b)
include hd

theorem base_zero [CableAPI] {p : Request} (e : p.1 = d.ξ)
    (hh : EqOn p.2.uncurry d.u.uncurry (d.shadow ∪ d.collar)) :
    EqOn (d.error p d.u).uncurry 0 d.field := by
  intro z hz
  refine sub_eq_zero.mpr ?_
  change (d.F p.1 d.u).uncurry z =
    Real.smoothTransition (1-d.h (tx (z 0) (sp z))) • (d.F p.1 p.2).uncurry z
  rw [e, tx_sp]
  by_cases hh' : d.h z < 2
  · have hz' := hd.cover hz
    have hz'' : z ∈ d.shadow ∪ d.collar :=
      hz'.symm.imp_right (fun ha => ⟨ha, hh'⟩)
    have hj := j2_congr (hh.eventuallyEq_of_mem
      ((hd.open_shadow.union hd.open_collar).mem_nhds hz''))
    rw [← uncurry_j2, ← uncurry_j2] at hj
    have hm := mem_cube.mpr (Walk.narrow hd.radius hz).le
    have he := (hd.cable.env_collar d.ξ p.2 hm (.inr hh')).trans
      (hd.cable.env_collar d.ξ d.u hm (.inr hh')).symm
    have hf : (d.F d.ξ p.2).uncurry z = (d.F d.ξ d.u).uncurry z :=
      congrArg (clip d.γ).form.resid (congrArg₂ Prod.mk he hj)
    rw [hf]
    rcases hz' with ha | hs
    · rw [hd.equation ha, Pi.zero_apply, smul_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_smul]
  have ha : z ∈ d.active := ⟨hz, by linarith [hd.deep]⟩
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  exact hd.equation ha

theorem base_exact [CableAPI] {e : Experiment} (hg : d.Grounded e)
    (he : e.dial = d.ξ) (hp : d.Patch j e.request.2 d.u) :
    d.Exact j e.request d.u :=
  ⟨hp, hd.base_per, base_zero hd he hg.2.2.2⟩

theorem develop_rest [PanelAPI] [ParaPhysAPI] {K} {x : SpanPair}
    (h : d.Rested d.active x.2) (e : EqOn (inner K x) d.u.uncurry d.shadow) :
    d.develop K x = d.u := by
  refine (walk_congr ?_).trans (walk_ext hd.radius hd.ext (le_trans (by decide) hd.large))
  intro z hz
  by_cases ha : z ∈ d.active
  · exact (stack_active ha).trans (h.eval _ ha)
  · exact (ite_eq_right ha).trans (e ((hd.cover hz).resolve_left ha))

theorem sharp_abs [CableAPI] (p : Hy Request) (u : Hy State) {a : Hy ℝ}
    (h : Sharp ω.K d.active j a (d.error p u - d.error (sought ω.K d.quiet) d.u)) :
    Sharp ω.K d.active j a (d.error p u) := by
  simp only [quiet_sought] at h
  intro z hz
  refine SharpAt.germ (h z hz) ?_
  have he : EqOn (d.error (d.ξ,d.u) d.u).uncurry 0 d.field := base_zero hd rfl (fun _ _ => rfl)
  filter_upwards [hz] with _ hz
  exact (d.open_field.eventually_mem hz.1).mono fun x hx =>
    show (d.error p u).uncurry x - (d.error (d.ξ,d.u) d.u).uncurry x = _ by
      rw [he hx, Pi.zero_apply, sub_zero]

end Crossing

/-! ## Entering correction

Use the editing theorem to order `2*n`; we retain order `n` with
ample reserves.
-/

def rough (d : Deck) (K σ : ℝ) (n : ℕ) (e : Experiment) :=
  d.develop K (d.basePage K σ n e)

namespace Equipped

variable (ok : d.Equipped n b)
include ok

theorem slack : 200 ≤ n ∧ 200*n + 200 ≤ depthGoal n ∧ depthGoal n < 2 * fuel n :=
  ⟨(le_trans (by decide) ok.1), by unfold depthGoal; have := ok.1; unfold W at *; omega,
    by have := ok.goal_room; omega⟩

theorem rate : ω.K ^ 2 * toll ω (depthGoal n) ≲ toll ω (100*(2*n)) := by
  have le : 100*(2*n)+2 ≤ depthGoal n := by have := ok.slack; omega
  have h := Kpow_inv_le ω le
  simp only [pow_add] at h
  unfold toll
  ugrow [h]

theorem size : 1000 * W ≤ 2*n := ok.1.trans (by omega)

theorem range : 20 * (2*n) ≤ 2 * fuel n := by have := ok.slack; omega

end Equipped

theorem Boarding.trace_poly (h : d.Boarding ω n b e) :
    e.request.2 ≲g[ω.poly, Iso b univ] 1 :=
  h.poly.map (.of_forall (fun _ h => h.2))

theorem Presented.lower (hp : d.Presented ω j x u) (le : n ≤ j) : d.Presented ω n x u :=
  ⟨hp.shows, hp.patch.mono fun h => ⟨Crossing.lower h.ext le, h.vanishes⟩⟩

variable [PanelAPI] [RegAPI] [ParaPhysAPI] [BulwarkAPI]
  [CableAPI] [ClipAPI] [Reduced.ReducedAPI]

namespace Boarding

variable (h : d.Boarding ω n b e) (ok : d.Equipped n b)
include h ok

theorem story :
    d.Story ω True (depthGoal n) (depthGoal n) 1 e.col d.quiet (d.basePage ω.K ω.σ n e) :=
  (h.first ok).lower goal_mid

theorem shows :
    d.Presented ω (10*(2*n)) (d.basePage ω.K ω.σ n e) (d.rough ω.K ω.σ n e) := by
  have := ok.slack
  refine Page.present ok.2 (by omega) ((h.story ok).right.lower (by omega)) ?_
  simpa only [base_sought] using h.high.mono (·.2)

theorem patch :
    Ev (d.Patch (10*(2*n)) e.request.2 (d.rough ω.K ω.σ n e)) := by
  simpa only [base_sought] using (h.shows ok).patch

theorem forecast [CanonLogAPI] :
    d.Forecast (10*(2*n)) e.dial (d.rough ω.K ω.σ n e) := by
  have := ok.slack
  have p := (h.story ok).right
  refine ⟨Presented.close ok.2 (p.lower (by omega)) (h.shows ok) ?_ ?_,
    h.valid, (h.patch ok).mono (·.ext),
    p.periodic ok.2 (by simpa only [base_sought] using h.echo.mono (·.1))⟩
  · exact Page.poly ok.2 (by omega) (p.lower (by omega))
      (by simpa only [base_sought] using h.trace_poly)
  · simpa only [base_sought] using h.dim

theorem draft [CanonLogAPI] :
    d.Draft ω b (2*n) e.request (d.rough ω.K ω.σ n e) := by
  have := ok.slack
  have t := h.story ok
  have hv := (h.shows ok).shows
  refine ⟨h.forecast ok, filter_all _i => ⟨(¡h.high).2, (¡h.echo).1⟩,
    (h.patch ok).mono (·.vanishes),
    Page.sharp ok.2 (by omega) (t.right.lower (by omega)) hv, ?_, ?_⟩
  · have hj : 9*(2*n)+3 ≤ depthGoal n := by omega
    simpa only [base_sought] using sharp_abs ok.2 _ _
      (Story.error ok.2 (by omega) (t.lower hj) Shows.quiet hv (by simpa only [one_mul] using ok.rate))
  · intro u hu
    suffices d.Portal ω (sought ω.K (d.basePage ω.K ω.σ n e)).1 u by simpa only [base_sought] using this
    exact t.portal ok.2 hv (by omega) (by omega)
      ((JB.of_iso (((GBound.of_ball hu).iso_of_le (by omega)).trans_base
        (Kpow_inv_le ω (by omega)))).restrict (subset_univ _))

theorem paired (p : d.Paired ω n e e') (h' : d.Boarding ω n b e') :
    d.rough ω.K ω.σ n e' - d.rough ω.K ω.σ n e ≺₀g[ω.poly, Iso (4*(2*n)) univ] 1 := by
  have := ok.slack
  have le := ok.goal_le
  refine Page.coherent ok.2 (by omega) ((h.story ok).right.lower (by omega))
    ((h'.story ok).right.lower (by omega)) ((p.coherence ok h h').lower
      (le_trans (by omega) goal_mid)) ?_
  simp only [inner, base_sought]
  exact p.request (by omega)

theorem copy_grounded
    (cp : d.Copy ω b (2*n) e.request (d.rough ω.K ω.σ n e) u)
    (hg : Ev (d.Grounded e)) :
    Ev (u = d.u ∧ d.Rested d.active (d.basePage ω.K ω.σ n e).2) := by
  have hp : Ev (d.Patch (4*(2*n)) e.request.2 (d.rough ω.K ω.σ n e)) :=
    (h.patch ok).mono fun hp => ⟨Crossing.lower hp.ext (by omega), hp.vanishes⟩
  filter_upwards [hp, h.rest ok hg, h.dial_eq hg, cp.uniq, hg, one_le_K ω] with _ hp hr he hu hg hk
  have heq : d.rough ω.K ω.σ n e = d.u := develop_rest ok.2 hr (by
    rw [inner, base_sought]
    exact fun _ hz => hg.2.2.2 (.inl hz))
  rw [heq] at hp hu
  refine ⟨(hu _ ?_ (base_exact ok.2 hg he hp)).symm, hr⟩
  rw [Inside, sub_self]
  exact Iso_valid.mono Iso_valid.zero (by positivity)

theorem addendum
    (t : d.Story ω flag (depthGoal n) (depthGoal n) δ c (d.basePage ω.K ω.σ n e) y)
    (he : ∀ [UIdx], sought ω.K y = e.request + δ • s)
    (hs : Ev (d.Ready b s)) :
    ∃ v : Hy State, d.Shows ω y v ∧
      d.Addendum ω (2*n) e.request (d.rough ω.K ω.σ n e) s δ (v - d.rough ω.K ω.σ n e) := by
  have := ok.slack
  have hb : Ev (d.Ext b (sought ω.K y).2) := by
    simp only [he]
    exact filter_all _i => add_ext (¡h.high).2 (smul_ext (¡hs).2 _)
  have hb' := (h.shows ok).lower (by omega : 4*(2*n) ≤ 10*(2*n))
  have hv := Page.present (j := 4*(2*n)) ok.2 (by omega) (t.right.lower (by omega)) hb
  refine ⟨_, hv.shows, ?_, Story.sharp ok.2 (by omega) (t.lower (by omega)) hb'.shows hv.shows, ?_⟩
  · filter_upwards [hb'.patch, hv.patch] with _ hp hv
    rw [base_sought] at hp
    rw [he] at hv
    exact patch_move hp hv
  · have le : 3*(2*n)+3 ≤ depthGoal n := by omega
    simpa only [base_sought, he, add_sub_cancel] using
      Story.error ok.2 (by omega) (t.lower le) hb'.shows hv.shows
        ((show δ ≲ δ from .rfl).mul ok.rate)

theorem negotiate
    (t : d.Story ω flag (depthGoal n) (depthGoal n) δ c (d.basePage ω.K ω.σ n e) y)
    (he : ∀ [UIdx], sought ω.K y = e.request + δ • s)
    (hs : Ev (d.Ready b s)) (u w : Hy State)
    (accepts : ∀ v : Hy State, d.Addendum ω (2*n) e.request (d.rough ω.K ω.σ n e) s δ v →
      δ • w - v ≲g[Iso (2*n) univ] δ * toll ω (2*n)) :
    Accurate ω d.beam d.active n δ c.2.uncurry
      (d.label ω.K ((e.dial,u) + δ • (s.1,w)) y.2 -
        d.label ω.K (e.dial,u) (d.basePage ω.K ω.σ n e).2) := by
  have := ok.slack
  have hr : n ≤ depthGoal n := by omega
  obtain ⟨v, hv, hy⟩ := h.addendum ok t he hs
  have cost : JB d.active n (δ * toll ω n) (((u + δ • w) - u) - (v - d.rough ω.K ω.σ n e)).uncurry := by
    simp only [add_sub_cancel_left]
    exact (JB.of_iso (((accepts _ hy).iso_of_le (by omega)).trans_base
      (Bound.mul .rfl (Kpow_inv_le ω (by omega))))).restrict (subset_univ _)
  have rule (K x u) : d.labelOf K x u = d.label K ((sought K x).1,u) x.2 := rfl
  have r := t.change ok.2 (h.shows ok).shows hv hr hr cost
  simp only [rule, he, base_sought] at r
  exact r

theorem twin
    (cp : d.Copy ω b (2*n) e.request (d.rough ω.K ω.σ n e) u)
    (hs : Ev (d.Ready b s)) (hc : d.Column (fuel n) c)
    (he : Ev (s.1 = ω.σ • c.1)) (ht : d.Twin ω d.collar (fuel n) e.request e.rep s c) :
    d.Twin ω d.active n (e.dial,u) (d.basePage ω.K ω.σ n e).2 (s.1, d.flow e.request u s) c := by
  have hb : s.1 ≲g[slotsGauge] 1 :=
    ((dial_valid.smul (s := 1) (by ugrow [σ_tiny ω]) hc.knobs).trans_base (by ugrow [])).congr
      (he.mono Eq.symm)
  obtain ⟨t, hp, ht'⟩ := cp.close_flow s hs hb
  intro tol htol
  obtain ⟨δ, r, hδ, cert⟩ := ht (min 1 (min t tol))
    (filter_all _i => lt_min zero_lt_one (lt_min ¡hp ¡htol))
  simp only [mem_Ioo, lt_min_iff] at hδ
  have hsmall : δ ≲ 1 := .of_le (hδ.mono (·.1.le)) (hδ.mono (·.2.1.le))
  have story := h.second ok hc he hsmall cert
  exact ⟨δ, _, hδ.mono fun h => ⟨h.1, h.2.2.2⟩,
    h.negotiate ok story (fun [_] => alt_sought ..) hs _ _
      (ht' δ (hδ.mono fun h => ⟨h.1, h.2.2.1⟩))⟩

variable [CanonLogAPI]

theorem arrives
    (cp : d.Copy ω b (2*n) e.request (d.rough ω.K ω.σ n e) u) :
    d.Arrival ω n b e u (d.basePage ω.K ω.σ n e).2 := by
  have := ok.slack
  have c := (h.forecast ok).close
  have low : u - d.rough ω.K ω.σ n e ≺₀g[Iso 1 univ] 1 :=
    (cp.close.iso_of_le (by omega)).trans_rel (by
      have hs := toll_strict ω (show 1 ≤ 2*n by omega)
      unfold toll at hs
      ugrow [hs, σ_tiny ω])
  have cost : JB d.active n (toll ω n) (u - d.rough ω.K ω.σ n e).uncurry :=
    (JB.of_iso ((cp.close.iso_of_le (by omega)).trans_base (Kpow_inv_le ω (by omega)))).restrict
      (subset_univ _)
  have t := h.story ok
  obtain ⟨pu, pf⟩ := cp.poly h.trace_poly h.bounded
  refine ⟨cp.solves, cp.stable, ⟨c.dial, ?_⟩, ?_, pu, ?_,
    t.right.echo ok.2, h.copy_grounded ok cp,
    cp.solves_flow, cp.shift_flow, pf, fun _ _ => h.twin ok cp⟩
  · simpa only [sub_add_sub_cancel] using Iso_valid.evValid.add low c.state
  · suffices d.Portal ω (sought ω.K (d.basePage ω.K ω.σ n e)).1 u by
      simpa only [base_sought] using! this
    exact t.portal ok.2 (h.shows ok).shows (by omega) (by omega)
      ((cost.lower (by omega)).mono (Kpow_inv_le ω (by omega)))
  · have hr : n ≤ depthGoal n := by omega
    have rule (K x u) : d.labelOf K x u = d.label K ((sought K x).1,u) x.2 := rfl
    simpa only [rule, base_sought] using! t.label ok.2 (h.shows ok).shows hr hr cost

end Boarding

/-! ## Stage procedure -/

@[instance_reducible]
def makeProcedure : Procedure where
  voyage d ω n _ e := d.edit (2*n) ω.K e.request (d.rough ω.K ω.σ n e)
  logbook d ω n _ e := (d.basePage ω.K ω.σ n e).2

attribute [local instance] makeProcedure in
theorem makeStageAPI [EditAPI] [CanonLogAPI] : @StageAPI makeProcedure where
  arrive ok h := h.arrives ok (EditAPI.correct ok.2 ok.size ok.range (h.draft ok))
  coherence {d ω n b e f} ok h h' p := (p.coherence ok h h').lower
    (le_trans (by have := ok.slack; omega) goal_mid)
  jets {P _ _ _ d ω n b E s D} ok hD h pairs data ready :=
    EditAPI.path (p := fun x => (E x).request) (dp := s)
      (a := fun x => d.rough ω.K ω.σ n (E x))
      ok.2 ok.size ok.range hD (fun x hx => (h x hx).draft ok)
      (fun x y hx hy hxy => (h x hx).paired ok (pairs x y hx hy hxy) (h y hy)) data ready

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Next.Deck.makeProcedure
  SmoothBranching.Stab.Laser.Next.Deck.makeStageAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck
