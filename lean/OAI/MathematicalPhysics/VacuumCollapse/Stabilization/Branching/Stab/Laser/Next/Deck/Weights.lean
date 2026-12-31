module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Screen
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Two weights for WKB

The mild weight through a screen grows slowly enough that we can
trade its powers against small powers of `K`. In particular the iteration
will use two gain factors: `β` for the slow channel, `√β` for a
single gain in all channels including the little extra weight needed
for transport.

For slow and phase variables there is only one angle-independent
jet to budget. For the fast variable we need decay paying the
**steep** weight; we use it to recover uniform unweighted bounds
through all orders used. We'll also use that it leaves us a large
power saving even near the far end of the window (to afford errors
in the transport solve). The `Weight` structure keeps the costs
together; `Tip` is the refinement for leading variations.

This file develops:

* the weight conventions and their basic estimates;
* the geometry (cores, masked packets) for screens coming from `Firm` decks;
* estimates after evaluation, and how to read off the leading variation
  estimates needed later (`Tip.glint`, etc.).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Filter

/-! ## Variables and costs -/

section

variable {j n : ℕ} {a b : Hy ℝ}

namespace Quote

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (X → E)} {B B' : Hy (X → ℝ)} {A A' : Hy (Set X)}

theorem lower (h : Quote A n B f) (le : j ≤ n) : Quote A j B f :=
  fun _ hx => (h _ hx).less le

theorem cd (h : Quote A n B f) : Ev (∀ x ∈ A, ContDiffAt ℝ n f x) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h _ hx).cd

theorem subset (h : Quote A n B f) (sub : Ev (A' ⊆ A)) : Quote A' n B f :=
  fun _ hx => h _ ((sub.and hx).mono fun h => h.1 h.2)

theorem restrict {A A' : Set X} (h : Quote A n B f) (sub : A' ⊆ A) :
    Quote A' n B f :=
  h.subset (.of_forall fun hx => sub hx)

theorem agree (h : Quote A n B f) (op : Ev (IsOpen A)) (eq : Ev (EqOn f g A)) :
    Quote A n B g := by
  intro x hx
  apply (h x hx).congr
  filter_upwards [op, eq, hx] with _ ho he hx
  exact he.symm.eventuallyEq_of_mem (ho.mem_nhds hx)

theorem eqOn {A : Set X} (h : Quote A n B f) (op : IsOpen A) (eq : Ev (EqOn f g A)) :
    Quote A n B g :=
  h.agree (.of_forall op) eq

theorem zero : Quote A n B (0 : Hy (X → E)) :=
  fun _ _ => JetAt.zero

theorem add (h : Quote A n B f) (k : Quote A n B g) : Quote A n B (f + g) :=
  fun _ hx => (h _ hx).add (k _ hx)

theorem sub (h : Quote A n B f) (k : Quote A n B g) : Quote A n B (f - g) :=
  fun _ hx => (h _ hx).sub (k _ hx)

theorem enlarge (h : Quote A n B f) (le : ∀ x : Hy X, Ev (x ∈ A) → B x ≲ B' x) :
    Quote A n B' f :=
  fun _ hx => (h _ hx).relax (le _ hx)

protected theorem fderiv (h : Quote A (n+1) B f) : Quote A n B (fderiv ℝ f) :=
  fun _ hx => (h _ hx).fderiv

section
variable {A : Set X}

theorem mono (h : WJB A n B a f) (le : a ≲ b) : WJB A n B b f :=
  h.enlarge fun _ _ => le.mul .rfl

theorem reprice (h : WJB A n B a f) (le : ∀ x : Hy X, Ev (x ∈ A) → B x ≲ B' x) :
    WJB A n B' a f :=
  h.enlarge fun _ hx => .mul .rfl (le _ hx)

theorem toJB (h : WJB A n B a f) (le : ∀ x : Hy X, Ev (x ∈ A) → B x ≲ 1) :
    JB A n a f :=
  fun _ hx => (h _ hx).relax (by ugrow [le _ hx])

theorem ofJB (h : JB A n a f) (le : ∀ x : Hy X, Ev (x ∈ A) → 1 ≲ B x) :
    WJB A n B a f :=
  fun _ hx => (h _ hx).relax (by ugrow [le _ hx])

theorem zero_cost (h : WJB A n B 0 f) : JB A n 0 f :=
  fun _ hx => by simpa only [zero_mul] using h _ hx

end

end Quote

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem jet_scale {L : Hy (Y →L[ℝ] X)} {r : Hy ℝ} {y : Hy Y} {f : Hy (X → E)}
    (h : AtCost n a f (L y)) (lr : Ev (1 ≤ r)) (bound : Ev (‖L‖ ≤ r)) :
    AtCost n (r ^ n * a) (f ∘ L) y := by
  refine JetAt.of_bound ((Budget.Bound.refl (r ^ n)).mul h.bound) ?_
  filter_upwards [h.cd, lr, bound] with _ h lr bound
  exact ⟨h.comp _ L.contDiff.contDiffAt, (jnorm_comp_clm L h).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le lr bound) n)
      (jnorm_nonneg ..))⟩

theorem jet_pull (L : Y →L[ℝ] X) {y : Hy Y} {f : Hy (X → E)}
    (h : AtCost n a f (L y)) : AtCost n a (f ∘ L) y :=
  (jet_scale h (.of_forall (le_max_left _ ‖L‖)) (.of_forall (le_max_right ..))).relax (by ugrow [])

theorem Quote.pad {A : Hy (Set Sp)} {B : Hy Scalar} {f : Hy (Sp → E)}
    (h : Quote A n B f) : Quote (padded A) n (B ∘ Prod.fst) (f ∘ Prod.fst) :=
  fun _ hx => jet_pull (.fst ℝ Sp ℝ) (h _ hx)

/-- Weighted gluing; may impose an extra domain such as the phase core. -/
theorem Cut.on {U V : Set X} {ψ : X → ℝ} (cut : Cut U V ψ)
    {A A' : Hy (Set X)} (sub : Ev (A' ⊆ V ∧ U ∩ A' ⊆ A))
    {B : Hy (X → ℝ)} {f : Hy (X → E)} (h : Quote A n B f) :
    Quote A' n B (ψ • f) := by
  intro x hx
  have hv : Ev (x ∈ V) := (sub.and hx).mono fun h => h.1.1 h.2
  by_cases hu : Ev (x ∈ U)
  · have ha := (sub.and (hu.and hx)).mono fun h => h.1.2 h.2
    exact ((cut.smooth n x hv).smul (h x ha) (.const _)).relax (by ugrow [])
  apply JetAt.zero.congr
  filter_upwards [hv, ev_not.mpr hu] with _ hv hu
  filter_upwards [cut.off _ hv hu] with y hy
  change ψ y • f y = 0
  rw [hy, Pi.zero_apply, zero_smul]

theorem Cut.quote {U V : Set X} {ψ : X → ℝ} (cut : Cut U V ψ)
    {B : Hy (X → ℝ)} {f : Hy (X → E)} (h : Quote U n B f) :
    Quote V n B (ψ • f) :=
  cut.on (.of_forall ⟨.rfl, inter_subset_left⟩) h

end

/-! ## Weight arithmetic -/

abbrev χ (ω : Scale) : Hy ℝ := Real.sqrt (β ω)
abbrev toll (ω : Scale) (m : ℕ) : Hy ℝ := (ω.K ^ m)⁻¹

section
variable (ω : Scale)

theorem χ_sq : Ev (χ ω ^ 2 = β ω) :=
  (β_pos ω).mono fun h => Real.sq_sqrt h.le

theorem β_χ : β ω ≺ χ ω := by ugrow [χ_sq ω, β_pos ω, β_tiny ω]
theorem χ_tiny : χ ω ≺ 1 := by ugrow [χ_sq ω, β_tiny ω]
theorem χ_high : χ ω ^ 10 ≺ ω.K⁻¹ := by ugrow [χ_sq ω, β_high ω]

end

variable {d : Deck} {ω : Scale} {s : Hy Screen} {q r : ℕ} {A A' : Set Sp}

/-- We work with one screen for an entire continuation, including any
variations and any paths of data. -/
structure Crew (d : Deck) (ω : Scale) (s : Hy Screen) (q r : ℕ) : Prop
    extends d.Firm q r where
  screen : Screen.Good d q ω s

structure Money (ω : Scale) (q : ℕ) (w H : Hy ℝ) : Prop where
  pos : 0 < q
  mild : Ev (1 ≤ w)
  cap : Ev (w ^ (1000 * q) ≤ H ∧ w ^ (1000 * q) ≤ ω.K)

namespace Money

variable {w H : Hy ℝ} (m : Money ω q w H)
include m

private theorem banked (h : n ≤ 1000*q) :
    Ev (1 ≤ w ^ n ∧ w ^ n ≤ H ∧ w ^ n ≤ ω.K) := by
  filter_upwards [m.mild, m.cap] with _ h1 h2
  have b := pow_le_pow_right₀ h1 h
  exact ⟨one_le_pow₀ h1, b.trans h2.1, b.trans h2.2⟩

/-- Hints in the format used by `ugrow`. -/
theorem basic : Ev (1 ≤ w ∧ w ^ 8 ≤ H ∧ w ^ 8 ≤ ω.K) := by
  have := m.pos
  exact m.mild.and ((m.banked (n := 8) (by omega)).mono (·.2))

theorem mileage (h : n ≤ q) :
    Ev (1 ≤ (w ^ 4) ^ n ∧
      (w ^ 4) ^ n * w ^ 4 ≤ H ∧ (w ^ 4) ^ n * w ^ 4 ≤ ω.K) := by
  simp only [← pow_mul, ← pow_add]
  have := m.pos
  exact (m.mild.mono fun h => one_le_pow₀ h).and
    ((m.banked (n := 4*n+4) (by omega)).mono (·.2))

theorem pay : β ω * w ^ 8 ≲ χ ω := by
  have := m.pos
  ugrow [m.mild, m.banked (n := 128) (by omega), β_high ω, χ_sq ω]

theorem foggy : β ω * w ^ 4 ≲ fog ω := by
  unfold fog
  have := m.pos
  ugrow [m.mild, m.banked (n := 128) (by omega), β_high ω]

end Money

def Bank (ω : Scale) (s : Hy Screen) (q : ℕ) (A : Set Sp) :=
  ∀ x : Hy Sp, Ev (x ∈ A) → Money ω q (s.w x) (s.H x)

/-- Zones in which the weights are of constant order. -/
def Easy (s : Hy Screen) (A : Set Sp) :=
  ∀ x : Hy Sp, Ev (x ∈ A) → s.w x ≐ 1 ∧ s.H x ≐ 1

theorem Bank.restrict (m : Bank ω s q A) (sub : A' ⊆ A) : Bank ω s q A' :=
  fun _ hx => m _ (hx.mono fun h => sub h)

theorem Bank.easy (m : Bank ω s q A)
    (h : ∀ x : Hy Sp, Ev (x ∈ A) → s.H x ≲ 1) : Easy s A :=
  fun _ hx => by ugrow [(m _ hx).basic, h _ hx]

namespace Crew

variable (c : d.Crew ω s q r)
include c

theorem pos : 0 < q := lt_of_lt_of_le (by decide) c.large

theorem bank : Bank ω s q d.active := by
  intro x hx
  have p := (c.screen.size.and hx).mono fun h => h.1 _ h.2
  exact ⟨c.pos, p.mono (·.1), p.mono (·.2)⟩

theorem collar_easy : Easy s d.collar :=
  (c.bank.restrict d.collar_active).easy c.screen.mild

theorem west_easy (h : d.rate ≤ 0) : Easy s d.active :=
  c.bank.easy (c.screen.west h)

end Crew

/-! ## Weight of a representative -/

structure Weight (s : Hy Screen) (A : Set Sp) (n : ℕ) (a : Hy ℝ) (u : Hy Rep) : Prop where
  g : JB A n a u.g
  amp : WJB (padded A) n s.aw a u.amp
  φ : WJB A n s.pw a u.φ

variable {x y : Hy Rep}

namespace Weight

theorem lower (h : Weight s A n a x) (hle : j ≤ n) : Weight s A j a x :=
  ⟨h.g.lower hle, h.amp.lower hle, h.φ.lower hle⟩

theorem mono (h : Weight s A n a x) (hab : a ≲ b) : Weight s A n b x :=
  ⟨h.g.mono hab, h.amp.mono hab, h.φ.mono hab⟩

theorem restrict (h : Weight s A n a x) (hA : A' ⊆ A) : Weight s A' n a x :=
  ⟨h.g.restrict hA, h.amp.restrict (padded_mono hA), h.φ.restrict hA⟩

theorem zero : Weight s A n a 0 :=
  ⟨.zero, .zero, .zero⟩

theorem add (hx : Weight s A n a x) (hy : Weight s A n a y) : Weight s A n a (x + y) :=
  ⟨hx.g.add hy.g, hx.amp.add hy.amp, hx.φ.add hy.φ⟩

theorem of_diff (hd : Weight s A n a (x - y)) (hy : Weight s A n b y) (hab : a ≲ b) :
    Weight s A n b x := by
  simpa only [sub_add_cancel] using (hd.mono hab).add hy

variable {beam : Hy Beam} {u : Hy TenField}

theorem slow (h : Weight s A n a (x - rest beam u)) :
    JB A n a (x.g - u) := h.g

theorem amp_rest (h : Weight s A n a (x - rest beam u)) :
    WJB (padded A) n s.aw a x.amp := by
  have h' : WJB (padded A) n s.aw a (x.amp - 0) := h.amp
  simpa only [sub_zero] using h'

theorem easy (h : Weight s A n a x) (easy : Easy s A) : RepCost A n a x :=
  ⟨h.g, h.amp.toJB (fun z hz => by unfold Screen.aw; ugrow [easy z.1 hz]),
    h.φ.toJB (fun _ hx => by unfold Screen.pw; ugrow [easy _ hx])⟩

theorem of_easy (h : RepCost A n a x) (easy : Easy s A) : Weight s A n a x :=
  ⟨h.g, .ofJB h.amp (fun z hz => by unfold Screen.aw; ugrow [easy z.1 hz]),
    .ofJB h.φ (fun _ hx => by unfold Screen.pw; ugrow [easy _ hx])⟩

theorem coarse (h : Weight s A n a x) (m : Bank ω s q A) :
    RepCost A n (a * ω.K) x := by
  refine ⟨h.g.mono (by ugrow [one_le_K ω]), fun z hz => (h.amp z hz).relax ?_,
    fun z hz => (h.φ z hz).relax ?_⟩
  · unfold Screen.aw
    ugrow [(m z.1 hz).basic]
  · unfold Screen.pw
    ugrow [(m _ hz).basic]

theorem free (h : Weight s A n 0 x) : RepCost A n 0 x :=
  ⟨h.g, h.amp.zero_cost, h.φ.zero_cost⟩

end Weight

/-- For continuity just at the scale of negligible changes. -/
def Light (ω : Scale) (s : Hy Screen) (A : Set Sp) (n : ℕ) (x : Hy Rep) :=
  ∃ a : Hy ℝ, a ≺[ω.poly] 1 ∧ Weight s A n a x

theorem Light.lower (h : Light ω s A n x) (le : j ≤ n) : Light ω s A j x :=
  let ⟨_, ha, hx⟩ := h
  ⟨_, ha, hx.lower le⟩

theorem Light.negl (h : Light ω s A n x) (m : Bank ω s q A) : RepNegl ω A n x :=
  let ⟨_, ha, hx⟩ := h
  (hx.coarse m).negl (by ugrow [ha, ω.K_poly])

/-- Refine weight with leading data. Equivalent on easy zones to
`Leads` (for bounded column); uses an actual payment rather than
little-o on individual components. This lets us conveniently
escalate a cost to the `β`-times-smaller scale paid for slow
discrepancies. -/
def Tip (ω : Scale) (s : Hy Screen) (A : Set Sp) (n : ℕ) (δ : Hy ℝ) (c : Hy TenField)
    (x : Hy Rep) :=
  ∃ a : Hy ℝ, δ * ω.σ ≲ a ∧ a ≺₀ δ * β ω ∧ Weight s A n a x ∧
    JB A n (β ω * a) (x.g - (δ * ω.σ) • c)

namespace Tip

variable {δ : Hy ℝ} {c : Hy TenField}

theorem lower (h : Tip ω s A n δ c x) (le : j ≤ n) : Tip ω s A j δ c x :=
  let ⟨_, ha, low, hx, slow⟩ := h
  ⟨_, ha, low, hx.lower le, slow.lower le⟩

theorem cost (h : Tip ω s A n δ c x) : Weight s A n (δ * β ω) x :=
  let ⟨_, _, low, hx, _⟩ := h
  hx.mono low.bound

theorem of_leads (h : Leads ω A n δ c x) (easy : Easy s A) (hc : JB A n 1 c) :
    Tip ω s A n δ c x :=
  let ⟨_, ha, low, hx, slow⟩ := h.pay hc
  ⟨_, ha, low, .of_easy hx easy, slow⟩

theorem leads (h : Tip ω s A n δ c x) (easy : Easy s A) : Leads ω A n δ c x :=
  let ⟨_, _, low, hx, slow⟩ := h
  Leads.paid low (hx.easy easy) slow

theorem change_rest {p p' : Hy Beam} {f : Hy TenField}
    (h : Tip ω s A n δ c (x - rest p f)) (op : IsOpen A)
    (eq : Ev (EqOn p.φ p'.φ A)) : Tip ω s A n δ c (x - rest p' f) :=
  let ⟨_, ha, low, hx, slow⟩ := h
  ⟨_, ha, low, ⟨hx.g, hx.amp, hx.φ.eqOn op (eq.mono fun h _ hy =>
    congrArg₂ (· - ·) rfl (h hy))⟩, slow⟩

end Tip

end

/-!
## Cored eikonals

Consequences of screening that concern geometry: openness of the new
core and of the packet complement, eikonal for the capped phase,
agreement of both masks on the collar (and throughout the active zone
in the bounded-flight case). Also a lemma for discarding high-age
terms.

Here the `active` and `collar` sets are treated as open on
all edges, so we won't need agreement of phases or masks all the way
to an exit boundary.
-/

section

variable {d : Deck} {q b : ℕ} {A : Set Sp}

def Boxed (d : Deck) (A : Set Sp) := A = d.active ∨ A = d.collar

theorem Boxed.subset (h : d.Boxed A) : A ⊆ d.active := by
  rcases h with rfl|rfl
  exact subset_rfl
  exact d.collar_active

theorem Firm.open_box (hd : d.Firm q b) (h : d.Boxed A) : IsOpen A := by
  rcases h with rfl|rfl
  exact hd.open_active
  exact hd.open_collar

namespace Screen.Matches

variable {s : Screen} {K : ℝ} (m : Matches d q K s)
include m

theorem clear {x} (hx : x ∈ d.active) :
    x ∈ d.beam.clear q K ↔ 1 < s.ρ x := by
  simpa only [not_and_or, not_le] using! (m.packet _ hx).not.symm

theorem flat (hd : d.Firm q b) (ha : d.Boxed A) {u}
    (h : Next.Shape s.toBeam A u) {x} (hx : x ∈ A) (off : 1 < s.ρ x) (t : ℝ) :
    u =ᶠ[𝓝 (x,t)] 0 := by
  let S := {y ∈ closure d.active | d.beam.ρ y ≤ 1 ∧ d.beam.age y ≤ Long q * Real.log K}
  have e (y) (hy : y ∈ A) : y ∈ Sᶜ ↔ 1 < s.ρ y := by
    rw [← not_le, m.packet _ (ha.subset hy)]
    exact (and_iff_right (subset_closure (ha.subset hy))).not
  have op : IsOpen Sᶜ := (hd.road.closed _ (by norm_num) _).isOpen_compl
  filter_upwards [continuousAt_fst ((hd.open_box ha).mem_nhds hx),
    continuousAt_fst (op.mem_nhds ((e _ hx).mpr off))] with z hz hs
  exact h.support _ hz ((e _ hz).mp hs) z.2

private theorem inside (hd : d.Firm q b) {x} (hx : x ∈ s.core d.active) :
    (s.core d.active ∈ 𝓝 x) ∧ ContinuousAt d.beam.age x ∧ d.beam.Optical d.baseA x := by
  have ⟨hρ, ha⟩ := (m.core x hx.1).mp hx.2
  obtain ⟨_, _, _, _, road⟩ := hd.road.data
  have p := road x (subset_closure hx.1) (hρ.trans (by norm_num))
  refine ⟨?_, p.cd_age.continuousAt, p.toOptical⟩
  filter_upwards [hd.open_active.mem_nhds hx.1, p.cd_ρ.continuousAt (gt_mem_nhds hρ),
    p.cd_age.continuousAt (gt_mem_nhds ha)] with y hy r a
  exact ⟨hy, (m.core y hy).mpr ⟨r,a⟩⟩

theorem open_core (hd : d.Firm q b) : IsOpen (s.core d.active) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => (m.inside hd hx).1

theorem open_young (hd : d.Firm q b) : IsOpen (s.young d q K) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    let ⟨h, c, _⟩ := m.inside hd hx.1
    inter_mem h (c (gt_mem_nhds hx.2))

theorem eikonal (hd : d.Firm q b) {x} (hx : x ∈ s.core d.active) :
    symb (d.baseA x) (grad s.φ x) = 0 := by
  have ⟨h, _, p⟩ := m.inside hd hx
  have e : grad s.φ x = grad d.beam.φ x := by
    funext i
    unfold grad pd
    rw [(m.agrees.eventuallyEq_of_mem h).fderiv_eq]
  rw [e]
  exact p.null

end Screen.Matches

structure Screen.Same (s : Screen) (d : Deck) (A : Set Sp) : Prop where
  core : s.core A = d.beam.core A
  shape : ∀ f, Next.Shape s.toBeam A f ↔ Next.Shape d.beam A f

namespace Crew

variable {ω : Scale} {s : Hy Screen} (c : d.Crew ω s q b)
include c

theorem open_core : Ev (IsOpen (s.core d.active)) :=
  c.screen.matches'.mono fun m => m.open_core c.toFirm

private theorem same (sub : A ⊆ d.active)
    (fold : Folds (closure A) d.jump)
    (cont : ContinuousOn d.beam.age (closure A)) :
    Ev (s.Same d A) := by
  obtain ⟨B, hb⟩ := (fold.image c.road.collar.per_age cont).bddAbove
  have eb : Ev (B ≤ Long q * Real.log ω.K ∧ B < 2 * Long q * Real.log ω.K) := by
    ugrow [long_pos c.pos, ω.log_pos, ω.huge.log.one_strict]
  filter_upwards [c.screen.matches', eb] with _ m hi
  have bound x (hx : x ∈ A) : d.beam.age x ≤ B :=
    hb (mem_image_of_mem _ (subset_closure hx))
  have p x (hx : x ∈ A) : 1 < s.ρ x ↔ 1 < d.beam.ρ x := by
    rw [← not_le, m.packet _ (sub hx), and_iff_left ((bound x hx).trans hi.1), not_le]
  have r x (hx : x ∈ A) : s.ρ x < 6 ↔ d.beam.ρ x < 6 := by
    rw [m.core _ (sub hx), and_iff_left ((bound x hx).trans_lt hi.2)]
  exact ⟨Set.ext fun _ =>
    ⟨fun h => ⟨h.1, (r _ h.1).1 h.2⟩, fun h => ⟨h.1, (r _ h.1).2 h.2⟩⟩,
    fun _ => ⟨fun h => ⟨h.periodic, fun _ hx hr => h.support _ hx ((p _ hx).2 hr)⟩,
      fun h => ⟨h.periodic, fun _ hx hr => h.support _ hx ((p _ hx).1 hr)⟩⟩⟩

theorem same_west (h : d.rate ≤ 0) : Ev (s.Same d d.active) :=
  c.same Subset.rfl c.folds_active fun _ hx =>
    ((c.west_valid h).cd_age _ hx).continuousAt.continuousWithinAt

theorem same_collar : Ev (s.Same d d.collar) := by
  have sub : d.collar ⊆ d.plusCollar := fun _ hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  refine c.same d.collar_active (c.folds (closure_mono d.collar_active) isClosed_closure ?_)
    (fun _ hx =>
      (c.road.collar.cd_age _ (closure_mono sub hx)).continuousAt.continuousWithinAt)
  intro x
  let e := Homeomorph.addRight d.jump
  change x ∈ e ⁻¹' closure d.collar ↔ _
  rw [e.preimage_closure, show e ⁻¹' d.collar = d.collar from Set.ext c.jump_collar]

/-- For discarding late errors in screened transport. The price
here allows one transport operator applied to controlled amplitude
(though not the solving operator). -/
theorem tail {f : Hy Carrier} {n : ℕ} {a : Hy ℝ}
    (cost : WJB (padded d.active) n (fun z => s.aw z * s.w z.1) a f)
    (shape : Ev (Next.Shape s.toBeam d.active f))
    (zero : Ev (EqOn f 0 (padded (s.young d q ω.K)))) :
    JB (padded d.active) n (a * toll ω q) f := by
  intro z hz
  by_cases core : Ev (z.1 ∈ s.core d.active)
  swap
  · apply JetAt.zero.congr
    filter_upwards [hz, ev_not.mpr core, c.screen.matches', shape] with _ hz off m sh
    have : 1 < s.ρ z.1 := lt_of_not_ge fun h => off ⟨hz, lt_of_le_of_lt h (by norm_num)⟩
    exact m.flat c.toFirm (.inl rfl) sh hz this z.2
  by_cases y : Ev (z.1 ∈ s.young d q ω.K)
  · apply JetAt.zero.congr
    filter_upwards [y, c.screen.matches', zero] with _ y m e
    exact e.eventuallyEq_of_mem ((padded_open (m.open_young c.toFirm)).mem_nhds y)
  have late : Ev ((ω.K ^ q)^2 ≤ s.H z.1) := by
    filter_upwards [c.screen.late, core, ev_not.mpr y] with _ h hc hy
    rw [← pow_mul, Nat.mul_comm]
    exact h _ hc hy
  have low : Ev (ω.K ≤ ω.K ^ q) := (one_le_K ω).mono fun h => le_self_pow₀ h c.pos.ne'
  exact (cost z hz).relax (by
    unfold Screen.aw toll
    ugrow [(c.bank z.1 hz).basic, late, low])

end Crew

end

/-!
## Evaluation at fast angles

Even with our capped phase in place, its jets need not be bounded at
high ages. Our two-weight convention means this extra cost does **not**
require extra frequency powers for evaluation. Locally in jet estimates,
we increase `K` by a factor `v = w^4` and divide the phase by the same
amount. Returning to the original scales costs powers of `v` which
are provided by amplitude decay.

For generic terms without that decay, the loss is still at most one
frequency power, even for estimates on differences (compared to the
corresponding estimates without weights). See `turn`.
-/

variable {n q : ℕ} {a b c d : Hy ℝ} {ω : Scale}
variable {x : Hy Sp}

private theorem return_scale {K v : Hy ℝ} {f : Hy TenField}
    (hv : Ev (1 ≤ v)) (h : SharpAt (K * v) n a f x) :
    SharpAt K n (v ^ n * a) f x := by
  let L : Hy (Sp →L[ℝ] Sp) := v • ContinuousLinearMap.id ℝ Sp
  have bound : Ev (‖L‖ ≤ v) := hv.mono fun hv =>
    L.opNorm_le_bound (zero_le_one.trans hv) (fun z => by
      change ‖v • z‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hv)])
  refine (jet_scale (h.congr_point (.of_forall (map_zero L).symm)) hv bound).congr ?_
  filter_upwards [hv] with _ hv
  exact Eventually.of_forall fun y => by
    dsimp only [Function.comp_apply]
    rw [mul_inv, mul_smul, show L y = v • y from rfl,
      inv_smul_smul₀ (zero_lt_one.trans_le hv).ne']

private theorem tilt (φ : Scalar) (K v : ℝ) (h : 1 ≤ v) :
    angle (v⁻¹ • φ) (K * v)⁻¹ = angle φ K⁻¹ := by
  funext z
  simp only [angle, Pi.smul_apply, smul_eq_mul, inv_inv, mul_assoc,
    mul_inv_cancel_left₀ (zero_lt_one.trans_le h).ne']

/-- Rotate the arguments by quickly varying phases, controlling a
difference. Both phases have local budget `v`; accordingly we need
extra headroom `v^n` for amplitude differences and `v^n * v` for
base amplitudes. -/
theorem turn {K v : Hy ℝ} {φ ψ : Hy Scalar} {f g : Hy Carrier}
    (hK : Ev (1 ≤ K)) (hv : Ev (1 ≤ v))
    (hφ : AtCost n (1 * v) φ x)
    (hψ : AtCost n (1 * v) ψ x)
    (hd : AtCost n (d * v) (φ - ψ) x)
    (hfg : ∀ t : Hy ℝ, AtCost n b (f - g) (x,t))
    (hg : ∀ t : Hy ℝ, AtCost (n+1) a g (x,t))
    (rb : v ^ n * b ≲ c)
    (ra : v ^ n * v * (K * a * d) ≲ c) :
    SharpAt K n c (f ∘ angle φ K⁻¹ - g ∘ angle ψ K⁻¹) x := by
  have vn : Ev (1 ≤ v ^ n) := hv.mono fun h => one_le_pow₀ h
  have phase {e : Hy ℝ} {p : Hy Scalar} (hp : AtCost n (e * v) p x) :
      AtCost n e (v⁻¹ • p) x :=
    (hp.const_smul .rfl).relax (by ugrow [hv])
  have big : Ev (1 ≤ K * v) := by ugrow [hK, hv]
  have h := SharpAt.diff_angle big (phase hφ) (phase hψ)
    (b := d) (by simpa only [smul_sub] using phase hd) (c := c / v^n)
    (fun t => (hfg t).relax (by ugrow [vn, rb]))
    hg (by ugrow [vn, ra])
  apply ((return_scale hv h).enlarge (by ugrow [vn])).germ
  filter_upwards [hv] with _ hv
  rw [tilt _ _ _ hv, tilt _ _ _ hv]

variable {s : Hy Screen} {A : Set Sp}

namespace Weight

variable {r t : Hy Rep}

theorem diff_fast (m : Bank ω s q A) (le : n ≤ q)
    (hr : Weight s A n 1 r) (ht : Weight s A n 1 t)
    (ha : WJB (padded A) (n+1) s.aw a t.amp)
    (hd : Weight s A n b (r - t))
    (rate₁ : ω.K⁻¹ * b ≲ c) (rate₂ : a * b ≲ c) (hx : Ev (x ∈ A)) :
    SharpAt ω.K n c (r.eval ω.K - t.eval ω.K - (r.g - t.g)) x := by
  have hK := one_le_K ω
  have h := m x hx
  have j := turn (v := (s.w x)^4) hK (by ugrow [h.mild])
    (hr.φ _ hx) (ht.φ _ hx) (hd.φ _ hx)
    (f := r.amp) (g := t.amp) (a := a * (s.H x)⁻¹) (b := b * (s.H x)⁻¹) (d := b)
    (fun u => hd.amp (x,u) hx) (fun u => ha (x,u) hx)
    (c := ω.K * c) ?_ ?_
  · simp only [Rep.eval, add_sub_add_comm, add_sub_cancel_left, ← smul_sub]
    exact (j.const_smul .rfl).relax (by ugrow [hK])
  · ugrow [h.basic, h.mileage le, rate₁]
  · ugrow [h.basic, h.mileage le, rate₂]

theorem fast (m : Bank ω s q A) (le : n ≤ q)
    (hr : Weight s A n 1 r) (ha : WJB (padded A) n s.aw a r.amp)
    (hx : Ev (x ∈ A)) :
    SharpAt ω.K n (ω.K⁻¹ * a) (r.eval ω.K - r.g) x := by
  have h := m x hx
  have j := turn (v := (s.w x)^4) (one_le_K ω) (by ugrow [h.mild])
    (hr.φ _ hx) (hr.φ _ hx)
    (d := 0) (by simp only [sub_self]; exact JetAt.zero)
    (f := r.amp) (g := 0) (a := 0) (b := a * (s.H x)⁻¹)
    (fun t => by simpa only [sub_zero] using! ha (x,t) hx)
    (fun _ => JetAt.zero) (c := a) (by ugrow [h.basic, h.mileage le]) (by ugrow [])
  simp only [Function.comp_def, Pi.zero_apply, ← Pi.zero_def, sub_zero] at j
  simp only [Rep.eval, add_sub_cancel_left]
  exact j.const_smul .rfl

theorem diff_wave (m : Bank ω s q A) (le : n+1 ≤ q)
    (hr : Weight s A (n+1) 1 r) (ht : Weight s A (n+2) 1 t)
    (hd : Weight s A (n+1) b (r - t)) (hx : Ev (x ∈ A)) :
    SharpAt ω.K n (ω.K * b) (j1 (r.eval ω.K - t.eval ω.K)) x := by
  have hf := hr.diff_fast m le (ht.lower (n+1).le_succ) ht.amp hd
    (c := b) (by ugrow [one_le_K ω]) (by ugrow []) hx
  exact (hf.two_speed (one_le_K ω) ((hd.g x hx).relax (by ugrow [one_le_K ω])) .rfl).2

theorem wave (m : Bank ω s q A) (le : n+1 ≤ q) (hr : Weight s A (n+1) 1 r) (hx : Ev (x ∈ A)) :
    SharpAt ω.K n 1 (j1 (r.eval ω.K)) x :=
  ((hr.fast m le hr.amp hx).two_speed (one_le_K ω) (hr.g x hx) (by ugrow [one_le_K ω])).2

theorem low (m : Bank ω s q A) (hr : Weight s A 1 1 r) :
    JB A 1 1 (r.eval ω.K) :=
  fun x hx => ((hr.fast m (m x hx).pos hr.amp hx).two_speed (one_le_K ω) (hr.g x hx)
    (by ugrow [one_le_K ω])).1

variable {beam : Hy Beam} {u : Hy TenField}

theorem diff_low (m : Bank ω s q A) (hd : Weight s A 1 b (r - rest beam u))
    (hr : Weight s A 1 1 r) :
    JB A 1 b (r.eval ω.K - u) := by
  intro x hx
  have hf := hr.fast m (m x hx).pos hd.amp_rest hx
  have he : SharpAt ω.K 1 (ω.K⁻¹ * b) (r.eval ω.K - u - (r.g - u)) x := by
    simpa only [sub_sub_sub_cancel_right] using hf
  exact (he.two_speed (one_le_K ω) (hd.slow x hx) (by ugrow [one_le_K ω])).1

end Weight

namespace Light

variable {r t : Hy Rep}

theorem of_negl (h : RepNegl ω A n r) (easy : Easy s A) :
    Light ω s A n r :=
  let ⟨_, ha, hx⟩ := ((allowance_small _).and h.allow).exists
  ⟨_, ha, .of_easy hx easy⟩

theorem fast_negl (m : Bank ω s q A) (le : n ≤ q)
    (hr : Weight s A (n+1) 1 r) (ht : Weight s A n 1 t)
    (h : Light ω s A n (t-r)) :
    Negl ω A n (t.eval ω.K - r.eval ω.K - (t.g - r.g)) := by
  obtain ⟨a, ha, hd⟩ := h
  have hg : JB A n (ω.K ^ n * a) (t.eval ω.K - r.eval ω.K - (t.g - r.g)) :=
    fun _ hz => (ht.diff_fast m le (hr.lower n.le_succ) hr.amp hd
      (by ugrow [one_le_K ω]) (by ugrow []) hz).to_jet (one_le_K ω)
  exact hg.negl (by ugrow [ha, ω.Kpow_poly n])

theorem eval_negl (m : Bank ω s q A) (le : n ≤ q)
    (hr : Weight s A (n+1) 1 r) (ht : Weight s A n 1 t)
    (h : Light ω s A n (t-r)) :
    Negl ω A n (t.eval ω.K - r.eval ω.K) := by
  have hd : Negl ω A n (t.g-r.g) := (h.negl m).g
  obtain ⟨_, ha, h₁, h₂⟩ := ((allowance_small _).and
    ((h.fast_negl m le hr ht).allow.and hd.allow)).exists
  simpa only [sub_add_cancel] using (h₁.add h₂).negl ha

end Light

/-! ## Reading off leading variations -/

section
variable {r t : Hy Rep} {col f : Hy TenField} {δ : Hy ℝ}

theorem toll_short (ω : Scale) (pos : 0 < n) : toll ω n ≺ ω.σ * β ω := by
  have h : ω.K⁻¹ ≺ ω.σ * β ω := by ugrow [β_sq ω, β_tiny ω, β_low ω]
  exact (Kpow_inv_le ω pos).trans_strict (by simpa using h)

private theorem glint_aux {C : Hy (Set Sp)} {g : Hy TenField}
    (nz : Ev (δ ≠ 0)) (small : a ≺₀ δ * ω.σ)
    (slow : JB A n a (δ • f - g)) (fast : JB A 0 a g)
    (off : Ev (EqOn g 0 (A ∩ C))) : GlintAt ω A C n f := by
  have b : δ⁻¹ * a ≺₀ ω.σ := by ugrow [nz, small]
  constructor
  · refine JB.little ?_ b
    refine (((slow.lower (Nat.zero_le _)).add fast).const_smul .rfl).congr ?_
    exact nz.mono fun h => by rw [sub_add_cancel, inv_smul_smul₀ h]
  · refine ⟨_, (slow.const_smul .rfl).little b, ?_⟩
    filter_upwards [nz, off] with _ h hoff x hx
    change δ⁻¹ • (δ • f x - g x) = _
    rw [hoff hx, Pi.zero_apply, sub_zero, inv_smul_smul₀ h]

/-- If a variation follows a leading column, then so does the actual
field (with small errors). Globally this is only a values estimate;
on a clear zone, we recover a smooth estimate by substituting the
slow approximation (keeping the small errors). -/
theorem Tip.glint (m : Bank ω s q A) (pos : 0 < n)
    (h : Tip ω s A n δ col (t-r)) (nz : Ev (δ ≠ 0))
    (hr : Weight s A 0 1 r) (ht : Weight s A 0 1 t)
    (ha : WJB (padded A) 1 s.aw (β ω) r.amp)
    {C : Hy (Set Sp)}
    (off : Ev (EqOn r.amp 0 (padded (A ∩ C)) ∧ EqOn t.amp 0 (padded (A ∩ C))))
    (cost : JB A n (δ * toll ω n) (δ • f - (t.eval ω.K - r.eval ω.K))) :
    GlintAt ω A C n (f - ω.σ • col) := by
  obtain ⟨a, floor, low, hd, slow⟩ := h
  apply glint_aux (a := β ω * a)
    (g := t.eval ω.K - r.eval ω.K - (t.g - r.g)) nz (by ugrow [low, β_sq ω])
  · refine ((cost.mono (by ugrow [floor, toll_short ω pos])).add slow).congr (.of_forall ?_)
    intro _
    rw [smul_sub, smul_smul, show (t-r).g = t.g - r.g from rfl]
    abel
  · intro x hx
    have i := ht.diff_fast m (Nat.zero_le _) hr ha (hd.lower (Nat.zero_le _))
      (c := β ω * a) (by ugrow [Kinv_β ω]) .rfl hx
    simpa only [pow_zero, one_mul] using i.to_jet (one_le_K ω)
  · filter_upwards [off] with _ off x hx
    simp only [Rep.eval, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    rw [off.1 hx, off.2 hx]
    simp

private theorem haze_aux (pos : 0 < n) {g : Hy TenField}
    (slow : JB A n (β ω) g)
    (fast : ∀ x : Hy Sp, Ev (x ∈ A) → SharpAt ω.K n (ω.K⁻¹ * β ω) (f-g) x) :
    HazeAt ω A n f := by
  have hk := one_le_K ω
  constructor
  · intro x hx
    have b := (((fast x hx).lower pos).two_speed hk ((slow x hx).less pos)
      (by ugrow [hk])).1
    refine ⟨by simpa only [Nat.cast_one] using b.cd, ?_⟩
    ugrow [b.bound, β_sub ω]
  · refine ⟨g, fun x hx => ?_⟩
    have h := fast x hx
    have s := slow x hx
    have cd : Ev (ContDiffAt ℝ n f x) := by
      filter_upwards [(h.to_jet hk).cd, s.cd] with _ h s
      simpa only [Pi.sub_apply, sub_add_cancel] using h.add s
    exact ⟨cd.and s.cd, by ugrow [s.bound, β_sub ω], by ugrow [h.bound, β_sub ω, hk]⟩

/-- For the unvaried field, a small enclosure of slow cost `β`
and fast cost `K⁻¹ * β` suffices for the haze estimates.
Small errors can go in the slow component. -/
theorem Weight.haze (m : Bank ω s q A) (le : n ≤ q) (pos : 0 < n) {u : Hy TenField}
    (hd : Weight s A n (β ω) (r - rest s.toBeam u)) (hr : Weight s A n 1 r)
    (cost : JB A n (toll ω n) (f - r.eval ω.K)) :
    HazeAt ω A n (f-u) := by
  refine haze_aux pos ((cost.mono (by ugrow [toll_short ω pos, σ_tiny ω])).add hd.slow)
    (fun x hx => ?_)
  simpa only [← add_sub_assoc, sub_sub_sub_cancel_right, ← sub_sub, sub_sub_cancel] using
    hr.fast m le hd.amp_rest hx

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
