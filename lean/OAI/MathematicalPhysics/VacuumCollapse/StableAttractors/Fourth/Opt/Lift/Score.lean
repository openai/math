module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Site
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Last shift of profile envelopes

Finish the lift reduction. The last step for short panels is
to pass through the warp. The profile's side field (and tone)
must carry the *exact* size, in powers. See `Score`. But even a
large soft-rate loss on differentiating is fine: the phase shift
inside the tone term is actually as small as waist times a soft loss,
on the region where the tone could be nonzero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate

variable [Epoch] {q : Bill} {R : Region} {p : ℋ Panel}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Representation at full accuracy in phase symbols through all orders. -/
@[expose] public def Score (R : Region) (p : ℋ Panel) (a : ℋ ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∃ H : ℋ (Mode → Y → E), Ev (Sings p f H) ∧
    ∀ (l : Mode) (x : ℋ (X 4)) (θ : ℋ ℝ), Ev (x ∈ p.dom) →
      K.g.Sym ⊤ (H l) (x, θ) (costPhase (loss R) p.ℓ) a

end

/-! ## Geometry and price of shifting

The action on envelope arguments is `nudge`. There
is a periodic representation of the label displacement,
with uniform symbol bounds (`Small`). In using it on
side we needn't shift phase (μ=0); when using it on tone,
the phase change may be expensive, but in fact only
off the tone's support. -/

open Opt.Frame (b)

def nudge (φ : Y → ℝ) (μ : ℝ) (z : Y) : Y :=
  z + (X.cons (φ z) 0, μ * φ z)

omit [Epoch] in
lemma tail_nudge (φ μ z) : X.tail (nudge φ μ z).1 = X.tail z.1 := by
  ext i
  simp [nudge, X.tail]

omit [Epoch] in
lemma head_nudge (φ μ z) : (nudge φ μ z).1 0 = z.1 0 + φ z := by
  simp [nudge]

def size [Cur] (R : Region) (p : Panel) (x : X 4) := loss R * p.ℓ * b p x ^ 2

structure Push (p : Panel) (F : Move) (φ : Y → ℝ) : Prop where
  periodic (x) : x ∈ p.target → ∀ θ, φ (x, θ + 2 * Real.pi) = φ (x, θ)
  inside (μ x θ) : x ∈ p.target → (nudge φ μ (x, θ)).1 ∈ p.dom
  val (μ x) : x ∈ p.target → (nudge φ μ (x, p.Ω * x 0)).1 = F.shift x

def Small (R : Region) (p : ℋ Panel) (φ : ℋ (Y → ℝ)) : Prop :=
  ∀ (x : ℋ (X 4)) (θ : ℋ ℝ), Ev (x ∈ p.target) →
    K.g.Sym ⊤ φ (x, θ) (costPhase (loss R) p.ℓ) (size R p x)

namespace SetUp
variable {F : ℋ Move} {S : ℋ (Set (X 4))} {φ : ℋ (Y → ℝ)} {x : ℋ (X 4)}
variable (h : SetUp q.book R p)
include h

lemma fitting (s : Small R p φ)
    (hx : Ev (x ∈ p.target)) (θ μ : ℋ ℝ)
    (hm : K.g.Dom (loss R * (μ * size R p x)) 1) :
    K.g.Fits ⊤ (nudge φ μ) (x, θ)
      (costPhase (loss R) p.ℓ) (costPhase (loss R) p.ℓ) := by
  unfold nudge
  apply Gauge.Fits.id.add
  apply Gauge.Fits.of_coord
  rintro (i|_)
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨size R p x, (s x θ hx).drift, ?_⟩
      change K.g.Dom (loss R * size R p x) _
      unfold size
      dominance only [h.residue, h.loss_ge, h.b_small x]
    · refine ⟨0, ?_, ?_⟩
      · exact Gauge.Drift.const 0
      · dominance only
  · exact ⟨_, (Gauge.Sym.mul (.const .refl) (s x θ hx)).drift, hm⟩

lemma inside (s : Small R p φ) :
    Ev (∀ x ∈ p.target, ∀ θ μ, (nudge φ μ (x, θ)).1 ∈ p.dom) := by
  apply Ev.forall_iff.mpr; intro x
  apply Ev.imp_iff.mpr; intro hx
  apply Ev.forall_iff.mpr; intro θ
  have rp : Ev (1 ≤ p.R) := h.valid.mono (fun v => v.pos.2.2.1)
  have hs : K.g.Dom (φ (x, θ)) (size R p x) := (s x θ hx).val
  unfold size at hs
  have hb : Ev (|φ (x, θ)| ≤ p.R⁻¹) := by
    dominance only [h.residue, h.loss_ge, h.r, h.rp, h.b_small x, rp, hs]
  evt [h.valid, hx, hb] with v hx hb
  intro μ
  refine service_line v hx (tail_nudge ..) ?_
  simpa [head_nudge, Real.dist_eq] using hb

variable (s : Success K p ⊤ (rate q.book) F S)
include s

lemma push (t : Ev (p.T = 1)) :
    ∃ φ : ℋ (Y → ℝ), Ev (Push p F φ) ∧ Small R p φ := by
  obtain ⟨a, b', hv, hi⟩ := s.envelope t
  let φ : ℋ (Y → ℝ) := fun z => a z.1 + b' z
  have hs : Small R p φ := by
    intro x θ hx
    obtain ⟨ha, hb⟩ := hi x hx
    specialize hb θ
    let P : ℋ Panel := ⟨F.pack p S (rate q.book), p.target, p.start⟩
    have hc : ∀ i, K.g.Dom (Warp.cap P x i) (Opt.cap (loss R) p.ℓ i) := by
      intro i
      unfold Warp.cap Opt.cap
      split
      · exact h.rates
      · change K.g.Dom (rate q.book / b p x) _
        dominance only [h.ell, h.b_floor x, h.rates]
    have hd := (h.gain x (h.target_ok hx)).1
    refine Gauge.Sym.add ((ha.cost hc).mono ?_ |>.liftLeft) ((hb.cost ?_).mono ?_)
    · change K.g.Dom (rate q.book * p.d x ^ 2 * (p.ℓ * b p x ^ 2)) _
      unfold size
      dominance only [hd, h.rates]
    · rintro (i|_)
      · exact hc i
      · exact h.rates
    · change K.g.Dom (rate q.book * p.d x ^ 2 * (p.ℓ ^ 3 * Real.sqrt p.ℓ)) _
      unfold size
      dominance only [hd, h.rates, h.ell, h.ell_small, h.b_floor x]
  refine ⟨φ, ?_, hs⟩
  evt [hv, h.inside hs, s.in_place] with hv hi hh
  constructor
  · intro x hx θ
    exact congrArg (a x + ·) ((hv x hx).2.1 θ)
  · intro μ x θ hx; exact hi x hx θ μ
  · intro μ x hx
    apply (X.cons_tail _).symm.trans
    rw [tail_nudge, head_nudge]
    have he : φ (x, p.Ω * x 0) = F.shift x 0 - x 0 := (hv x hx).1.symm
    rw [he, add_sub_cancel, ← hh.line x hx, X.cons_tail]

end SetUp

/-! ## Shifted pair estimate -/

section
variable {E : Type} [AddCommGroup E]
omit [Epoch]

def chord (p : Panel) (φ : Y → ℝ) (f : X 4 → E) (H : Mode → Y → E) (z : Y) : E :=
  (H .side (nudge φ 0 z) + H .tone (nudge φ p.Ω z)) + f (nudge φ 0 z).1

lemma chord_val {p : Panel} {F : Move} {φ : Y → ℝ} {f g : X 4 → E} {H}
    (a : Sings p (g - f) H) (c : Push p F φ) (x : X 4) (hx : x ∈ p.target) :
    (∀ θ, chord p φ f H (x, θ + 2 * Real.pi) = chord p φ f H (x, θ)) ∧
      chord p φ f H (x, p.Ω * x 0) = g (F.shift x) := by
  have side θ : H .side (nudge φ 0 (x, θ)) =
      H .side ((nudge φ 0 (x, θ)).1, 0) :=
    a.side _ (c.inside 0 x θ hx) _
  unfold chord
  constructor
  · intro θ
    rw [side, side]
    have he μ : nudge φ μ (x, θ + 2 * Real.pi) =
        ((nudge φ μ (x, θ)).1, (nudge φ μ (x, θ)).2 + 2 * Real.pi) := by
      unfold nudge
      rw [c.periodic x hx θ, Prod.mk_add_mk]
      dsimp; rw [add_right_comm]
    rw [he 0, he p.Ω, a.tone _ (c.inside _ _ _ hx)]
  · have hi : F.shift x ∈ p.dom := c.val 0 x hx ▸ c.inside _ _ _ hx
    rw [side, c.val 0 x hx]
    symm
    apply sub_eq_iff_eq_add.mp
    rw [← Pi.sub_apply, a.val _ hi]
    congr 2
    symm
    apply Prod.ext (c.val _ x hx)
    rw [← c.val p.Ω x hx, head_nudge, mul_add]
    rfl

end

namespace SetUp
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℋ Move} {S : ℋ (Set (X 4))}
variable (h : SetUp q.book R p) (s : Success K p ⊤ (rate q.book) F S)
variable {a : ℋ ℝ} {f g : ℋ (X 4 → E)}
include h s

/-- Through the successful shift. -/
public lemma pair (t : Ev (p.T = 1))
    (slow : Slow K p.toDeck p.R a f)
    (score : Score R p a (g - f))
    (off : Ev (∀ x ∈ p.dom, p.w < |x 0| → g x = f x)) :
    Pair K (F.pack p S (rate q.book)).toDeck (loss R) a f (g ∘ F.shift) := by
  refine ⟨fun x hx => (slow x (h.target_ok hx)).cost fun _ => h.rp, ?_, ?_⟩
  swap
  · evt [off, s.in_place] with o hp
    intro x hx he
    have hi := hp.inside x hx
    rw [hp.off x hx he] at hi
    rw [Function.comp_apply, hp.off x hx he, o x hi he]
  obtain ⟨H, ha, hs⟩ := score
  -- Apply the nudge to all three fields of the decomposition.
  obtain ⟨φ, c, m⟩ := h.push s t
  refine ⟨chord p φ f H, ?_, ?_⟩
  · evt [ha, c] with ha c
    exact chord_val ha c
  intro x hx θ
  change Ev (x ∈ p.target) at hx
  change K.g.Sym _ _ _ (costPhase (loss R) p.ℓ) _
  unfold chord
  have hi (μ : ℋ ℝ) : Ev ((nudge φ μ (x, θ)).1 ∈ p.dom) := by
    evt [c, hx] with c hx
    exact c.inside μ x θ hx
  have step (l : Mode) (μ : ℋ ℝ)
      (hm : K.g.Dom (loss R * (μ * size R p x)) 1) :
      K.g.Sym ⊤ (fun z => H l (nudge φ μ z)) (x, θ) (costPhase (loss R) p.ℓ) a :=
    Gauge.Sym.comp (hs l _ (nudge φ μ (x, θ)).2 (hi μ)) (h.fitting m hx θ μ hm)
  refine Gauge.Sym.add ?_ (Gauge.Sym.comp (g := fun z : Y => f z.1) (f := nudge φ 0)
    (((slow _ (hi 0)).cost fun i => h.rp.trans (h.cheap i)).liftLeft)
    (h.fitting m hx θ 0 (by dominance only)))
  -- It remains to transport side and tone via `step`.
  refine Gauge.Sym.add (step _ _ (by dominance only)) ?_
  by_cases hz : Ev (b p x ≤ p.R * p.ℓ)
  · refine step _ _ ?_
    unfold size
    dominance only [h.residue, h.loss_ge, h.ell, h.phase_soft, h.rp, h.b_pos x, hz]
  · apply Gauge.Sym.zero.congr
    evt [ha, c, hx, h.valid, Ev.not_iff.mpr hz] with ha c hx v hz
    filter_upwards [continuousAt_fst (v.open_target.mem_nhds hx),
      ((b_cont p).comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (not_le.mp hz))] with z h1 h2
    refine ha.core _ (c.inside p.Ω z.1 z.2 h1) ?_ _
    unfold b; rw [tail_nudge]
    exact h2

public lemma plain (t : Ev (p.T = 1))
    (slow : Slow K p.toDeck p.R a f) :
    Pair K (F.pack p S (rate q.book)).toDeck (loss R) a f (f ∘ F.shift) := by
  refine h.pair s t slow ?_ (.all fun _ _ _ => rfl)
  refine ⟨fun _ _ => 0, .all ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩,
    fun _ _ _ _ => .zero⟩
  simp

end SetUp

/-! ## Profile transfer -/

open Ribbon Ledger
open Kit (Lens)
variable {l : ℋ Lens} {x : ℋ (X 4)}

local notation "ξ" => (read R p l)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (X 4 → E)}

/-- Profile reaction: no contributions off tape; on tape follows given readout. -/
structure Echo (q : Bill) (R : Region) (p : ℋ Panel) (l : ℋ Lens) (f : ℋ (X 4 → E))
    (s : ℋ ℝ) (a : ℋ (Readout E)) : Prop extends Site q R p l where
  off : Ev (∀ x ∈ p.dom, ¬ hit R p x → f x = 0)
  at_hit (x : ℋ (X 4)) : Ev (x ∈ p.dom) → Ev (hit R p x) →
    Readout.At K profileCap a (R.roster l) (read R p l x) (f x) s

lemma Site.echo (h : Site q R p l) (r : R = .interior)
    (see : ∀ x y : ℋ (X 4), Ev (x ∈ p.dom) → K.Negl (y - p.host.y x) → Profile.sees y)
    {f₀ : ℋ (X 4 → E)} {s : ℋ ℝ} (pf : Profile s f₀ f) :
    ∃ a : ℋ (Readout E),
      Echo q R p l (fun x => f (p.host.y x) - f₀ (p.host.y x)) s a := by
  obtain ⟨a, ha⟩ : ∃ a : ℋ (Readout E), Ev l.Ok → Profile.Trace s f₀ f l a := by
    by_cases hl : Ev l.Ok
    · obtain ⟨a, ha⟩ := pf.trace _ hl
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, 0⟩, fun h => False.elim (hl h)⟩
  refine ⟨a, h, ?_, ?_⟩
  · apply Ev.forall_iff.mpr; intro z
    apply Ev.imp_iff.mpr; intro hz
    have seen := see z (p.host.y z) hz (by simp only [sub_self]; exact .zero)
    subst R
    evt [pf.off _ seen] with eq
    exact fun hi => sub_eq_zero.mpr (eq fun hz => hi ⟨trivial, hz⟩)
  intro z hz ht
  have wet : Wet q R p l z := ⟨⟨h, hz⟩, ht⟩
  have eq : Ev (R.roster.place R.tapes l (ξ z) = p.host.y z) := by
    subst R
    exact wet.tape_at.place
  have seen := see z (R.roster.place R.tapes l (ξ z)) hz
    (.congr .zero (eq.mono (by intro _ e; rw [e, sub_self])))
  have trace : Readout.At K profileCap a (R.roster l) (ξ z)
      (f (R.roster.place R.tapes l (ξ z)) - f₀ (R.roster.place R.tapes l (ξ z))) s := by
    subst R
    exact ha wet.tape_at.ok _ wet.tape_at.mem seen
  refine ⟨?_, trace.periodic, trace.zero, trace.p, trace.h⟩
  evt [eq, trace.value] with eq v
  rw [eq] at v
  exact v

namespace Echo
variable {a : ℋ (Readout E)} {s : ℋ ℝ}
variable (e : Echo q R p l f s a)
include e

lemma eq_hit :
    Ev (∀ z ∈ p.dom, hit R p z →
      f z = a.p (ξ z) + a.h (phys R p l z)) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.imp_iff.mpr; intro hz
  exact Ev.imp_iff.mpr fun h => (e.at_hit z hz h).value

lemma quiet :
    Ev (∀ z ∈ p.dom, (hit R p z → collar R p l z) → f z = 0) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.imp_iff.mpr; intro hz
  by_cases hit : Ev (hit R p z)
  · evt [hit, (e.at_hit z hz hit).zero, (e.at_hit z hz hit).value] with hi h v
    intro a; obtain ⟨hp, hh⟩ := h (a hi)
    rw [v, hp, hh, add_zero]
  · evt [e.off, hz, Ev.not_iff.mpr hit] with h hx hi
    exact fun _ => h _ hx hi

lemma plays : Plays R p l (fun z => a.h (pitch R p l z)) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.imp_iff.mpr; intro hz
  apply Ev.imp_iff.mpr; intro hi
  evt [(e.at_hit z hz hi).zero, (e.at_hit z hz hi).periodic] with h p
  simp only [pitch, phi]
  exact ⟨fun θ => by rw [add_right_comm, p], fun c θ => (h c).2 _⟩

local notation "ρ" => (duet q R p f (fun z => a.h (pitch R p l z)))

/-- Full ink estimates with exact value-level bound. Off focus, both
fields vanish locally. At focus, tone uses the rapidly decaying
`Tint` component in the readout. Side uses the readout edge component,
plus the small carrier spill from clipping the tone. -/
lemma estimate (hx : Ev (x ∈ p.dom)) (m : Mode) (θ : ℋ ℝ) :
    q.book.Ink 34 627 (ρ m) (x, θ) (clef p x) s ∧ K.g.Dom (ρ m (x, θ)) s := by
  have h : SpotAt q R p l x := ⟨e.toSite, hx⟩
  by_cases hf : Ev (focus R p l x)
  case neg =>
    have miss := Ev.not_iff.mpr hf
    have zero : Ev (ρ m =ᶠ[𝓝 (x, θ)] fun _ => 0) := by
      evt [e.plays.silent h miss f, e.quiet, h.germ, h.silent miss] with d q g s
      filter_upwards [continuousAt_fst.eventually (d.and (g.and s))] with z hz
      cases m with
      | tone => exact hz.1.1 _
      | side => exact (hz.1.2 _).trans (q _ hz.2.1 hz.2.2)
    exact ⟨vanishes zero,
      Gauge.Dom.zero.congr (zero.mono fun eq => eq.eq_of_nhds.symm)⟩
  have v : Aperture q R p l x := ⟨⟨h, hf.mono fun e => e.1⟩, hf⟩
  have hr := e.at_hit x hx v.hit
  have tint : Tint q R p l x a.h s := by
    intro θ j
    refine (hr.h θ j).cost ?_
    rintro (i|_)
    · exact v.core_profile i
    · exact v.profile
  have hc : K.g.Dom (clip q p x) 1 := by
    dominance only [Ev.and_iff.mp (.all (clip_bound q p x))]
  cases m with
  | tone =>
    have eq := v.duet_tone f (fun z => a.h (pitch R p l z)) θ
    refine ⟨(h.clipped θ (fun e => v.pitched tint e θ)).congr eq, ?_⟩
    refine Gauge.Dom.congr ?_ (eq.mono fun e => e.eq_of_nhds.symm)
    exact (hc.smul (hr.h (phi R p l (x, θ)) 0).val).trans (by dominance only)
  | side =>
    have eq : Ev (ρ .side =ᶠ[𝓝 (x, θ)] fun z =>
        a.p (ξ z.1) + (1 - clip q p z.1) • a.h (phys R p l z.1)) := by
      evt [v.duet_side f (fun z => a.h (pitch R p l z)) θ, e.eq_hit, h.germ, v.germ_hit]
        with d hv g i
      filter_upwards [d, continuousAt_fst.eventually (g.and i)] with z dz hz
      rw [dz, hv _ hz.1 hz.2, pitch_phys, sub_smul, one_smul, add_sub_assoc]
    constructor
    · apply Ink.congr _ eq
      refine lift_note θ (Ink.add (f := fun z => a.p (ξ z)) (s := s) ?_
        (h.rest (i := 626) fun e => (v.spilled tint e 0).mono (by dominance only)))
      refine (Ink.comp (f := ξ) (x := x) (B := q.book) (i := 0)
        (feed hr.p ?_ ?_) v.address).tick (by decide)
      · intro j; exact (v.edge_profile j).trans (h.profile.mul_right _)
      · dominance only [q.book.paid .sharp 0]
    · refine Gauge.Dom.congr ?_ (eq.mono fun e => e.eq_of_nhds.symm)
      exact hr.p.val.add (((Gauge.Dom.refl.sub hc).smul
        (hr.h (ξ x 0 / (R.roster l).s.lam) 0).val).trans (by dominance only))

lemma score (full : q.book.full) : Score R p s f := by
  refine ⟨ρ, e.plays.song e.toSite f, ?_⟩
  intro m x θ hx
  obtain ⟨h, v⟩ := e.estimate hx m θ
  have eq : q.book.order .sharp 34 = ⊤ := ite_eq_left (.inl full)
  rw [← eq]
  refine (h.sharp .sharp v (by dominance only [q.book.paid .sharp 627])).cost ?_
  have hb : K.g.Dom (q.book.loss .sharp (627+1)) (loss R) :=
    (q.book.growth .sharp (show _ ≤ 990 by decide)).trans e.rates
  rintro (i|_)
  · change K.g.Dom (_ * note p x i) (Opt.cap (loss R) p.ℓ i)
    by_cases hi : i.val < 2
    · simp only [SetUp.note_lot _ _ hi, Opt.cap, ite_eq_left hi, mul_one]
      exact hb
    · simp only [note, fee, Opt.cap, ite_eq_right hi]
      dominance +defeq only [hb, e.short x hx full i, e.b_floor x, e.ell]
  · change K.g.Dom (_ * 1) (loss R)
    dominance only [hb]

end Echo

public lemma Site.score (h : Site q R p l) (r : R = .interior)
    (full : q.book.full)
    (see : ∀ x y : ℋ (X 4), Ev (x ∈ p.dom) → K.Negl (y - p.host.y x) → Profile.sees y)
    {g : ℋ (X 4 → E)} {s : ℋ ℝ} (pf : Profile s g f) :
    Score R p s (f ∘ p.host.y - g ∘ p.host.y) := by
  obtain ⟨_, e⟩ := h.echo r see pf
  exact e.score full

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
