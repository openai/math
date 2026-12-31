module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Mass
public import OAI.Analysis.AsymptoticField.FrequencyBand
public import OAI.Analysis.AsymptoticField.Step
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Regularity for placements, momentum and time splices

* `Rig`: placement equipped for changes of coordinates. Its sea interval
  extends through a collar of a specified watch (time span).
* `Boat`: placement and momentum equipped for projection, giving
  mild regularity both of the push and of the self velocity
  (by `Play.projection`).
* `Print`: additional requirements for passage from real packets.
  `Shawl`s ("letter" and "voice") for momentum and self velocity:
  in particular, horizontal-angle width at fixed time. And stronger
  angle silence than in `Shawl` (self velocity quiet off active).
* `Piece`: Boat whose letter and voice have standard probe spectrum as well.
  Not requiring stronger silence.

We want to splice one piece to another through the overlap from meeting to
pivot, with a time-only weighted average. We show this preserves the
envelope properties of *both* the momentum and the self velocity. Hence
neither projecting nor interpolating the distinct watches and collars
has to change any of the horizontal widths in the relay.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {s : Scene} {p : Placement} {t : 𝓡} {k : PacketField}
variable [Params]

/-! ## Unpriced collars -/

section

namespace Scene

/-- Actual rough-chamber span. -/
abbrev rough (s : Scene) := s.showtime.toWatch
/-- Relay span. -/
abbrev deck (s : Scene) := s.g.toWatch
/-- Prefix of rough chamber. -/
abbrev warm (s : Scene) : Watch := ⟨s.enter, s.pivot⟩
/-- Meeting to pivot. -/
abbrev both (s : Scene) : Watch := ⟨s.meet, s.pivot⟩
/-- Meeting on. -/
abbrev tail (s : Scene) : Watch := ⟨s.meet, s.g.stop⟩
/-- Prefix of relay span. -/
abbrev early (s : Scene) : Watch := ⟨s.g.start, s.pivot⟩

end Scene

namespace Stagecraft

lemma warm_rough (h : Stagecraft s) : s.warm.span ⊆ s.rough.span :=
  Icc_subset_Icc le_rfl h.stop

lemma tail_rough (h : Stagecraft s) : s.tail.span ⊆ s.rough.span :=
  Icc_subset_Icc h.enter le_rfl

lemma early_deck (h : Stagecraft s) : s.early.span ⊆ s.deck.span :=
  Icc_subset_Icc le_rfl h.stop

lemma tail_deck (h : Stagecraft s) : s.tail.span ⊆ s.deck.span :=
  Icc_subset_Icc h.start le_rfl

lemma both_warm (h : Stagecraft s) : s.both.span ⊆ s.warm.span :=
  Icc_subset_Icc h.enter le_rfl

lemma both_early (h : Stagecraft s) : s.both.span ⊆ s.early.span :=
  Icc_subset_Icc h.start le_rfl

lemma both_tail (h : Stagecraft s) : s.both.span ⊆ s.tail.span :=
  Icc_subset_Icc le_rfl h.stop

lemma aft_tail (h : Stagecraft s) : s.aft ⊆ s.tail.span :=
  Icc_subset_Icc h.meet.le le_rfl

lemma warm (h : Stagecraft s) : Season (s.on s.warm) := ⟨h.enter.trans_lt h.meet, h.margin⟩

lemma rough (h : Stagecraft s) : Season (s.on s.rough) := ⟨h.warm.long.trans_le h.stop, h.margin⟩

lemma tail (h : Stagecraft s) : Season (s.on s.tail) := ⟨h.meet.trans_le h.stop, h.margin⟩

lemma early (h : Stagecraft s) : Season (s.on s.early) := ⟨h.start.trans_lt h.meet, h.margin⟩

lemma deck (h : Stagecraft s) : Season (s.on s.deck) := ⟨h.early.long.trans_le h.stop, h.margin⟩

end Stagecraft

variable {w w' : Watch} {b b' a a' : ℝ}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma symbol_watch {f : Pt → E} (h : (s.on w).Symbol b a f)
    (sub : w'.span ⊆ w.span) : (s.on w').Symbol b a f := by
  have i := w'.sea_subset sub (le_refl b)
  have j : (s.on w').labels b ⊆ (s.on w).labels b := prod_mono i subset_rfl
  obtain ⟨_, H⟩ := h.jet
  exact ⟨h.reg.mono j, ⟨_, fun _ hz => H _ (j hz)⟩,
    fun _ _ hz => h.periodic _ _ (j hz), fun _ ht => h.quiet _ (i ht)⟩

lemma play_watch (h : Play (s.on w) s.active p b a)
    (sub : w'.span ⊆ w.span) (hb : b ≤ b') (ha : a ≤ a') :
    Play (s.on w') s.active p b' a' := by
  have i := w'.sea_subset sub hb
  exact ⟨symbol_watch (h.Y.mono hb ha) sub, symbol_watch (h.F.mono hb ha) sub,
    symbol_watch (h.η.mono hb ha) sub, h.supported, fun β _ ht => h.jac β _ (i ht),
    fun _ hz => h.det _ ⟨i hz.1, hz.2⟩, fun β _ ht => h.inj β _ (i ht),
    fun _ ht => h.cost _ (sub ht)⟩

lemma play_ev (h : Play (s.on w) s.active p b a) :
    ∀ᶠ c in atTop, Play (s.on w) s.active p c c := by
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop a] with c i j
  exact play_watch h subset_rfl i j

/-- Placement through a collar. No length condition on watch. -/
structure Rig (s : Scene) (p : Placement) (w : Watch) : Prop extends Stagecraft s where
  play : ∀ᶠ b in atTop, Play (s.on w) s.active p b b

namespace Rig

lemma mono (r : Rig s p w) (sub : w'.span ⊆ w.span) : Rig s p w' :=
  ⟨r.toStagecraft, r.play.mono fun _ h => play_watch h sub le_rfl le_rfl⟩

lemma float (r : Rig s p w) (ht : t ∈ w.span) : Float s p t :=
  let ⟨_, h⟩ := r.play.exists
  h.float r.toStagecraft (w.span_subset_sea _ ht)

lemma Y (r : Rig s p w) : Shawl (s.on w) p.Y :=
  let ⟨_, h⟩ := r.play.exists; .of_symbol h.Y

lemma F (r : Rig s p w) : Shawl (s.on w) p.F :=
  let ⟨_, h⟩ := r.play.exists; .of_symbol h.F

lemma η (r : Rig s p w) : Shawl (s.on w) (fun z => p.η z.2) :=
  let ⟨_, h⟩ := r.play.exists; .of_symbol h.η

lemma supported (r : Rig s p w) : ∀ x ∈ s.g.W \ s.active, ∀ θ, p.η (x, θ) = 0 :=
  let ⟨_, h⟩ := r.play.exists; h.supported

lemma fcost (r : Rig s p w) (ht : t ∈ w.span) {x} (hx : x ∈ s.g.W) (θ) :
    ‖p.F (t, x, θ)‖ ≤ fee 878 :=
  let ⟨_, h⟩ := r.play.exists; (h.cost _ ht _ hx θ).1

lemma ecost (r : Rig s p w) (ht : t ∈ w.span) {x} (hx : x ∈ s.g.W) (θ) :
    ‖p.η (x, θ)‖ ≤ fee 878 :=
  let ⟨_, h⟩ := r.play.exists; (h.cost _ ht _ hx θ).2

end Rig

/-- Volume condition at a time. -/
def Full (s : Scene) (p : Placement) (t : 𝓡) : Prop :=
  ∀ x ∈ s.g.W, ∀ θ, (p.F (t, x, θ)).det = 1

omit [Params] in
lemma full_ev (h : ∀ z ∈ floorplan s (w.sea b), (p.F z).det = 1) :
    ∀ᶠ c in atTop, ∀ t ∈ w.sea c, Full s p t := by
  filter_upwards [eventually_ge_atTop b] with c i
  exact fun _ ht _ hx _ => h _ ⟨w.sea_anti i ht, hx, trivial⟩

namespace House

lemma rig (h : House s) : Rig s s.actual s.rough :=
  let ⟨_, _, j, _⟩ := h.enterPlay
  ⟨h.toStagecraft, play_ev j⟩

lemma rigDeck (h : House s) : Rig s s.virtual s.deck :=
  let ⟨_, _, j, _⟩ := h.replay
  ⟨h.toStagecraft, play_ev j⟩

lemma full_actual (h : House s) :
    ∀ᶠ b in atTop, ∀ t ∈ s.rough.sea b, Full s s.actual t :=
  let ⟨_, _, _, j⟩ := h.enterPlay
  full_ev j

lemma full_virtual (h : House s) :
    ∀ᶠ b in atTop, ∀ t ∈ s.deck.sea b, Full s s.virtual t :=
  let ⟨_, _, _, _, j⟩ := h.replay
  full_ev j

lemma full (h : House s) (ht : t ∈ s.rough.span) : Full s s.actual t :=
  let ⟨_, j⟩ := h.full_actual.exists
  j _ (s.rough.span_subset_sea _ ht)

lemma fullDeck (h : House s) (ht : t ∈ s.deck.span) : Full s s.virtual t :=
  let ⟨_, j⟩ := h.full_virtual.exists
  j _ (s.deck.span_subset_sea _ ht)

lemma agreeF (h : House s) (ht : t ∈ s.tail.span) {x} (hx : x ∈ s.active) (θ) :
    s.actual.F (t, x, θ) = s.virtual.F (t, x, θ) := by
  let β := θ - s.g.phase x
  have eq := (h.rig.float (h.tail_rough ht)).frame_congr
    (β := β) (γ := β) (h.rigDeck.float (h.tail_deck ht)) (h.inner hx)
    (mem_of_superset (h.active.1.mem_nhds hx) (fun _ hy => h.agree t ht _ hy _))
  simpa [cutAt, address, β] using eq

end House

end

/-! ## A placement and momentum over an unpriced collar -/

section

variable {w w' : Watch} {l : PacketField}

/-- Placement and supported label momentum on some collar with mild regularity. -/
structure Boat (s : Scene) (p : Placement) (w : Watch) (k : PacketField) : Prop
    extends Rig s p w where
  skiff : ∃ b, Mild k (floorplan s (w.sea b)) ∧ ∀ t ∈ w.sea b, Onboard s k t

namespace Boat

lemma mono (g : Boat s p w k) (sub : w'.span ⊆ w.span) : Boat s p w' k :=
  let ⟨b, r, h⟩ := g.skiff
  let i := w'.sea_subset sub (le_refl b)
  ⟨g.toRig.mono sub, _, r.mono (prod_mono i subset_rfl), fun t ht => h t (i ht)⟩

lemma jacket (g : Boat s p w k) :
    ∀ᶠ b in atTop, Mild k (floorplan s (w.sea b)) ∧
      ∀ t ∈ w.sea b, Still s p k t := by
  obtain ⟨a, r, h⟩ := g.skiff
  filter_upwards [g.play, eventually_ge_atTop a] with b f hb
  refine ⟨r.mono (prod_mono (w.sea_anti hb) subset_rfl), fun t ht =>
    ⟨f.float g.toStagecraft ht, r.reg.holdLeft (w.sea_anti hb ht), h t (w.sea_anti hb ht)⟩⟩

lemma still (g : Boat s p w k) (ht : t ∈ w.span) : Still s p k t :=
  let ⟨_, _, j⟩ := g.jacket.exists
  j _ (w.span_subset_sea _ ht)

lemma difference (g : Boat s p w k) (f : Boat s p w l) : Boat s p w (k - l) := by
  obtain ⟨b, h, i⟩ := (g.jacket.and f.jacket).exists
  exact ⟨g.toRig, b, h.1.sub i.1, fun t ht => ((h.2 t ht).difference (i.2 t ht)).onboard⟩

lemma wallet (g : Boat s p w k) : Mild k (floorplan s w.span) :=
  let ⟨_, r, _⟩ := g.skiff
  r.mono (prod_mono (w.span_subset_sea _) subset_rfl)

variable [NearlyInternal.ColKernelTheory]

lemma mass_reg (g : Boat s p w k) (β) : RegularOn (mass s p k β) (w.span ×ˢ univ) :=
  let ⟨_, f, m, h⟩ := (g.play.and g.jacket).exists
  ((f.projection g.toStagecraft m h).1 β).mono (prod_mono (w.span_subset_sea _) subset_rfl)

lemma vel_mild (g : Boat s p w k) :
    ∃ b, Mild (selfVel s p k) ((s.on w).labels b) :=
  let ⟨_, f, m, h⟩ := (g.play.and g.jacket).exists
  ⟨_, (f.projection g.toStagecraft m h).2⟩

lemma vel_reg (g : Boat s p w k) : RegularOn (selfVel s p k) (floorplan s w.span) :=
  let ⟨_, v⟩ := g.vel_mild
  v.reg.mono (prod_mono (w.span_subset_sea _) subset_rfl)

end Boat

lemma Rig.empty (r : Rig s p w) : Boat s p w 0 :=
  ⟨r, 0, .const 0, fun _ _ _ _ _ => rfl⟩

/-- Enough that support holds through the span: then extrapolate the zeros. -/
lemma Rig.from_span (r : Rig s p w) (season : Season (s.on w)) {b}
    (m : Mild k (floorplan s (w.sea b))) (h : ∀ t ∈ w.span, Onboard s k t) :
    Boat s p w k := by
  obtain ⟨a, sh, i⟩ := ((Shaded.eventually_of_mild season.long season.space m).and
    (eventually_ge_atTop b)).exists
  refine ⟨r, a, m.mono (prod_mono (w.sea_anti i) subset_rfl), fun t ht x hx θ => ?_⟩
  exact norm_le_zero_iff.mp (sh.bound ⟨hx.1, trivial⟩
    (fun t ht => norm_le_zero_iff.mpr (h t ht x hx θ)) t ht)

/-- Boats with horizontal-angle widths and silence even after projection. -/
structure Print (s : Scene) (p : Placement) (k : PacketField) : Prop
    extends Boat s p s.rough k where
  letter : Shawl s.showtime k
  voice : Shawl s.showtime (selfVel s p k)
  quiet : ∀ t ∈ s.rough.span, ∀ x ∈ s.g.W \ s.active, ∀ θ θ',
    selfVel s p k (t, x, θ) = selfVel s p k (t, x, θ')

end

/-! ## Symbol algebra over a collar -/

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {G : Type} {G₀ : ℕ → Type} [Model G G₀] [NormedAddCommGroup G] [NormedSpace 𝓡 G]
variable {g : Deck} {u v : Pt → E}

namespace Shawl

lemma eventually (h : Shawl g u) : ∀ᶠ b in atTop, Mild u (g.labels b) := by
  obtain ⟨b, j⟩ := h.mild
  exact (eventually_ge_atTop b).mono fun _ c => j.mono (g.labels_anti c)

lemma const (x : E) : Shawl g (fun _ => x) :=
  ⟨⟨0, .const _⟩, ⟨_, fun _ _ _ _ _ => .const _⟩,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

lemma zip {v : Pt → F} (h : Shawl g u) (k : Shawl g v)
    (φ : E → F → G)
    (hm : ∀ b, Mild u (g.labels b) → Mild v (g.labels b) →
      Mild (fun z => φ (u z) (v z)) (g.labels b))
    (j : ∀ A B, ∃ C, ∀ t x, JetBound hops (MovingDomain.freeze u t) x A →
      JetBound hops (MovingDomain.freeze v t) x B →
      JetBound hops (fun y => φ (MovingDomain.freeze u t y) (MovingDomain.freeze v t y)) x C) :
    Shawl g (fun z => φ (u z) (v z)) where
  mild := let ⟨_, a, b⟩ := (h.eventually.and k.eventually).exists; ⟨_, hm _ a b⟩
  jet := by
    obtain ⟨A, a⟩ := h.jet
    obtain ⟨B, b⟩ := k.jet
    obtain ⟨_, c⟩ := j A B
    exact ⟨_, fun t ht x hx θ => c t _ (a t ht x hx θ) (b t ht x hx θ)⟩
  periodic t ht x hx θ i := congrArg₂ φ (h.periodic t ht x hx θ i) (k.periodic t ht x hx θ i)
  quiet t ht x hx a b := congrArg₂ φ (h.quiet t ht x hx a b) (k.quiet t ht x hx a b)

lemma add [ModelVectorSpace E E₀] (h : Shawl g u) (k : Shawl g v) :
    Shawl g (fun z => u z + v z) :=
  h.zip k (· + ·) (fun _ a b => a.add b) (fun _ _ => ⟨_, fun _ _ a b => a.add b⟩)

lemma sub [ModelVectorSpace E E₀] (h : Shawl g u) (k : Shawl g v) :
    Shawl g (fun z => u z - v z) :=
  h.zip k (· - ·) (fun _ a b => a.sub b) (fun _ _ => ⟨_, fun _ _ a b => a.sub b⟩)

lemma mulVec {u : Pt → AsymptoticMatrix3} {v : PacketField} (h : Shawl g u) (k : Shawl g v) :
    Shawl g (fun z => u z *ᵥ v z) :=
  h.zip k (· *ᵥ ·) (fun _ a b => a.mulVec b) (fun _ _ => ⟨_, fun _ _ a b => a.mulVec b⟩)

lemma transpose {u : Pt → AsymptoticMatrix3} (h : Shawl g u) : Shawl g (fun z => (u z).transpose) :=
  h.zip h (fun x _ => x.transpose) (fun _ a _ => a.transpose)
    (fun _ _ => ⟨_, fun _ _ a _ => a.transpose⟩)

lemma adjugate {u : Pt → AsymptoticMatrix3} (h : Shawl g u) : Shawl g (fun z => (u z).adjugate) :=
  h.zip h (fun x _ => x.adjugate) (fun _ a _ => a.adjugate)
    (fun _ _ => ⟨_, fun _ _ a _ => a.adjugate⟩)

lemma span_congr (h : Shawl g u) (o : IsOpen g.W)
    (mild : ∃ b, Mild v (g.labels b))
    (eq : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ, v (t, x, θ) = u (t, x, θ)) :
    Shawl g v where
  mild := mild
  periodic t ht x hx θ i := by rw [eq t ht x hx, eq t ht x hx, h.periodic t ht x hx]
  quiet t ht x hx a b := by rw [eq t ht x hx.1, eq t ht x hx.1, h.quiet t ht x hx a b]
  jet := by
    obtain ⟨_, a⟩ := h.jet
    exact ⟨_, fun t ht x hx θ => (a t ht x hx θ).congr (mem_of_superset
      ((o.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩) (fun _ hy => eq t ht _ hy.1 _))⟩

lemma watch {s : Scene} {w w' : Watch} (h : Shawl (s.on w) u) (sub : w'.span ⊆ w.span) :
    Shawl (s.on w') u where
  mild :=
    let ⟨_, j⟩ := h.mild
    ⟨_, j.mono (prod_mono (w'.sea_subset sub le_rfl) subset_rfl)⟩
  jet := let ⟨_, j⟩ := h.jet; ⟨_, fun _ ht => j _ (sub ht)⟩
  periodic _ ht := h.periodic _ (sub ht)
  quiet _ ht := h.quiet _ (sub ht)

end Shawl

namespace Hem

variable {a b : PacketField}

lemma zero : Hem g 0 := ⟨.const 0, fun _ _ _ _ _ _ => StdBandR.const 0⟩

lemma span_congr (h : Hem g a) (o : IsOpen g.W)
    (mild : ∃ c, Mild b (g.labels c))
    (eq : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ, b (t, x, θ) = a (t, x, θ)) :
    Hem g b where
  toShawl := h.toShawl.span_congr o mild eq
  tame t ht x hx θ i := by
    simpa only [Deck.cycle, eq t ht x hx] using h.tame t ht x hx θ i

lemma watch {s : Scene} {w w' : Watch} (h : Hem (s.on w) a) (sub : w'.span ⊆ w.span) :
    Hem (s.on w') a :=
  ⟨h.toShawl.watch sub, fun _ ht => h.tame _ (sub ht)⟩

lemma add (h : Hem g a) (k : Hem g b) : Hem g (a + b) :=
  ⟨h.toShawl.add k.toShawl,
    fun t ht x hx θ i => StdBandR.add (h.tame t ht x hx θ i) (k.tame t ht x hx θ i)⟩

lemma sub (h : Hem g a) (k : Hem g b) : Hem g (a - b) :=
  ⟨h.toShawl.sub k.toShawl,
    fun t ht x hx θ i => StdBandR.sub (h.tame t ht x hx θ i) (k.tame t ht x hx θ i)⟩

end Hem

omit [Params] in
lemma band_mulVec {A : 𝓡 → AsymptoticMatrix3} {v : 𝓡 → AsymptoticVector3}
    (h : ∀ i j, StdBandR (fun ξ => A ξ i j)) (k : ∀ i, StdBandR (fun ξ => v ξ i)) (i) :
    StdBandR (fun ξ => (A ξ *ᵥ v ξ) i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have m j := StdBandR.mul (h i j) (k j)
  exact StdBandR.add (StdBandR.add (m _) (m _)) (m _)

omit [Params] in
lemma band_adj {A : 𝓡 → AsymptoticMatrix3}
    (h : ∀ i j, StdBandR (fun ξ => A ξ i j)) (i j) :
    StdBandR (fun ξ => (A ξ).adjugate i j) := by
  simp only [adjugate_entry]
  exact StdBandR.sub (StdBandR.mul (h _ _) (h _ _)) (StdBandR.mul (h _ _) (h _ _))

end

/-! ## Season-local time cutoffs -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [ModelVectorSpace Y Y₀]

section
omit [Params]

lemma Modest.scale {f : X → Y} {U} (h : Modest f U) (c : 𝓡) :
    Modest (fun x => c • f x) U := by
  obtain ⟨_, _, r, j⟩ := h.size
  exact ⟨(RegularOn.const _).smul h.reg, _, _, r, fun x hx => (j x hx).const_smul _⟩

lemma Mild.union [ModelVectorSpace X X₀] {f : X → Y} {U V}
    (h : Mild f U) (g : Mild f V) (a : OpenRep U) (b : OpenRep V) : Mild f (U ∪ V) := by
  obtain ⟨A, _, r, H⟩ := h.size
  obtain ⟨B, _, s, G⟩ := g.size
  refine ⟨h.reg.union g.reg a b, max A B, _, lt_min r s, ?_⟩
  rintro x (hx | hx)
  · exact ((H x hx).mono_set (cdome_sub (min_le_left ..))).mono (le_max_left ..)
  · exact ((G x hx).mono_set (cdome_sub (min_le_right ..))).mono (le_max_right ..)

end

/-- A scalar cutoff for applying a source on watch w
when working towards a longer watch r. -/
structure Cuff (r w : Watch) (a : 𝓡 → 𝓡) : Prop where
  mild : Mild a univ
  norm : ∀ t, ‖a t‖ ≤ 1
  support : ∀ t ∈ r.span, a t ≠ 0 → t ∈ w.span
  collar : ∃ T, OpenRep T ∧ (∀ t ∈ T, a t = 0) ∧ ∀ b, r.sea b ⊆ w.sea b ∪ T

/-- Scale on each slice. -/
abbrev tack (a : 𝓡 → 𝓡) (f : Pt → Y) (z : Pt) := a z.1 • f z

variable {r w : Watch} {a : 𝓡 → 𝓡}

/-- A cutoff time by time can extend a shawl to the longer watch.
Only the extension of the mild bound involves actual cutting and
pasting. Slice properties follow directly. -/
lemma Cuff.shawl (c : Cuff r w a) (g : Stagecraft s)
    {f : Pt → Y} (h : Shawl (s.on w) f) :
    Shawl (s.on r) (tack a f) where
  mild := by
    obtain ⟨b, j⟩ := h.mild
    obtain ⟨T, o, e, i⟩ := c.collar
    have z : Mild (tack a f) (T ×ˢ univ) := by
      refine (Mild.const 0).congr (o.isOpen.prod isOpen_univ) ?_
      intro z hz
      rw [tack, e _ hz.1, zero_smul]
    refine ⟨b, (((c.mild.comp Modest.id.fst (mapsTo_univ ..)).smul j).union z
      ((sea_openRep w b).prod (g.space.prod .univ)) (o.prod .univ)).mono ?_⟩
    intro y hy
    rcases i b hy.1 with l | r
    · exact Or.inl ⟨l, hy.2⟩
    · exact Or.inr ⟨r, trivial⟩
  jet := by
    obtain ⟨C, j⟩ := h.jet
    refine ⟨max 0 C, fun t ht x hx θ => ?_⟩
    unfold tack MovingDomain.freeze
    by_cases hz : a t = 0
    · simp only [hz, zero_smul]
      exact (JetBound.const _).mono (norm_zero.trans_le (le_max_left ..))
    have k := j t (c.support t ht hz) x hx θ
    exact ((JetBound.const _).smul k).mono
      ((mul_le_of_le_one_left k.nonneg (c.norm t)).trans (le_max_right ..))
  periodic t ht x hx θ i := by
    by_cases hz : a t = 0
    · simp [tack, hz]
    exact congrArg (a t • ·) (h.periodic t (c.support t ht hz) x hx θ i)
  quiet t ht x hx θ η := by
    by_cases hz : a t = 0
    · simp [tack, hz]
    exact congrArg (a t • ·) (h.quiet t (c.support t ht hz) x hx θ η)

lemma Cuff.hem (c : Cuff r w a) (g : Stagecraft s)
    (h : Hem (s.on w) k) : Hem (s.on r) (tack a k) where
  toShawl := c.shawl g h.toShawl
  tame t ht x hx θ i := by
    by_cases hz : a t = 0
    · simp only [Deck.cycle, tack, hz, zero_smul, Pi.zero_apply]
      exact StdBandR.const 0
    exact StdBandR.mul (StdBandR.const (a t)) (h.tame t (c.support t ht hz) x hx θ i)

/-- Transition from meeting to pivot. -/
def rise (s : Scene) (t : 𝓡) :=
  cstep ((s.pivot - s.meet)⁻¹ • (t - s.meet))

abbrev fall (s : Scene) (t : 𝓡) := 1 - rise s t

omit [Params] in
lemma rise_mild (s : Scene) : Mild (rise s) univ := by
  have h : Mild cstep univ :=
    ⟨regular_cstep, _, _, one_pos, fun t _ => cjet_cstep t⟩
  exact h.comp ((Modest.id.sub (.const _)).scale _) (mapsTo_univ ..)

omit [Params] in
lemma rise_norm (s : Scene) (t) : ‖rise s t‖ ≤ 1 :=
  (cjet_cstep _).norm

lemma Stagecraft.low (g : Stagecraft s) (ht : t ≤ s.meet) : rise s t = 0 := by
  refine cstep_zero_of_nonpos ?_
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (sub_pos.mpr g.meet)).le
    (sub_nonpos.mpr ht)

lemma Stagecraft.high (g : Stagecraft s) (ht : s.pivot ≤ t) : rise s t = 1 := by
  refine cstep_one_of_one_le ?_
  rw [smul_eq_mul, le_inv_mul_iff₀ (sub_pos.mpr g.meet), mul_one]
  exact sub_le_sub_right ht _

lemma Stagecraft.rising (g : Stagecraft s) : Cuff s.deck s.tail (rise s) where
  mild := rise_mild s
  norm := rise_norm s
  support t ht n := ⟨(lt_of_not_ge (mt g.low n)).le, ht.2⟩
  collar := by
    refine ⟨Iio s.meet, .Iio _, fun _ ht => g.low (le_of_lt ht), fun b t ht => ?_⟩
    by_cases l : t < s.meet
    · exact Or.inr l
    exact Or.inl ((sea_fringe g.tail.long.le b t).mpr
      ⟨Fringe.le (not_lt.mp l), ((sea_fringe g.deck.long.le b t).mp ht).2⟩)

lemma Stagecraft.falling (g : Stagecraft s) : Cuff s.deck s.early (fall s) where
  mild := (Mild.const _).sub (rise_mild s)
  norm t := um_sub norm_one.le (rise_norm _ _)
  support t ht n := ⟨ht.1, le_of_not_gt fun gt => n (by rw [fall, g.high gt.le, sub_self])⟩
  collar := by
    refine ⟨Ioi s.pivot, .Ioi _, fun t ht => ?_, fun b t ht => ?_⟩
    · rw [fall, g.high (le_of_lt ht), sub_self]
    by_cases l : s.pivot < t
    · exact Or.inr l
    exact Or.inl ((sea_fringe g.early.long.le b t).mpr
      ⟨((sea_fringe g.deck.long.le b t).mp ht).1, Fringe.le (not_lt.mp l)⟩)

end

/-! ## Splicing across a watch -/

variable {w w' : Watch} {l : PacketField}

/-- Through one piece: momentum and self velocity with low-mode envelopes. -/
structure Piece (s : Scene) (p : Placement) (w : Watch) (k : PacketField) : Prop
    extends Boat s p w k where
  letter : Hem (s.on w) k
  voice : Hem (s.on w) (selfVel s p k)

lemma Invitation.Script.piece {w : Watch} (r : Rig s s.virtual w)
    (h : Script s w.start w.stop k) : Piece s s.virtual w k := by
  obtain ⟨b, _, f, g, a⟩ := h
  exact ⟨⟨r, b, symbol_mild f.toSymbol, a⟩, .of_vector f, .of_vector g⟩

variable [NearlyInternal.ColKernelTheory]

lemma Rig.empty_piece (r : Rig s p w) : Piece s p w 0 :=
  ⟨r.empty, .zero, by rw [vel_zero]; exact Hem.zero⟩

namespace Piece

lemma difference (f : Piece s p w k) (g : Piece s p w l) : Piece s p w (k - l) :=
  let b := f.toBoat.difference g.toBoat
  ⟨b, f.letter.sub g.letter,
    (f.voice.sub g.voice).span_congr f.room.1 b.vel_mild fun _ ht x _ θ =>
      (f.still ht).vel_sub (g.still ht) x θ⟩

lemma sum (f : Piece s p w k) (g : Piece s p w l) : Piece s p w (k + l) := by
  simpa only [zero_sub, sub_neg_eq_add] using
    f.difference (f.toRig.empty_piece.difference g)

end Piece

/-- A cutoff time by time can extend a piece. The key is preserving
widths and spectral properties of the self velocity: these are pure
slice properties, and mildness is automatic by projection. -/
lemma Cuff.pulled {a} (c : Cuff w' w a) (f : Piece s p w k)
    (r : Rig s p w') (season : Season (s.on w')) :
    Piece s p w' (tack a k) := by
  have lettr := c.hem f.toStagecraft f.letter
  have b : Boat s p w' (tack a k) := by
    obtain ⟨_, m⟩ := lettr.mild
    refine r.from_span season m (fun t ht x hx θ => ?_)
    by_cases hz : a t = 0
    · simp [tack, hz]
    rw [tack, (f.still (c.support t ht hz)).onboard x hx θ, smul_zero]

  refine ⟨b, lettr, (c.hem f.toStagecraft f.voice).span_congr f.room.1 b.vel_mild ?_⟩
  intro t ht x _ θ
  have e := (b.float ht).vel_congr (k := tack a k) (l := a t • k) (fun _ _ _ => rfl) x θ
  rw [e, tack]
  by_cases hz : a t = 0
  · rw [hz, zero_smul, vel_zero, Pi.zero_apply, zero_smul]
  · exact (f.still (c.support t ht hz)).vel_smul _ x θ

/-- Transition blend. -/
def splice (s : Scene) (k l : PacketField) :=
  tack (fall s) k + tack (rise s) l

lemma Piece.splice_piece (r : Rig s p s.deck)
    (f : Piece s p s.early k) (g : Piece s p s.tail l) :
    Piece s p s.deck (splice s k l) :=
  (r.falling.pulled f r r.deck).sum (r.rising.pulled g r r.deck)

omit [Params] [NearlyInternal.ColKernelTheory] in
lemma splice_eq (k l : PacketField) (x θ) :
    splice s k l (t, x, θ) = k (t, x, θ) + rise s t • (l (t, x, θ) - k (t, x, θ)) := by
  rw [splice, Pi.add_apply, tack, tack, fall, sub_smul, one_smul, smul_sub]
  abel

omit [NearlyInternal.ColKernelTheory] in
lemma splice_aft (h : Stagecraft s) (ht : t ∈ s.aft) (k l : PacketField) (x θ) :
    splice s k l (t, x, θ) = l (t, x, θ) := by
  rw [splice_eq, h.high ht.1, one_smul, add_sub_cancel]

lemma splice_vel (f : Boat s p s.early k) (g : Boat s p s.tail l)
    (ht : t ∈ s.early.span) (x θ) :
    selfVel s p (splice s k l) (t, x, θ) = selfVel s p k (t, x, θ) +
      rise s t • (selfVel s p l (t, x, θ) - selfVel s p k (t, x, θ)) := by
  have a := f.still ht
  rw [(a.vel_congr (l := k + rise s t • (l - k)) (fun _ _ _ => splice_eq ..))]
  by_cases hz : rise s t = 0
  · simp only [hz, zero_smul, add_zero]
  have b := g.still (f.rising.support _ (f.early_deck ht) hz)
  rw [a.vel_add ((b.difference a).smul _), (b.difference a).vel_smul, b.vel_sub a]

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
