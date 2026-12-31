module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayLicense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.ArrayGauges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# E stride: validation using the G bank

When an oscillator or complex/real multiplier is implemented by scalar
seat hops, we will use a compatibility check with each of the slot
scans. But even with complete control of yaw weathering and all the
scan tests it is not automatic that the reprinted field is suitable
for cold row reuse; this is an obstacle in activation.

Here is the argument for hops in E-active slots, with the additional
locality-with-multiplier feature in mixed slots. In idle:
* Localize in spacetime by a continuous micro-box decomposition after
  fixing an adjusted yaw parameter.
* In each micro-box, after E slot extraction, the nonblank modes have
  block credentials: one scalar multiplier and optional mask price.
* The blank block sees only the wage of the signal.

This way one does not need recombination mode by mode (nor control
of off-lattice data).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Aurora Place
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Zoom] [Size] {b : Book}

namespace Office

variable (o : Office b) (s : Show o.toJar) (τ : Season)
open G.Lyre
open G.Reel (mode)

/-- Reduction of weather through the lit region to broad scopes. -/
def Broad : Prop :=
  ∀ ⦃sc⦄, sc ∈ o.scopes s τ → ∀ ⦃d⦄, s.ZoomPose sc d →
  (∃ t ∈ delta, b.Lit (d t).2.2) →
    ∃ w : Widths, w.Moderate b s.x ∧ b.blank ≤ w.x ∧ b.blank ≤ w.time ∧ w.scope b = sc

/-- Block credential in denominator notation. -/
def Bill (v : Film b.page) (k : Spool b.page) : Prop :=
  ∃ z, o.good s τ z ∧ ∃ p, o.Cool s τ p ∧
  ∃ i, (∀ h, i = some h → h ∉ (gh k).pegs) ∧
    ∀ r, CartInt r → Cipher.Alike (gh r) (gh k) →
      mode v r = (mden i (gh r))⁻¹ • (p * mode z r)

/-- The block principle for offices, supplied from a wharf. -/
structure Clearing : Prop where
  play {z} : o.good s τ z → ∀ {k}, CartInt k → k ≠ 0 → mode z k ≠ 0 → (gh k).play
  clear {v} : Lifts v → (∀ a X, PeriodicZ fun k => v (a, k, X)) →
    (∀ k, CartInt k → mode v k ≠ 0 → o.Bill s τ v k) → o.good s τ v

variable {o s τ} [Socket]

/-- First build the output and check day regularity. -/
theorem reprint_role [ArcTheory] [FourierTheory]
    (admission : s.Admission)
    {y} (source : s.canvas.Holds y)
    {r h} (role : Role s r h)
    (absorb : ∀ d l, CartInt l → l.1 = 0 → h.run (seat y) d l = 0)
    (lift : LiftsOn (Function.uncurry (h.run (seat y))) {p | CartInt p.2})
    (loop : ∀ l, CartInt l → ∀ a X, PeriodicZ fun θ => h.run (seat y) (a, θ, X) l) :
    ∃ z, s.canvas.Holds z ∧
      (∀ d l, CartInt l → seat z d l = h.run (seat y) d l) ∧
      ∀ d l, CartInt l → seat z d l ≠ 0 → b.Lit d.2.2 := by
  let v := h.run (seat y)
  have support d l (hl : CartInt l) (nz : v d l ≠ 0) : b.Lit d.2.2 ∧ s.Admits d l := by
    have c := (role.carries hl (left_ne_zero_of_mul nz)
      (source.carries hl (right_ne_zero_of_mul nz))).1
    obtain ⟨_, _, _, entry⟩ := c.entry (fun g => nz (absorb d l hl g))
    exact ⟨entry.lit, c⟩
  have tunes p (hp : p ∈ s.canvas.scans) : p.Tunes fun _ => v :=
    (role.safe hp).tunes (fun _ _ _ _ => source.carries) (fun _ m _ => source.tunes m)
  have regular : Tray.Regular s.canvas.w v := by
    refine ⟨lift, fun {l} hl => admission.payable.wide l ?_ (fun d => support d l hl) ?_,
      loop _, fun hl n => admission.affordable.price (support _ _ hl n).2⟩
    · exact lift.comp (LiftsOn.id.pair (.const l)) (fun _ _ => hl)
    · intro d pose
      exact tunes (s.motion d) (.inl ⟨d, ⟨_, rfl, pose⟩, rfl⟩) l hl
  refine ⟨printFilm v, .prints (fun _ => admission.payable.canvas.scans) regular
    (fun d l hl n => (support d l hl n).2) tunes ?_,
    fun d _ => regular.seat_print d, ?_⟩
  · intro X dark a θ θ' l hl
    have dry u : v (a, u, X) l = 0 :=
      not_ne_iff.mp fun n => dark (support _ _ hl n).1
    rw [dry, dry]
  · intro d l hl; rw [regular.seat_print d hl]
    exact fun n => (support d l hl n).1

/-- Setting for cold row reuse. -/
structure Stride (o : Office b) (s : Show o.toJar) (τ : Season)
    (r : Ret) (h : Hop b.page) (y z : Film b.page) : Prop where
  tart : o.Tart s τ
  broad : o.Broad s τ
  clearing : o.Clearing s τ
  idle : s.program.stage = .idle
  role : Role s r h
  src : o.space s τ y
  tgt : s.canvas.Holds z
  formula (d l) : CartInt l → seat z d l = h.run (seat y) d l
  lit (d l) : CartInt l → seat z d l ≠ 0 → b.Lit d.2.2

namespace Stride

variable {r : Ret} {h : Hop b.page} {y z : Film b.page}
  (c : o.Stride s τ r h y z) {e : Code b.page K}

include c

/-- Weather in broad scopes for the G-zero slots. -/
theorem wage [ArcTheory] [FourierTheory] [IntegrationTheory]
    (he : CartInt e) :
    o.Wage s τ z e := by
  intro sc hsc d pose
  have hi : CartInt (e, (0 : G.Head.Score b.page K)) := cartInt_prod.mpr ⟨he, .zero⟩
  by_cases touch : ∃ t ∈ delta, b.Lit (d t).2.2
  swap
  · refine (Arc.const 0).congr (fun t ht => ?_)
    have : seat z (d t) (e, 0) = 0 :=
      not_ne_iff.mp fun nz => touch ⟨t, ht, c.lit _ _ hi nz⟩
    rw [this, mul_zero]
  obtain ⟨w, m, x, t, rfl⟩ := c.broad hsc pose touch
  have p : s.motion d ∈ s.motions {w.scope b} := ⟨d, ⟨_, rfl, pose⟩, rfl⟩
  obtain ⟨_, ⟨u, ⟨_, rfl, k⟩, rfl⟩, _, a, ha, f⟩ := c.role.broad w m x t p _ hi
  change Arc a at ha
  refine (ha.mul (c.tart.wage c.src he hsc k)).congr (fun t ht => ?_)
  rw [c.formula _ _ hi]
  exact (f t ht (seat y) (fun _ _ => c.src.1.carries)).symm

theorem local_slot (d) {l : Label b.page} (hl : CartInt l) (n : l.2 ≠ 0) :
    seat z d l = h.mul d l * seat y d l := by
  rw [c.formula _ _ hl, Hop.run]
  by_cases u : h.mul d l = 0
  · rw [u, zero_mul, zero_mul]
  have k := fun v => (c.role.mixed c.idle).local' hl u v n
  by_cases g : seat y (h.back d l) l ≠ 0
  · rw [k (.inl (c.src.1.carries hl g))]
  by_cases f : seat y d l ≠ 0
  · rw [k (.inr (c.src.1.carries hl f))]
  rw [not_ne_iff.mp g, not_ne_iff.mp f]

variable [FourierTheory] [IntegrationTheory]

variable {ξ : K} {k : Spool b.page}

local notation "row" => Brush.row (brush o s τ)
open scoped Classical

omit c in
theorem read_mode {v} (g : s.canvas.Holds v) (hk : CartInt k) (a X) :
    mode (row v e ξ) k (a, X) =
      if eh k = 0 ∧ chi k = 0 then
        s.dyeE (o.ring a ξ X) e * seat v (o.ring a ξ X) (e, gh k)
      else 0 := by
  obtain ⟨i, _, t⟩ := cartInt_decode.mp hk
  exact (o.brush s τ).mode_row g.regular.width.lifts e ξ a X i t

omit c in
theorem read_slot {v} (g : s.canvas.Holds v) (hk : CartInt k) {a X}
    (nz : mode (row v e ξ) k (a, X) ≠ 0) :
    seat v (o.ring a ξ X) (e, gh k) ≠ 0 ∧ (k ≠ 0 → gh k ≠ 0) := by
  rw [read_mode g hk] at nz
  split at nz; swap; · contradiction
  rename_i ok
  refine ⟨right_ne_zero_of_mul nz, fun n d => n ?_⟩
  calc
    _ = enc (eh k) (gh k) (chi k) := (enc_decode k).symm
    _ = 0 := by rw [ok.1, ok.2, d, enc_zero]

theorem local_mode (he : CartInt e) (hk : CartInt k) (n : gh k ≠ 0) (a X) :
    mode (row z e ξ) k (a, X) =
      h.mul (o.ring a ξ X) (e, gh k) * mode (row y e ξ) k (a, X) := by
  have l : CartInt (e, gh k) := cartInt_prod.mpr ⟨he, (cartInt_decode.mp hk).2.1⟩
  rw [read_mode c.tgt hk, read_mode c.src.1 hk, c.local_slot _ l n]
  split
  · exact mul_left_comm ..
  · rw [mul_zero]

/-- No unpriced silent nonzero modes: a sounding mixed slot witnesses
an active source mode, hence by the source credentials its G score plays. -/
theorem play (he : CartInt e) (hk : CartInt k) (nk : k ≠ 0) {a X}
    (nz : mode (row z e ξ) k (a, X) ≠ 0) :
    (gh k).play := by
  rw [c.local_mode he hk ((read_slot c.tgt hk nz).2 nk)] at nz
  exact c.clearing.play (c.src.2 c.idle e he ξ) hk nk
    (Function.ne_iff.mpr ⟨_, right_ne_zero_of_mul nz⟩)

section
omit c [Socket] [Size] [FourierTheory] [IntegrationTheory]
variable {m : Menu}
open G.Head

theorem plays_iff (g : G.Head.Score m K) : g.play ↔ ∃ h, (g h).play := by
  simp only [Score.play, Score.pegs, Score.masks, decide_eq_true_eq,
    Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, Row.play,
    Bool.or_eq_true, exists_or]

theorem same_play {g u : G.Head.Score m K} (a : Cipher.Alike g u) :
    g.play ↔ u.play := by
  simp only [plays_iff, a.play]

theorem same {g u : G.Head.Score m K} (a : Cipher.Alike g u)
    (p : u.play) : Same u g ∧ g ≠ 0 := by
  have w := (same_play a).mpr p
  refine ⟨⟨fun h => (a.knots h).symm, fun _ => a.anchor.symm, w⟩, ?_⟩
  intro e
  rw [e, G.Head.Score.play_zero] at w
  contradiction
end

/-! ## Localize in spacetime -/

variable {β : K4 → KC}

def spot {m : Menu} (β : K4 → KC) (v : Film m) : Film m :=
  fun q => β q.2.2 * v q

omit c [Socket] [FourierTheory] [IntegrationTheory] in
theorem spot_mode {m : Menu} (β : K4 → KC) (v : Film m) (k a X) :
    mode (spot β v) k (a, X) = β X * mode v k (a, X) :=
  fourierCoeffZ_smul (β X) (fun j => v (a, j, X)) k

theorem blank_bill [ArcTheory] (cut : o.Cutout s τ β) (he : CartInt e) (ξ) :
    o.Bill s τ (spot β (row z e ξ)) 0 := by
  have cool := c.tart.ink_cool c.idle c.tgt he (c.wage he) ξ
  refine ⟨_, c.tart.blank c.idle cool, _, cut.cool, none, by simp, fun k hk alike => ?_⟩
  rw [show mden none (gh k) = 1 from rfl, inv_one, one_smul]
  ext1 ⟨a, X⟩
  rw [spot_mode]
  change β X * _ = β X * fourierCoeffZ (fun _ => o.ink s z e ξ (a, X)) k
  congr 1
  rw [fourierCoeffZ_const _ hk]
  split
  · subst k
    exact (c.tart.ink_eq_mode c.tgt.regular.width.lifts ..).symm
  · rename_i nk
    by_contra nz
    have g := (same_play alike).mp (c.play he hk nk nz)
    rw [gh_zero, G.Head.Score.play_zero] at g
    contradiction

theorem active_bill (cut : o.Cutout s τ β) (he : CartInt e)
    (hk : CartInt k) (nk : k ≠ 0) (fires : mode (spot β (row z e ξ)) k ≠ 0) :
    o.Bill s τ (spot β (row z e ξ)) k := by
  obtain ⟨⟨a, X⟩, u⟩ := Function.ne_iff.mp fires
  rw [spot_mode] at u
  have nz := right_ne_zero_of_mul u
  have live := left_ne_zero_of_mul u
  have slot := read_slot c.tgt hk nz
  have plays := c.play he hk nk nz
  -- Choose the quote here; it will work for the whole block.
  have lat : CartInt (e, gh k) := cartInt_prod.mpr ⟨he, (cartInt_decode.mp hk).2.1⟩
  obtain ⟨i, p, g, peg, q⟩ := (c.role.mixed c.idle).glaze lat (slot.2 nk) plays
    (c.tgt.carries lat slot.1)
  refine ⟨_, c.src.2 c.idle e he ξ, _, cut.glaze live g, i, ?_, fun k' hk' alike => ?_⟩
  · intro j ij
    rcases peg with rfl|⟨eq, _⟩
    · contradiction
    · change (gh k).pegs = ∅ at eq
      simp [eq]
  obtain ⟨sameness, n⟩ := same alike plays
  ext1 ⟨a', Y⟩
  rw [spot_mode, c.local_mode he hk' n]
  change _ = (mden i (gh k'))⁻¹ * ((β Y * p (a', Y)) * mode (row y e ξ) k' (a', Y))
  by_cases d : β Y = 0
  · rw [d]; simp only [zero_mul, mul_zero]
  by_cases e' : mode (row y e ξ) k' (a', Y) = 0
  · rw [e']; simp only [mul_zero]
  have beat : o.beat (o.ring a' ξ Y) = o.beat (o.ring a ξ X) := by
    simp only [Jar.beat, Jar.ring, sub_add_cancel]
  have ik := (cartInt_decode.mp hk').2.1
  have rate : h.mul (o.ring a' ξ Y) (e, gh k') = (mden i (gh k'))⁻¹ * p (a', Y) :=
    q _ ik sameness _ beat (cut.diameter live d)
      (c.src.1.carries (cartInt_prod.mpr ⟨he, ik⟩) (read_slot c.src.1 hk' e').1)
  rw [rate, mul_assoc, mul_assoc]
  exact mul_left_comm ..

theorem good [ArcTheory] (he : CartInt e) (ξ) : o.good s τ (row z e ξ) := by
  have lift := (c.tart.brush c.idle).lifts_row c.tgt he ξ
  apply c.tart.patch c.idle lift
  · intro a k X nz
    change s.dyeE (o.ring a ξ X) e * slotE z (o.ring a ξ X) e (gh k) ≠ 0 at nz
    obtain ⟨g, ig, u⟩ := exists_seat_of_slotE c.tgt.regular.width.lifts c.tgt.regular.loop
      (right_ne_zero_of_mul nz)
    exact c.lit (o.ring a ξ X) (e, g) (cartInt_prod.mpr ⟨he, ig⟩) u
  intro β cut
  apply c.clearing.clear
  · exact ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post cut.cool.1.lifts).mul lift
  · intro a X j k hk
    exact congrArg (β X * ·)
      ((o.brush s τ).periodic_row c.tgt.regular.loop e ξ a X j k hk)
  · intro k hk fires
    by_cases n : k = 0
    · subst k; exact c.blank_bill cut he ξ
    · exact c.active_bill cut he hk n fires
end Stride

/-- Reprint and recover the cold row credentials if needed. -/
theorem Tart.stride [ArcTheory] [FourierTheory] [IntegrationTheory]
    (tart : o.Tart s τ) (admission : s.Admission)
    (broad : o.Broad s τ)
    (clearing : o.Clearing s τ)
    {y} (source : o.space s τ y)
    {r h} (role : Role s r h)
    (absorb : ∀ d l, CartInt l → l.1 = 0 → h.run (seat y) d l = 0)
    (lift : LiftsOn (Function.uncurry (h.run (seat y))) {p | CartInt p.2})
    (loop : ∀ l, CartInt l → ∀ a X, PeriodicZ fun θ => h.run (seat y) (a, θ, X) l) :
    ∃ z, o.space s τ z ∧ ∀ d l, CartInt l → seat z d l = h.run (seat y) d l := by
  obtain ⟨z, tgt, eq, lit⟩ := reprint_role admission source.1 role absorb lift loop
  refine ⟨z, ⟨tgt, fun idle e he ξ => ?_⟩, eq⟩
  have c : o.Stride s τ r h y z :=
    ⟨tart, broad, clearing, idle, role, source, tgt, eq, lit⟩
  exact c.good he ξ
end Office

/-! ## Setup and era deployment -/

namespace Licensing

section
omit [Size]

theorem dyeG_zero (j : Jar b) (d) : j.dyeG d 0 = 1 := by
  have hz (x) : (0 : G.Head.Score b.page K).hard x = 0 := rfl
  have mz (x) : (0 : G.Head.Score b.page K).mask x = 0 := rfl
  simp [Jar.dyeG, G.Head.Roll.tone, G.Head.Score.active, G.Head.Score.masks, hz, mz]

theorem echo_add {a : Atlas b} (s : Program a) (c j y z q) :
    s.echo c j (y + z) q = s.echo c j y q + s.echo c j z q := by
  unfold Program.echo
  split
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by rw [← add_mul, sub_add_sub_comm]; rfl)
  · rw [add_zero]

theorem fee_add {a : Atlas b} (s : Program a) (c j e g x p) :
    s.wage c j (e + g) x p = s.wage c j e x p + s.wage c j g x p := by
  simp only [Program.wage, Atlas.theme, Atlas.note, Prod.fst_add, Pi.add_apply,
    add_dotProduct, Finset.sum_add_distrib, echo_add, mul_add]
  exact add_add_add_comm ..

theorem wage_add {j : Jar b} (s : Show j) (d e g) :
    s.wage d (e + g) = s.wage d e + s.wage d g := by
  unfold Show.wage
  split
  · exact fee_add ..
  · rw [add_zero]

theorem dyeE_zero {j : Jar b} (s : Show j) (d) :
    s.dyeE d 0 = 1 := by
  have e := wage_add s d 0 0
  rw [add_zero] at e
  rw [Show.dyeE, add_eq_left.mp e.symm, neg_zero, KC.phase_zero]

theorem dyeE_add {j : Jar b} (s : Show j) (d e g) :
    s.dyeE d (e + g) = s.dyeE d e * s.dyeE d g := by
  rw [Show.dyeE, Show.dyeE, Show.dyeE, wage_add, neg_add, KC.phase_add]

theorem tiny {j : Jar b} {s : Show j} (u : s.Sturdy)
    {d : K → PixelSite} (arc : Arc d)
    (m : Set.MapsTo d delta (disc j.wide (d 0)))
    (touch : ∃ t ∈ delta, b.Lit (d t).2.2) :
    s.ZoomPose s.day d := by
  obtain ⟨t, h, l⟩ := touch
  have e : d 0 ∈ disc j.wide (d t) := by
    rw [disc_eq (m h)]
    exact mem_disc_self
  exact u.tiny arc m ((u.wide l (mem_disc.mp e)).lit.mp l)
end

open Geo G.Head
variable [Flute] [Camera] [G.Bank]
variable {i : G.Issue} {o : Office (.openSet i.y i.h)} {s : Show o.toJar} {τ : Season}
variable {g : G.Wharf i}

variable (o s τ g) in
/-- Match a valid wharf for this show and season. -/
structure Anchor : Prop where
  valid : g.Valid
  good : o.good s τ = g.Good
  cold : g.cold = o.scopes s τ
  width : o.wide = g.w
  day : G.Wx.day i.y g.T g.B = {s.day}

namespace Anchor
variable (a : Anchor o s τ g)
include a

theorem cool {p} : o.Cool s τ p ↔ g.Cold p := by
  unfold Office.Cool; rw [a.width, ← a.cold]
  exact ⟨fun c => ⟨c.1, c.2⟩, fun c => ⟨c.uniform, c.test⟩⟩

variable [G.Quay] [G.Bridge]

theorem clearing [G.Lawn] : o.Clearing s τ := by
  have v := a.valid.certified
  constructor
  · intro z good k hk n f
    rw [a.good] at good
    obtain ⟨⟨A, X⟩, nz⟩ := Function.ne_iff.mp f
    have legal : g.skin.Legal k :=
      (a.valid.scene.proper.law.range (v.grows good) k hk n A X nz).1.mem
    exact legal.play
  · intro z l per bills
    rw [a.good]
    refine v.blocks l (fun x => per x.1 x.2) ?_
    intro k hk f
    obtain ⟨y, u, p, c, j, peg, e⟩ := bills k hk f
    rw [a.good] at u
    refine ⟨y, u, p, a.cool.mp c, ?_⟩
    cases j with
    | none => exact .inl ⟨(1 : KC)⁻¹, e⟩
    | some h =>
        refine .inr ⟨1, h, peg _ rfl, fun r hr alike => ?_⟩
        rw [one_div]
        exact e r hr alike

omit [G.Quay] in
theorem mono [Socket] {τ' g'} (a' : Anchor o s τ' g')
    (extends' : s.program.stage = .idle → g.idle = true ∧ g'.idle = true ∧ g.Allows g') :
    o.space s τ ≤ o.space s τ' := by
  rintro v ⟨day, cold⟩
  refine ⟨day, fun idle e he ξ => ?_⟩
  change o.good s τ' ((o.brush s τ).row v e ξ)
  obtain ⟨h, h', k⟩ := extends' idle
  rw [a'.good]; apply a.valid.certified.mono a'.valid h h' k
  rw [← a.good]; exact cold idle e he ξ

omit [G.Quay] in
theorem brush (lens : Lens o.toJar) (seen : Closeup o.toJar s)
    (idle : s.program.stage = .idle) :
    (o.brush s τ).Valid s.canvas := by
  have v := a.valid.certified
  unfold Office.brush; rw [a.good]
  refine ⟨v.stable, v.one, v.mul, dyeE_zero _, fun _ _ _ _ => dyeE_add .., fun _ _ => Price.phase _,
    ?_, seen.toll idle⟩
  obtain ⟨F, l, e⟩ := lens.yaw
  exact ⟨F, l, fun _ _ _ p q => e _ _ _ p (q.imp_right (fun d => not_not.mp d))⟩

theorem slap [AxK.Theory] [IntegrationTheory] [ArcTheory] [ElemTheory] [Socket]
    {v seed d} (auth : Authentic o.toJar v seed d)
    (h : s.Valid) :
    o.Slap s τ := by
  have k := a.valid.certified
  have view := auth.closeup h
  have adm := auth.admission h.sound
  exact {
    wide := fun _ _ x => by
      rw [a.good] at x; rw [a.width]
      exact (k.dry x).uniform
    dx := fun _ _ x => by rw [a.good] at x ⊢; exact k.dx x
    vivid := fun _ _ _ _ x => view.vivid x
    slip := view.slip
    jitter := auth.lens.jitter
    warm := by rw [← a.cold]; exact a.valid.scene.inherits
    folder := Book.buffered rfl (a.valid.credible.regular.mono (by
      change _ ≤ Book.fare i.y; unfold Book.fare; eprice [i.y.pos]))
    light := fun x => auth.lens.boxlet x
    canvas := adm.payable.canvas
    brush := a.brush auth.lens view
    blank := by
      intro _ z cool; rw [a.good]
      exact k.still.mpr (a.cool.mp cool)
    ice := by
      intro _ y hy; rw [a.good] at hy
      exact a.cool.mpr (k.mean hy)
    width := h.sound.x.2.trans (by
      rw [a.width]
      change i.y.f * Rung.band i.menu ≤ _
      eprice [i.y.pos])
    day := by rw [← a.cold, ← a.day]; exact a.valid.scene.covers
    dyeE := dyeE_zero s
    dyeG := dyeG_zero o.toJar
    tiny := tiny adm.sturdy
  }

omit [G.Bridge] in
theorem broad [G.Fares] [G.Calendar] (lens : Lens o.toJar) (h : s.Sound) :
    o.Broad s τ := by
  intro sc in_scope d pose touch
  rw [← a.cold] at in_scope
  have f := lens.geometry.aperture
  have m := a.valid.scene.climate
  cases e : g.idle
  · rw [a.valid.payout e, a.day] at in_scope
    obtain ⟨x, y, z⟩ := h.day_moderate
    exact ⟨_, x, y, z, (Set.mem_singleton_iff.mp in_scope).symm⟩
  rcases a.valid.idle e with warm|⟨_, _, active⟩
  · rw [warm.cold] at in_scope
    obtain ⟨x, y, z⟩ := h.cool_moderate
    have k := pose.crowned f m.cool in_scope touch
    exact ⟨_, x, y, z, (Widths.scope_cool _).trans k.symm⟩
  · rw [active.cold] at in_scope
    have crown := (active.festival.stage.outfit.fly.ladder active.range).windy m
    obtain ⟨x, y, z⟩ := h.windy_moderate
    exact ⟨_, x, y, z, (pose.crowned f crown in_scope touch).symm⟩

end Anchor

end Licensing
end

section

open ZoomCalc Aurora Place Licensing Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Touch.Battery]
  [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot] [Size] [Socket]
  [Geo.Camera] [G.Bank]
  [Charter] [Calder]
  [G.Quay] [G.Bridge] [G.Calendar] [G.Fares] [G.Lawn]
  [ArcTheory] [IntegrationTheory] [FourierTheory] [ElemTheory] [AxK.Theory]

public theorem licenseProvider : LicenseTheory where
  licensed {_ i z o} hon := by
    have p := hon.package
    have a {s : Show o.toJar} {τ : Season} (hs : s.Valid) (ht : τ.Valid) :
        Anchor o s τ (s.wharf i τ) :=
      ⟨p.valid_wharf hs ht, p.good s τ, p.toWellRigged.cold s τ, p.guide.width, rfl⟩
    constructor
    · exact fun hs ht => (a hs ht).slap p.authentic hs
    · intro s τ τ' hs ht ht' w
      exact (a hs ht).mono (a hs ht') fun idle =>
        ⟨Show.wharf_idle.mpr idle, Show.wharf_idle.mpr idle, Show.allows ht' w⟩
    · intro s τ hs ht _ source _ _ role
      have u := a hs ht
      exact (u.slap p.authentic hs).toTart.stride (p.authentic.admission hs.sound)
        (u.broad p.authentic.lens hs.sound) u.clearing source role

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.licenseProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
