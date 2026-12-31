module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Focus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Departure
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Negative
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Terminal

open scoped FastVector Finance Book.Fees Earnings

section

open Set

structure HeatTicket (c : Caps) (l : Reel) : Prop extends Fares.Fare c where
  steam {z R E B} : l.Clears c z R E B →
    Vapor.Kit (c.cell E B) (l.rig c z R) R

/-!
## The final bath

Developing the cable ends with a misting operation on all the
lanes. The only requirements on the preceding print are in
`Handoff`. In particular there is no need for any jet accuracy.
The misting gives `Hit`, just what's needed for the whole negative.

We also use the bath alone (`shower`).
-/

section

variable {ι : Type}

/-- From incoming exposure to bath inlet. -/
structure Handoff (c : Caps) (E : ℝ) (B : Set R3)
    (τ g f : ℝ) (H : ι → VF → VF) (w v : Wire ι) : Prop where
  valid : Vapor.Valid (c.cell E B) v
  ink (b i) : v.ink b i = (↑(f / g) : ℂ) * w.ink b i
  frame (i) : SupLe (heat τ (v.f i) - H i (w.f i)) (E ^ (-2.7 : ℝ))
  dim {i} : SupLe (w.f i) 1 → SupLe (v.f i) (Vapor.dose (c.cell E B))

variable [Fintype ι]

structure Bath (c : Caps) (l : Reel) (z : R3) (R E : ℝ) (B : Set R3)
    (x : ι → R3) (τ : ℝ) (M : Cable ι ι) : Prop where
  works : Shoots c l z R E B x c.box (Vapor.Valid (c.cell E B)) M
  hit {g f H e w v} : Env.Allowed (c.cell E B) M.score.I e →
    Handoff c E B τ g f H w v → Hit c E g f H M.score e w (M.out e v)

abbrev bathTime (c : Caps) := Icc (c.N ^ (-200 : ℝ)) (1 : ℝ)

variable {c : Caps} [c.Funds] {l : Reel} {z : R3} {R E : ℝ}
  {B : Set R3} {x : ι → R3}

theorem bath_time : bathTime c ⊆ Book.Dial.times c :=
  Icc_subset_Icc (by pay) le_rfl

namespace Studio

variable [KernelTheory] [Chamber.ViscousTheory]
  (s : Studio c l z R E B x) (fare : HeatTicket c l)
include s fare

theorem bath {a b τ} (hd : b - a ∈ bathTime c) (ht : τ ∈ Vapor.band (c.cell E B)) :
    ∃ M : Cable ι ι, M.score.a = a ∧ M.score.b = b ∧ Bath c l z R E B x τ M := by
  have kit := fare.steam s.toClears
  obtain ⟨S, rfl, rfl, boil⟩ := kit.rent hd ht
  have hw := Vapor.works kit boil s.bank.seated
  have hp : S.score.Performs (l.rig c z R).pay := boil.heated.play.performs
  have hg := s.grade hp (bath_time hd)
  refine ⟨_, rfl, rfl, hw.mono group_box, ?_⟩
  intro g f H e w v he h
  have mist := Vapor.mist kit boil s.bank.seated he h.valid
  exact {
    ink b i := by rw [Vapor.ink]; exact h.ink b i
    packet i := (mist i).1
    near i := ((mist i).2.trans (h.frame i)).mono (by pay [s.allows])
    sup i := by
      have hn : 0 ≤ τ := (exposure_time c).1.le.trans ht.1
      exact (fill (mist i).2 (norm_heat_le hn (h.valid.sup i))).mono
        (by unfold Cell.allowance; pay [s.allows])
    sharp dear dark hi := by
      refine Vapor.mist_sharp s.allows hg dear.2.1 dear.2.2 fare.toFare kit boil s.bank.seated he
        h.valid ?_ (h.dim hi)
      intro j
      rw [Wire.c, h.ink, ← Wire.c, dark, mul_zero]
  }

theorem shower {a b f r t} (hd : Book.Length c (b - a)) (hf : f ∈ tariff c E)
    (hr : r ∈ Icc 1 (Vapor.feed (c.cell E B))) (ht : t ∈ input c) (hrad : radius c ≤ t) :
    ∃ S, Shower c E (there z B) (here z x) f r t S ∧ Paid c l z R a b S := by
  have ramp := flat hf
  let H : ι → VF → VF := fun _ => heat (1 : ℝ)
  obtain ⟨M, rfl, rfl, m⟩ :=
    s.bath fare ⟨le_trans (by pay) hd.1, hd.2⟩ ⟨(exposure_time c).2, le_rfl⟩
  have pass {w} (h : Dispatch (c.cell E B) f f r w) : Handoff c E B 1 f f H w w := {
    valid := h.mono (by finance [s.allows]) hr.2 (by unfold Cell.allowance; pay [s.allows])
    ink b i := by rw [div_self ramp.pos.ne', Complex.ofReal_one, one_mul]
    frame i := by dsimp [H]; rw [sub_self]; exact SupLe.zero.mono (by pay [s.allows])
    dim hi := hi.mono (by pay)
  }
  have n : Negative c l z R E B x f f r H M :=
    ⟨(m.works.mono box_canister).restrict fun _ hw => (pass hw).valid,
      fun he hw => m.hit he (pass hw)⟩
  exact n.develop s ramp (duration hd) ⟨hr.1, hr.2.trans (by pay)⟩ ht hrad

end Studio

end

/-!
## Ramp and project

Pre-bath part: setter to set the level and profile; pose to
approximate a translated and rotated profile. Verify their joint contract
(`daybreak`). Follow with `Bath`, critical for sharp output.
-/

section

variable {ι : Type}

abbrev shutter (c : Caps) := (Real.log c.N)⁻¹

/-- Setup contract. -/
abbrev setter (c : Caps) (E : ℝ) (B : Set R3) (g f : ℝ) : WireSpec ι ι :=
  Gate.setter (c.cell E B) c.reg (fun _ => f / g) (fun _ => 1)

abbrev move (P : Cell) (reg : Register) (p : ι → Look) : WireSpec ι ι :=
  SlotMove.spec P reg (SlotMove.window P) p

abbrev daybreak (c : Caps) (E : ℝ) (B : Set R3) (g f r : ℝ) (p : ι → Look) : WireSpec ι ι :=
  ⟨Dispatch (c.cell E B) g f r, Handoff c E B (shutter c) g f fun i => posed c (p i)⟩

variable {c : Caps} [c.Funds] {E g f r : ℝ} {B : Set R3}

theorem develops (he : c.Allows E) (reg : c.reg.Good c.N)
    (hr : r ∈ input c) {p : ι → Look} :
    ((setter c E B g f).seq (move (c.cell E B) c.reg p)).Refines (daybreak c E B g f r p) := by
  intro w h
  change Dispatch (c.cell E B) g f r w at h
  refine Contract.step ⟨h.mono (by finance [he]) hr.2 le_rfl, h.raised⟩ ?_
  intro u post
  let z := fun i => c.reg.read (w.f i)
  let src i := z i • c.reg.profile
  have near i : SupLe (u.f i - src i) (E ^ (-2.916 : ℝ)) := by
    simpa only [Complex.ofReal_one, one_mul] using! post.near i
  have size i : ‖z i‖ ≤ E ^ (1e-9 : ℝ) :=
    (reg.read_bd (h.sup i)).trans (by pay [he, c.read_fee])
  have bound i : SupLe (src i) (‖z i‖ * 10) := SupLe.smul reg.bd _
  constructor
  · refine ⟨fun i => (post.packet i).mono (by pay), fun i => ?_, fun b i => ?_⟩
    · exact (fill (near i) (bound i)).mono (by pay [he, size i])
    · rw [post.ink]
      exact (h.raised b i).trans (by finance [he])
  intro v out
  have ink b i := (congrFun (congrFun out.ink b) i).trans (post.ink b i)
  have close i : SupLe (v.f i - (p i).map (src i)) (E ^ (-2.7 : ℝ)) :=
    (out.close ((size i).trans (by pay [he])) (by pay [he]) (near i)).mono (by pay [he])
  have sup i := fill (close i) ((p i).sup (bound i))
  refine ⟨?_, ink, ?_, ?_⟩
  · refine ⟨fun i => (out.packet i).mono (by pay),
      fun i => (sup i).mono (by unfold Cell.allowance; pay [he, size i]), fun b i => ?_⟩
    rw [ink]
    exact (h.raised b i).trans (by unfold Cell.allowance; finance [he])
  · intro i
    have ht := (exposure_time c).1
    rw [posed, target, ← heat_smul, ← Look.scale,
      ← heat_sub_of_bound ht (out.packet i).cont (sup i)
        ((p i).packet (reg.toIsPacket.smul _)).cont ((p i).sup (bound i))]
    exact norm_heat_le ht.le (close i)
  intro i hi
  have hz : ‖z i‖ ≤ _ := reg.read_bd hi
  exact (sup i).mono (by pay [he, hz, c.read_fee])

variable [Fintype ι] {l : Reel} {z : R3} {R : ℝ} {x : ι → R3}
  {p : ι → Look} {a b : ℝ}

namespace Studio

variable (s : Studio c l z R E B x)
include s

theorem dawn (chart : PoseChart (c.cell E B) x x p) (ramp : Ramp c E g f)
    (hr : r ∈ input c) (hd : b - a ∈ Book.Dial.times c) :
    let P := c.cell E B
    let u := P.port ∘ x
    let t := l.rig c z R
    Executable P t.pay t.work a b c.box u u (daybreak c E B g f r p) := by
  intro P u rig
  let : P.Knob := Book.knob
  have w : Book.Wide c E B := rfl
  have : Gate.Cash P := Book.cash s.allows
  have D := s.parts s.toClears
  refine w.exec hd ⟨3 * (P.rungs + 1) + 1, ⟨by omega, ?_⟩, fun T => ?_⟩
  · change _ ≤ 1000 * (P.rungs + 1); omega
  have set : Gate.Build P rig T _ x x (setter c E B g f) :=
    w.setter D s.allows s.bank (ramp.level s.allows) (by pay) T
  refine (set.seq ?_).verify (develops s.allows D.reg hr)
  generalize T.drop _ = T'
  unfold Gate.Build
  rw [Cell.charges_one]
  exact D.move D.reg chart s.bank.seated s.bank.seated (T'.increment 0)

end Studio

theorem sunrise (hd : Book.Length c (b - a)) :
    ∃ t, t - a ∈ Book.Dial.times c ∧ b - t ∈ bathTime c := by
  have half : (b - a) / 2 ∈ bathTime c :=
    ⟨by finance [hd.1], by linarith only [hd.2]⟩
  exact ⟨a + (b - a) / 2, by rw [add_sub_cancel_left]; exact bath_time half,
    by rw [show b - (a + (b - a) / 2) = (b - a) / 2 by ring]; exact half⟩

theorem Studio.portrait
    [KernelTheory] [Chamber.ViscousTheory]
    (s : Studio c l z R E B x) (fare : HeatTicket c l)
    (hd : Book.Length c (b - a)) (chart : PoseChart (c.cell E B) x x p)
    (hf : f ∈ Icc (c.fee E) (bill c E)) (hr : r ∈ input c) :
    ∃ S, Portrait c E (there z B) (here z x) p f r S ∧ Paid c l z R a b S := by
  have h := duties_tariff s.allows (Book.duty_fee s.allows)
  have ramp : Ramp c E (c.fee E) f := ⟨h, hf.1, h.1.trans hf.1, hf.2⟩
  obtain ⟨t, ha, hb⟩ := sunrise hd
  obtain ⟨M, rfl, rfl, d, pass⟩ := s.dawn chart ramp hr ha
  obtain ⟨N, h, rfl, m⟩ := s.bath fare hb ⟨le_rfl, (exposure_time c).2⟩
  -- Join the ordinary contract with the bath, whose sharp price
  -- inherits the ambient premium (`Dear`) on its time segment.
  have n : Negative c l z R E B x (c.fee E) f r (fun i => posed c (p i)) (M.seq N) := by
    refine ⟨(d.seq m.works h.symm
      (fun _ _ he hw => (pass _ _ he hw).valid)).mono pair_canister, ?_⟩
    intro e w he hw
    have hl := MotionSchedule.left_subset h.symm m.works.le
    have hr := MotionSchedule.right_subset h.symm d.le
    have v := m.hit (he.mono hr) (pass _ _ (he.mono hl) hw)
    exact ⟨v.ink, v.packet, v.sup, v.near, fun hd =>
      v.sharp ⟨hd.1, hd.2.1, fun t ht => hd.2.2 t (hr ht)⟩⟩
  exact n.develop s ramp (duration hd) hr ⟨by pay, by pay⟩ le_rfl

end

end

/-!
## One bank painting while another waits

Apply the sleeve in the visible range: even the waiting passengers
are emitted, and we really do use a badge in the solo construction.
Package as a single tile whose analytic guarantees remain in force.

* Here we only want multiplier one. Fees are bright; no need to vary
  the multiplier to see the passengers.
* Active output packets are exact from a solo trial (under the
  perturbed weather). Their imprint follows by the solo theory.
* For the waiting packets assume they already have good ink.
  We need not control their derivatives to use a near-identity storage
  estimate: use it **at the smooth icon** and transfer just the imprint
  guarantee. Even if each painting used a different template error
  tolerance, the storage costs pay.
-/

section

open Shield Sleeve

variable {ι κ σ τ : Type}

/-- Storage geometry, badge `B`, seat `A`. -/
structure Berth (c : Caps) (E : ℝ) (B : Set R3)
    (T : Tile ι κ σ) (A : Set R3) (C : Board τ) : Prop where
  aboard : Aboard c E T A C
  apart : C.Apart
  band : Band c B C
  ready : (T.sleeve C).Ready c
  fee (i) : C.fee i ∈ Set.Icc (c.V ^ (-10 : ℝ)) (c.V ^ (-0.7559 : ℝ))
  rad (i) : C.rad i ∈ Set.Icc (radius c) (c.N ^ (0.25 : ℝ))

variable {c : Caps} [Lightbox c] {E f : ℝ} {B A : Set R3} {C : Board τ}

namespace Lamp

variable [Finite ι] [Finite κ] [Finite τ] {T : Tile ι κ σ}
  (h : Lamp c E B f T) (b : Berth c E B T A C)
include h b

theorem berth {e x}
    (he : c.Cool E T.score.I e) (hx : Batch E (T.sleeve C).A x) :
    ∃ e', Travel c E T A C e e' x (fun _ => 1) ∧
      Trial c E B f T e' (x ∘ Sum.inl) ((fun _ : σ ⊕ τ => 1) ∘ Sum.inl) := by
  have stage {e'} (he' : c.Spring B E T.score.I e') :
      Trial c E B f T e' (x ∘ Sum.inl) ((fun _ : σ ⊕ τ => 1) ∘ Sum.inl) :=
    { spring := he'
      has := (Board.has_sum.mp hx.has).1
      sup := fun i => hx.sup (.inl i)
      marks := fun _ => Charges.one h.fee }
  have t : Ticket c E T C B e x (fun _ => 1) := {
    cool := he
    has := hx.has
    cap := fun j => (hx.sup (.inr j)).mono (by finance [h.allows])
    safe := by
      refine .inr ⟨b.apart, b.band, fun j => ((hx.sup (.inr j)).smul _).mono ?_⟩
      rw [one_mul, Complex.norm_of_nonneg (by pay [(b.fee j).1])]
      pay [h.allows, (b.fee j).2]
    fires := fun he' => h.fires (stage he')
  }
  obtain ⟨e', he', w⟩ := Lightbox.sleeve.travel b.aboard t
  exact ⟨_, w, stage he'⟩

theorem joint (hf : c.V ^ (-10 : ℝ) ≤ f) :
    Bright c E (· = 1) (T.sleeve C) where
  allows := h.allows
  ready := b.ready
  cap := by rintro _ rfl; rw [norm_one]; finance
  input := by
    rintro _ rfl i
    rw [norm_one]
    pay [(b.ready.inlet.fee i).2]
  window := by
    rintro _ rfl i
    refine Window.of_visible rfl ?_
    rw [norm_one, one_mul]
    cases i with
    | inl k =>
      change _ ≤ T.B.fee k
      rw [h.outlet]
      pay [hf]
    | inr j =>
      change _ ≤ C.fee j
      pay [(b.fee j).1]
  lights := by
    rintro e x _ he hx rfl
    obtain ⟨e', w, t⟩ := h.berth b he hx
    refine ⟨w.fired, ?_⟩
    rintro (k | j)
    · rw [w.active]
      exact (h.bound t k).mono (by pay [])
    · exact (w.bound (hx.sup (.inr j))).mono (by pay [h.allows])

end Lamp

theorem Ink.retained {j a g} (ink : Ink c E j a g)
    (cal : Calibration c) (hE : c.Allows E)
    {S e q d R} (save : SaveLaw c S A d R) (he : Breeze c S.I e) (hq : Wide c S.I q)
    (hr : R ∈ Set.Icc (radius c) (c.N ^ (0.25 : ℝ)))
    (hg : IsPacket R g) {y} (hy : IsPacket (4 * R) y)
    (close : SupLe (y - saved c S A e q d R g) (tiny c * (c.N * ‖a‖))) :
    Imprint c E j a y := by
  obtain ⟨f, fp, fj, ft⟩ := cal.icon hE j
  have ft' := ft.smul a
  rw [smul_sub] at ft'
  have diff := ink.near.trans ft'.symm
  have fj' := fj.const_smul a
  have hf := (fp.mono hr.1).smul a
  have nh := save.near he hq hg hf diff fj'
  refine cal.imprint hE (hy.mono (by pay [hr.2])) ?_
  exact ((close.trans nh).trans ft').mono (by finance [hE, tiny_le c])

variable [Finite ι] [Finite τ] [KernelTheory] [Chamber.ViscousTheory]

theorem Portrait.paint {x : ι → R3} {d : ι → Fin 3} {r S}
    (h : Portrait c E B x (dyes d) f r S)
    (b : Berth c E B (film c E x f r S) A C)
    (cal : Calibration c) (hf : c.V ^ (-10 : ℝ) ≤ f)
    (hp : S.Performs c.pay) (hw : ((stock c E x r).sum C).Within c.pay.seat) :
    Paint c E x d f r C (day c ((film c E x f r S).sleeve C)) where
  toSunny := (h.toLamp.joint b hf).sunny hp hw
  here v hs := by
    obtain ⟨_, w, t⟩ := h.toLamp.berth b (v.mild.cool h.allows) (v.batch h.allows)
    simp only [day]
    rw [w.active]
    exact (h.ink cal t hs).toImprint
  there {_ _ i _ _ _} v hE ink := by
    obtain ⟨_, w, _⟩ := h.toLamp.berth b (v.mild.cool h.allows) (v.batch h.allows)
    have save := Lightbox.shield.save b.aboard.stage (b.aboard.ok.shape i)
    have receipt := (h.toLamp.joint b hf).receipt v
    exact ink.retained cal hE save w.breeze w.proxy (b.rad i) (v.has (.inr i))
      (receipt.has (.inr i)) (w.near ink.sup)

end

/-!
## Boarding the passengers for Paint

Use a local badge outside the work ball; in world coordinates
it will contain the stored boards' shielding annuli.
-/

section

open Set

variable {ι : Type} {κ : Type}

open Metric

abbrev badge (c : Caps) (l : Reel) (z : R3) (R : ℝ) :=
  {y : R3 | ∀ k, l.work z R + 1 ≤ ‖y + perShift c.L k‖}

theorem badge_ok (c : Caps) (l : Reel) (z R) : l.Badge c z R (badge c l z R) :=
  fun _ hy k => (lt_add_one _).trans_le (hy k)

variable {c : Caps} {l : Reel} {z : R3} {R E : ℝ} {C : Board κ}

namespace Storage
variable [fund : c.Funds]

theorem band (h : Storage c l z R C) :
    Shield.Band c (there z (badge c l z R)) C where
  closed := by
    change IsClosed {x | ∀ k, _}
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  periodic := by
    intro i x
    apply propext
    change (∀ k, _ ≤ ‖-z + (x + _) + perShift c.L k‖) ↔ _
    rw [← perShift_unit]
    simp_rw [← add_assoc, add_assoc (-z + x), ← perShift_add]
    exact ((Equiv.addLeft _).surjective.forall
      (p := fun k => l.work z R + 1 ≤ ‖-z + x + perShift c.L k‖)).symm
  contains i x hx k := by
    obtain ⟨lo, hi⟩ := abs_le.mp hx
    have nx := h.gap i
    have nc := h.center i
    by_cases hk : k = 0
    · rw [hk, perShift_zero, add_zero]
      have := norm_add_le z (-z + x)
      rw [add_neg_cancel_left] at this
      linarith only [lo, nx, this]
    rw [add_assoc (-z)]
    have := norm_add_le z (-z + (x + perShift c.L k))
    rw [add_neg_cancel_left] at this
    have h' := norm_sub_le (x + perShift c.L k) x
    rw [add_sub_cancel_left] at h'
    linarith only [this, h', nx, nc, hi, fund.outer.2, fund.outer.1,
      (le_abs_self _).trans (norm_perShift_lower c.L hk)]

omit [c.Funds] in
theorem clear (h : Storage c l z R C) (j) {y} (hy : y ∈ closedBall z (l.seat R)) :
    4 ≤ dist (C.port j).center y := by
  have gap := h.gap j
  unfold Reel.work at gap
  have hy' := dist_triangle y z 0
  have hy'' := dist_triangle (C.port j).center y 0
  simp only [dist_zero_right] at hy' hy''
  linarith only [gap, norm_nonneg z, mem_closedBall.mp hy, hy', hy'']

theorem apart_here (h : Storage c l z R C) : C.Apart := by
  intro i j e
  apply lt_of_le_of_lt _ (h.apart i j e)
  apply add_le_add
  · change _ ≤ 20 * (4 * C.rad i) * (C.port i).h
    finance [(h.ok.rad i).1, h.ok.h i]
  · change _ ≤ 20 * (4 * C.rad j) * (C.port j).h
    finance [(h.ok.rad j).1, h.ok.h j]

theorem ok_there (h : Storage c l z R C) : (C.grow 4).OK c where
  h := h.ok.h
  center := h.ok.center
  fee := h.ok.fee
  card := h.ok.card
  rad i := show 1 ≤ 4 * C.rad i ∧ _ from
    ⟨by pay [(h.ok.rad i).1], show 4 * C.rad i ≤ _ by pay [(h.rad i).2]⟩

theorem within (h : Storage c l z R C) : C.Within c.pay.seat := by
  rw [fund.round]
  intro i
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  exact (add_le_add (by pay [h.ok.rad i, h.ok.h i]) (h.center i)).trans
    (show 1 + (c.outer - 1) ≤ c.outer by linarith)

theorem berth [Finite ι] [Finite κ]
    (h : Storage c l z R C)
    {T : Tile ι ι ι} (hr : T.Ready c) (he : c.Allows E)
    (hs : Shield.Stage c T.score (closedBall z (l.seat R)))
    (ha : T.A.Within (closedBall z (l.seat R)))
    (hb : T.B.Within (closedBall z (l.seat R))) :
    Berth c E (there z (badge c l z R)) T (closedBall z (l.seat R)) C where
  aboard := ⟨he, hr, hs, ha, h.ok, fun j _ hy => h.clear j hy⟩
  apart := h.apart_here
  band := h.band
  fee := h.fee
  rad := h.rad
  ready := by
    have ok := hr.outlet.sum h.ok_there hr.apart h.apart
    exact ⟨hr.grade, hr.inlet.sum_of_card h.ok ok.card, ok,
      hr.apart.sum h.apart (fun i j => by
        have ra := hr.outlet.rad i
        have wa := hr.outlet.h i
        have rb := h.ok_there.rad j
        have wb := h.ok_there.h j
        have cen := hb i (mem_closedBall_self (by pay [ra, wa]))
        rw [dist_comm]
        exact lt_of_lt_of_le (by finance [ra, wa, rb, wb]) (h.clear j cen)),
      ok.card.trans (by pay)⟩

end Storage

theorem Studio.boarding [Fintype ι] [Finite κ] [rsv : c.Funds] {x : ι → R3}
    (s : Studio c l z R E (badge c l z R) x)
    (h : Storage c l z R C) {a b f r p S} (hr : r ∈ input c)
    (hp : Portrait c E (there z (badge c l z R)) (here z x) p f r S)
    (paid : Paid c l z R a b S) :
    Berth c E (there z (badge c l z R)) (film c E (here z x) f r S)
      (closedBall z (l.seat R)) C := by
  have seat := s.sub
  rw [rsv.round] at seat
  exact h.berth hp.ready s.allows
    ⟨paid.2.2, seat.trans (closedBall_subset_closedBall rsv.outer.2), hp.ready.grade.length.2⟩
    (s.cabin hr) (s.cabin ⟨by pay, by pay⟩)

end

/-!
## Site grid as pose chart

Triple the fine pitch. Lanes augmented by a trit in each dimension
(fine address mod 3) determine the pose, since they even recover the
site mod 3: refinement is dyadic. For spacing inside the pitch box we
represent each trit about zero, not about the lower edge of the pitch.
-/

section

variable {ι : Type} {s : ι → Book.Place}

/-- Lane and site x mod 3 suffice to determine pose. -/
structure Uniform (s : ι → Book.Place) (z : ι → Look) : Prop where
  small : ∀ i, ‖(z i).offset‖ ≤ 1
  choice : ∀ i j, (s i).lane = (s j).lane →
    (s i).site 0 ≡ (s j).site 0 [ZMOD 3] → z i = z j

theorem Settle.uniform {d} (h : Settle s d) : Uniform s (poses d) :=
  ⟨h.small, fun i j l m => by unfold poses; rw [h.choice i j l m]⟩

theorem Ordered.uniform {d} (h : Ordered s d) : Uniform s (dyes d) :=
  ⟨fun i => by simp [dyes], fun i j l _ => by unfold dyes; rw [h i j l]⟩

namespace Grid

abbrev Lane := Fin 1001
abbrev Trit := Set.Icc (-1 : ℤ) 1
abbrev Digits := Fin 3 → Trit
abbrev Address := Lane × Digits

theorem count : Fintype.card Address = 27027 := by
  unfold Address Digits Lane Trit
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_Icc]
  simp

def trit (n : ℤ) : Trit :=
  ⟨n.bmod 3, Int.le_bmod (by decide), Int.lt_add_one_iff.mp (Int.bmod_lt (by decide))⟩

theorem recover {x y : ℤ} (m : ℕ)
    (h : trit (2 ^ m * x) = trit (2 ^ m * y)) : x ≡ y [ZMOD 3] := by
  have e : 2 ^ m * x ≡ 2 ^ m * y [ZMOD 3] :=
    Int.bmod_emod.symm.trans ((congrArg (fun t => t.val % 3) h).trans Int.bmod_emod)
  have cp : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by decide⟩
  have gcd : Int.gcd 3 (2 ^ m) = 1 := Int.isCoprime_iff_gcd_eq_one.mp cp.pow_right
  simpa [gcd] using e.cancel_left_div_gcd (by decide)

open Gate
open scoped Gate.Pay

def block (p : Cell) (d : Digits) : R3 :=
  WithLp.toLp 2 fun j => p.P ^ 2 * (d j).val

theorem coord (p : Cell) d j :
    block p d j = p.P ^ 2 * (d j).val := rfl

def row (p : Cell) (l : Lane) := stripe p l.val

def spot (p : Cell) (i : Address) := block p i.2 + row p i.1

variable {p : Cell} [Gate.Cash p]

theorem gap {d e} (h : d ≠ e) : p.P ^ 2 ≤ dist (block p d) (block p e) := by
  apply grid_gap (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
  intro eq
  apply h
  funext j
  ext
  apply (Int.cast_injective (α := ℝ))
  exact mul_left_cancel₀ (by pay) (congrArg (fun x => x j) eq)

theorem box : LaneBox p (3 * p.P ^ 2) (spot p) := by
  have wide : Spacious p (row p) := stripe_wide Fin.val_injective fun l =>
    (Nat.cast_le.mpr l.isLt.le).trans (by pay)
  constructor
  · intro i j
    have td : |((i.2 j).val : ℝ)| ≤ 1 := by exact_mod_cast abs_le.mpr (i.2 j).prop
    have bd : |block p i.2 j| ≤ p.P ^ 2 := by rw [coord]; pay [td]
    have row := (PiLp.norm_apply_le _ j).trans (wide.edge i.1)
    refine (abs_add_le ..).trans ((add_le_add bd row).trans ?_)
    linear_combination (7 / 100) * sq_nonneg p.P
  · intro i j ne
    by_cases h : i.2 = j.2
    · rw [spot, spot, h, dist_add_left]
      exact le_trans (by pay) (wide.apart fun e => ne (Prod.ext e h))
    have far := (gap (p := p) h).trans (dist_triangle4 _ (spot p i) (spot p j) _)
    unfold spot at far ⊢
    rw [dist_self_add_right, dist_self_add_left] at far
    apply le_trans (by pay : _ ≤ p.P ^ 2 / 2)
    linear_combination far + wide.edge i.1 + wide.edge j.1 + (3 / 10) * sq_nonneg p.P

variable [Fintype ι] {x : ι → R3} {R : ℝ}

/-- The Grid and pose choices define a pose chart. -/
theorem pose (h : Grid p R x s) {z} (o : Uniform s z) :
    PoseChart p x x z := by
  classical
  obtain ⟨m, q⟩ := h.refinement
  let fine i j := 2 ^ m * (s i).site j
  let pick (i : ι) : Address :=
    (⟨(s i).lane, Nat.lt_succ_of_le (h.lane i)⟩, trit ∘ fine i)
  -- Unused lanes may be given arbitrary small poses.
  have fits (a : Address) : ∃ p : Look, ‖p.offset‖ ≤ 1 ∧ ∀ i, pick i = a → z i = p := by
    by_cases present : ∃ j, pick j = a
    · obtain ⟨j, rfl⟩ := present
      refine ⟨z j, o.small j, fun i eq => o.choice i j ?_ (recover m ?_)⟩
      · exact congrArg (fun b : Address => b.1.val) eq
      · exact congrArg (fun b : Address => b.2 0) eq
    · exact ⟨⟨0, 0⟩, by simp, fun i eq => (present ⟨i, eq⟩).elim⟩
  choose poses small agrees using fits

  let home (i : ι) := x i - p.h • spot p (pick i)
  have anchor i : x i = home i + p.h • spot p (pick i) := (sub_add_cancel ..).symm
  refine .mk _ _ _ poses pick home ?_ ?_ box box small ?_ anchor anchor (fun i => agrees _ i rfl)
  · rw [count]; norm_num; pay
  · exact ⟨by pay, by pay⟩
  intro i j
  refine ⟨(fine i j).bdiv 3, ?_⟩
  unfold home
  rw [PiLp.sub_apply, h.point, Function.comp_apply, Book.point_apply, q.eqn,
    PiLp.smul_apply, smul_eq_mul, spot, PiLp.add_apply, coord, row, stripe_apply]
  have eq : (2 : ℝ) ^ m * (s i).site j =
      ((pick i).2 j).val + 3 * ((fine i j).bdiv 3 : ℝ) := by
    exact_mod_cast (Int.bmod_add_bdiv (fine i j) 3).symm
  rw [mul_assoc (p.h * p.P ^ 2), eq, show (pick i).1.val = (s i).lane from rfl]
  ring

end Grid

end

/-!
## Leasing terminal scores
-/

section

theorem Studio.chart {ι : Type} [Fintype ι] {c : Caps} [c.Funds]
    {l : Reel} {z : R3} {R E : ℝ} {B : Set R3} {x : ι → R3} {s p}
    (h : Studio c l z R E B x) (hx : Grid (c.cell E) R x s) (hp : Uniform s p) :
    PoseChart (c.cell E B) x x p := by
  have grid : Grid (c.cell E B) R x s :=
    ⟨h.bank, hx.refinement.imp (fun _ hm => ⟨hm.1, hm.eqn⟩), hx.point, hx.lane⟩
  have : Gate.Cash (c.cell E B) := Book.cash h.allows
  exact grid.pose hp

theorem Depot.lease [Chamber.ViscousTheory]
    [KernelTheory]
    {c : Caps} [Lightbox c] {l : Reel} (d : Depot c l)
    (fare : HeatTicket c l) (cal : Calibration c) :
    Lease c l where
  basis := cal.axis_close
  mist he fits hd hx hf hr ht hrad := by
    have s := d.studio (fits.clears he) hx
    obtain ⟨_, sh, paid⟩ := s.shower fare hd (duties_tariff he hf) hr ht hrad
    exact ⟨_, sh.mist hf, paid⟩
  eject he fits hd hx hf hr := by
    have s := d.studio (fits.clears he) hx
    obtain ⟨_, er, paid⟩ := Erase.erase s (duration hd) hf hr
    exact ⟨_, er.eject (s.collect paid) (s.within hr), paid⟩
  screen {E _ _ _ _ _} _ {_ _ _} he fits hd hx hp := by
    have s := d.studio (fits.clears he) hx.bank
    have hf : c.fee E ≤ bill c E := (duties_tariff he (Book.duty_fee he)).2
    have hr : (c.cell E).regRad ∈ input c := ⟨by pay, by pay⟩
    obtain ⟨_, po, paid⟩ := s.portrait fare hd (s.chart hx hp.uniform) ⟨le_rfl, hf⟩ hr
    exact ⟨_, po.screen cal hp.small, paid⟩
  expose he fits hd hx hp hf hr := by
    have s := d.studio (fits.clears he) hx.bank
    obtain ⟨_, po, paid⟩ := s.portrait fare hd (s.chart hx hp.uniform) hf hr
    exact ⟨_, po.expose cal (s.collect paid) (s.within hr), paid⟩
  paint he fits hd hx hp hc hf hr := by
    have s := d.studio ⟨fits, he, badge_ok c l _ _⟩ hx.bank
    obtain ⟨_, po, paid⟩ := s.portrait fare hd (s.chart hx hp.uniform)
      ⟨le_trans (by finance [he]) hf.1, hf.2⟩ hr
    have berth := s.boarding hc hr po paid
    exact ⟨_, po.paint berth cal hf.1 (s.collect paid)
      ((s.within hr).sum hc.within), paid⟩

public theorem api
    [Chamber.ViscousTheory] [KernelTheory]
    [Passive.Theory]
    [PocketCutAPI] [Stroke.Theory] [Dark.Theory] [Block.Theory]
    [Wash.API] [SlotMove.API] [Quad.API] [BackendTheory] :
    API where
  lease := by
    open ForReels in
      refine mono
        ((depots.and (of_pockets Vapor.kits)).and
          ((of_caps (@lightbox _)).and
            ((of_caps (@BackendTheory.library _)).and
              (of_caps (@calibration _)))))
        ?_
    exact fun _ _ ⟨⟨d, vapor⟩, _, lib, cal⟩ =>
      d.lease ⟨lib.toFare, fun h => vapor h⟩ cal

end

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes
