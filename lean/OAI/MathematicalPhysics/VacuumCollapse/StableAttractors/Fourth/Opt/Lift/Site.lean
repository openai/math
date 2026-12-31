module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.LiftPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysTapeGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn

/-!
# Placement sites

A site has a single tape covering all hits. This file develops
the price facts at a point in the tape aperture, including the
routes transporting envelope symbols, and verifies stability of
the hit there. Other tools:

* `duet`, a pair of envelopes approximated through simple
  formulas at wet points in focus, and reducible to one trivial envelope off focus;
* first geometry of close encounters (radius);
* `Flex` prices for the very lowest slots in quick tasks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance

open Ep (K)
open Warp Sheaf Set Filter Topology
open scoped Accelerate
open Opt.Frame (b)
open Ribbon Ledger
open Kit (Lens)

variable [Epoch]

section
variable (q : Bill) (R : Region) (p : ℋ Panel) (l : ℋ Lens) (x : ℋ (X 4))

/-- Collection of hypotheses on a site; includes placement, stripe estimates
and tape force estimates. We add to this the membership of the reading point in
domain (`SpotAt`), a hit of the tape (`Wet`), and finally the focus margins
(`Aperture`). -/
public structure Site : Prop extends SetUp q.book R p, Found q.book R p l where
  inst : Ep.Fill.Installed R
  tapes : Ep.RealForce
  path (x : ℋ (X 4)) : Ev (x ∈ p.dom) →
    q.book.Stroke 34 600 p.host.y x (fun _ => 1) 1

public structure SpotAt : Prop extends Site q R p l where
  dom : Ev (x ∈ p.dom)

public structure Wet : Prop extends SpotAt q R p l x where
  hit : Ev (hit R p x)

public structure Aperture : Prop extends Wet q R p l x where
  focus : Ev (focus R p l x)

@[expose] public def tapeTest : Test (Fin 0) :=
  { R.test l with K := K, s := (R.roster l).s, hi := (R.roster l).hi, R := R.reed.R }

public lemma test_eq : tapeTest R l = R.test l := by cases R <;> rfl

end

/-! ## Collar stability -/

@[expose] public def collar [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) :=
  Readout.closed (R.roster l) (read R p l x)

section
variable [Cur] {R : Region} {p : Panel} {l : Lens} {x : X 4}

lemma Spot.sight (a : Spot R p l x) (h : hit R p x) (s : R.roster.Sound R.tapes) :
    Ep.TapeSight R (p.host.y x) l (read R p l x) := by
  obtain ⟨ok, _, _, box, _, place⟩ := a.foot h
  exact ⟨a.projects, ok, place, box, s⟩

variable (v : Valid p) (hx : x ∈ p.dom) (s : R.roster.Sound R.tapes)
  (job : ∀ z ∈ p.dom, Spot R p l z)
include v hx s job

lemma read_germ (h : hit R p x) :
    ContinuousAt (read R p l) x ∧ ∀ᶠ z in 𝓝 x,
      R.roster.place R.tapes l (read R p l z) = R.master (p.host.y z) := by
  have y : x ∈ p.host.dom := v.same.1.symm ▸ hx
  have g := ((job x hx).sight h s).germ
  have c := (v.host.smooth_y x y).continuousAt
  exact ⟨g.1.comp c, c.eventually g.2⟩

omit [Epoch] [Cur] v hx s job in
lemma continuousXX : Continuous xx := by unfold xx; fun_prop

lemma apertures (h : focus R p l x) : ∀ᶠ z in 𝓝 x, hit R p z := by
  obtain ⟨hl, _, _, _, time, _⟩ := (job x hx).foot h.1
  have al := (Ep.roster_ok R l).mpr hl
  obtain ⟨co, ge⟩ := read_germ v hx s job h.1
  have ax : |read R p l x 0| < 8 * (R.roster l).s.r := by
    linarith only [h.2.1, s.legit.r l al]
  have bx : ‖xx (read R p l x)‖ < (R.roster l).s.width := by
    linarith only [h.2.2, s.legit.width l al]
  have cx : ContinuousAt (fun z => ‖xx (read R p l z)‖) x :=
    (continuousXX.continuousAt.comp co).norm
  filter_upwards [v.act.open_dom.mem_nhds hx, ge, cx.eventually (gt_mem_nhds bx),
    (continuous_apply 0 |>.continuousAt.comp co).abs.eventually (gt_mem_nhds ax),
    (continuous_apply 3 |>.continuousAt.comp co).eventually (isOpen_Ioo.mem_nhds time)]
    with z hz eq b a t
  exact ⟨(job _ hz).projects, mem_iUnion₂.mpr ⟨l, al, _, ⟨⟨a.le, b.le⟩, t.1.le, t.2.le⟩, eq⟩⟩

lemma misses (h : ¬ focus R p l x) :
    ∀ᶠ z in 𝓝 x, hit R p z → collar R p l z := by
  by_cases hi : hit R p x
  case neg =>
    filter_upwards [mem_interior_iff_mem_nhds.mp ((job x hx).dry hi)] with z hz
    exact fun e => False.elim (hz e)
  have al := ((job x hx).sight hi s).active
  have co := (read_germ v hx s job hi).1
  rcases not_and_or.mp ((not_and_or.mp h).resolve_left (not_not.mpr hi)) with a|b
  · have lt : 7.1 * (R.roster l).s.r < |read R p l x 0| := by
      linarith only [a, s.legit.r l al]
    filter_upwards [(continuous_apply 0 |>.continuousAt.comp co).abs.eventually
      (lt_mem_nhds lt)] with z hz
    exact fun _ => Or.inl hz.le
  · have lt : 0.9 * (R.roster l).s.width < ‖xx (read R p l x)‖ := by
      linarith only [b, s.legit.width l al]
    filter_upwards [(continuousXX.continuousAt.comp co).norm.eventually
      (lt_mem_nhds lt)] with z hz
    exact fun _ => Or.inr hz.le

end

/-! ## Wet points and prices -/

variable {q : Bill} {R : Region} {p : ℋ Panel} {l : ℋ Lens} {x : ℋ (X 4)}

local notation "𝓈" => (Case.s (Region.roster R l))
local notation "ξ" => (read R p l)
local notation "τ" => (read R p l x 3)

namespace SpotAt

variable (h : SpotAt q R p l x)
include h

public lemma spot : Ev (Spot R p l x) := by
  evt [h.room, h.dom] with job hx
  exact job x hx

public lemma germ : Ev (∀ᶠ z in 𝓝 x, z ∈ p.dom) := by
  evt [h.valid, h.dom] with v hx
  exact v.act.open_dom.mem_nhds hx

public lemma silent (miss : Ev (¬ focus R p l x)) :
    Ev (∀ᶠ z in 𝓝 x, hit R p z → collar R p l z) := by
  evt [h.valid, h.dom, h.inst.sound, h.room, miss] with v hx s job m
  exact misses v hx s job m

public lemma yn : q.book.Stroke 34 600 p.host.y x (note p x) 1 :=
  (h.path x h.dom).cost (h.note_lo h.dom)

end SpotAt

namespace Wet

variable (h : Wet q R p l x)
include h

public lemma tape_at : Ep.TapeAt R (p.host.y x) l (ξ x) := by
  have sight := ((h.spot.and h.hit).and h.inst.sound).mono fun ⟨⟨a, b⟩, c⟩ => a.sight b c
  exact ⟨sight, h.tapes _ _ (sight.mono fun g => g.ok)⟩

public lemma waist_eq : Ev (p.ℓ = (𝓈).ℓ) := by
  evt [h.spot, h.hit] with e hi
  exact (e.foot hi).2.1

public lemma label : Ev (|x 0| ≤ p.w) := by
  evt [h.spot, h.hit] with e hi
  exact (e.foot hi).2.2.1

public lemma emb : Ev ((R.tapes l).emb (ξ x) =
    R.master (p.host.y x) - (R.roster l).offset) :=
  h.tape_at.place.mono (fun e => eq_sub_iff_add_eq.mpr e)

public lemma test_in : (tapeTest R l).In (ξ x) := by
  rw [test_eq]; exact h.tape_at.inside

public lemma test : (tapeTest R l).Valid := by
  rw [test_eq]; exact h.tape_at.tape.valid

public lemma geometry : (tapeTest R l).Geometry R.reed.p (fun _ => R.tapes l) := by
  rw [test_eq]; exact h.tape_at.tape.geometry

public lemma fields : (tapeTest R l).Bounds R.reed.p (fun _ => R.fields l) := by
  rw [test_eq]; exact h.tape_at.tape.strong.toBounds

public lemma sep : GoodSpan.Sep K 𝓈 R.reed.R := h.test.sep

public lemma ti (i) :
    Ev (0 < (𝓈).ti τ i) ∧ K.g.Dom ((𝓈).ti τ i) 1 ∧ K.g.Dom ((𝓈).d τ) ((𝓈).ti τ i) :=
  h.test.ti_size h.test_in.time i

public lemma rc : K.g.Dom ((𝓈).rc (ξ x)) 1 := (h.test.rc h.test_in).2.1

public lemma frm_bound :
    K.g.Dom ((R.tapes l).frm (ξ x)) 1 ∧ K.g.Dom ((R.tapes l).frm (ξ x)).inv 1 := by
  have htest := h.test_in
  rw [test_eq] at htest
  have hb := h.tape_at.tape.product.bounds htest
  exact ⟨hb.1.of_ordinary, hb.2.1.of_ordinary⟩

public lemma lam_pos : Ev (0 < (𝓈).lam) := h.test.lam_pos

public lemma lam_floor : K.g.Dom (p.ℓ ^ 2) (𝓈).lam := by
  unfold Span.lam
  dominance only [h.waist_eq, h.sep]

end Wet

namespace Aperture

variable (h : Aperture q R p l x)
include h

public lemma germ_hit : Ev (∀ᶠ z in 𝓝 x, hit R p z) := by
  evt [h.valid, h.dom, h.inst.sound, h.room, h.focus] with v hx s job f
  exact apertures v hx s job f

public lemma depths :
    K.g.Dom ((𝓈).d τ) (p.d x) ∧ K.g.Dom (p.d x) ((𝓈).d τ) :=
  ⟨(h.patch x h.dom h.focus).1, (h.patch x h.dom h.focus).2.1⟩

public lemma stripes : Stripe q.book p ((𝓈).ti τ) (ratio R p l) ξ x :=
  (h.patch x h.dom h.focus).2.2

public lemma dp : Ev (0 < p.d x) ∧ K.g.Dom (p.d x) 1 :=
  ⟨h.dpos h.dom, (h.gain x h.dom).1⟩

public lemma width_high : K.g.Dom (b p x) ((𝓈).ℓ + ‖xx (ξ x)‖) := by
  change K.g.Dom (min 1 (p.ℓ + ‖transverse p x‖)) _
  dominance only [h.waist_eq, h.stripes.width, h.ell]

public lemma width_low :
    K.g.Dom (xx (ξ x)) (q.book.loss .sharp 620 * b p x) :=
  Gauge.Dom.pi (fun i => (h.stripes.transverse i).val)

public lemma W : Ev (0 < (𝓈).W R.reed.R (ξ x)) := (h.test.W (ξ x)).1

public lemma W_upper :
    K.g.Dom ((𝓈).W R.reed.R (ξ x) * b p x) R.reed.R := by
  unfold Span.W
  dominance only [h.width_high, h.sep, h.b_small x]

public lemma W_lower :
    K.g.Dom ((𝓈).W R.reed.R (ξ x))⁻¹ (q.book.loss .sharp 620 * b p x) := by
  unfold Span.W
  dominance only [h.sep, h.width_low, h.waist_eq, h.b_floor x, q.book.paid .sharp 620]

public lemma rapid (outer : Ev (reach q p ≤ b p x)) :
    ¬ K.g.Dom (1 : ℋ ℝ) ((𝓈).rh (ξ x)) := by
  unfold reach at outer
  unfold Span.rh
  dominance only [h.sep, h.width_high, h.waist_eq, outer, h.tape, q.step 0 500, h.large .sharp 500]

end Aperture

/-! ## Envelope routes

The address (`ξ`) is cheap for edge derivative costs. For tone, we need
the auxiliary phase inside `pitch`, which is cheap only near the waist;
then too, tape carrier costs are cheap. Thus we can play any tone near
the waist, and also discard it as a negligible spill farther out.
-/

-- Waist and transverse costs for edge or tone maps.

@[expose] public def addr [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) : X 4 :=
  Readout.wt 1 (b p x) (R.roster l) (read R p l x)

local notation "α" => (addr R p l x)

public lemma addr_tx [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) (i) :
    addr R p l x (tx i) =
      1 / (b p x * (R.roster l).s.ti (read R p l x 3) i) := by
  simp [addr, Readout.wt, ixt_tx]

namespace Aperture
variable (h : Aperture q R p l x)
include h

public lemma note_raw : q.book.Ink 34 620 ξ x (note p x) 1 :=
  (h.stripes.raw.cost (h.note_lo h.dom)).tick (by decide)

public lemma address : q.book.Route 34 620 ξ x (note p x) α := by
  have hr (i) := (h.note_raw.apply i).stroke
  intro j
  cases j using tx_cases with
  | tx i =>
    refine ⟨_, h.stripes.stripe i, ?_⟩
    simp only [addr_tx]
    dominance only
  | _ => exact ⟨1, hr _, by change K.g.Dom (1*1) _; dominance only⟩

public lemma edge_fee (j) : K.g.Dom ((𝓈).edge R.reed.R (ξ x) j) (R.reed.R * α j) := by
  unfold Span.edge Span.cap
  cases j using tx_cases with
  | tx i =>
    simp only [ixt_tx, addr_tx]
    dominance +defeq only [h.W_upper, h.W, h.ti i, h.b_pos x, h.sep]
  | _ => change K.g.Dom R.reed.R (R.reed.R * 1); dominance +defeq only

public lemma edge_profile (j) : K.g.Dom
    (Readout.wt profileCap ((𝓈).ℓ + ‖xx (ξ x)‖) (R.roster l) (ξ x) j)
    (profileCap * α j) := by
  unfold Readout.wt
  cases j using tx_cases with
  | tx i =>
    simp only [ixt_tx, addr_tx]
    dominance +defeq only [h.width_high, h.b_pos x]
  | _ => change K.g.Dom profileCap (profileCap * 1); dominance only

public lemma core_fee (j) :
    K.g.Dom ((𝓈).core R.reed.R j)
      (Readout.wt (q.book.loss .sharp 0) (𝓈).ℓ (R.roster l) (ξ x) j) := by
  unfold Span.core Readout.wt
  cases j using tx_cases with
  | tx i =>
    simp only [ixt_tx]
    dominance +defeq only [h.ti i, q.book.paid .sharp 0]
  | _ => exact h.tape

public lemma core_profile (j) :
    K.g.Dom (Readout.wt profileCap (𝓈).ℓ (R.roster l) (ξ x) j)
      (Readout.wt (q.book.loss .sharp 0) (𝓈).ℓ (R.roster l) (ξ x) j) := by
  unfold Readout.wt
  cases j using tx_cases with
  | tx i =>
    simp only [ixt_tx]
    dominance +defeq only [h.profile]
  | _ => exact h.profile

end Aperture

@[expose] public def carrierCap [Cur] (q : Bill) (R : Region) (p : Panel) (l : Lens)
    (x : X 4) : Key → ℝ :=
  let c := R.roster l
  let r := q.book.loss .sharp 0
  Sum.elim (Readout.wt r c.s.ℓ c (read R p l x)) (fun _ => r)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Envelope supply with rapid transverse decay at the waist. -/
@[expose] public def Tint (q : Bill) (R : Region) (p : ℋ Panel) (l : ℋ Lens) (x : ℋ (X 4))
    (f : ℋ (Y → E)) (s : ℋ ℝ) :=
  ∀ (θ : ℋ ℝ) (j : ℕ), K.g.Sym ⊤ f (read R p l x, θ) (carrierCap q R p l x)
    (s * (R.roster l).s.rh (read R p l x) ^ j)

end

section
variable [Cur] (R : Region) (p : Panel) (l : Lens)

-- don't use local notation above in pointwise defs: would capture section variables

@[expose] public def phi (z : Y) : ℝ :=
  z.2 + (read R p l z.1 0 / (R.roster l).s.lam - p.Ω * z.1 0)

@[expose] public def pitch (z : Y) : Y := (read R p l z.1, phi R p l z)

@[expose] public def phys (x : X 4) : Y :=
  (read R p l x, read R p l x 0 / (R.roster l).s.lam)

end

namespace Aperture
variable (h : Aperture q R p l x)
include h

lemma cap_one (i) :
    K.g.Dom (carrierCap q R p l x (.inl i))
      (q.book.loss .sharp 0 * (b p x / (𝓈).ℓ) * α i) := by
  change K.g.Dom (Readout.wt _ _ _ _ _) _
  unfold Readout.wt
  cases i using tx_cases with
  | tx i =>
    simp only [ixt_tx, addr_tx]
    dominance +defeq only [h.b_pos x]
  | _ =>
    change K.g.Dom (q.book.loss .sharp 0)
      (q.book.loss .sharp 0 * (b p x / (𝓈).ℓ) * 1)
    dominance only [h.waist_eq, h.b_floor x, h.ell]

lemma pitch_route (θ : ℋ ℝ) (near : Ev (b p x ≤ 3 * reach q p)) :
    q.book.Route 34 625 (pitch R p l) (x, θ) (clef p x) (Test.ang α) := by
  rintro (i|_)
  · obtain ⟨a, hi, ha⟩ := h.address i
    exact ⟨_, (lift_stroke θ hi).tick (by decide), ha⟩
  refine ⟨1, ?_, by change K.g.Dom (1*1) _; dominance only⟩
  change q.book.Stroke _ _ (phi R p l) _ _ _
  unfold phi
  refine .add (.coord_self (Sum.inr ()) ?_) ?_
  · change K.g.Dom (1 : ℋ ℝ) (_ * (1 * 1))
    dominance only [q.book.paid .sharp 625]
  have hs := (lift_note θ h.stripes.phase).mul
    (Ink.const' (Gauge.Dom.refl (a := (𝓈).lam⁻¹)) (i := 620))
  apply (((hs.pay ?_).tick (by decide)).stroke).congr
  · evt [h.lam_pos] with hp
    apply Eventually.of_forall
    intro z
    unfold phase ratio
    field_simp
  · unfold reach at near
    change K.g.Dom _ (q.book.loss .sharp 621 * 1)
    dominance only [near, h.lam_floor, h.b_pos x, q.step 500 621, q.book.paid .sharp 621]

lemma phys_route :
    q.book.Route 34 625 (phys R p l) x (note p x) (Sum.elim α (fun _ => (𝓈).lam)) := by
  rintro (i|_)
  · exact (h.address.tick (by decide)) i
  · refine ⟨(𝓈).lam⁻¹, ?_, ?_⟩
    · change q.book.Stroke _ _ (fun z => ξ z 0 / (𝓈).lam) _ _ _
      apply Ink.stroke
      simp only [div_eq_mul_inv]
      stain [h.note_raw] using [h.lam_pos]
    · change K.g.Dom ((𝓈).lam * (𝓈).lam⁻¹) _
      dominance only

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Y → E)} {s : ℋ ℝ}

public lemma pitched (t : Tint q R p l x f s) (near : Ev (b p x ≤ 3 * reach q p)) (θ : ℋ ℝ) :
    q.book.Ink 34 626 (fun z => f (pitch R p l z)) (x, θ) (clef p x) s := by
  refine Ink.comp (i := 520) ?_ (h.pitch_route θ near)
  refine feed (t (phi R p l (x, θ)) 0) ?_ ?_
  · rintro (i|_)
    · refine (h.cap_one i).trans ?_
      change K.g.Dom _ (_ * α i)
      unfold reach at near
      dominance only [near, h.b_pos x, h.waist_eq, h.ell, q.step 0 520, q.step 500 520,
        q.book.paid .sharp 520]
    · change K.g.Dom (q.book.loss .sharp 0) (_ * 1)
      dominance only [q.book.growth .sharp (show 0 ≤ 520 by decide)]
  · dominance only [q.book.paid .sharp 520]

public lemma spilled (t : Tint q R p l x f s)
    (outer : Ev (reach q p ≤ b p x)) (e : ℝ) :
    q.book.Ink 34 626 (fun z => f (phys R p l z)) x (note p x) (s * K.val ^ e) := by
  refine Ink.comp (i := 0) ?_ h.phys_route
  refine Ink.of_sym (sym_rapid (t (ξ x 0 / (𝓈).lam)) (h.rapid outer) ?_ e)
  obtain ⟨a, ha⟩ := h.moderate .sharp 0
  obtain ⟨b, hb⟩ := h.waist
  rintro (i|_)
  · exact ⟨a+b, (h.cap_one i).trans (by
      change K.g.Dom _ (_ * α i)
      dominance only [ha, hb, h.waist_eq, h.b_small x])⟩
  · exact ⟨a+2*b, by
      change K.g.Dom (q.book.loss .sharp 0) (_ * (𝓈).lam)
      dominance only [ha, hb, h.lam_floor, h.ell]⟩

end Aperture

/-! ## Making a song out of the carrier -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℋ (X 4 → E)} {g : ℋ (Y → E)}

open Classical in
def pulse [Cur] (q : Bill) (R : Region) (p : Panel) (g : Y → E) (z : Y) : E :=
  if hit R p z.1 then clip q p z.1 • g z else 0

/-- Envelopes for `f`: clipped tone `g` at hits; side the exact discrepancy
of `f` from this at the physical phase. -/
public def duet [Cur] (q : Bill) (R : Region) (p : Panel) (f : X 4 → E) (g : Y → E) :
    Mode → Y → E
  | .tone, z => pulse q R p g z
  | .side, z => f z.1 - pulse q R p g (z.1, p.Ω * z.1 0)

omit [NormedSpace ℝ E] in
@[expose] public def Plays (R : Region) (p : ℋ Panel) (l : ℋ Lens) (g : ℋ (Y → E)) : Prop :=
  Ev (∀ x ∈ p.dom, hit R p x →
    (∀ θ, g (x, θ + 2 * Real.pi) = g (x, θ)) ∧
      (collar R p l x → ∀ θ, g (x, θ) = 0))

public lemma Plays.song (a : Plays R p l g) (h : Site q R p l) (f : ℋ (X 4 → E)) :
    Ev (Sings p f (duet q R p f g)) := by
  unfold Plays at a
  evt [a, h.clip_outer, h.reach_ok] with a c r
  constructor
  · intros; rfl
  · intro x hx θ
    simp only [duet, pulse]
    split
    · rw [(a _ hx ‹_›).1]
    · rfl
  · intro x hx e θ
    simp [duet, pulse, c _ (r.2.2.1.trans_lt e)]
  · intro x hx
    simp [duet]

public lemma Plays.silent (a : Plays R p l g) (h : SpotAt q R p l x)
    (miss : Ev (¬ focus R p l x)) (f : ℋ (X 4 → E)) :
    Ev (∀ᶠ z in 𝓝 x,
      (∀ θ, duet q R p f g .tone (z, θ) = 0) ∧ (∀ θ, duet q R p f g .side (z, θ) = f z)) := by
  unfold Plays at a
  evt [a, h.silent miss, h.germ] with a c d
  filter_upwards [c, d] with z hz hd
  have e θ : pulse q R p g (z, θ) = 0 := by
    unfold pulse
    split
    · rw [(a _ hd ‹_›).2 (hz ‹_›), smul_zero]
    · rfl
  simp [duet, e]

namespace Aperture
variable (h : Aperture q R p l x)
include h

public lemma duet_tone (f : ℋ (X 4 → E)) (g : ℋ (Y → E)) (θ : ℋ ℝ) :
    Ev (duet q R p f g .tone =ᶠ[𝓝 (x, θ)] fun z => clip q p z.1 • g z) := by
  evt [h.germ_hit] with e
  filter_upwards [continuousAt_fst.eventually e] with z hz
  simp [duet, pulse, hz]

public lemma duet_side (f : ℋ (X 4 → E)) (g : ℋ (Y → E)) (θ : ℋ ℝ) :
    Ev (duet q R p f g .side =ᶠ[𝓝 (x, θ)]
      fun z => f z.1 - clip q p z.1 • g (z.1, p.Ω * z.1 0)) := by
  evt [h.germ_hit] with e
  filter_upwards [continuousAt_fst.eventually e] with z hz
  simp [duet, pulse, hz]

end Aperture

namespace SpotAt
variable (h : SpotAt q R p l x) {i : ℕ} {s : ℋ ℝ}
include h

public lemma clipped (θ : ℋ ℝ)
    (good : Ev (b p x ≤ 3 * reach q p) →
      q.book.Ink 34 i g (x, θ) (clef p x) s) :
    q.book.Ink 34 (max 2 i + 1) (fun z => clip q p z.1 • g z) (x, θ) (clef p x) s := by
  by_cases e : Ev (b p x ≤ 3 * reach q p)
  · exact ((lift_note θ (h.clip_ink h.dom)).smul (good e)).mono (by dominance only)
  · apply vanishes
    evt [Ev.not_iff.mpr e, h.clip_outer] with he hc
    filter_upwards [((b_cont p).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (not_le.mp he))] with z hz
    rw [hc _ hz, zero_smul]

public lemma rest
    (good : Ev (reach q p ≤ b p x) → q.book.Ink 34 i f x (note p x) s) :
    q.book.Ink 34 (max 2 i + 1) (fun z => (1 - clip q p z) • f z) x (note p x) s := by
  by_cases e : Ev (reach q p ≤ b p x)
  · exact ((Ink.sub (.fixed 1) (h.clip_ink h.dom)).smul (good e)).mono (by dominance only)
  · apply vanishes
    evt [Ev.not_iff.mpr e, h.clip_inner] with he hc
    filter_upwards [(b_cont p).continuousAt.eventually (gt_mem_nhds (not_le.mp he))]
      with z hz
    rw [hc _ hz, sub_self, zero_smul]

end SpotAt

end

public lemma pitch_phys [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) :
    pitch R p l (x, p.Ω*x 0) = phys R p l x := by
  simp [pitch, phi, phys]

/-! ## Tape taper and close encounters -/

@[expose] public def taper [Cur] (R : Region) (p : Panel) (l : Lens) (x : X 4) :=
  (R.roster l).tape (read R p l x)

namespace Aperture
variable (h : Aperture q R p l x)
include h

lemma tape_sym :
    K.g.Sym ⊤ (R.roster l).tape (ξ x) (fun _ => R.reed.R) 1 := by
  apply Case.sym_tape
  · dominance only [h.sep]
  · unfold Span.width
    dominance only [h.sep]

public lemma taper_bd : K.g.Dom (taper R p l x) 1 := h.tape_sym.val

public lemma taper_base :
    q.book.Ink 34 601 (taper R p l) x (fun _ => 1) 1 := by
  have hf : q.book.Ink 34 0 (R.roster l).tape (ξ x) (fun _ => 1) 1 :=
    feed h.tape_sym (fun _ => by dominance only [h.tape])
      (by dominance only [q.book.paid .sharp 0])
  exact hf.comp (h.stripes.raw.route (fun _ => by dominance only))

public lemma taper_note : q.book.Ink 34 601 (taper R p l) x (note p x) 1 :=
  h.taper_base.cost (h.note_lo h.dom)

public lemma close_radius (hc : Ev (close R p l x)) :
    Ev (p.radius x ≤ p.ℓ ^ (0.99 : ℝ)) := by
  have time : Ev (|τ| < (𝓈).r ^ 20) := by
    evt [hc] with h
    convert h.2.2 using 2
    cases R <;> rfl
  have depth : K.g.Dom (1 : ℋ ℝ) ((𝓈).d τ) := by
    have near : Ev (|τ| ≤ 1) := by dominance only [h.sep, time]
    have e : K.g.Dom ((𝓈).d 0) ((𝓈).d τ) :=
      h.test.d_near (t := 0) (Gauge.Dom.of_le (by evt [near] with h; simpa))
    exact e.congr (Ev.all (by simp [Span.d]))
  have dim : K.g.Dom (transverse p x) (p.ℓ ^ (0.995 : ℝ)) := by
    have : Ev (‖xx (ξ x)‖ < p.ℓ ^ (0.995 : ℝ)) := hc.mono fun e => e.2.1
    dominance only [h.stripes.width, h.ell, h.ell_small, this]
  have hh : K.g.Dom (X.tail (X.tail x) - p.mid) (p.ℓ ^ (0.995 : ℝ)) := by
    refine Gauge.Dom.pi fun i => ?_
    have : K.g.Dom (p.χ i * ((X.tail (X.tail x) - p.mid) i)) (p.ℓ ^ (0.995 : ℝ)) :=
      dim.clm (.proj i)
    dominance only [depth, h.depths, h.chT h.dom i, this]
  unfold Deck.radius
  dominance only [hh, h.waist_eq, h.sep, h.ell]

end Aperture

/-!
## Exact low prices for force

For this calculation we work at exact (not inked) prices, and may
charge every transverse derivative a factor cost / √ℓ where cost
is 1 off encounters, inverse shutter on the worst beads. Indeed
the perturbations themselves can be charged √ℓ, and we also have
ample powers of depth for use in the frame transformation.
-/

@[expose] public def directions : Mask (Fin 4) :=
  (Mask.limit 0).via fun j => if j.val < 2 then some j else none

public abbrev Flex (p : ℋ Panel) (x : ℋ (X 4)) (c : ℋ ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (s : ℋ ℝ) : Prop :=
  K.g.Sym 1 f x (fun _ => c / Real.sqrt p.ℓ) s directions

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℋ ℝ}

omit [Epoch] in
public lemma flex {f : ℋ (X 4 → E)} {s : ℋ ℝ} (uc : UCAt 1 f x)
    (hv : K.g.Dom (f x) s)
    (pd : ∀ i, K.g.Dom (pd (screen i) f x) (s * (c / Real.sqrt p.ℓ))) :
    Flex p x c f s := by
  refine ⟨uc, ?_⟩
  rintro (_|⟨j, _|_⟩) hl hm
  · simpa
  · have hn : ¬ j.val < 2 := by
      intro e
      fin_cases j <;> contradiction
    obtain ⟨i, rfl⟩ := SetUp.unscreen j hn
    simp only [List.map_cons, List.map_nil, List.prod_singleton]
    exact pd i
  · norm_cast at hl

public lemma flex_ink {f : ℋ (X 4 → E)} {s a : ℋ ℝ} {i : ℕ} {d : ℋ (X 4)}
    (hf : q.book.Ink 34 i f x d a)
    (hv : K.g.Dom (f x) s)
    (cost : ∀ j, K.g.Dom (q.book.loss .sharp (i+1) * (a * d (screen j)))
      (s * (c / Real.sqrt p.ℓ))) :
    Flex p x c f s :=
  flex (hf.uc.lower le_top) hv fun j => (hf.pd _).val.trans (cost j)

end

namespace SpotAt
variable (h : SpotAt q R p l x)
include h

public lemma tick_cheap (i : ℕ) (hi : i ≤ 990 := by decide) :
    K.g.Dom (q.book.loss .sharp i * Real.sqrt p.ℓ) 1 := by
  have hh := (q.book.growth .sharp hi).trans h.rates
  dominance only [hh, h.loss_ge, h.residue, h.ell]

end SpotAt

/-! ## A mask helper -/

omit [Epoch] in
public lemma right_only {ι κ : Type} (m : Mask ι) (w : List κ) (_ : w ∈ (⊤ : Mask κ)) :
    w.map Sum.inr ∈ m.left := by
  change (w.map Sum.inr).filterMap (Sum.elim some (fun _ => none)) ∈ m
  induction w with
  | nil => exact m.nil'
  | cons i w ih => exact ih trivial

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift
