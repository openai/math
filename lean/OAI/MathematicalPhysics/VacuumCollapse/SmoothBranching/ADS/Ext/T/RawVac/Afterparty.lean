module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Gig

/-!
# The private disk

Use the single-ring solver for a problem at *fixed* frequencies:
metric restoration in a private disk after the global solve. This time
the stationary metric solver lets us specify a target pair (central
readings), thus the frequencies. It also allows slope knobs, used here
to obtain balance.

Reversibility is not required. We solve the forced problem up to the Ward
criterion, and specialize at zero forcing to agree with the global metric.

Companion to ADS `tprivate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Scale Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block] [Ridge]

lemma Nearby.exact [Ridge.Valid] {j P} (h : Nearby j P) (i) :
    ExactPrice 0 (P i) := by
  have t : High 0 (P i - Round.S j i) := ⟨_,by tune_time,h i⟩
  simpa using (show ExactPrice 0 (Round.S j i) by tune_exact []; rfl).add t

variable [Radii.Spec]

structure Party (j : Center) where
  gig : Gig j
  g : ProfileM
  table : Center → Hand → K
  answer : Soft.Answer

namespace Party

variable {j : Center} (q : Party j)

def guest (x : Rig) : Gig j := ⟨q.gig.P,x⟩

def pitch₀ := Soft.gradient q.table j 0

def knob (x : Rig) : Soft.Trim :=
  fun i => if i=0 then
    (q.gig.P 1)⁻¹ • (q.gig.trim - (q.guest x).trim)
    else 0

def pitch (x : Rig) := Soft.gradient q.table j (q.knob x)

lemma pitch_eq (x) : q.pitch x = q.pitch₀ + q.knob x := by
  funext i
  simp [pitch, pitch₀, Soft.gradient, sub_eq_add_neg, add_comm]

omit [Ridge] in
lemma guest_base : q.guest q.gig.x = q.gig := rfl

omit [Ridge] in
lemma knob_base : q.knob q.gig.x = 0 := by funext i; simp [knob, guest_base]

variable [Arts] [FourierTheory] [Vortex.Book]

def detune := q.gig.tune.detune j q.g

def target (x) := q.detune - (q.guest x).tune.bias

def solve (x) (F) :=
  q.answer (q.guest x).pack (average F) (q.target x) (q.knob x)

lemma target_base : q.target q.gig.x = Soft.reading j q.g := by
  simp [target, detune, guest_base, Tune.detune]

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

def step (F x) := (q.guest x).step (q.solve x F) F

structure Good (w : ℝ) (zone : Set (KV 2)) : Prop where
  base : ∃ w z, q.gig.Live w z q.pitch₀ q.g 0
  fixed : q.gig.step q.g 0 = q.gig.x
  floor : Floor w zone
  answer : Soft.Responds j w zone q.table q.gig.pack q.g q.answer

def best (F : Ward.Tensor) : Rig := fixedZ (q.step F) (unitBall Rig.Private)

def act (x : Rig) (F : Ward.Tensor) : Ward.Tensor :=
  ((q.guest x).session (q.solve x F) F).act (q.solve x F)

def restore (F) := q.act (q.best F) F

variable {q}

namespace Good
open scoped Band

variable {w zone} (h : q.Good w zone)

include h

lemma gig : q.gig.Good := (h.base.choose_spec.choose_spec).good

lemma guest {x} (a : x ∈ unitBall Rig.Private) : (q.guest x).Good :=
  ⟨h.gig.power,a.1,a.2⟩

variable {x} (a : x ∈ unitBall Rig.Private)

variable [Ridge.Valid]

lemma exact : ExactPrice 0 (q.gig.P 1) := h.gig.power.exact _

lemma balance (x) : load (q.guest x).P (q.pitch x) = (q.guest x).trim := by
  obtain ⟨_,_,g⟩ := h.base
  rw [q.pitch_eq]
  change load q.gig.P _ = _
  have t := g.balance
  rw [load] at t
  simp only [load,Pi.add_apply,smul_add,Finset.sum_add_distrib,neg_add,t]
  simp [knob, h.exact.ne_zero]

include a

lemma knob_price : Price 0 (q.knob x) := by
  intro i
  rw [knob]
  split
  · tune_price [h.exact, h.gig.price_trim, (h.guest a).price_trim]
    tune_time
  · exact .zero

lemma pitch : Price 0 (q.pitch x) := by
  obtain ⟨_,_,g⟩ := h.base
  rw [q.pitch_eq]
  exact g.beat.pitch.add (h.knob_price a)

variable [Soft.LogTheory]

lemma target : Price 0 (q.target x) := by
  obtain ⟨_,_,g⟩ := h.base
  exact g.beat.on.size.sub (h.guest a).tune.price_bias

variable [GenericTheory] {F} (f : Feed w zone F)
include f

lemma offer : Soft.Offer w zone (q.guest x).pack (average F) (q.target x) (q.knob x) :=
  ⟨(h.guest a).packet, f.load h.floor, (h.target a).mono (by tune_time),
    (h.knob_price a).mono (by tune_time)⟩

lemma receipt :
    Soft.Receipt j w zone q.table (q.guest x).pack (average F)
      (q.target x) (q.knob x) (q.solve x F) :=
  h.answer.receipt (h.offer a f)

lemma live : (q.guest x).Live w zone (q.pitch x) (q.solve x F) F where
  good := h.guest a
  beat := {
    floor := h.floor
    state := (h.receipt a f).state
    tune := (h.guest a).tune
    pitch := h.pitch a
    reading := (h.receipt a f).reading_eq.symm ▸ h.target a
    sig := (h.receipt a f).signature (h.guest a).sharp
      ((h.target a).mono (by tune_time)) ((h.knob_price a).mono (by tune_time))
  }
  balance := h.balance x
  feed := f

lemma tuned : ((q.guest x).session (q.solve x F) F).δ = q.detune := by
  change (q.guest x).tune.detune _ _ = _
  rw [Tune.detune, (h.receipt a f).reading_eq,Party.target,sub_add_cancel]

omit a f

lemma jam {r : K → Rig} {M : K → Ward.Tensor}
    (u : ∀ t ∈ delta, Feed w zone (M t))
    (b : ∀ Z ∈ zone, ∀ ψ, Arc (fun t => M t Z ψ))
    (ra : Arc r) (rm : ∀ t ∈ delta, r t ∈ unitBall Rig.Private) :
    Gig.Jam (fun t => q.guest (r t)) w zone (fun t => q.pitch (r t))
      (fun t => q.solve (r t) (M t)) M := by
  have g : Gig.Moves (fun t => q.guest (r t)) :=
    ⟨fun t e => h.guest (rm t e), Arc.const q.gig.P, ra⟩
  have k : Arc (fun t => q.knob (r t)) := by
    rw [arc_pi_iff]
    intro i
    unfold knob
    split
    · exact (Arc.const _).smul ((Arc.const _).sub g.trim)
    · exact Arc.const _
  exact {
    live := fun t e => h.live (rm t e) (u t e)
    moves := g
    soft := h.answer.arc (fun t e => h.offer (rm t e) (u t e)) g.pack
      (fun Z z => arc_average (fun t e => (u t e).toCable) z (b Z z))
      ((Arc.const q.detune).sub g.tune.bias) k
    feed := b
  }

variable [Atlas.Geometry]

include f

lemma basin : BasinZ (q.step F) (unitBall Rig.Private) :=
  Rig.private_choir.basin zero_lt_one
    (fun _ t => ⟨(h.live t f).out,(h.live t f).gain⟩)
    fun _ ra rm => (h.jam (fun _ _ => f) (fun _ _ _ => .const _) ra rm).step

lemma mem : q.best F ∈ unitBall Rig.Private :=
  (h.basin f).mem

lemma play :
    (q.guest (q.best F)).Live w zone (q.pitch (q.best F)) (q.solve (q.best F) F) F :=
  h.live (h.mem f) f

omit f

lemma arc {M : K → Ward.Tensor}
    (u : ∀ t ∈ delta, Feed w zone (M t))
    (b : ∀ Z ∈ zone, ∀ ψ, Arc (fun t => M t Z ψ)) :
    ∀ Z ∈ zone, ∀ ψ, Arc (fun t => q.restore (M t) Z ψ) := by
  have : ArcLimitZ Rig := Audio.arcLimit
  have r : Arc (fun t => q.best (M t)) :=
    arc_fixedZ (fun t e => h.basin (u t e))
      ⟨_,.const 0,fun _ _ => Rig.private_choir.mem⟩
      (fun _ a m => (h.jam u b a m).step)
  exact (h.jam u b r (fun t e => h.mem (u t e))).act

private lemma agree : Set.EqOn (q.restore 0) ((q.gig.session q.g 0).act q.g) zone := by
  obtain ⟨_,_,g⟩ := h.base
  have e : Set.EqOn (Soft.here j (q.solve q.gig.x 0)) (Soft.here j q.g) zone := by
    rw [Party.solve, q.knob_base,q.target_base,q.guest_base,average_zero]
    exact fun Z z => h.answer.unchanged (fun _ _ => rfl) Z z
  have b : q.gig.x ∈ unitBall Rig.Private := ⟨h.gig.drum,h.gig.size⟩
  have l := h.live b Feed.zero
  rw [q.guest_base] at l
  have s := l.same g (e.mono h.floor.buffer) (fun _ _ => rfl)
  have z : q.best 0 = q.gig.x := by
    apply (h.basin Feed.zero).eq b
    rw [Party.step,q.guest_base,Gig.step_congr s,h.fixed]
  rw [restore,z,act,q.guest_base,s]
  intro Z zx
  funext ψ
  simp only [Session.act,Pi.add_apply,steady,e zx]

variable [EE.Theory] [Cal.ZoomTheory]

include f in
lemma recover : Ward.Recover (space j q.detune zone) (q.restore F)
    ((space j q.detune zone).density (q.restore F) - F) := by
  have a := h.mem f
  have l := h.play f
  rw [← h.tuned a f]
  exact (l.room (h.basin f).fixed).recover l.outer (fun _ => (h.receipt a f).gain)

lemma series : Series j q.detune w zone ((q.gig.session q.g 0).act q.g) q.restore where
  cable t := (h.play t).cable
  cost t := (h.play t).cost
  arc := h.arc
  agree := h.agree
  recover t := h.recover t

end Good
end Party

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
