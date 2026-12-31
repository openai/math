module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Marconi

/-!
# Booking readout and boarding through a ferry

A broadcast over some final index set is an angle-independent
choice of speakers, width rates and passive crossings, as well as
answers on passive cuts (essentially for correctness testing).
Decoding depends also on the angles fed to readout. Given an input
crew member, ferry to vertical, and angles for readout, we can
also decode from that earlier crew member. These constructions
(cruises) are total.

For validity we ask that the broadcast is actually transmitting
both actively (on this angle channel), and passively (independently).
As usual we state both yearly credentials and their almost-everywhere
variants.

Once licensed, all these readouts have tours permitting entry at the
final port, by completeness; see `Bound`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor

open LatticeModifications Filter

variable {B : Backdrop} {P Q R : WireSys B.N} {Ω : Store.{0}}
    {D : ChartBook Ω} {M : PackOn D B.N.op} {σ : SpoolData B.N.op}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear B.N.op]
    (d : Harbor M P.op Q.op σ) (o : PortCall Ω R.op)

structure Broadcast (K : Type) where
  q : K → ℝ
  head : Heading P R K
  speaker : K → d.Call o
  cross : UFrame K → P.Junction (fun _ : K => R)

variable {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop}

structure Registered (s : g.Shop) : Prop extends d.Register s where
  finish : o.ship.Pass s d.seed

namespace Broadcast

variable {d o} (p : d.Broadcast o K)

structure Voice (V : UFrame K) : Prop where
  valid : (p.cross V).Valid V
  calls {X} (a : P.pred X) : (p.cross V).rel a (fun k => p.head.call k a)

structure Band (V : UFrame K) (a : K → d.s.I) : Prop extends p.Voice V where
  tuned : d.Tuned o p.speaker p.head.op
  current : d.Current o V a p.speaker p.q

variable (c : V.Branch W) (a : K → d.s.I) (w : J → SpanWidth) (t : K → SpanWidth)

@[instance_reducible]
def decode : Cruise d.vert w o.ship t c where
  leg j := d.relay o (c.over j) a p.speaker (w j) t
  cross j := p.cross (c.over j)

def Row (j : J) : Prop :=
  p.Band (c.over j) a ∧ Ratio (c.over j) (w j) t p.q

def Live : Prop := ∀ᶠ j in V.f, p.Row c a w t j

def Clear : Prop := ∀ᶠ j in V.f, p.Voice (c.over j)

variable {p c a w t} {j : J}

omit [QLinear B.N.op] in
theorem Row.heard (h : p.Row c a w t j) (r : d.Ready) :
    d.Heard o (c.over j) a p.speaker (w j) t :=
  Harbor.heard r h.1.current h.2

theorem Row.sound (h : p.Row c a w t j) (r : d.Ready) :
    (p.decode c a w t).Sound p.head j :=
  ⟨relay_safe r h.1.current h.2 h.1.tuned,h.1.valid,h.1.calls⟩

theorem Row.fine (h : p.Row c a w t j) (r : d.Registered o s) :
    (p.decode c a w t).Fine s j :=
  (h.sound r.ready).fine r.on r.lots (r.toRegister.pass .vert) r.finish

theorem Live.fair (h : p.Live c a w t) (r : d.Registered o s) :
    (p.decode c a w t).Fair s := by
  unfold Live at h
  exact h.mono fun _ hj => hj.fine r

section
variable {w' : J → SpanWidth} {t' : K → SpanWidth}

open Cruise

theorem reveals_iff {X Y} (f : d.vert.a.B.Arr (d.vert.wire X) (d.vert.wire Y))
    (k : K → o.ship.a.B.Arr (o.ship.wire X) (o.ship.wire Y)) :
    ((p.decode c a w t).leg j).Line (image d.vert (w j) f)
      (fun i => image o.ship (t i) (k i)) ↔
    d.Reveals o (c.over j) a p.speaker (w j) t (X := X) (Y := Y) f k := by
  have ef : image d.vert (w j) f = (d.s.D.W.coeff (X := d.s.root X) (Y := d.s.root Y)
      f (w j)).range := steamer_read_image _ _ _ _
  have ek i : image o.ship (t i) (k i) = (o.A.W.coeff (X := o.wire X) (Y := o.wire Y)
      (k i) (t i)).range := steamer_read_image _ _ _ _
  simp_rw [ef, ek]
  exact Iff.rfl

theorem Row.dims (h' : p.Row c a w' t' j) (r : d.Ready)
    (le : (w j).val ≤ (w' j).val) (h : p.Row c a w t j) :
    (p.decode c a w' t').Dims (p.decode c a w t) j where
  cross := id
  carries hf := (reveals_iff _ _).mpr
    (reveals_down r h'.1.current h'.2 ((reveals_iff _ _).mp hf) le h.2)

end

variable {b : U.Branch V}

section
variable {x : Ship Ω P.op} {v : I → x.View}
    (p) (f : Ferry x v d.vert w b) (c a t)

@[instance_reducible]
def board (f : Ferry x v d.vert w b) (c : V.Branch W) (a : K → d.s.I) (t : K → SpanWidth) :=
  f.transfer (p.decode c a w t) (fun i => p.cross ((b.trans c).over i))

variable [RankQuotients.{0}] {p f c a t}

theorem sound_angle (h : p.Live c a w t) (r : d.Ready) (ok : f.OK)
    (clr : p.Clear (b.trans c)) :
    ∀ᶠ i in U.f, (p.board f c a t).Sound p.head i ∧
      f.cruise.Angle (p.decode c a w t) (p.board f c a t) i := by
  unfold Live at h
  unfold Clear at clr
  unfold Ferry.OK at ok
  filter_upwards [ok,b.eventually_iff.mp h,clr] with i hf hi hc
  have ae := hi.mono fun _ hj => hj.sound r
  have hs : (p.board f c a t).Sound p.head i :=
    Ferry.transfer_sound hf ae hc.valid (fun _ => hc.calls)
  exact ⟨hs,Ferry.transfer_angle hf ae hs⟩

theorem board_fair (h : p.Live c a w t) (r : d.Registered o s)
    (hx : d.Crew x) (ok : f.OK) (clr : p.Clear (b.trans c)) :
    (p.board f c a t).Fair s :=
  (sound_angle h r.ready ok clr).mono fun _ hi => hi.1.fine r.on r.lots (r.toRegister.pass hx) r.finish

end

section
variable {v : I → SpanWidth} {ζ : J → d.s.I} {ξ : K → d.s.I}

theorem spin_angle [RankQuotients.{0}] (r : d.Ready)
    (hs : d.Wrap b v w ζ)
    (h : p.Live c ξ w t)
    (h' : p.Live (b.trans c) a v t)
    (join : ∀ᶠ j in V.f, ∀ᶠ k in (c.over j).f, a k = ζ j) :
    ∀ᶠ i in U.f, (d.ferrySpin b v w ζ).cruise.Angle (p.decode c ξ w t)
      (p.decode (b.trans c) a v t) i := by
  have ok := okSpin r hs
  unfold Live at *
  filter_upwards [ok.sound,hs,b.eventually_iff.mp h,h',b.eventually_iff.mp join]
    with i hf hs' hi hi' ji
  apply Cruise.Sound.angle hf (hi.mono fun _ hj => hj.sound r) (hi'.sound r)
  exact again_relay r _ (hi.mono fun _ hj => hj.heard r) hs'.1 hs'.2 ji

end

variable {J' K' : Type} {V' : UFrame J'} {W' : UFrame K'}
    {c' : V'.Branch W'} {p' : d.Broadcast o K'}
    {τ : J' → J} {ρ : K' → K} {j' : J'}

theorem square (r : d.Ready) (he : p'.head = p.head.after ρ)
    (hs : p'.speaker = p.speaker ∘ ρ)
    (h : p.Row c a w t (τ j')) (h' : p'.Row c' (a ∘ ρ) (w ∘ τ) (t ∘ ρ) j')
    (hρ : Tendsto ρ (c'.over j').f (c.over (τ j')).f) :
    (p.decode c a w t).Square (p'.decode c' (a ∘ ρ) (w ∘ τ) (t ∘ ρ)) j' := by
  have ss := h'.sound r
  rw [he] at ss
  apply Cruise.Sound.square (h.sound r) ss hρ
  change Leg.Twin _ _ (d.relay o _ _ p'.speaker _ _)
  rw [hs]
  exact relay_twin r _ _

end Broadcast
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor
