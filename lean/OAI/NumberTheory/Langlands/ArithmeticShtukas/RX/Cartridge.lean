module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.SpotPrint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Solo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart

/-! Passive cartridge for one scene (one year, angle, and cabin). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open Filter Topology WireSys Display Showroom Low FundamentalCurve

section
variable {K : Ac} [Tensor K] {F H D : WireSys K} {Z : Type*} {β : Filter Z}

def relay (e : F.Echo H β) (g : H.Emb D) : F.Echo D β where
  cut X := {
    rep x z := g (e.rep x z)
    bot := (e.cut X).bot.mono fun _ h => (congrArg g.app h).trans g.app_bot
    top := (e.cut X).top.mono fun _ h => (congrArg g.app h).trans g.app_top
    sup x y := ((e.cut X).sup x y).mono fun _ h => (congrArg g.app h).trans (g.app_sup ..)
    inf x y := ((e.cut X).inf x y).mono fun _ h => (congrArg g.app h).trans (g.app_inf ..)
    rank x := ((e.cut X).rank x).mono fun _ h => (g.rk_app _).trans h
  }
  map f x := (e.map f x).mono fun _ h => (congrArg g.app h).trans (g.app_map ..)
  pre f x := (e.pre f x).mono fun _ h => (congrArg g.app h).trans (g.app_pre ..)
  cyl Y _ x := (e.cyl Y x).mono fun _ h => (congrArg g.app h).trans (g.app_cyl ..)

end

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I M : Type} {B : Cloud} [B.Central] [LengthComplete B.C]
variable {p : ℕ} [Fact p.Prime] {V : UFrame M}
variable {S : Slots B (chart p) V} {a : Band (chart p)} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B (chart p)} [LengthComplete R.actor.C]
variable {r : Stage B}
variable {K : Base} [K.R.NeutralTensor] {T : Tower K} [T.ProductLaws]
variable {L : T.Lock} {G : TFun K.R.N B.N}
variable {F : WireSys K.R.N}

/-- Fixed pairing of a crossing disk and actual stage to a recording.
`F` is the external vocabulary (also for the year-end check). -/
structure Tuner (L : T.Lock) (p : ℕ) [Fact p.Prime] (F : WireSys K.R.N)
    (r : Stage B) (G : TFun K.R.N B.N) where
  track : Recording L F p
  adapt : F.Emb (Drum r G)
  full : r.Full

namespace Tuner
variable (c : Tuner L p F r G) (t : Scene R r)
variable {X : K.R.N} {d : ℝ}

def swing (x : L.unary.pred X) (z : Cyc.Pt p) : (Drum r G).pred X :=
  c.adapt (c.track.swing z x)

local notation "DG" => diag U G

def film (p : Cyc.Pt p → F.pred X) : (Drum t.act DG).pred X :=
  box t G (fun j => c.adapt (p j.2))

structure Ready (h : R.Holds P) : Prop where
  closed : t.act.door.genSub.AttainClosed
  spot {X'} (x : L.unary.pred X') :
    Spot t G h (box t G (c.swing x ∘ Prod.snd)) (c.swing x)

def echo : (L.prod Bool).Echo (Drum r G) (residual (Cyc.Pt p)) :=
  relay c.track.duo c.adapt

omit [Wires.ExtensionKit] [GenericKit] [Serre.Available] [Brew] [Blend] in
theorem dense (a : Band (chart p)) : Tendsto id a.g.f (residual (Cyc.Pt p)) :=
  tendsto_id'.mpr (chart_residual a.pos)

def mix : (L.prod Bool).Spec (Drum t.act DG) := play t G (dense a) c.echo

variable {h : R.Holds P} (v : c.Ready t h)
omit [LengthComplete B.C] in
include v in
theorem seen_echo (i) {X} (p : L.unary.pred X) :
    Seen t G h id c.echo (L.axis i p) := by
  cases i with
  | false =>
    exact ⟨fun _ => c.adapt (c.track.still p), ((dense a).eventually (c.track.quiet p)).mono
      (fun _ hz => congrArg c.adapt.app hz), spot_const t G h _⟩
  | true =>
    exact ⟨c.swing p, ((dense a).eventually (c.track.loud p)).mono
      (fun _ hz => congrArg c.adapt.app hz), v.spot p⟩

include v in
theorem visible_mix (x : (L.prod Bool).pred X) :
    (visible t.act DG).mem ((c.mix t).sp x) :=
  visible_play L.axis (dense a) (L.generated Bool) (c.seen_echo t v) c.full v.closed _

namespace Ready

variable {c t}

/-- **Passive cartridge.** One scene solved, without assuming Ult or fast
escape. -/
def duo : (L.prod Bool).Spec (Wing t.act DG) :=
  catchWing _ _ (c.mix t) (c.visible_mix t v)

theorem dist_duo (x y : (L.prod Bool).pred X) :
    dist (v.duo.sp x) (v.duo.sp y) = dist x y := by
  obtain ⟨e,he⟩ := (c.mix t).embedding_of_duo L.axis (L.generated Bool)
    (fun i j _ p q => Seen.pair (dense a) c.full (c.seen_echo t v i p) (c.seen_echo t v j q))
  rw [← (unveil _ _).dist_app]
  change dist ((c.mix t).sp x) ((c.mix t).sp y) = _
  rw [he]
  exact e.dist_app ..

variable [L.CanFold] {J : Type} [Finite J] (y : J) (k : J → ℤ)

def cart : (L.prod (Option J)).Spec (Wing t.act DG) :=
  v.duo.comp (c.track.solo y k)

theorem dist_cart (x x' : (L.prod (Option J)).pred X) :
    dist ((v.cart y k).sp x) ((v.cart y k).sp x') =
      dist ((c.track.solo y k).sp x) ((c.track.solo y k).sp x') := v.dist_duo ..

theorem cart_film (x : (L.prod (Option J)).pred X) :
    unveil t.act DG ((v.cart y k).sp x) = c.film t (c.track.demo y k x) := rfl

theorem cart_box (x : (L.prod (Option J)).pred X)
    {s : Cyc.Pt p → (Drum r G).pred X}
    (hs : ∀ᶠ z in residual _, c.adapt (c.track.demo y k x z) = s z) :
    unveil t.act DG ((v.cart y k).sp x) = box t G (s ∘ Prod.snd) := by
  rw [cart_film]
  exact box_congr _ _ (show ∀ᶠ _i in U.f, _ from
    Eventually.of_forall fun _ => (dense a).eventually hs)

theorem cart_quiet (j : Option J) (hj : j ≠ some y) (x : L.unary.pred X) :
    unveil t.act DG ((v.cart y k).sp (L.axis j x)) =
    box t G (fun _ => c.adapt (c.track.still (L.shift (c.track.turn 1 k j) x))) :=
  v.cart_box y k _ (s := fun _ => _) ((c.track.demo_quiet y k j hj x).mono
    (fun _ hz => congrArg c.adapt.app hz))

theorem cart_loud (x : L.unary.pred X) :
    unveil t.act DG ((v.cart y k).sp (L.axis (some y) x)) =
    box t G (c.swing x ∘ Prod.snd) :=
  v.cart_box y k _ ((c.track.demo_loud y k x).mono (fun _ hz => congrArg c.adapt.app hz))

end Ready

/-- External passive vocabulary into wing. -/
def touch : F.Spec (Wing r G) :=
  catchWing _ _ c.adapt.spec (fun _ => visible_all _ _ c.full _)

/-- Corresponding day strike. -/
def ring (hd : 0 < d) : F.Spec (Day G hd) := (raise r G hd).comp c.touch

omit [Serre.Available] [Brew] [Blend] in
theorem ring_sp (hd : 0 < d) (x : F.pred X) :
    (c.ring hd).sp x = strike r G hd (c.adapt x) := rfl

omit [Serre.Available] [Brew] [Blend] in
theorem ring_limit {J : Type*} {m : Filter J} {w : J → ℝ}
    (pos : ∀ j, 0 < w j) (top : Tendsto w m atTop) (x y : F.pred X) :
    Tendsto (fun j => dist ((c.ring (pos j)).sp x) ((c.ring (pos j)).sp y)) m (𝓝 (dist x y)) := by
  rw [← c.adapt.dist_app x]
  exact strike_limit r G pos top (visible_all _ _ c.full _) (visible_all _ _ c.full _)

namespace Ready

variable {c t} [L.CanFold] {J : Type} [Finite J] (y : J) (k : J → ℤ)

def call (hd : 0 < d) : (L.prod (Option J)).Spec (Eye R G hd) :=
  (raise t.act DG hd).comp (v.cart y k)

theorem call_sp (hd : 0 < d) (x : (L.prod (Option J)).pred X) :
    (v.call y k hd).sp x = strike t.act DG hd (unveil t.act DG ((v.cart y k).sp x)) := rfl

theorem call_quiet (hd : 0 < d) (j : Option J) (hj : j ≠ some y) (x : L.unary.pred X) :
    (v.call y k hd).sp (L.axis j x) = R.plug hd G
      ((c.ring hd).sp (c.track.still (L.shift (c.track.turn 1 k j) x))) := by
  rw [call_sp, v.cart_quiet y k j hj, strike_box_const _ _ h, ring_sp]

theorem aim_loud (hd : 0 < d) (x : L.unary.pred X) (z : a.Ends I) :
    (aim h G hd z).sp ((v.call y k hd).sp (L.axis (some y) x)) =
      (samples U G hd).cls fun i => (c.ring hd).sp (c.track.swing (z i).1 x) := by
  rw [call_sp, cart_loud]
  exact (v.spot x).read hd z

theorem call_print (hd : 0 < d) (x : (L.prod (Option J)).pred X) :
    R.Print (X := G X) ((v.call y k hd).sp x)
      (fun j => (c.ring hd).sp (c.track.demo y k x j.2)) := by
  rw [call_sp, cart_film]
  have hx : (visible t.act DG).mem (c.film t (c.track.demo y k x)) := by
    rw [← v.cart_film y k]
    exact ((v.cart y k).sp x).property
  exact box_print t G hd (fun j => c.adapt (c.track.demo y k x j.2)) hx

end Ready
end Tuner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
