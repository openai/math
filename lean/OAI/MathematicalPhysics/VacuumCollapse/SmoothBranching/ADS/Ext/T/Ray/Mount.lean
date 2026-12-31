module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Address
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Mounting the cylinder optics

One cylinder at each sign of axial momentum. The cylinders are compactly
tapered and then mounted, so as to give a patch in the Silo protocol.
Tapering doesn't hurt conservation, since it's performed where axial symmetry
is restored and the integral is axial momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZRead RealArith
section
open ZoomCalc Ultra Set

structure Hub (F : Type) where
  s : Rig F
  mid : F
  rad : F
  m : F
  V : F

section
variable {F : Type} [Field F]

def sign (i : Fin 2) : F := if i = 0 then 1 else -1

def Hub.slide (g : Hub F) (i : Fin 2) (t θ : F) :=
  move (g.m*t) (g.m * (sign i * θ - g.V*t)) 0

def rim (big : Bool) : F := if big then 5 else 4

def Rig.dial (s : Rig F) (z : DeckPt F) : Triple F :=
  triple (s.t^60 * pos z) (j z / s.edge) (s.τ * s.k z / s.edge)

def taper (st : F → F) (big : Bool) (s : Rig F) (z : DeckPt F) :=
  let d := s.dial z
  let a (i) := st (rim big^2 - d i ^ 2)
  a 0 * a 1 * a 2

abbrev Node (F : Type) := F × F × F

def scaleNode (r : F) (x : Node F) : Node F := (x.1,r*x.2.1,r*x.2.2)

structure Core (F : Type) where
  hub : Hub F
  H : DeckPt F → F
  Y : DeckPt F → F

def Core.lab (p : Core F) (x : DeckPt F) := p.H x + p.hub.V * P x

def Core.signal (p : Core F) (st : F → F) (big : Bool) (i : Fin 2) (x : DeckPt F) : Node F :=
  let c := taper st big p.hub.s x
  (c, c * p.lab x, sign i * (p.Y x - P x))

def graft (f : DeckPt F → Node F) : Plate.Graft F where
  cover z := (f z).1
  H z := (f z).2.1
  Y z := (f z).2.2

end

structure Film extends Core ℝ where
  gate : DeckPt ℝ → Option (DeckPt ℝ)

def Film.pick (r : Film) (big : Bool) (i) (z) :=
  match r.gate z with
  | none => 0
  | some x => r.signal Real.smoothTransition big i x

def mountRaw (r : Fin 2 → Film) (big : Bool) :=
  graft fun z => (r 0).pick big 0 z + (r 1).pick big 1 z

variable [Zoom]

structure Card extends Core K where
  gate : E → E → Prop

def Card.shows (p : Card) (z x : E) : Prop := p.gate z x ∧ 0 < P x

local notation "st" => K.smoothTransition

open Classical in
def Card.pick (p : Card) (big : Bool) (i : Fin 2) (z : E) : Node K :=
  if h : ∃ x, p.shows z x then p.signal st big i h.choose else 0

abbrev RackPair := Fin 2 → Card

def receive (p : RackPair) (big) (z) := (p 0).pick big 0 z + (p 1).pick big 1 z

def mount (p : RackPair) (big) := graft (receive p big)

/-! ### Mounting specifications -/

structure Hub.Link (g : Hub K) (r : Hy (Hub ℝ)) : Prop where
  s : g.s.Link r.s
  mid : Reads g.mid r.mid
  rad : Reads g.rad r.rad
  m : Reads g.m r.m
  V : Reads g.V r.V

structure Payload (p : Core K) (w : ℝ) (r : Hy (Core ℝ)) : Prop where
  clean : p.hub.s.Clean w
  priceV : Price (-w) p.hub.V
  link : p.hub.Link r.hub
  plays : Pairing p.hub.s (writeFee w) (10^100*10^40) (p.hub.s.t^4002)
    p.H p.Y r.H r.Y

def socketFee (q : ℝ) := 10^60*q
def mountFee (q : ℝ) := 10^120*(10^120*q)

def Loaded (q : ℝ) (z : E) : Prop := Price (-q) z.2 ∧ Low q z.2

/-- Local lab-to-cylinder map used on a disc at a point under the mount. -/
def Hub.Hook (g : Hub K) (φ : E → E) (z : E) : Prop :=
  ∀ v, (difZ φ z v).1 0 = g.m * v.1 0 ∧
    (φ z).2 ⬝ᵥ space (difZ φ z v) = g.m * (z.2 ⬝ᵥ space v - g.V * P (φ z) * v.1 0)

structure Socket (w : ℝ) (f : Plate.Frame K) (a : Hall K) (i : Fin 2)
    (g : Hub K) (G : E → E → Prop) (r : Hy (DeckPt ℝ → Option (DeckPt ℝ))) : Prop where
  m : g.m ≠ 0
  axial : ∀ {z x}, G z x → P x = sign i * Plate.pPhi z
  sheet : ∀ {z x y}, G z x → G z y → ∃ n, CartInt n ∧ y = g.s.act n x
  zoom : ∀ {z x}, G z x → ∀ t, G (Plate.zoom t z) (Plate.zoom t x)
  rigid : ∀ {z x}, G z x → ∀ t θ, G (Plate.rigid t θ z) (g.slide i t θ x)
  slides : ∀ {t θ}, Plate.Turn f.freq t → Plate.Turn f.m θ →
    ∃ n, CartInt n ∧ g.slide i t θ = g.s.act n
  region : ∀ {z x}, G z x → f.Inside (a.level z.1) ∧ Plate.Reef a z.1
  patch : ∀ {z x q}, w ≤ q → Loaded q z → G z x → 0 < P x → g.s.Table 5 x →
    Zone (socketFee q) x ∧ ∃ φ, φ z = x ∧ Moves (socketFee q) z φ ∧
      ∀ y ∈ disc (socketFee q) z, G y (φ y) ∧ g.Hook φ y
  reads : ∀ {z} {y u : Hy (DeckPt ℝ)}, Reads z y → z ∈ Plate.slit →
    Ev (r y = some u) → ∃ x, Reads x u ∧ G z x ∧ 0 < P x
  emits : ∀ {z x} {y : Hy (DeckPt ℝ)}, Reads z y →
    G z x → 0 < P x → g.s.Table 5 x → Ev (r y ≠ none)

structure Mounted (p : RackPair) (w : ℝ) (f : Plate.Frame K) (a : Hall K)
    (r : Hy (Fin 2 → Film)) : Prop where
  payload (i) : Payload (p i).toCore w (r i).toCore
  socket (i) : Socket w f a i (p i).hub (p i).gate (r i).gate

/-! ### Tapering -/

theorem sign_inv (i) (x : K) : sign i * (sign i * x) = x := by
  unfold sign; split <;> simp

theorem sign_abs (i) : |(sign i : K)| = 1 := by unfold sign; split <;> simp

theorem sign_price (i) : Price 0 (sign i : K) := by
  unfold sign; split; exact .one; exact Price.one.neg

theorem sign_read (i) : Reads (sign i : K) (sign i) := by
  by_cases h : i = 0
  · simpa only [sign,ite_eq_left h] using Reads.one (A := K)
  · simpa only [sign,ite_eq_right h] using (Reads.one (A := K)).neg

namespace Rig

theorem taper_move (s : Rig K) (big t a b x) :
    taper st big s (move t a b x) = taper st big s x := by
  simp only [taper,dial,pos,move,Pi.add_apply,basept_3,add_zero]
  rfl

theorem taper_zoom (s : Rig K) (big) {r} (l : 0 < r) (x) :
    taper st big s (Plate.zoom r x) = taper st big s x := by
  simp only [taper,dial,pos_zoom,j_zoom l.ne', k_zoom s l.ne']

variable {s : Rig K}
namespace Bounds
variable (h : s.Bounds) {x : E}
include h

theorem table_dial (c) : s.Table c x ↔ ∀ i, |s.dial x i| ≤ c :=
  h.table_addr c true x

theorem taper_one {big} (t : s.Table (rim big - 1) x) :
    taper st big s x = 1 := by
  have q i : st (rim big^2 - (s.dial x i)^2) = 1 := by
    apply K.smoothTransition.one_of_one_le
    have l : 1 ≤ (rim big : K) := by cases big <;> norm_num [rim]
    have z := sq_le_sq.mpr (((h.table_dial _).mp t i).trans (le_abs_self _))
    linarith
  simp [taper,q]

theorem taper_support {big} (t : taper st big s x ≠ 0) : s.Table (rim big) x := by
  simp only [taper,mul_ne_zero_iff] at t
  rw [h.table_dial]
  intro i
  by_contra! e
  have q : st (rim big^2 - (s.dial x i)^2) = 0 := by
    apply K.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by cases big <;> norm_num [rim])]
    exact e.le
  fin_cases i
  · exact t.1.1 q
  · exact t.1.2 q
  · exact t.2 q

theorem taper_zero (big) (t : ¬ s.Table 5 x) : taper st big s x = 0 := by
  by_contra e
  exact t (h.table_mono (h.taper_support e) (by cases big <;> norm_num [rim]))

theorem taper_inner (big) (t : s.Table 3 x) : taper st big s x = 1 :=
  h.taper_one (h.table_mono t (by cases big <;> norm_num [rim]))

end Bounds

namespace Clean
variable [ArcTheory] {q : ℝ} (h : s.Clean q) {x : E}
include h

theorem dialFair (u : Zone q x) (i) : FairZ (10^4*q) x (fun y => s.dial y i) := by
  have t (n : ℕ) : FairZ 0 x (fun _ => s.t^n) :=
    .const le_rfl ((h.price_t.pow n).mono (by simp))
  have e : FairZ q x (fun _ => s.edge) := .const h.nonneg h.edge
  have p := u.momFair
  have k := (p.apply 2).div ((FairZ.const h.nonneg h.price_q).mul (p.apply 0)) (h.low_q.mul u.low)
  fin_cases i
  · exact ((t 60).mul u.posFair).mono (by rarith [h.nonneg])
  · exact (u.jFair.div e h.low_edge).mono (by rarith [h.nonneg])
  · exact (((t 100).mul k).div e h.low_edge).mono (by rarith [h.nonneg])

theorem taperFair [ElemTheory] (u : Zone q x) (big) :
    FairZ (10^7*q) x (taper st big s) := by
  have a (i) := (h.dialFair u i).pow 2
  have l : Price 0 (rim big : K) := by
    cases big
    · exact .ofNat 4
    · exact .ofNat 5
  have := h.nonneg
  have r (i) := ((FairZ.const (by positivity) ((l.pow 2).mono (by push_cast; rarith [h.nonneg]))).sub
    (a i)).smoothTransition
  exact (((r 0).mul (r 1)).mul (r 2)).mono (by push_cast; rarith [h.nonneg])

theorem across (k : 0 < P x) {a b : K} (l : a < b) :
    (s.Table a x → ∀ᶠ y in nhdsZ x, s.Table b y) ∧
    (¬ s.Table b x → ∀ᶠ y in nhdsZ x, ¬ s.Table a y) := by
  obtain ⟨v,m,u⟩ := Zone.exists_ge k.ne' q
  have d (i) := ((h.mono m).dialFair u i).holAt
  simp only [h.bd.table_dial]
  constructor
  · intro t
    rw [Filter.eventually_all]
    intro i
    obtain ⟨j,n⟩ := abs_lt.mp ((t i).trans_lt l)
    filter_upwards [Cipher.near_lt (.const _) (d i) j,
      Cipher.near_lt (d i) (.const _) n] with y j n
    exact (abs_lt.mpr ⟨j,n⟩).le
  · push Not
    rintro ⟨i,n⟩
    rcases lt_abs.mp (l.trans n) with j|j
    · exact (Cipher.near_lt (.const _) (d i) j).mono fun _ e => ⟨i, lt_abs.mpr (.inl e)⟩
    · exact (Cipher.near_lt (.const _) (d i).neg j).mono fun _ e => ⟨i, lt_abs.mpr (.inr e)⟩

end Clean

theorem Link.dialRead {r : Hy (Rig ℝ)} (j : s.Link r) (h : s.Bounds)
    {x : E} {y : Hy (DeckPt ℝ)} (n : Reads x y) (k : 0 < P x) :
    Reads (s.dial x) (r.dial y) := fun i =>
  (j.addr_draws h true k).reads n (false,i)

theorem Link.taperRead {r : Hy (Rig ℝ)} (j : s.Link r) (h : s.Bounds)
    {x : E} {y : Hy (DeckPt ℝ)} (n : Reads x y) (k : 0 < P x) (big) :
    Reads (taper st big s x) (taper Real.smoothTransition big r y) := by
  have e : Reads (rim big : K) (rim big) := by
    cases big
    · exact .ofNat 4
    · exact .ofNat 5
  unfold taper
  zread [j.dialRead h n k,e]

end Rig

/-! ### Patch on the cylinder -/

def Core.patch (p : Core K) (big) (x : E) :=
  taper st big p.hub.s x * p.lab x - p.hub.V * P x

namespace Payload
variable {p : Core K} {w : ℝ} {r : Hy (Core ℝ)} (h : Payload p w r) {x : E}
include h

theorem signal_zoom (k : 0 < P x) {u} (l : 0 < u) (big i) :
    p.signal st big i (Plate.zoom u x) = scaleNode u (p.signal st big i x) := by
  simp [Core.signal,Rig.taper_zoom _ _ l,scaleNode,Core.lab,h.plays.graph.conic k l,
    h.plays.integral.conic k l,P_zoom]
  constructor <;> ring

theorem signal_act (k : 0 < P x) {n} (l : CartInt n) (big i) :
    p.signal st big i (p.hub.s.act n x) = p.signal st big i x := by
  simp only [Core.signal,Core.lab,h.plays.graph.deck k l,h.plays.integral.deck k l]
  rw [Rig.act,Rig.translate,Rig.taper_move]
  rfl

theorem signal_zero (k : 0 < P x) (t : ¬ p.hub.s.Table 5 x) (big i) :
    p.signal st big i x = 0 := by
  simp [Core.signal,h.clean.bd.taper_zero big t,(h.plays.outer x k
    (fun e => t (h.clean.bd.table_mono e (by norm_num)))).2]

theorem signalRead {y : Hy (DeckPt ℝ)} (n : Reads x y) (k : 0 < P x) (big i) :
    Reads (p.signal st big i x) (r.signal Real.smoothTransition big i y) := by
  unfold Core.signal Core.lab P
  zread [h.link.s.taperRead h.clean.bd n k big,h.plays.graph.read n k,
    h.plays.integral.read n k,n,h.link.V,sign_read i]

variable [ArcTheory] [ElemTheory]

def peak (q : ℝ) := 10^100 * (10^42 * q)

theorem signalFair (k : 0 < P x) (big i)
    {q} (l : writeFee w ≤ q) (u : Zone q x) :
    FairZ (peak q) x (p.signal st big i) := by
  have a := (write_le h.clean.nonneg).trans l
  have p₀ := u.momFair.apply 0
  have b := (FairZ.const h.clean.nonneg h.priceV).mul p₀
  have c := (h.clean.mono a).taperFair u big
  have d := c.mul ((h.plays.graph.fair l u k).add (b.mono (by rarith [a,u.nonneg])))
  have e := (FairZ.const le_rfl ((sign_price i).mono (by rarith))).mul
    ((h.plays.integral.fair l u k).sub (p₀.mono (by rarith [u.nonneg])))
  refine .pair (c.mono ?_) (.pair (d.mono ?_) (e.mono ?_))
  all_goals unfold peak; rarith [u.nonneg]

theorem patchHol (k : 0 < P x) (big) : HolAt (p.patch big) x := by
  obtain ⟨_,l,u⟩ := Zone.exists_ge k.ne' (writeFee w)
  exact (h.signalFair k big 0 l u).snd.fst.holAt.sub
    ((HolAt.const _).mul (u.momFair.apply 0).holAt)

theorem patchDrift (k : 0 < P x) (big) : Plate.drift (p.patch big) p.Y x = 0 := by
  by_cases t : p.hub.s.Table (5/2) x
  · have d : ∀ᶠ y in nhdsZ x, p.H y = p.patch big y := by
      filter_upwards [(h.clean.across k (by norm_num : (5/2:K)<3)).1 t] with y m
      simp [Core.patch,h.clean.bd.taper_inner _ m,Core.lab]
    have u v : difZ (p.patch big) x v = difZ p.H x v :=
      (((h.plays.graph.hol k).hasDifZ v).congr d).difZ
    rw [Plate.drift,show Plate.charVec (p.patch big) x = Plate.charVec p.H x by
      simp [Plate.charVec]
      exact ⟨funext (fun _ => u _),funext (fun _ => u _)⟩]
    exact h.plays.drift x k
  · refine axial_drift (h.patchHol k big) (fun a => ?_) ?_
    · have v := h.plays.outer x k (fun e => t (h.clean.bd.table_mono e (by norm_num)))
      simp only [Core.patch,Rig.taper_move,Core.lab,v.1 0 a]; rfl
    · filter_upwards [Cipher.near_P k,(h.clean.across k (by norm_num : (2:K)<5/2)).2 t]
        with y n e
      exact (h.plays.outer y n e).2.symm

end Payload

theorem rigid_eq (t θ) (z : E) :
    Plate.rigid t θ z =
      (basept (z.1 0+t) (θ.cos*z.1 1-θ.sin*z.1 2) (θ.sin*z.1 1+θ.cos*z.1 2) (z.1 3),
       triple (θ.cos*z.2 0-θ.sin*z.2 1) (θ.sin*z.2 0+θ.cos*z.2 1) (z.2 2)) := by
  refine Prod.ext ?_ ?_
  · simp only [Plate.rigid,Function.comp_apply,Plate.shift,Plate.rot,AxK.rot]
    funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> rfl

theorem rigid_turn (θ) (z : E) : Plate.rigid 0 θ z = Plate.rot θ z := by
  simp [Plate.rigid,Plate.shift]

theorem rigid_time (t) (z : E) : Plate.rigid t 0 z = Plate.shift t z := by
  ext i <;> fin_cases i <;> simp [rigid_eq, Plate.shift]

theorem rigid_add (t θ v φ) (z : E) :
    Plate.rigid t θ (Plate.rigid v φ z) = Plate.rigid (t+v) (θ+φ) z := by
  ext i <;> fin_cases i <;> simp [rigid_eq,K.cos_add,K.sin_add] <;> ring

theorem rigid_neg (t θ) (z : E) :
    Plate.rigid (-t) (-θ) (Plate.rigid t θ z) = z := by
  simp [rigid_add,rigid_time,Plate.shift]

theorem turn_zero (m) : Plate.Turn m 0 := by simp [Plate.Turn]

/-! ### Receiving the signal -/

def Lit (p : RackPair) (z : E) := ∃ i x, (p i).shows z x

namespace Mounted
variable {p : RackPair} {w : ℝ} {f : Plate.Frame K} {a : Hall K} {r : Hy (Fin 2 → Film)}
variable (h : Mounted p w f a r) {z x : E} {i : Fin 2}

theorem dark (d : ¬ Lit p z) (big) : receive p big z = 0 := by
  have n (i) : ¬ ∃ x, (p i).shows z x := fun e => d ⟨i,e⟩
  simp [receive,Card.pick,n]

include h

theorem pick (d : (p i).shows z x) (big) :
    (p i).pick big i z = (p i).signal st big i x := by
  have t : ∃ y, (p i).shows z y := ⟨x,d⟩
  obtain ⟨_,m,e⟩ := (h.socket i).sheet d.1 t.choose_spec.1
  rw [Card.pick,dite_eq_left t,e,(h.payload i).signal_act d.2 m]

theorem darkPick (d : (p i).shows z x) (big) {j} (l : i ≠ j) : (p j).pick big j z = 0 := by
  have n : ¬ ∃ y, (p j).shows z y := by
    rintro ⟨_,e⟩
    have a := d.2.trans_eq ((h.socket i).axial d.1)
    have b := e.2.trans_eq ((h.socket j).axial e.1)
    fin_cases i <;> fin_cases j <;> simp [sign] at a b l <;> linarith
  rw [Card.pick,dite_eq_right n]

theorem recv (d : (p i).shows z x) (big) :
    receive p big z = (p i).signal st big i x := by
  fin_cases i
  · rw [receive,h.darkPick d big (j := 1) (by decide),add_zero]
    exact h.pick d big
  · rw [receive,h.darkPick d big (j := 0) (by decide),zero_add]
    exact h.pick d big

theorem cover (d : (p i).shows z x) (big) :
    (mount p big).cover z = taper st big (p i).hub.s x :=
  congrArg Prod.fst (h.recv d big)

theorem lab (d : (p i).shows z x) (big) :
    (mount p big).H z = (mount p big).cover z * (p i).lab x := by
  rw [h.cover d]; exact congrArg (fun y => y.2.1) (h.recv d big)

theorem integral (d : (p i).shows z x) (big) :
    Plate.pPhi z + (mount p big).Y z = sign i * (p i).Y x := by
  have m : (mount p big).Y z = sign i * ((p i).Y x - P x) :=
    congrArg (fun y => y.2.2) (h.recv d big)
  rw [m,(h.socket i).axial d.1,mul_sub,sign_inv]; ring

theorem active {big} (l : receive p big z ≠ 0) :
    ∃ i x, (p i).shows z x ∧ (p i).hub.s.Table 5 x := by
  by_cases d : Lit p z
  · obtain ⟨i,x,u⟩ := d
    refine ⟨i,x,u,?_⟩
    by_contra n
    exact l ((h.recv u big).trans ((h.payload i).signal_zero u.2 n big i))
  · exact (l (dark d _)).elim

theorem pickRead {y : Hy (DeckPt ℝ)} (n : Reads z y) (s : z ∈ Plate.slit) (i big) :
    Reads ((p i).pick big i z) ((r i).pick big i y) := by
  have e : Ev ((r i).gate y = none ∨ ∃ x, (r i).gate y = some x) := .of_forall (by
    intro; cases (r i).gate y <;> simp)
  rcases ev_or.mp e with u|u
  · have m : (p i).pick big i z = 0 := by
      by_cases t : ∃ x, (p i).shows z x
      · obtain ⟨x,d⟩ := t
        have v : ¬ (p i).hub.s.Table 5 x := fun a =>
          ev_not.mp ((h.socket i).emits n d.1 d.2 a) u
        rw [h.pick d,(h.payload i).signal_zero d.2 v]
      · rw [Card.pick,dite_eq_right t]
    rw [m]
    exact Reads.zero.congr (u.mono (fun e => by simp [Film.pick,e]))
  · obtain ⟨_,t⟩ := ev_exists.mp u
    obtain ⟨x,v,j,k⟩ := (h.socket i).reads n s t
    rw [h.pick ⟨j,k⟩]
    exact ((h.payload i).signalRead v k big i).congr
      (t.mono (fun e => by simp [Film.pick,e]))

theorem reps (big) : (mount p big).Reps (mountRaw r big) :=
  ⟨fun _ s _ n => ((h.pickRead n s 0 big).add (h.pickRead n s 1 big)).fst,
    fun _ s _ n => ((h.pickRead n s 0 big).add (h.pickRead n s 1 big)).snd.fst,
    fun _ s _ n => ((h.pickRead n s 0 big).add (h.pickRead n s 1 big)).snd.snd⟩

theorem zoom (d : (p i).shows z x) {u} (l : 0 < u) :
    (p i).shows (Plate.zoom u z) (Plate.zoom u x) :=
  ⟨(h.socket i).zoom d.1 _,mul_pos l d.2⟩

theorem scale (big) (z) {u} (l : 0 < u) :
    receive p big (Plate.zoom u z) = scaleNode u (receive p big z) := by
  by_cases b : Lit p z
  · obtain ⟨i,x,d⟩ := b
    rw [h.recv d,h.recv (h.zoom d l),(h.payload i).signal_zoom d.2 l]
  have v : ¬ Lit p (Plate.zoom u z) := by
    rintro ⟨i,_,d⟩
    have m := h.zoom d (inv_pos.mpr l)
    rw [show Plate.zoom u⁻¹ (Plate.zoom u z) = z by simp [Plate.zoom,l.ne']] at m
    exact b ⟨i,_,m⟩
  rw [dark b,dark v]
  simp [scaleNode]; rfl

theorem rigid (d : (p i).shows z x) (t θ) :
    (p i).shows (Plate.rigid t θ z) ((p i).hub.slide i t θ x) :=
  ⟨(h.socket i).rigid d.1 _ _,d.2⟩

theorem dim (d : ¬ Lit p z) (t θ) : ¬ Lit p (Plate.rigid t θ z) := by
  rintro ⟨i,x,e⟩
  have j := h.rigid e (-t) (-θ)
  rw [rigid_neg] at j
  exact d ⟨i,_,j⟩

theorem cover_rigid (big z t θ) :
    (mount p big).cover (Plate.rigid t θ z) = (mount p big).cover z := by
  by_cases b : Lit p z
  · obtain ⟨i,x,d⟩ := b
    rw [h.cover d,h.cover (h.rigid d t θ),Hub.slide,Rig.taper_move]
  · simp [mount,graft,dark b,dark (h.dim b _ _)]

theorem slide (big z) {t θ} (u : Plate.Turn f.freq t) (v : Plate.Turn f.m θ) :
    receive p big (Plate.rigid t θ z) = receive p big z := by
  by_cases b : Lit p z
  · obtain ⟨i,x,d⟩ := b
    obtain ⟨_,j,m⟩ := (h.socket i).slides u v
    rw [h.recv d,h.recv (h.rigid d t θ),m,(h.payload i).signal_act d.2 j]
  · rw [dark b,dark (h.dim b _ _)]

theorem time (big z) {t} (u : Plate.Turn f.freq t) :
    receive p big (Plate.shift t z) = receive p big z := by
  rw [← rigid_time, h.slide _ _ u (turn_zero _)]

theorem spin (big z) {θ} (v : Plate.Turn f.m θ) :
    receive p big (Plate.rot θ z) = receive p big z := by
  rw [← rigid_turn, h.slide _ _ (turn_zero _) v]

/-- Off full coverage, even the other patch has axial symmetry.
Also here the integral agrees with angular momentum. -/
theorem toric {big} (u : (mount p big).cover z ≠ 1) (b) :
    (mount p b).Y z = 0 ∧
    ∀ t θ, (mount p b).H (Plate.rigid t θ z) = (mount p b).H z := by
  by_cases d : Lit p z
  · obtain ⟨i,x,d⟩ := d
    have n := (h.payload i).clean.bd
    rw [h.cover d] at u
    obtain ⟨k,m⟩ := (h.payload i).plays.outer x d.2 (fun e =>
      u (n.taper_inner _ (n.table_mono e (by norm_num))))
    constructor
    · have v := h.integral d b
      rw [m,(h.socket i).axial d.1,sign_inv] at v
      exact (add_eq_left.mp v)
    · intro t θ
      rw [h.lab d,h.lab (h.rigid d t θ),h.cover_rigid,Core.lab,Hub.slide,k]
      rfl
  · simp [mount,graft,dark d,dark (h.dim d _ _)]

/-- If we blend with any base graph using the big patch, the small patch
is already a piece of the result. -/
theorem double (v : K) : (mount p false).H z =
    (mount p false).cover z * ((mount p true).H z + (1 - (mount p true).cover z)*v) := by
  by_cases d : Lit p z
  · obtain ⟨i,x,d⟩ := d
    rw [h.lab d,h.lab d,h.cover d,h.cover d]
    by_cases e : taper st false (p i).hub.s x = 0
    · simp [e]
    have n := (h.payload i).clean.bd
    rw [n.taper_one (big := true) (n.table_mono (n.taper_support e) (by norm_num [rim]))]
    ring
  · simp [mount,graft,dark d]

theorem lower (big z) {c : K} (u : c ≤ 1)
    (v : ∀ i, c ≤ (p i).hub.s.t ^ 4002) :
    c * |Plate.pPhi z| ≤ |Plate.pPhi z + (mount p big).Y z| := by
  by_cases d : Lit p z
  · obtain ⟨i,x,d⟩ := d
    have e := abs_of_pos d.2
    nth_rw 1 [(h.socket i).axial d.1, abs_mul, sign_abs, one_mul] at e
    rw [h.integral d,abs_mul,sign_abs,one_mul,e]
    exact ((mul_le_mul_of_nonneg_right (v i) d.2.le).trans
      ((h.payload i).plays.lower _ d.2)).trans (le_abs_self _)
  · simpa [mount,graft,dark d] using mul_le_of_le_one_left (abs_nonneg (Plate.pPhi z)) u

theorem nonneg : 0 ≤ w := (h.payload 0).clean.nonneg

end Mounted

/-! ### Regularity and drift -/

theorem Loaded.center {z y : E} {q} (u : Loaded q z) (n : 0 ≤ q) (m : y ∈ disc q z) :
    Loaded q y := by
  have d : High q (y.2-z.2) := (mem_disc.mp m).snd
  exact ⟨by simpa using (d.price.mono (by rarith [n] : -q ≤ q)).add u.1,
    by simpa using u.2.sub d.sub_symm⟩

theorem loaded_band {z : E} (b : z ∈ Plate.band) {q} (n : 0 ≤ q) : Loaded q z := by
  change ExactPrice 0 z.2 at b
  exact ⟨b.price.mono (by rarith [n]),b.low.mono n⟩

theorem loaded_slit {z : E} (s : z ∈ Plate.slit) (w : ℝ) : ∃ q, w ≤ q ∧ Loaded q z := by
  obtain ⟨x,d⟩ := exists_low s
  obtain ⟨y,e⟩ := exists_price z.2
  exact ⟨max w (max x (-y)),le_max_left ..,
    e.mono (neg_le.mp (le_max_of_le_right (le_max_right ..))),
    d.mono (le_max_of_le_right (le_max_left ..))⟩

variable [ArcTheory] [ElemTheory]

theorem dark_drift {H Y : E → K} {z : E} (m : ∀ᶠ y in nhdsZ z, H y = 0 ∧ Y y = 0) :
    Plate.drift H (Plate.pPhi + Y) z = 0 := by
  have e (v) := difZ_congr (m.mono (fun _ n => n.1)) v
  let v := Plate.charVec H z
  have h (i) : v.1 (Fin.succ i) = 0 := by simp [v,Plate.charVec,Plate.dp,e]
  have k (i) : v.2 i = 0 := by simp [v,Plate.charVec,Plate.dx,e]
  have y : Plate.pPhi + Y =ᶠ[nhdsZ z] Plate.pPhi := m.mono fun _ n => by simp [n.2]
  have d := HasDifZ.id (x := z) (v := v)
  have p := ((d.fst.apply 1).mul (d.snd.apply 1)).sub
    ((d.fst.apply 2).mul (d.snd.apply 0))
  rw [Plate.drift,difZ_congr y]
  have a : v.1 1 = 0 := h 0
  have b : v.1 2 = 0 := h 1
  rw [a,b,k,k] at p
  simp only [zero_mul,mul_zero,add_zero,sub_self] at p
  exact p.difZ

namespace Mounted
variable {p : RackPair} {w : ℝ} {f : Plate.Frame K} {a : Hall K} {r : Hy (Fin 2 → Film)}
variable (h : Mounted p w f a r) {z : E}
include h

theorem lit_drift {φ : E → E} {i big}
    (c : HolAt (mount p big).H z) (c' : HolAt φ z)
    (l : (p i).shows z (φ z)) (j : (p i).hub.Hook φ z)
    (e : ∀ᶠ y in nhdsZ z, (p i).shows y (φ y) ∧ (p i).hub.Hook φ y) :
    Plate.drift (mount p big).H (Plate.pPhi + (mount p big).Y) z = 0 := by
  have d := h.payload i
  have m := (h.socket i).m
  have k := char_pull c' c (d.patchHol l.2 big) m m (.const 0)
    (e.mono fun y u v => by
      rw [tau,tau,(u.2 v).1,(u.2 v).2,h.lab u.1,h.cover u.1,Core.patch]
      simp
      ring)
    (fun v => (j v).1)
  have b := d.plays.integral.hol l.2
  have s := (HasDifZ.const (sign i)).mul ((c'.hasDifZ (Plate.charVec (mount p big).H z)).comp b)
  have t := d.patchDrift l.2 big
  rw [Plate.drift] at t
  rw [k,b.difZ_dir_smul,t,smul_zero,zero_mul,mul_zero,zero_add] at s
  exact (s.congr (e.mono fun y u => (h.integral u.1 big).symm)).difZ

theorem fair_drift (big) {q} (l : w ≤ q) (u : Loaded q z) :
    FairZ (mountFee q) z (receive p big) ∧
    Plate.drift (mount p big).H (Plate.pPhi + (mount p big).Y) z = 0 := by
  have n := h.nonneg.trans l
  have n' : q ≤ mountFee q := by unfold mountFee; rarith [n]
  by_cases b : ∀ y ∈ disc (mountFee q) z, receive p big y = 0
  · refine ⟨(FairZ.zero.mono (n.trans n')).congr (fun _ d => (b _ d).symm),dark_drift ?_⟩
    exact (eventually_high_nhdsZ (mountFee q)).mono fun y d => by
      simp [mount,graft,b y (mem_disc.mpr d)]
  push Not at b
  obtain ⟨y,d,e⟩ := b
  obtain ⟨i,x,m,t⟩ := h.active e
  obtain ⟨v,φ,rfl,k,g⟩ := (h.socket i).patch l (u.center n (disc_anti n' d)) m.1 m.2 t
  have u' : socketFee q ≤ mountFee q := by unfold socketFee mountFee; rarith [n]
  have j : ∀ y' ∈ disc (mountFee q) y, (p i).shows y' (φ y') ∧ (p i).hub.Hook φ y' := by
    intro y' d'
    obtain ⟨a,b⟩ := g y' (disc_anti u' d')
    refine ⟨⟨a, v.discPos m.2 (k.mapsTo (by rarith [v.nonneg]) (disc_anti ?_ d'))⟩,b⟩
    unfold socketFee mountFee; rarith [n]
  have dz : z ∈ disc (mountFee q) y := mem_disc.mpr (mem_disc.mp d).sub_symm
  have fz : FairZ (mountFee q) z (receive p big) := by
    have a := (h.payload i).signalFair m.2 big i (by unfold writeFee socketFee; rarith [l,n]) v
    exact (((k.thenFair a).mono (by unfold Payload.peak mountFee socketFee; rarith [n])).congr
      (fun _ n => (h.recv (j _ n).1 big).symm)).center dz
  exact ⟨fz,h.lit_drift fz.snd.fst.holAt ⟨_,k.hol.center (disc_anti u' dz)⟩ (j z dz).1 (j z dz).2
    ((eventually_high_nhdsZ _).mono fun _ d' => j _ (disc_subset dz (mem_disc.mpr d')))⟩

/-- The patch specs in the Silo protocol. -/
theorem ok (big) {c : K} (u : c ≤ 1) (v : ∀ i, c ≤ (p i).hub.s.t ^ 4002)
    (μ) {q : ℝ} (g : mountFee w ≤ q) :
    (mount p big).OK q f a μ c := by
  have n : 0 ≤ q :=
    le_trans (by unfold mountFee; rarith [h.nonneg]) g
  have d (z) (b : z ∈ Plate.band) :=
    (h.fair_drift big le_rfl (loaded_band b h.nonneg)).1.mono g
  have m := h.reps big
  exact {
    regular_cover := ⟨n,
      fun {z} _ _ l => (congrArg Prod.fst (h.scale big z l)).trans rfl,
      fun _ b => (d _ b).fst.hol,
      (m.cover.lifts.mono Plate.band_subset_slit),
      fun _ b => (d _ b).fst.price⟩
    regular_H := ⟨n,
      fun {z} _ _ l => congrArg (fun x => x.2.1) (h.scale big z l),
      fun _ b => (d _ b).snd.fst.hol,
      (m.H.lifts.mono Plate.band_subset_slit),
      fun _ b => (d _ b).snd.fst.price⟩
    regular_Y := ⟨n,
      fun {z} _ _ l => congrArg (fun x => x.2.2) (h.scale big z l),
      fun _ b => (d _ b).snd.snd.hol,
      (m.Y.lifts.mono Plate.band_subset_slit),
      fun _ b => (d _ b).snd.snd.price⟩
    time_cover := fun _ k _ _ => congrArg Prod.fst (h.time big _ k)
    time_H := fun _ k _ _ => congrArg (fun x => x.2.1) (h.time big _ k)
    time_Y := fun _ k _ _ => congrArg (fun x => x.2.2) (h.time big _ k)
    full := fun _ _ t => (h.toric t big).1
    axial := by intro z _ θ; rw [← rigid_turn,h.cover_rigid]
    spin_H := fun _ k _ _ => congrArg (fun x => x.2.1) (h.spin big _ k)
    spin_Y := fun _ k _ _ => congrArg (fun x => x.2.2) (h.spin big _ k)
    support := by
      intro z _ e
      have b : receive p big z ≠ 0 := fun j => e (by simp [Plate.Graft.ZeroAt,mount,graft,j])
      obtain ⟨i,_,m,_⟩ := h.active b
      exact (h.socket i).region m.1
    integral := by
      intro z t
      obtain ⟨_,l,b⟩ := loaded_slit (z := z) t.1 w
      exact (h.fair_drift big l b).2
    low := fun z _ => h.lower big z u v
  }

end Mounted
end

/-!
# The cylinder phase coordinates within the belt chart
-/

open ZoomCalc Ultra Set

/-! ### Choosing angles -/

namespace Rose
open AxK

def arg (x : Fin 4 → ℝ) := (⟨x 1, x 2⟩ : ℂ).arg

theorem aligns (x) : x 1 = Ax.cylrad x * Real.cos (arg x) ∧
    x 2 = Ax.cylrad x * Real.sin (arg x) := by
  let z : ℂ := ⟨x 1, x 2⟩
  have r : Ax.cylrad x = ‖z‖ := by simp [Ax.cylrad,Complex.norm_def,z,sq]
  rw [r]
  exact ⟨(Complex.norm_mul_cos_arg z).symm,(Complex.norm_mul_sin_arg z).symm⟩

variable [Zoom]

def Bears (x : KV 4) (θ : K) :=
  x 1 = cylrad x * θ.cos ∧ x 2 = cylrad x * θ.sin

variable [AxK.Theory]
variable {x : KV 4} {θ : K}

theorem read {y : Hy (Fin 4 → ℝ)} (m : Reads x y) : ∃ θ, Reads θ (arg y) ∧ Bears x θ := by
  obtain ⟨θ,n⟩ := Moderate.exists_value (x := arg y)
    ((Moderate.const Real.pi).of_bound (.of_abs_le (.of_forall
      ((Complex.abs_arg_le_pi _).trans (le_abs_self _)))))
  have r := model_cylrad (mem_univ x) m
  exact ⟨θ,n,(m 1).eq (r.mul n.cos) (.of_forall (aligns _).1),
    (m 2).eq (r.mul n.sin) (.of_forall (aligns _).2)⟩

theorem some (x) : ∃ θ, Bears x θ := by
  obtain ⟨θ,_,b⟩ := read (Reads.rep x)
  exact ⟨_,b⟩

theorem polar_bears {q} (d : q ∈ polarDom) : Bears (polar q) (q 1) := by
  rw [Bears,cylrad_polar d,polar_eq]
  simp [mul_assoc]

theorem bears_long {t} (d : x ∈ polarTarget t) : Bears x (longitude t x) :=
  by
    have h := polar_bears (polarInv_maps d).1
    rw [polar_polarInv d] at h
    exact h

theorem Bears.form (b : Bears x θ) (r : 0 < cylrad x) :
    basept (x 0) θ (srad x) (latitude x) ∈ polarDom ∧
    polar (basept (x 0) θ (srad x) (latitude x)) = x := by
  obtain ⟨q,d,rfl⟩ := exists_polar r
  rw [polar_zero,srad_polar d,latitude_polar d]
  refine ⟨d,?_⟩
  rw [Bears,cylrad_polar d] at b
  rw [polar_eq]
  funext i
  fin_cases i
  · rfl
  · simpa [mul_assoc] using b.1.symm
  · simpa [mul_assoc] using b.2.symm
  · rfl

theorem Bears.sheet (b : Bears x θ) {φ} (c : Bears x φ) (r : 0 < cylrad x) :
    ∃ n, IntK n ∧ φ = θ + n*circle := by
  obtain ⟨n,m,t⟩ := (polar_eq_polar_iff (b.form r).1 (c.form r).1).mp
    ((b.form r).2.trans (c.form r).2.symm)
  exact ⟨n,m,congrFun t 1⟩

theorem Bears.center (b : Bears x θ) (r : 0 < cylrad x) :
    longitude θ x = θ := by
  obtain ⟨d,e⟩ := b.form r
  rw [← e]
  exact longitude_polar ⟨d,by simpa using half_pos K.pi_pos⟩

theorem Bears.rot (b : Bears x θ) : AxK.rot (-θ) x 1 = cylrad x := by
  simp [AxK.rot,b.1,b.2]
  linear_combination cylrad x * K.sin_sq_add_cos_sq θ

theorem Bears.around (b : Bears x θ) (r : Low 0 (cylrad x)) {y} (n : y ∈ disc 0 x) :
    y ∈ polarTarget θ := by
  have d : High 0 (AxK.rot (-θ) y 1 - cylrad x) := by
    rw [← b.rot,← Pi.sub_apply,← rotM_mulVec,← rotM_mulVec,← Matrix.mulVec_sub]
    rw [rotM_mulVec]
    obtain ⟨p,k,t⟩ := mem_disc.mp n
    exact ⟨p,k,(price_rot _ t).apply _⟩
  have m := d.abs_lt r
  rw [abs_of_nonneg (cylrad_nonneg x)] at m
  exact show 0 < AxK.rot (-θ) y 1 by linarith [(abs_lt.mp m).1]

theorem Bears.branch (b : Bears x θ) (r : Low 0 (cylrad x)) {y} (n : y ∈ disc 0 x) :
    Bears y (longitude θ y) :=
  bears_long (b.around r n)

theorem Bears.moves (b : Bears x θ) (r : Low 0 (cylrad x)) : Moves 0 x (longitude θ) := by
  have d := hol_longitude (show Low 0 (AxK.rot (-θ) x 1) by rwa [b.rot])
  refine ⟨le_rfl,d.sub (.const _),?_⟩
  intro y n
  rw [neg_zero,b.center ((cylrad_nonneg _).lt_of_ne r.ne_zero.symm)]
  exact Price.pi_const.of_abs_le (((polarInv_maps (b.around r n)).2.le.trans
    (half_le_self K.pi_pos.le)).trans (le_abs_self _))

theorem radiusFair (l : Low 0 (cylrad x)) (u : Price 0 (cylrad x)) :
    FairZ 0 x cylrad :=
  ⟨le_rfl,hol_cylrad l,fun y n => by
    simpa using (price_cylrad_sub (mem_disc.mp n).price).add u⟩

end Rose

/-! ### In the belt

Belt phase space coordinates have the actual meridian momenta
(in length units of the belt).
-/

section
variable {F : Type} [Field F]

/-- Meridian coordinates in the belt. -/
def wings (z : DeckPt F) : Fin 2 → F := ![z.1 2, z.1 3]

/-- Time and axial shift of a point in belt phase space. -/
def fly (t θ : F) : DeckPt F → DeckPt F := move t θ 0

namespace Hub
variable (g : Hub F)

def width := g.s.τ ^ 2

def plane (z : DeckPt F) := basept 0 (z.1 2/g.rad) (z.1 3/g.rad) 0

def aim (i : Fin 2) (z : DeckPt F) (θ r c s : F) : DeckPt F :=
  let p := sign i * z.2 0
  let u := c*z.2 1 + s*z.2 2
  let v := -s*z.2 1 + c*z.2 2
  (basept (g.m * z.1 0) (g.m * (sign i * z.1 1 - g.V * z.1 0)) (g.s.L*θ)
    ((r - g.mid)/g.width),
   triple p (g.m*g.rad*r*v / g.s.L) (g.m*g.rad*g.width*u))

def R (x : DeckPt F) := g.mid + g.width * pos x

def angle (x : DeckPt F) := x.1 2 / g.s.L

/-- Radial and tangential components of the belt momentum. -/
def u (x : DeckPt F) := b x / (g.m*g.rad*g.width)
def v (x : DeckPt F) := g.s.L * J x / (g.m*g.rad*g.R x)

def lay (i : Fin 2) (x : DeckPt F) (c s : F) : DeckPt F :=
  (basept (x.1 0/g.m) (sign i * ((x.1 1 + g.V*x.1 0) / g.m))
     (g.rad*g.R x*c) (g.rad*g.R x*s),
   triple (sign i * P x) (g.u x*c-g.v x*s) (g.u x*s+g.v x*c))

end Hub
end

namespace Hub

def radiusR (g : Hub ℝ) (z : DeckPt ℝ) := Ax.cylrad (g.plane z)

def aimR (g : Hub ℝ) (i) (z) :=
  let θ := Rose.arg (g.plane z)
  g.aim i z θ (g.radiusR z) (Real.cos θ) (Real.sin θ)

def layR (g : Hub ℝ) (i) (x) :=
  g.lay i x (Real.cos (g.angle x)) (Real.sin (g.angle x))

variable [Zoom]

structure Nice (g : Hub K) (w : ℝ) : Prop where
  clean : g.s.Clean w
  mid : 9/10 ≤ g.mid ∧ g.mid ≤ 11/10
  rad : 0 < g.rad ∧ g.rad ≤ 1/100
  lowRad : Low w g.rad
  lowM : Low w g.m
  priceM : Price (-w) g.m
  priceV : Price (-w) g.V

section
variable (g : Hub K)

def radius (z : E) := AxK.cylrad (g.plane z)

def castAt (i) (z : E) (θ : K) := g.aim i z θ (g.radius z) θ.cos θ.sin

def flat (i) (x : E) := g.lay i x (g.angle x).cos (g.angle x).sin

def Ring (z : E) : Prop := 1/2 ≤ g.radius z ∧ g.radius z ≤ 2

structure Focus (i : Fin 2) (z x : E) : Prop where
  ring : g.Ring z
  bearing : Rose.Bears (g.plane z) (g.angle x)
  eq : g.castAt i z (g.angle x) = x

end

namespace Nice
variable {g : Hub K} {w} (h : g.Nice w)
include h

theorem width_pos : 0 < g.width := pow_pos (pow_pos h.clean.bd.t_pos _) _

theorem R_cast (i z θ) : g.R (g.castAt i z θ) = g.radius z := by
  simp [R,pos,castAt,aim,mul_div_cancel₀ _ h.width_pos.ne']

theorem angle_cast (i z θ) : g.angle (g.castAt i z θ) = θ :=
  mul_div_cancel_left₀ _ h.clean.bd.L_ne

theorem focus {z} (r : g.Ring z) {θ} (t : Rose.Bears (g.plane z) θ) (i) :
    g.Focus i z (g.castAt i z θ) :=
  ⟨r,by rwa [h.angle_cast],by rw [h.angle_cast]⟩

theorem R_eq {z x i} (t : g.Focus i z x) : g.R x = g.radius z :=
  (congrArg g.R t.eq.symm).trans (h.R_cast ..)

theorem z2 {z} {θ} (t : Rose.Bears (g.plane z) θ) :
    z.1 2 = g.rad * g.radius z * θ.cos := by
  rw [mul_assoc,mul_comm,← div_eq_iff h.rad.1.ne']
  exact t.1

theorem z3 {z} {θ} (t : Rose.Bears (g.plane z) θ) :
    z.1 3 = g.rad * g.radius z * θ.sin := by
  rw [mul_assoc,mul_comm,← div_eq_iff h.rad.1.ne']
  exact t.2

theorem flat_cast {z} (r : 0 < g.radius z) {θ} (t : Rose.Bears (g.plane z) θ) (i) :
    g.flat i (g.castAt i z θ) = z := by
  have m := h.lowM.ne_zero
  have w := h.width_pos
  have a := h.rad.1
  have := h.clean.bd.L_ne
  have u : g.u (g.castAt i z θ) = θ.cos*z.2 1 + θ.sin*z.2 2 :=
    mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero m a.ne') w.ne')
  have v : g.v (g.castAt i z θ) = -θ.sin*z.2 1 + θ.cos*z.2 2 := by
    rw [Hub.v,h.R_cast]
    simp only [J,castAt,aim,triple_1]
    field_simp
  rw [flat,h.angle_cast,lay,u,v,h.R_cast]
  simp only [P,castAt,aim,triple_0,basept_0,basept_1,sign_inv]
  rw [← h.z2 t,← h.z3 t,mul_div_cancel_left₀ _ m,
    show (g.m * (sign i * z.1 1 - g.V * z.1 0) + g.V * (g.m * z.1 0)) / g.m =
      sign i * z.1 1 by field_simp; ring,sign_inv]
  ext j
  · fin_cases j <;> rfl
  fin_cases j <;> simp
  · linear_combination z.2 1 * K.sin_sq_add_cos_sq θ
  · linear_combination z.2 2 * K.sin_sq_add_cos_sq θ

theorem flat_eq {z x i} (t : g.Focus i z x) : g.flat i x = z :=
  (congrArg (g.flat i) t.eq.symm).trans
    (h.flat_cast ((by norm_num : (0:K)<1/2).trans_le t.ring.1) t.bearing i)

variable [AxK.Theory]

theorem plane_flat (i x) : g.plane (g.flat i x) =
    basept 0 (g.R x * (g.angle x).cos) (g.R x * (g.angle x).sin) 0 := by
  simp [plane,flat,lay,mul_assoc,mul_div_cancel_left₀ _ h.rad.1.ne']

theorem radius_flat (i) {x} (r : 0 < g.R x) : g.radius (g.flat i x) = g.R x := by
  apply (sq_eq_sq₀ (AxK.cylrad_nonneg _) r.le).mp
  rw [AxK.cylrad_sq,h.plane_flat,basept_1,basept_2]
  linear_combination g.R x ^ 2 * K.sin_sq_add_cos_sq (g.angle x)

theorem focus_flat (i) {x} (t : 1/2 ≤ g.R x ∧ g.R x ≤ 2) :
    g.Focus i (g.flat i x) x := by
  have m := h.lowM.ne_zero
  have w := h.width_pos
  have a := h.rad.1
  have l := h.clean.bd.L_ne
  have r : 0 < g.R x := (by norm_num : (0:K)<1/2).trans_le t.1
  have k := h.radius_flat i r
  constructor
  · rwa [Ring,k]
  · rw [Rose.Bears, show AxK.cylrad (g.plane (g.flat i x)) = _ from k,h.plane_flat]
    exact ⟨rfl,rfl⟩
  · rw [castAt,k]
    let z := g.flat i x
    let θ := g.angle x
    have hu : θ.cos * z.2 1 + θ.sin*z.2 2 = g.u x := by
      simp only [z,θ,flat,lay,triple_1,triple_2]
      linear_combination g.u x * K.sin_sq_add_cos_sq (g.angle x)
    have hv : -θ.sin*z.2 1 + θ.cos*z.2 2 = g.v x := by
      simp only [z,θ,flat,lay,triple_1,triple_2]
      linear_combination g.v x * K.sin_sq_add_cos_sq (g.angle x)
    simp only [aim]
    rw [hu,hv]
    simp only [flat,lay,triple_0,basept_0,basept_1,sign_inv]
    ext j
    · fin_cases j <;> simp [angle,R,pos] <;> field_simp
      ring
    · fin_cases j <;> simp [u,v,P,J,b] <;> field_simp

end Nice

namespace Focus
variable {g : Hub K} {z x : E} {i : Fin 2}

theorem zoom (t : g.Focus i z x) (l : K) : g.Focus i (Plate.zoom l z) (Plate.zoom l x) := by
  refine ⟨t.ring,t.bearing,?_⟩
  change g.castAt i (Plate.zoom l z) (g.angle x) = _
  refine Eq.trans ?_ (congrArg (Plate.zoom l) t.eq)
  refine Prod.ext rfl ?_
  simp only [Plate.zoom,castAt,aim]
  funext j
  have r : g.radius (z.1,l • z.2) = g.radius z := rfl
  fin_cases j <;> simp [r] <;> ring

theorem axial (t : g.Focus i z x) : P x = sign i * z.2 0 := congrArg P t.eq.symm

end Focus

theorem plane_fly (g : Hub K) (t θ z) : g.plane (fly t θ z) = g.plane z := by
  simp [plane,fly,move]

theorem radius_fly (g : Hub K) (t θ z) : g.radius (fly t θ z) = g.radius z := by
  rw [radius,plane_fly]; rfl

theorem cast_fly (g : Hub K) (i t θ z α) :
    g.castAt i (fly t θ z) α = g.slide i t θ (g.castAt i z α) := by
  rw [castAt,radius_fly,castAt]
  refine Prod.ext ?_ rfl
  funext j
  fin_cases j <;> simp [aim,fly,slide,move] <;> ring

theorem Focus.fly_eq {g : Hub K} {i z x} (l : g.Focus i z x) (t θ) :
    g.Focus i (fly t θ z) (g.slide i t θ x) := by
  have a : g.angle (g.slide i t θ x) = g.angle x := by simp [angle,slide,move]
  exact ⟨by rw [Ring,radius_fly]; exact l.ring, by rw [plane_fly,a]; exact l.bearing,
    by rw [cast_fly,a,l.eq]⟩

theorem sheet [AxK.Theory] {g : Hub K} {i z x y}
    (t : g.Focus i z x) (u : g.Focus i z y) :
    ∃ n, IntK n ∧ y = move 0 0 (g.s.L * (n*circle)) x := by
  have r : 0 < g.radius z := (by norm_num : (0:K)<1/2).trans_le t.ring.1
  obtain ⟨n,l,a⟩ := t.bearing.sheet u.bearing r
  refine ⟨n,l,u.eq.symm.trans (Eq.trans ?_ (congrArg _ t.eq))⟩
  have c : (g.angle y).cos = (g.angle x).cos := mul_left_cancel₀ r.ne'
    (u.bearing.1.symm.trans t.bearing.1)
  have s : (g.angle y).sin = (g.angle x).sin := mul_left_cancel₀ r.ne'
    (u.bearing.2.symm.trans t.bearing.2)
  rw [castAt,c,s,a]
  refine Prod.ext ?_ rfl
  funext j
  fin_cases j <;> simp [castAt,aim,move,mul_add]

/-! ### The contact calculation -/

namespace Nice
variable [ArcTheory] [ElemTheory]
variable {g : Hub K} {w} (h : g.Nice w)
include h

omit h in
theorem times {f : E → K} {z v a} (d : HasDifZ f z v a) (c : K) :
    HasDifZ (fun y => c*f y) z v (c*a) :=
  ((HasDifZ.const c).mul d).congr_value (by ring)

/-- If we pass through a belt chart and lift further to cylinder coordinates. -/
theorem contact {z : E} {v u t} {i} {φ ψ : E → E}
    (l : HasDifZ φ z v u) (k : HasDifZ ψ z v t)
    (f : g.Focus i (ψ z) (φ z))
    (j : ∀ᶠ y in nhdsZ z, g.Focus i (ψ y) (φ y)) :
    u.1 0 = g.m*t.1 0 ∧
      (φ z).2 ⬝ᵥ space u = g.m * ((ψ z).2 ⬝ᵥ space t - g.V*P (φ z)*t.1 0) := by
  let eq (m : Fin 4) :=
    j.mono (fun y p => congrArg (fun x : E => x.1 m) p.eq)
  refine ⟨(l.fst.apply 0).uniq ((times (k.fst.apply 0) g.m).congr (eq 0)),?_⟩
  have vu := (l.fst.apply 1).uniq
    ((times ((times (k.fst.apply 1) (sign i)).sub (times (k.fst.apply 0) g.V)) g.m).congr (eq 1))
  have ang : HasDifZ (fun y => g.angle (φ y)) z v (u.1 2/g.s.L) := by
    simpa only [angle,div_eq_inv_mul] using times (l.fst.apply 2) g.s.L⁻¹
  have rd : HasDifZ (fun y => g.radius (ψ y)) z v (g.width * u.1 3) :=
    (((HasDifZ.const g.mid).add (times (l.fst.apply 3) g.width)).congr_value (zero_add _)).congr
      (j.mono (fun _ d => h.R_eq d))
  have t2 := (k.fst.apply 2).uniq (((times rd g.rad).mul ang.cos).congr
    (j.mono fun _ d => (h.z2 d.bearing).symm))
  have t3 := (k.fst.apply 3).uniq (((times rd g.rad).mul ang.sin).congr
    (j.mono fun _ d => (h.z3 d.bearing).symm))
  rw [congrArg Prod.snd f.eq.symm,f.axial]
  simp only [dotProduct,Fin.sum_univ_three,space,castAt,aim,triple_0,triple_1,triple_2,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show Fin.succ 2 = (3 : Fin 4) from rfl]
  rw [vu,t2,t3]
  linear_combination g.m * t.1 1 * sign_inv i ((ψ z).2 0)

end Nice

/-! ### Coverage, fees and the radial portion of the gate -/

namespace Nice
variable {g : Hub K} {w} (h : g.Nice w)
include h

theorem mono {q} (l : w ≤ q) : g.Nice q :=
  ⟨h.clean.mono l,h.mid,h.rad,h.lowRad.mono l,h.lowM.mono l,
    h.priceM.mono (neg_le_neg l),h.priceV.mono (neg_le_neg l)⟩

theorem nonneg : 0 ≤ w := h.clean.nonneg

theorem priceRad : Price 0 g.rad :=
  Price.one.of_abs_le (by rw [abs_one,abs_of_pos h.rad.1]; linarith [h.rad.2])

theorem priceMid : Price 0 g.mid :=
  (Price.ofNat 2).of_abs_le (by rw [abs_of_pos (show 0 < g.mid by linarith [h.mid.1])]
                                exact le_trans (by linarith [h.mid.2]) (le_abs_self _))

theorem priceWidth : Price 0 g.width :=
  ((h.clean.price_t.pow 100).pow 2).mono (by simp)

theorem lowWidth : Low (200*w) g.width :=
  ((h.clean.low_t_pow 100).pow 2).mono (by push_cast; rarith)

theorem table_R {x} (t : g.s.Table 5 x) : 4/5 ≤ g.R x ∧ g.R x ≤ 6/5 := by
  have l := h.clean.bd
  have d : |g.width * pos x| ≤ 1/10 := by
    rw [show g.width = g.s.t^140 * g.s.t^60 by unfold width Rig.τ; ring, mul_assoc,
      abs_mul,abs_of_pos (pow_pos l.t_pos _)]
    have m : g.s.t^140 ≤ g.s.t := pow_le_of_le_one l.t_pos.le l.tiny.le (by decide)
    exact (mul_le_mul (m.trans l.small) t.1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  unfold R
  obtain ⟨m,n⟩ := abs_le.mp d
  constructor <;> linarith [h.mid.1,h.mid.2]

theorem inside {i z x} (p : g.Focus i z x) (t : g.s.Table 5 x) :
    4/5 ≤ g.radius z ∧ g.radius z ≤ 6/5 := by
  rw [← h.R_eq p]
  exact h.table_R t

theorem wings_bound {i z x} (p : g.Focus i z x) (j) : |wings z j| ≤ 1/50 := by
  have l : |g.rad * g.radius z| ≤ 1/50 := by
    have d : 0 ≤ g.radius z := by linarith [p.ring.1]
    rw [abs_of_nonneg (mul_nonneg h.rad.1.le d)]
    exact (mul_le_mul h.rad.2 p.ring.2 d (by norm_num)).trans (by norm_num)
  fin_cases j <;> simp [wings, -one_div]
  · rw [h.z2 p.bearing, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (K.abs_cos_le_one _)).trans l
  · rw [h.z3 p.bearing, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (K.abs_sin_le_one _)).trans l

end Nice

/-- Size needed in test for tiny axial momentum. -/
def guard {F : Type} [Field F] [LinearOrder F] (g : Hub F) :=
  2 + ((5*g.s.edge*g.s.q)/g.s.τ) / |g.m*g.rad*g.width| +
    (|g.s.L| * (5*g.s.edge)) / (|g.m*g.rad| * (1/2))

def Check (g : Hub ℝ) (i : Fin 2) (z : DeckPt ℝ) : Prop :=
  1/2 < g.radiusR z ∧ g.radiusR z < 2 ∧
    0 < sign i * z.2 0 ∧ ∀ j, |z.2 j| < g.guard * (sign i * z.2 0)

namespace Nice
variable [AxK.Theory] {g : Hub K} {w} (h : g.Nice w)
include h

theorem guarded {i z x} (l : g.Focus i z x) (k : 0 < P x) (t : g.s.Table 5 x) (j) :
    |z.2 j| < g.guard * P x := by
  have de := h.clean.bd.edge_pos
  have dq := h.clean.bd.q_pos
  have dt : 0 < g.s.τ := pow_pos h.clean.bd.t_pos _
  have dm : 0 < |g.m*g.rad| := abs_pos.mpr (mul_ne_zero h.lowM.ne_zero h.rad.1.ne')
  have dw : 0 < |g.m*g.rad*g.width| :=
    abs_pos.mpr (mul_ne_zero (abs_pos.mp dm) h.width_pos.ne')
  have bu : |g.u x| ≤ ((5*g.s.edge*g.s.q)/g.s.τ) / |g.m*g.rad*g.width| * P x := by
    have r := t.2.2
    rw [Rig.k,abs_mul,abs_of_pos dt,abs_div,abs_of_pos (mul_pos dq k)] at r
    rw [u,abs_div]
    field_simp at r ⊢
    exact r
  have bv : |g.v x| ≤ (|g.s.L| * (5*g.s.edge)) / (|g.m*g.rad| * (1/2)) * P x := by
    have r := t.2.1
    rw [Ray.j,abs_div,abs_of_pos k, div_le_iff₀ k] at r
    rw [v,abs_div,abs_mul,abs_mul (g.m*g.rad),div_mul_eq_mul_div,mul_assoc |g.s.L|]
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left r (abs_nonneg _))
      (by positivity)
    rw [h.R_eq l]
    exact mul_le_mul_of_nonneg_left (l.ring.1.trans (le_abs_self _)) dm.le
  have ba : |z.2 j| ≤ P x + (|g.u x|+|g.v x|) := by
    rw [← h.flat_eq l]
    fin_cases j <;> simp [flat,lay,abs_mul,sign_abs,abs_of_pos k]
    · positivity
    · apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      exact le_add_of_nonneg_of_le k.le (add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (K.abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (K.abs_sin_le_one _)))
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact le_add_of_nonneg_of_le k.le (add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (K.abs_sin_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (K.abs_cos_le_one _)))
  rw [guard,add_mul,add_mul, add_assoc]
  exact ba.trans_lt (add_lt_add_of_lt_of_le (by linarith only [k]) (add_le_add bu bv))

theorem priceGuard : Price (-(10^4*w)) g.guard := by
  have m := h.lowM.mul h.lowRad
  have e := (Price.ofNat 5).mul h.clean.edge
  have half : Low 0 (1/2 : K) :=
    by simpa using ((Price.ofNat 2).inv (by norm_num : (2:K) ≠ 0))
  exact (((Price.ofNat 2).mono (by rarith [h.nonneg])).add
    ((((e.mul h.clean.price_q).div (h.clean.low_t_pow 100)).div (m.mul h.lowWidth).abs).mono
      (by push_cast; rarith [h.nonneg]))).add
    (((h.clean.price_L.abs.mul e).div (m.abs.mul half)).mono (by rarith [h.nonneg]))

theorem axialLow {i z x} (l : g.Focus i z x) (k : 0 < P x) (t : g.s.Table 5 x)
    (m : Loaded w z) : Low (10^5*w) (P x) := by
  intro b
  have u : High w (g.guard * P x) := (h.priceGuard.mul_high b).mono (by rarith [h.nonneg])
  exact m.2 (high_pi_iff.mpr (fun j => u.of_abs_le ((h.guarded l k t j).le.trans (le_abs_self _))))

end Nice

namespace Link
variable [AxK.Theory] {g : Hub K} {r : Hy (Hub ℝ)} (l : g.Link r) {w} (h : g.Nice w)
include l h

theorem plane {z} {y : Hy (DeckPt ℝ)} (m : Reads z y) :
    Reads (g.plane z) (r.plane y) := by
  unfold Hub.plane basept
  zread [m,l.rad] <;> exact h.rad.1.ne'

theorem radius {z} {y : Hy (DeckPt ℝ)} (m : Reads z y) :
    Reads (g.radius z) (r.radiusR y) :=
  AxK.model_cylrad (mem_univ _) (l.plane h m)

theorem guard : Reads g.guard r.guard := by
  unfold Hub.guard width Rig.τ
  have := h.lowM.ne_zero
  have := h.rad.1
  have := h.clean.bd.t_pos
  zread [l.rad,l.m,l.s.q,l.s.t,l.s.L,l.s.edge] <;> positivity

theorem emits [ArcTheory] [GenericTheory] [TransferTheory]
    {z x i} {y : Hy (DeckPt ℝ)} (m : Reads z y) (f : g.Focus i z x)
    (k : 0 < P x) (t : g.s.Table 5 x) : Ev (r.Check i y) := by
  have d : Reads (P x) (sign i * y.2 0) := f.axial.symm ▸ (sign_read _).mul (m.snd 0)
  have b := h.inside f t
  have a := l.radius h m
  refine ev_and.mpr ⟨Reads.ev_lt (show Reads (1/2) (1/2) by zread; norm_num)
    a (by linarith [b.1]),ev_and.mpr ⟨a.ev_lt (.ofNat 2) (by linarith [b.2]), ev_and.mpr
      ⟨d.ev_pos k,Glyph.allEv fun j =>
       (m.snd j).abs.ev_lt ((l.guard h).mul d) (h.guarded f k t j)⟩⟩⟩

theorem checked {z i} {y : Hy (DeckPt ℝ)} (m : Reads z y) (s : z ∈ Plate.slit)
    (c : Ev (r.Check i y)) :
    ∃ x, g.Focus i z x ∧ 0 < P x ∧ Reads x (r.aimR i y) := by
  have a := l.radius h m
  have d := (sign_read i).mul (m.snd 0)
  have b : g.Ring z := ⟨Reads.le (show Reads (1/2) (1/2) by zread; norm_num)
    a (c.mono fun j => j.1.le),a.le (.ofNat 2) (c.mono fun j => j.2.1.le)⟩
  have k : 0 < sign i * z.2 0 := by
    have n := Reads.le .zero d (c.mono fun j => j.2.2.1.le)
    apply n.lt_of_ne
    intro e
    apply s
    funext j
    have u := (m.snd j).abs.le ((l.guard h).mul d) (c.mono fun q => (q.2.2.2 j).le)
    rw [← e,mul_zero,abs_nonpos_iff] at u
    exact u
  obtain ⟨θ,d',e⟩ := Rose.read (l.plane h m)
  refine ⟨_,h.focus b e i,k,?_⟩
  unfold castAt aimR aim basept triple width Rig.τ
  have := h.clean.bd.t_pos
  have := h.clean.bd.L_ne
  zread [m,a,sign_read i,d',l.rad,l.m,l.mid,l.V,l.s.t,l.s.L] <;> positivity

end Link

/-! ### Local patch of controlled cost -/

namespace Nice
variable [AxK.Theory] [ArcTheory] [ElemTheory]
variable {g : Hub K} {w} (h : g.Nice w) {z : E} (r : g.Ring z)

theorem ring_prices (r : g.Ring z) :
    Low 0 (g.radius z) ∧ Price 0 (g.radius z) := by
  have l : Low 0 (1/2:K) := by simpa using (Price.ofNat 2).inv (by norm_num : (2:K) ≠ 0)
  exact ⟨l.of_abs_le (by rw [abs_of_pos (by norm_num : (0:K)<1/2)]
                         exact r.1.trans (le_abs_self _)),
    (Price.ofNat 2).of_abs_le (by rw [radius,abs_of_nonneg (AxK.cylrad_nonneg _)]
                                  exact r.2.trans (le_abs_self _))⟩

include h

theorem planeMoves : Moves w z g.plane := by
  have p := (Moves.id (x := z) le_rfl).fst
  rw [show w = w+0 by ring]
  apply Moves.pi (by simpa using h.nonneg)
  intro i
  fin_cases i
  · exact .const _ (by simpa using h.nonneg)
  · exact (p.eval 2).divide h.lowRad h.nonneg
  · exact (p.eval 3).divide h.lowRad h.nonneg
  · exact .const _ (by simpa using h.nonneg)

include r

theorem radiusFair : FairZ (2*w) z g.radius :=
  (h.planeMoves.thenFair (Rose.radiusFair (ring_prices r).1 (ring_prices r).2)).mono (by rarith)

omit h r in
theorem cosFair (θ : K) : FairZ 0 θ K.cos :=
  ⟨le_rfl,hol_cos _,fun y _ => by simpa using Price.cos y⟩

omit h r in
theorem sinFair (θ : K) : FairZ 0 θ K.sin :=
  ⟨le_rfl,hol_sin _,fun y _ => by simpa using Price.sin y⟩

theorem castCost (i) {θ : E → K} (a : Moves (2*w) z θ) (l : Loaded w z) :
    let f := fun y => g.castAt i y (θ y)
    Moves (10^5*w) z f ∧ FairZ (10^5*w) z (fun y => pos (f y)) ∧
    FairZ (10^5*w) z (fun y => (f y).2) := by
  have n := h.nonneg
  have p := (Moves.id (x := z) n).snd.fair l.1
  have u := (Moves.id (x := z) le_rfl).fst
  have m := h.radiusFair r
  have posCost := (m.sub ((FairZ.const₀ h.priceMid).mono (by rarith [n]))).div
    (FairZ.const₀ h.priceWidth) h.lowWidth
  have M := FairZ.const (x := z) n h.priceM
  have sg : Price (-w) (sign i : K) := (sign_price i).mono (by rarith [n])
  have v := M.mul (.const₀ h.priceRad)
  have c := a.thenFair (cosFair _)
  have s := a.thenFair (sinFair _)
  have U := (c.mul (p.apply 1)).add (s.mul (p.apply 2))
  have V := (s.neg.mul (p.apply 1)).add (c.mul (p.apply 2))
  have K := ((v.mul m).mul V).div
    (.const (by positivity) h.clean.price_L) h.clean.low_L
  have B := (v.mul (.const₀ h.priceWidth)).mul U
  have b : FairZ (10^5*w) z (fun y => (g.castAt i y (θ y)).2) := by
    apply FairZ.pi (by positivity)
    intro j
    fin_cases j
    · exact ((FairZ.const n sg).mul (p.apply 0)).mono (by rarith [n])
    · exact K.mono (by rarith [n])
    · exact B.mono (by rarith [n])
  refine ⟨Moves.pair ?_ b.moves,posCost.mono (by rarith [n]),b⟩
  apply Moves.pi (by positivity)
  intro j
  fin_cases j
  · exact ((u.eval 0).times h.priceM n).mono (by rarith [n])
  · exact ((((u.eval 1).times sg n).sub ((u.eval 0).times h.priceV n)).times h.priceM n).mono
      (by rarith [n])
  · exact (a.times h.clean.price_L (by positivity)).mono (by rarith [n])
  · exact posCost.moves.mono (by rarith [n])

omit r in
theorem localPatch {i x} (l : g.Focus i z x) (k : 0 < P x) (t : g.s.Table 5 x) (b : Loaded w z) :
    Zone (10^5*w) x ∧ ∃ φ, φ z = x ∧ Moves (10^5*w) z φ ∧
      ∀ y ∈ disc (10^5*w) z, g.Focus i y (φ y) := by
  have n := h.nonneg
  have eb := (ring_prices l.ring).1
  let θ y := AxK.longitude (g.angle x) (g.plane y)
  let φ y := g.castAt i y (θ y)
  have a : Moves (2*w) z θ := (h.planeMoves.thenZ (l.bearing.moves eb)).mono (by rarith)
  obtain ⟨d,p,m⟩ := h.castCost l.ring i a b
  have e : φ z = x := by
    unfold φ θ
    rw [l.bearing.center ((AxK.cylrad_nonneg _).lt_of_ne eb.ne_zero.symm)]
    exact l.eq
  refine ⟨⟨by positivity,e ▸ p.price,e ▸ m.price,h.axialLow l k t b⟩,φ,e,d,?_⟩
  intro y u
  apply h.focus
  · have c := h.inside l t
    have v : High 0 (g.radius y - g.radius z) :=
      ((h.radiusFair l.ring).high_sub (disc_anti (by rarith [n]) u) (mem_disc.mp u)).mono
        (by rarith [n])
    have low : Low 0 (1/10:K) := by simpa using (Price.ofNat 10).inv (by norm_num : (10:K) ≠ 0)
    obtain ⟨j,r⟩ := abs_lt.mp (v.abs_lt low)
    rw [abs_of_pos (by norm_num : (0:K)<1/10)] at j r
    constructor <;> linarith [c.1,c.2]
  · exact l.bearing.branch eb ((h.planeMoves.mapsTo (by rarith [n]))
      (disc_anti (by rarith [n]) u))

end Nice
end Hub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
