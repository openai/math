module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Cook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.API

/-!
# Compact transaction expansion

* Turn inks into `Rule`s.
* Synthesize a ghost on a family universal for one leg. Its
  trace correction gives a ticket, and the ghost lets us verify
  the primary response in the stencil ring.
* Deduce suitability.
* Check the static coefficient knobs and gaps for the concrete packet.
* Relate the plane comparisons obtained for each piece to the plane
  stencil terms.
* Quote all the desks and fill the tail (`Universal.fill`).

This finishes `Taylor.Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix
open Oven Place Family

open Stencil

/-! ## Inks to rules -/

theorem letter_parts [Zoom] {n : ℕ} (f : KV n → KC) (w : List (Fin n)) :
    letter f w = fun x => partsD f x w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [letter, ih]; rfl

variable [FrameTheory] {F : Family} {V T : Type}

namespace Tin
variable {α : Type} (t : Tin F V T)

/-- Evaluation using scalar placeholders. -/
def play (a : α → F.Gas) (r : Rule V α) : F.Gas :=
  fun z i x => r.eval (t.value z i) x (fun p => a p z i x)

def flip (r : Rule V α) : Rule V α := List.map (fun q => (q.1,-q.2)) r

set_option backward.isDefEq.respectTransparency.types false in
theorem play_flip (a) (r : Rule V α) :
    t.play a (flip r) = -t.play a r := by
  funext z i x
  simp [play,flip,Stencil.Rule.eval, Function.comp_def]
  induction (show List (α × Poly V) from r) with
  | nil => simp
  | cons q r ih => simp [ih, add_comm]
variable [Fintype T]

def Feeds (I : Set T) (a : α → F.Gas) : Prop :=
  ∀ w, ∃ p, t.factor I w = a p

variable {t} {a : α → F.Gas} {I : Set T}

set_option backward.isDefEq.respectTransparency.types false in
theorem Dye.rule (p : t.Feeds I a) {f} (h : t.Dye I f) :
    ∃ r, F.Agree f (t.play a r) := by
  have e := h.encode
  clear h
  induction e with
  | zero => exact ⟨[],Joint.refl⟩
  | sub _ _ hf hg =>
    obtain ⟨r,h⟩ := hf
    obtain ⟨s,k⟩ := hg
    refine ⟨List.append r (flip s), Area.pair h k fun z i x h k => ?_⟩
    calc
      _ = t.play a r z i x + t.play a (flip s) z i x := by
        dsimp; rw [h,k,play_flip,sub_eq_add_neg]; rfl
      _ = _ := by simp [play,Stencil.Rule.eval]
  | congr _ e h =>
    obtain ⟨r,h⟩ := h
    exact ⟨r,Area.pair e h fun _ _ _ e => e.symm.trans⟩
  | term h =>
    obtain ⟨w,q,rfl⟩ := h
    obtain ⟨v,e⟩ := p w
    refine ⟨[(v,q)],Area.of_all fun z i x _ => ?_⟩
    rw [stroke,e]
    simp [play,Stencil.Rule.eval,pigment,Function.comp_def]

/-- One scalar stencil. -/
theorem score [ArcTheory] (p : t.Feeds I a) {s : t.Safe} {H : ℕ} {f g}
    (h : (t.rack s (5*H)).Diff (.mask I 0) f g) :
    ∃ r, F.Area fun z i x => Price (H * (F.scene i).d)
      (f z i x - (g z i x + (F.scene i).τ * t.play a r z i x)) := by
  obtain ⟨u,hu,e⟩ := h.tail
  rw [show (0:ℕ)+1=1 from rfl,pow_one] at e
  obtain ⟨r,hr⟩ := Dye.rule p hu
  refine ⟨r,Area.pair hr (e.high 1 zero_lt_one) fun z i x k h => ?_⟩
  rw [← k, ← sub_sub]
  have price : (t.rack s (5*H)).cap z i - 1 * F.d i = H * (F.scene i).d := by
    simp [Rack.cap,rack,digits,step,Family.d]
    ring
  rw [price] at h
  exact h.price

end Tin

/-! ## Single launch -/

variable {N : ℕ}

namespace Rail
omit [FrameTheory]
variable [Zoom]

structure Fresh (l : Rail) (s : Scene) (f : KV 2 → KC) : Prop where
  hol (x) : x ∈ s.area → Hol f (disc s.w (l.Y s x))
  bound (x) : x ∈ s.area → Price (-s.w) (f (l.Y s x))

end Rail

omit [FrameTheory] in
theorem Lit.fresh [Zoom] {t s l a f y} (h : Lit N t s l a f y) :
    l.Fresh s f :=
  ⟨h.hol,fun x hx => h.bound x hx _ (by simp [disc])⟩

namespace Route

variable (l : Route F N) (f : F.Launch)

def Fresh := ∀ (z : Zoom) i, (l.rail z i).Fresh (F.scene i) (f z i)

structure Shines (t : Ticket) (a : Fin 2) (y : F.Breeze) : Prop where
  primary : l.Primary y
  lit (z : Zoom) (i) : Lit N t (F.scene i) (l.rail z i) a (f z i) (y z i)

def lamp : Tin F LegKnob Unit where
  value z i := (l.rail z i).knows (F.scene i) N
  token _ := l.markY f

theorem flying : (l.lamp f).Flying l () f := rfl
theorem bright : (l.lamp f).Bright l := fun _ => .knob _
theorem channel : (l.lamp f).Channel l := (l.flying f).channel (l.bright f)

def payload (w : List (Fin 2)) : F.Gas :=
  fun z i x => partsD (f z i) ((l.rail z i).Y (F.scene i) x) w

theorem feeds : (l.lamp f).Feeds {()} (l.payload f) := by
  refine fun w => ⟨(w ()).2,?_⟩
  funext z i x
  simp [Tin.factor,lamp,payload,markY,along,letter_parts]

def initial (a : Fin 2) := F.single a (l.along f)

theorem initial_slot (a b : Fin 2) {t : Tin F V T} {j} (h : t.Flying l j f) :
    t.Dye {j} (fun z i x => l.initial f a z i x b) := by
  simp only [initial,single,Pi.single_apply]
  split
  · exact h.dye
  · exact .zero

variable {l f}

theorem Shines.fresh {t a y} (h : l.Shines f t a y) : l.Fresh f :=
  fun _ _ => (h.lit ..).fresh

theorem Fresh.err (h : l.Fresh f) : F.Err 0 (l.along f) :=
  l.along_err fun _ _ _ hx => ⟨(h ..).hol _ hx,(h ..).bound _ hx⟩

variable [ArcTheory]

theorem Fresh.safe (h : l.Fresh f) : (l.lamp f).Safe :=
  Tin.safe l.paints (l.bright f).tau fun | () => (l.flying f).color (l.bright f) h.err

theorem Fresh.initial (h : l.Fresh f) (H : ℕ) (a : Fin 2) :
    ((l.lamp f).rack h.safe H).GoodV (.mask {()} 0) (l.initial f a) :=
  fun b => .of_ink (l.initial_slot f a b (l.flying f))

theorem Fresh.move (h : l.Fresh f) (a : Fin 2) :
    F.EqV (l.move (l.initial f a)) 0 := by
  have s (b) : Tin.Still l (fun z i x => l.initial f a z i x b) := by
    simp only [Route.initial,single,Pi.single_apply]
    split
    · exact l.still _
    · exact Area.of_all fun _ _ _ _ => difZ_const ..
  have e := area_finite (l.move_slot (h.initial 0 a).warm)
  exact e.pair (area_finite s) fun _ _ _ h k => funext fun b => (h b).symm.trans (k b)

/-- Reservation for verification, with ghost field `y` and spin `b`. -/
structure Reserved (l : Route F N) (f : F.Launch) (H : ℕ) (a : Fin 2)
    (y : F.Breeze) (b : F.Spin) : Prop where
  ghost : l.Ghost (H+1) y b
  exact (k) : ∃ u, (l.lamp f).Dye {()} u ∧
    (fun z i x => b z i x k - l.initial f a z i x k) = F.tau * u

def Trace (l : Route F N) (f : F.Launch) (t : Ticket) (a : Fin 2) (b : F.Spin) :=
  F.Area fun z i x => x 2 = (F.scene i).sRef →
    t.spark N (F.scene i) (l.rail z i) a (f z i) ((l.rail z i).Y (F.scene i) x) = b z i x

def Stock (l : Route F N) (f : F.Launch) (H : ℕ) (t : Ticket) :=
  ∀ a, ∃ y b, l.Reserved f H a y b ∧ l.Trace f t a b

omit [ArcTheory] [FrameTheory] in
private theorem ref_eq [Zoom] (l : Rail) (s : Scene) (x : Pnt) (h : x 2 = s.sRef) :
    l.atRef s (l.Y s x) = x := by
  ext j
  fin_cases j <;> simp [Rail.atRef,Rail.Y,h]

variable {H : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
theorem Fresh.stock [ElemTheory] [SW.Theory] (h : l.Fresh f) (H : ℕ) :
    ∃ t, l.Stock f H t := by
  have m := (l.bright f).mounted h.safe H
  have s (a) : ∃ y b, l.Reserved f H a y b := by
    obtain ⟨y,b,e,g⟩ := m.synthesize ((l.channel f).primitive h.safe H _)
      (h.initial H a) (h.move a)
    refine ⟨y,b,g,fun k => ?_⟩
    obtain ⟨u,hu,p⟩ := e k
    rw [pow_one] at p
    exact ⟨u,hu,p⟩
  choose y b hb using s
  have k (a j) : ∃ r, F.Agree (fun z i x => b a z i x j - l.initial f a z i x j)
      (F.tau * (l.lamp f).play (l.payload f) r) := by
    obtain ⟨u,g,e⟩ := (hb a).exact j
    obtain ⟨r,t⟩ := g.rule (l.feeds f)
    refine ⟨r,?_⟩
    rw [e]
    exact Area.mp t fun z i x => congrArg (F.tau z i x * ·)
  choose t ht using k
  refine ⟨t,fun a => ⟨_,_,hb a,(area_finite (ht a)).mp fun z i x e hx => ?_⟩⟩
  funext j
  rw [Ticket.spark,ref_eq _ _ x hx]
  rw [show (if a = j then _ else _) = l.initial f a z i x j from ?_]
  · exact (eq_add_of_sub_eq' (e j)).symm
  · simp [Route.initial,single,Pi.single_apply,along,eq_comm]

omit [ArcTheory] in
theorem Stock.reindex {t} (h : l.Stock f H t)
    {Case' : Zoom → Type} (e : ∀ z : Zoom, Case' z → F.Case z) :
    (l.reindex e).Stock (fun z i => f z (e z i)) H t := by
  intro a
  obtain ⟨y,b,r,q⟩ := h a
  refine ⟨_,_,⟨r.ghost.reindex e,fun k => ?_⟩,Area.reindex e q⟩
  obtain ⟨u,g,p⟩ := r.exact k
  refine ⟨fun z i => u z (e z i),?_,?_⟩
  · rw [← Set.image_id {()}]
    exact g.reindex id Function.injective_id (fun _ => .knob _) (fun _ _ => .token ..)
  · funext z i x
    exact congrFun (congrFun (congrFun p z) (e z i)) x

omit [ArcTheory] in
theorem swap {g} (h : (l.lamp f).Dye {()} g)
    {t : Tin F V T} {j} (b : t.Bright l) (u : t.Flying l j f) :
    t.Dye {j} g := by
  rw [← show (fun _ : Unit => j) '' {()} = {j} from Set.image_singleton]
  exact h.reindex (e := fun _ => id) (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _)
    b (fun _ => u.dye_mark)

theorem Stock.launch [ElemTheory] [SW.Theory] [IntegrationTheory]
    {t a y} (h : l.Stock f H t) (p : l.Shines f t a y)
    {v : Tin F V T} {j} (s : v.Safe) (k : v.Bright l) (sail : v.Flying l j f) :
    (v.rack s H).DiffM (.mask {j} 0) y (l.input a (l.along f)) := by
  obtain ⟨_,b,r,q⟩ := h a
  rw [← l.write_single]
  refine (k.mounted s H).launch r.ghost p.primary ?_ ?_ (fun i => ?_)
  · refine Tin.travel (I := {()}) (l.channel f) fun i => ?_
    obtain ⟨u,g,e⟩ := r.exact i
    have d := (l.bright f).tau.act g
    have w := l.initial_slot f a i (l.flying f)
    let bb : F.Gas := fun z k x => b z k x i
    let aa : F.Gas := fun z k x => l.initial f a z k x i
    rw [← show bb - aa = _ from e] at d
    change (l.lamp f).Dye {()} aa at w
    simpa only [sub_add_cancel] using d.add w
  · exact Ev.mp q fun z i e x hx hr => ((p.lit z i).lab x hx hr).trans (e x hx hr)
  · refine ⟨.of_ink (l.initial_slot f a i sail), Rack.Exact.good ?_⟩
    obtain ⟨u,g,e⟩ := r.exact i
    exact ⟨u,swap g k sail,e.trans (by rw [Nat.zero_add,pow_one])⟩

end Route

/-- Opening correction compatible across all applications at this precision. -/
def Spark (N H : ℕ) (t : Ticket) :=
  ∀ {F : Family} (l : Route F N) {f}, l.Fresh f → l.Stock f (5*H) t

namespace Spark

structure Lamp (N : ℕ) [Zoom] where
  s : Scene
  l : Rail
  f : KV 2 → KC
  sound : s.Sound
  valid : l.Valid s N
  fresh : l.Fresh s f

def base (N : ℕ) : Family where
  Case _ := Lamp N
  scene i := i.s
  sound i := i.sound

def route (pos : 0 < N) : Route (base N) N where
  rail _ i := i.l
  valid i := i.valid
  pos := pos

theorem build [ArcTheory] [ElemTheory] [SW.Theory] (pos : 0 < N) (H) :
    ∃ t, Spark N H t := by
  have fresh : (route pos).Fresh (fun _ i => i.f) := fun _ i => i.fresh
  obtain ⟨t,h⟩ := fresh.stock (5*H)
  exact ⟨t,fun {F} l {f} hf => h.reindex fun _ i =>
    ⟨_,_,_,F.sound i,l.valid i,hf _ i⟩⟩

end Spark

variable {H : ℕ} {t : Ticket}

theorem Route.Shines.launch [ArcTheory] [ElemTheory] [SW.Theory] [IntegrationTheory]
    {l : Route F N} {f a y} (p : l.Shines f t a y) (spark : Spark N H t)
    {v : Tin F V T} {j} (s : v.Safe) (k : v.Bright l) (u : v.Flying l j f) :
    (v.rack s (5*H)).DiffM (.mask {j} 0) y (l.input a (l.along f)) :=
  (spark l p.fresh).launch p s k u

/-! ## Suitability -/

namespace Rail
omit [FrameTheory]
variable [Zoom] (l : Rail)
open SW.Rosen

theorem flatP_cast (j) : (l.flatP j : KC) = l.P j := by
  fin_cases j <;> simp [flatP,P,X,Z,C_eq]

theorem flatH_cast (a) : (l.flatH a).map KC.ofK = l.H a := by
  change (SW.pols _ _).map (algebraMap K KC) = SW.pols l.screen _
  rw [map_pols]
  congr 1
  funext j k
  change ((co _ _ _ _ _ : K) : KC) = _
  fin_cases j <;> fin_cases k <;> simp [screen,v,co_one,vec,X,Z]

theorem lead_eq (s a f x) :
    l.lead s a f x = l.input a (f (l.Y s x)) := by
  rw [lead, flatH_cast]
  rfl

theorem first_eq (s a f j x) :
    highOne (l.pitch false) (l.lead s a f) j x =
      (KC.I * ↑l.weight * ↑(l.flatP j)) • l.lead s a f x := by
  rw [flatP_cast]
  simp [highOne,pitch,weighted,W,sign,mul_assoc]

def Match (N : ℕ) (s : Scene) (a : Fin 2) (f : KV 2 → KC) (y : Wave) :=
  ∀ x ∈ s.area,
    Price (0.1*s.d) (y x - l.lead s a f x) ∧
    ∀ i, Price (0.1*s.d)
      ((s.t N : KC) • s.der l.p i y x -
        (KC.I * ↑l.weight * ↑(l.flatP i)) • l.lead s a f x)

end Rail

namespace Family

def NearM (F : Family) (u v : F.Breeze) :=
  F.Area fun z i x => Price (0.1*(F.scene i).d) (u z i x - v z i x)

end Family

theorem Rack.DiffM.near {R : Rack F T} {I u v} (h : R.DiffM (.mask I 0) u v) :
    F.NearM u v := by
  refine (area_finite fun j => area_finite fun k =>
    (h j k).tail.step.high 0.5 (by norm_num)).mp fun z i x h j k => ?_
  rw [show 0.1 * (F.scene i).d = F.step z i - 0.5 * F.d i by
    unfold step Family.d; ring]
  exact (h j k).price

open Filter

def Scene.Wide [Zoom] (s : Scene) (c : ℕ) := c*s.w < s.d

theorem Family.Ev.extract {P} (h : F.Ev P) :
    ∀ᶠ c : ℕ in atTop, ∀ (z : Zoom) (i : F.Case z), (F.scene i).Wide c → P z i := by
  obtain ⟨c,h⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_ge (5*c)
  refine (eventually_ge_atTop n).mono fun m hm z i g => h z i ?_
  have u : 5*c*F.w i ≤ (m:ℝ)*F.w i :=
    mul_le_mul_of_nonneg_right (hn.trans (by exact_mod_cast hm)) (F.wn i)
  have b := u.trans_lt g
  unfold Family.d
  linarith

variable [ArcTheory] [ElemTheory] [SW.Theory] [IntegrationTheory]

theorem Route.Shines.matches {l : Route F N} {f a y} (p : l.Shines f t a y)
    (spark : Spark N H t) :
    F.Ev fun z i => (l.rail z i).Match N (F.scene i) a (f z i) (y z i) := by
  have d := p.launch spark p.fresh.safe (l.bright f) (l.flying f)
  have e : l.input a (l.along f) =
      fun (z : Zoom) i => (l.rail z i).lead (F.scene i) a (f z i) := by
    funext z i x; exact (Rail.lead_eq ..).symm
  rw [e] at d
  have m := (l.bright f).mounted p.fresh.safe (5*H)
  have h := area_finite fun j => (d.absolute.first m.heard l.pos j).get.near
  refine Area.pair d.near h fun z i x u v => ⟨u,fun j => ?_⟩
  rw [← Rail.first_eq]
  exact v j

namespace Spark

structure Stage (N : ℕ) (t : Ticket) (a : Fin 2) [Zoom] extends Lamp N where
  y : Wave
  primary : s.Primary s.w l.p y
  lit : Lit N t s l a f y

theorem suitable (p : Spark N H t) (hN : 0 < N) :
    ∃ c, Suitable N t c := by
  have h (a : Fin 2) : ∀ᶠ c : ℕ in atTop,
      ∀ (_ : Zoom) (i : Stage N t a), i.s.Wide c → i.l.Match N i.s a i.f i.y := by
    let e := fun (_ : Zoom) (i : Stage N t a) => i.toLamp
    have u : ((route hN).reindex e).Shines (fun _ i => i.f) t a (fun _ i => i.y) :=
      ⟨.all fun _ i => i.primary, fun _ i => i.lit⟩
    exact (u.matches p).extract
  obtain ⟨c,hc⟩ := (eventually_all.mpr h).exists
  exact ⟨c,fun s g w l v a f y m n => hc a _ ⟨⟨_,_,_,g,v,n.fresh⟩,y,m,n⟩ w⟩

end Spark

end

/-! ## Rigging packets -/

section
open scoped Rack.InkTac
open ZoomCalc
open scoped Matrix
open Oven Place Family

open Stencil Symbol Place.Glass
variable {d : Dim} {k : Kind}

private theorem large (d : Dim) : 3 ≤ Fintype.card d.Part :=
  le_trans (by decide : 3 ≤ 40000) (by simpa [Dim.Part] using d.big)

private theorem covered (i : d.Leg k) : ∃ (e : d.Edge k) (j : d.Part), d.hit e j = i := by
  cases k with
  | cut => exact ⟨i.1,i.2,rfl⟩
  | star => exact ⟨(),i,rfl⟩
  | square => exact ⟨(false,i.1),_,d.atStripe_row i⟩
  | loom =>
    exact ⟨(i.1,false,i.2.1),_,Prod.ext rfl (d.atStripe_row i.2)⟩
  | pair =>
    exact ⟨.inl (i.1,false,i.2.1),_,Prod.ext rfl (d.atStripe_row i.2)⟩

private theorem weight_gap (i : d.Leg k) :
    ∃ g : Symbol.Gap d k, ∀ [Zoom] (l : d.Leg k → Rail), gap (sampled l) g = (l i).weight := by
  obtain ⟨e,j,rfl⟩ := covered i
  have h := large d
  refine ⟨.long e ⟨{j}, by rw [Finset.card_singleton]; omega⟩,fun l => ?_⟩
  rw [gap,Sample.long,Finset.sum_singleton]; rfl

/-! ## Kinematic comparisons -/

section
variable [Zoom] (l : d.Leg k → Rail)

private theorem cost_cast (i : d.Leg k) : ((sampled l).cost i : KC) = (l i).C := by
  rw [Rail.C_eq]
  change ((EE.half * ((l i).z ^ 2 + (l i).x ^ 2) : K) : KC) = _
  have h : (EE.half : K) = 2⁻¹ := by simp [EE.half,map_ofNat]
  rw [h,Rail.cost,div_eq_mul_inv,mul_comm]

private theorem k_cast (i : d.Leg k) (j) :
    ((sampled l).k i j : KC) = (l i).Kvec j := by
  fin_cases j
  · exact (KC.ofK_neg _).trans (congrArg Neg.neg (cost_cast l i))
  · exact KC.ofK_neg _
  · exact KC.ofK_neg _
  · exact (KC.ofK_neg _).trans (congrArg Neg.neg KC.ofK_one)

namespace Edge

variable (e : d.Edge k)

def view := (sampled l).edge e
def leg (j : d.Part) := l (d.hit e j)
def pitch (j) := (leg l e j).pitch false
def note (I : Finset d.Part) := ∑ j ∈ I, pitch l e j

private theorem p_cast (j a) :
    ((view l e).p j a : KC) = (leg l e j).P a := by
  fin_cases a
  · exact KC.ofK_one
  · exact KC.ofK_neg _
  · exact KC.ofK_neg _
  · exact cost_cast l _

private theorem pitch_cast (j a) :
    (↑((view l e).w j * (view l e).p j a) : KC) = pitch l e j a := by
  rw [KC.ofK_mul,p_cast,pitch,Rail.pitch,Rail.weighted,
    show sign false = 1 from rfl, one_mul]
  rfl

theorem note_cast (I a) :
    (↑((view l e).moment I a) : KC) = note l e I a := by
  rw [Sample.moment,note,Finset.sum_apply,KC.ofK_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => pitch_cast l e j a

theorem long_cast (I) :
    (↑((view l e).long I) : KC) = note l e I 0 := by
  rw [← note_cast]
  simp [Sample.long,Sample.moment,Sample.p]

theorem square_cast (I) :
    (↑((view l e).square I) : KC) = SW.sq plane (note l e I) := by
  have h := map_sq (algebraMap K KC) (plane : SW.Mat K) ((view l e).moment I)
  rw [show _ ∘ _ = note l e I from funext (note_cast l e I),
    show plane.map (algebraMap K KC) = plane from ?_] at h
  · exact h
  · exact Matrix.ext (map_plane (algebraMap K KC))

private theorem p_mom (j) :
    Gen.momenta 1 (view l e).velocity (view l e).w j = (view l e).w j • (view l e).p j := by
  open SW.Rosen in
  have h : omega 1 ((view l e).velocity j) = (view l e).cost j := by
    simp [omega,dotProduct,Fin.sum_univ_two,Sample.velocity,Sample.cost,sq]
  rw [Gen.momenta,SW.Rosen.mom,h]; rfl

theorem action_cast [Tree.Theory] (w : d.Part → Fin 2) :
    (↑((view l e).action w) : KC) =
      Tree.amp plane (pitch l e) (fun j => (leg l e j).H (w j)) Finset.univ := by
  rw [Sample.action,Gen.row,metric_one]
  change algebraMap K KC _ = _
  refine Tree.Map.amp ⟨?_,fun j _ => ?_⟩ (fun j _ => (leg l e j).flatH_cast (w j))
  · exact Matrix.ext (map_plane (algebraMap K KC))
  · rw [p_mom]
    exact funext (pitch_cast l e j)

end Edge
end

variable [FrameTheory] {F : Family} {N : ℕ}

/-! ## Packet knobs -/

namespace Tin
open MvPolynomial

theorem Dye.real_poly {V T L : Type} {t : Tin F V T}
    (x : ∀ z : Zoom, F.Case z → L → K)
    (h : ∀ a, t.Dye ∅ fun z i _ => (x z i a : KC)) (p : MvPolynomial L ℝ) :
    t.Dye ∅ fun z i _ => (aeval (x z i) p : KC) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact (Dye.cplx c).congr (Area.of_all fun _ _ _ _ => KC.complex_ofReal _)
  | add p q hp hq =>
    simp only [map_add,KC.ofK_add]; exact hp.add hq
  | mul_X p a hp =>
    simp only [map_mul,aeval_X,KC.ofK_mul]; exact hp.act (h a)

end Tin

variable [Boards]

/-- Family of packets. -/
structure Packet (F : Family) (d : Dim) (k : Kind) (N : ℕ) where
  rails : ∀ z : Zoom, F.Case z → d.Leg k → Rail
  ready (z : Zoom) (i) : Ready N (F.scene i) (rails z i)
  pos : 0 < N

namespace Packet
variable (p : Packet F d k N) {T : Type}

def leg (j : d.Leg k) : Route F N :=
  ⟨fun z i => p.rails z i j,fun i => (p.ready _ i).valid j,p.pos⟩

def spine (e : d.Edge k) : Spine F d.Part N :=
  ⟨fun j => p.leg (d.hit e j)⟩

def mark (z : Zoom) (i) := stamp N (F.scene i) (p.rails z i)

abbrev Paint (F : Family) (T : Type) := T → Word → F.Gas

def tin (u : Paint F T) : Tin F (Minor.Knob d k) T where
  value z i := (p.mark z i).values
  token := u

variable (u : Paint F T)

def sample (z : Zoom) (i) := sampled (p.rails z i)

theorem works (z : Zoom) (i) : (board d k).Works (p.sample z i) :=
  Boards.works _ (p.ready z i).low.ne_zero

theorem knob (v) : (p.tin u).Dye ∅ ((p.tin u).knob v) :=
  .knob v

theorem gap_inv (g) :
    (p.tin u).Dye ∅ fun z i _ => (↑(gap (p.sample z i) g) : KC)⁻¹ := by
  simp only [← KC.ofK_inv, ← (p.works _ _).inv]
  refine Tin.Dye.real_poly _ ?_ _
  rintro (_ | c)
  · exact p.knob u .reciprocal
  · exact p.knob u (.dial (.velocity c))

theorem bright (j) : (p.tin u).Bright (p.leg j) := by
  intro v
  cases v with
  | germ a => exact p.knob u (.germ a)
  | tau => exact p.knob u (.dial .tau)
  | x => exact p.knob u (.dial (.velocity (j,0)))
  | z => exact p.knob u (.dial (.velocity (j,1)))
  | weight => exact p.knob u (.dial (.velocity (j,2)))
  | invWeight =>
    obtain ⟨g,h⟩ := weight_gap j
    exact (p.gap_inv u g).congr (Area.of_all fun _ _ _ _ => by
      dsimp [sample,leg,Rail.knows]
      rw [h,KC.ofK_inv])
  | shearA => exact p.knob u (.dial (.shearA j))
  | shearX => exact p.knob u (.dial (.shearX j))
  | curve r a => exact p.knob u (.dial (.curve j r a))

theorem fee (v) : F.Err 0 ((p.tin u).knob v) := by
  cases v with
  | dial a =>
    cases a with
    | tau => exact paints_tau
    | velocity v =>
      obtain ⟨j,c⟩ := v
      fin_cases c
      · exact (p.leg j).paints .x
      · exact (p.leg j).paints .z
      · exact (p.leg j).paints .weight
    | shearA j => exact (p.leg j).paints .shearA
    | shearX j => exact (p.leg j).paints .shearX
    | curve j r a => exact (p.leg j).paints (.curve r a)
  | germ v => exact paints_germ v
  | zeta => exact paints fun _ i => (F.sound i).zeta
  | reciprocal => exact paints fun z i => (p.ready z i).low.inv

variable {u}

theorem safe (h : ∀ j, (p.tin u).Color j) : (p.tin u).Safe :=
  Tin.safe (p.fee u) (p.knob u (.dial .tau)) h

section
variable [ArcTheory]

def rack (H : ℕ) (h : (p.tin u).Safe) := (p.tin u).rack h (5*H)

theorem mounted (H : ℕ) (h : (p.tin u).Safe) (j) :
    (p.rack H h).Mounted (p.leg j) :=
  (p.bright u j).mounted h _

theorem canvas (H : ℕ) (h : (p.tin u).Safe) : (p.rack H h).Canvas :=
  (p.mounted H h Classical.ofNonempty).toCanvas

theorem slow (H : ℕ) (h : (p.tin u).Safe) : (p.rack H h).Slow F.offset := by
  intro j
  refine .same (.of_ink ?_)
  simp [chord,offset,Scene.offset,Pi.single_apply]
  split
  · exact p.knob u .zeta
  · simp only [KC.ofK_zero]
    exact (p.rack H h).zero

theorem bound (e) {u : Paint F d.Part} (H : ℕ) (h : (p.tin u).Safe) :
    (p.rack H h).BoundSpine (p.spine e) := by
  refine ⟨large d,fun j => p.mounted H h _,?_,fun I hi => ?_⟩
  · funext z i j
    change Edge.note _ e Finset.univ j = 0
    rw [← Edge.note_cast,Edge.view,(p.ready z i).conserved,Pi.zero_apply,KC.ofK_zero]
  · obtain ⟨lo,up⟩ := hi
    let l := Symbol.Gap.long e ⟨I,by omega,by omega⟩
    let q := Symbol.Gap.square e ⟨I,lo,up⟩
    let m := F.moment (p.spine e).k I
    have lon (z : Zoom) i : (↑(gap (p.sample z i) l) : KC) = m z i 0 :=
      Edge.long_cast (p.rails z i) e I
    have squ (z : Zoom) i : (↑(gap (p.sample z i) q) : KC) = SW.sq plane (m z i) :=
      Edge.square_cast (p.rails z i) e I
    have nz (z : Zoom) i g : (↑(gap (p.sample z i) g) : KC) ≠ 0 := by
      exact (map_ne_zero (algebraMap K KC)).mpr ((p.works z i).regular g)
    change (p.rack H h).Separation m
    refine ⟨fun z i => ⟨?_,?_⟩,?_,?_⟩
    · rw [← lon]; exact nz _ _ _
    · rw [← squ]; exact nz _ _ _
    · simp only [← lon]; exact p.gap_inv u l
    · simp only [← squ]; exact p.gap_inv u q

end

theorem amp [Tree.Theory] (z : Zoom) (i) (e w) :
    (↑(((p.mark z i).s.edge e).action w) : KC) =
      Tree.amp plane ((p.spine e).k z i) ((p.spine e).pol w z i) Finset.univ :=
  Edge.action_cast (p.rails z i) e w

theorem force (z : Zoom) (i) (j : d.Leg k) (a b f g μ ν) :
    (p.rails z i j).force a b f g μ ν =
      if a = b then (p.mark z i).pressure j μ ν * (g * f) else 0 := by
  rw [Rail.force]
  split
  · simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,Stamp.pressure,
      mark,stamp,KC.ofK_mul,KC.ofK_pow,k_cast,KC.ofK_neg]
    change -2 * _ ^ 2 * _ * _ * _ =
      -(↑(2:K):KC) * (p.rails z i j).W^2 * _ * _ * _
    rw [show (↑(2:K):KC) = 2 from by simp]
    ring
  · rfl

end Packet

/-! ## Stencil derivatives -/

namespace Scene
omit [FrameTheory] [Boards]
variable [Zoom] (s : Scene)

private theorem δ_zero (f : Pnt → KC) :
    δ flatDirs s.offset 0 f = (KC.I * ↑s.ζ) • f := by
  funext x
  simp [δ,flatDirs,difZ_dir_zero,offset]

private theorem δ_succ (f : Pnt → KC) (j : Fin 3) :
    δ flatDirs s.offset j.succ f = fun x => difZ f x (Pi.single j 1) := by
  have d : flatDirs j.succ = Pi.single j 1 := by fin_cases j <;> rfl
  funext x
  simp [δ,d,offset]

theorem δ_one (f : Pnt → KC) (x) (i) :
    δ flatDirs s.offset i f x = grad s.ζ (partsD f x) i := by
  cases i using Fin.cases with
  | zero => rw [δ_zero]; rfl
  | succ i => rw [δ_succ]; simp only [grad,Fin.cons_succ]; rfl

variable [ArcTheory]

private theorem δ_hol {f : Pnt → KC} {x} (h : HolAt f x) (i) :
    HolAt (δ flatDirs s.offset i f) x := by
  cases i using Fin.cases with
  | zero => rw [δ_zero]; exact (HolAt.const _).mul h
  | succ i => rw [δ_succ]; exact h.holAt_difZ_const _

private theorem δ_two {f : Pnt → KC} {x} (h : HolAt f x) (i j) :
    δ flatDirs s.offset i (δ flatDirs s.offset j f) x =
      hess s.ζ (partsD f x) i j := by
  cases j using Fin.cases with
  | zero =>
    rw [δ_zero, δ_scale _ _ _ h, δ_one]
    cases i using Fin.cases <;> simp [hess,grad]
  | succ j =>
    rw [δ_succ, δ_one]
    cases i using Fin.cases <;> simp only [hess,grad,Fin.cons_zero,Fin.cons_succ] <;> rfl

theorem δ_unit {f : Pnt → KC} {x} (h : HolAt f x) (a b i j) :
    δ flatDirs s.offset i (δ flatDirs s.offset j (fun y => f y • Staff.unit a b)) x =
      hess s.ζ (partsD f x) i j • (Staff.unit a b : SW.Mat KC) := by
  let L := LinearMap.toSpanSingleton KC _ (Staff.unit a b : SW.Mat KC)
  rw [← δ_two _ h]
  refine Eq.trans ?_ (δ_linear flatDirs s.offset i (δ_hol s h j) L)
  have at_y (y) (hy : HolAt f y) :
      δ flatDirs s.offset j (fun z => f z • (Staff.unit a b : SW.Mat KC)) y =
      L (δ flatDirs s.offset j f y) := δ_linear _ _ _ hy L
  exact congrArg₂ (· + ·) (difZ_congr (h.eventually.mono at_y) _)
    (congrArg ((KC.I * ↑(s.offset x i)) • ·) (at_y x h))

theorem δ_slot {f : Pnt → KC} {x} (h : HolAt f x) (i : Fin 4) (a c : Fin 2) :
    δ flatDirs s.offset i (fun y => (Pi.single a (f y) : Fin 2 → KC)) x c =
      if a = c then grad s.ζ (partsD f x) i else 0 := by
  let L : KC →ₗ[KC] (Fin 2 → KC) := LinearMap.single KC (fun _ => KC) a
  have e := congrFun (δ_linear flatDirs s.offset i h L) c
  rw [δ_one] at e
  exact e.trans (by simp [L, Pi.single_apply, eq_comm])

end Scene

namespace Packet
variable (p : Packet F d k N)

theorem advance [ArcTheory] (j : d.Leg k) (a c : Fin 2) (f : F.Gas) (z : Zoom) (i)
    (x) (h : HolAt (f z i) x) :
    (p.leg j).advance true F.offset (F.single a f) z i x c =
      if a = c then (p.mark z i).transport j (partsD (f z i) x) else 0 := by
  unfold Family.single
  simp only [Route.advance,leg,Family.offset,(F.scene i).δ_slot h]
  split
  · rw [Stamp.transport,dotProduct_comm]
    simp only [mark,stamp,k_cast,Rail.weighted,sign,Bool.cond_true,neg_mul,one_mul,mul_neg,neg_neg]
    rfl
  · simp [dotProduct]

end Packet

/-! ## Receipt desks

We now need five collections of rules. At any one desk we ask for
the approximation of a gas (the scalar response), from
a given lead gas and given derivative payloads. To quote the
desk is to find the rule. -/

namespace Packet
variable (p : Packet F d k N) {α : Type}
open Filter

structure Desk (F : Family) (α : Type) where
  response : F.Gas
  lead : F.Gas
  payload : α → F.Gas

def Reads (H : ℕ) (w : Desk F α) (r : Stencil.Rule (Minor.Knob d k) α) (c : ℕ) :=
  ∀ (z : Zoom) (i), (F.scene i).Wide c → ∀ x ∈ (F.scene i).area,
    Price (H * (F.scene i).d)
      (w.response z i x - (w.lead z i x + (F.scene i).τ *
        r.eval (p.mark z i).values x (fun a => w.payload a z i x)))

def Quote (H : ℕ) (w : Desk F α) :=
  ∃ r, ∀ᶠ c : ℕ in atTop, p.Reads H w r c

theorem score [ArcTheory] {H} (w : Desk F α) {T : Type} [Fintype T]
    {u : Paint F T} {s : (p.tin u).Safe} {I : Set T}
    (δ : (p.rack H s).Diff (.mask I 0) w.response w.lead)
    (a : (p.tin u).Feeds I w.payload) :
    p.Quote H w :=
  let ⟨r,h⟩ := Tin.score a δ
  ⟨r,Ev.extract h⟩

end Packet

namespace Family
omit [Boards]

def localPay (g : F.Gas) (o : List (Fin 3)) : F.Gas :=
  fun z i x => partsD (g z i) x o

def Wet (F : Family) (g : F.Gas) :=
  ∀ (z : Zoom) i, Taylor.Wet (F.scene i) (g z i)

theorem Wet.err {g} (h : F.Wet g) : F.Err 0 g :=
  ⟨Area.of_all fun z i => (h z i).hol,
    1,Area.of_all fun z i x hx => by simpa [w] using (h z i).bound x hx⟩

def unit (g : F.Gas) (a b : Fin 4) : F.Breeze :=
  fun z i x => g z i x • Staff.unit a b

def metricDesk (g : F.Gas) (a b μ ν : Fin 4) : Packet.Desk F (List (Fin 3)) where
  response z i x := F.lin F.offset (unit g a b) z i x μ ν
  lead z i x := leadH (F.scene i).ζ a b μ ν (partsD (g z i) x)
  payload := localPay g

end Family

omit [Boards] in
theorem Rack.Good.unit {T : Type} {R : Rack F T} {s : Grade F T} {g} (h : R.Good s g) (a b) :
    R.GoodM s (Family.unit g a b) := by
  intro μ ν
  have e : R.Base (fun _ _ _ => Staff.unit a b μ ν) (fun _ _ _ => Staff.unit a b μ ν) := by
    simp only [Staff.unit,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.single_apply]
    exact .act .half (.add (by split <;> ink []) (by split <;> ink []))
  exact (Diff.act' (.same h) e).left

namespace Tin
omit [Boards]

theorem Local.feeds {T V : Type} [Fintype T] {v : Tin F V T}
    {j g} (h : v.Local j g) :
    v.Feeds {j} (localPay g) := by
  unfold Local at h
  refine fun w => ⟨(w j).1,?_⟩
  funext z i x
  simp [factor,h,localPay,markX,letter_parts]

end Tin

namespace Packet
variable (p : Packet F d k N)

def plain (g : F.Gas) : Paint F Unit := fun _ => F.markX g

theorem local_plain (g : F.Gas) : (p.tin (plain g)).Local () g := rfl

theorem plain_safe [ArcTheory] {g} (hg : F.Wet g) : (p.tin (plain g)).Safe :=
  p.safe fun | () => (p.local_plain g).color hg.err

theorem metric [ArcTheory] [ElemTheory] {g} (hg : F.Wet g) (H : ℕ) (a b μ ν) :
    p.Quote H (metricDesk g a b μ ν) := by
  let s := p.plain_safe hg
  have h : (p.rack H s).Good (.mask {()} 0) g := .of_ink (p.local_plain g).dye
  have m := ((h.unit a b).same.absolute.slow_lin (p.canvas H s) (p.slow H s)).get μ ν
  refine p.score _ (m.congr Joint.refl ?_) (p.local_plain g).feeds
  refine Area.mp hg.err.warm.at fun z i x hol => ?_
  dsimp only [offset,metricDesk,leadH]
  unfold Family.unit
  simp only [Scene.δ_unit _ hol]
  rfl

end Packet

namespace Packet

/-! ### Debt desks -/

variable (p : Packet F d k N)

def Debt (j : d.Leg k) (b : Fin 2) (g : F.Gas) (y : F.Breeze) :=
  ∀ (z : Zoom) i, Owes (F.scene i) (p.rails z i j) b (g z i) (y z i)

def debtDesk (j : d.Leg k) (b c : Fin 2) (g : F.Gas) (y : F.Breeze) :
    Desk F (List (Fin 3)) where
  response z i x := (p.leg j).response (p.leg j).opp y z i x c
  lead z i x := if b = c then (p.mark z i).transport j (partsD (g z i) x) else 0
  payload := localPay g

def feeDesk (j : d.Leg k) (a b : Fin 2) (f : F.Launch) (g : F.Gas) (y v : F.Breeze)
    (μ ν : Fin 4) : Desk F Word where
  response z i x := (p.leg j).quad y v z i x μ ν
  lead z i x := if a = b then
    (p.mark z i).pressure j μ ν * (g z i x * (p.leg j).along f z i x) else 0
  payload o := localPay g o.1 * (p.leg j).payload f o.2

def pair (j : d.Leg k) (f : F.Launch) (g : F.Gas) : Paint F Bool
  | false => (p.leg j).markY f
  | true => F.markX g

variable {p} {H : ℕ} {t : Ticket} {j : d.Leg k} {a b : Fin 2}
  {f : F.Launch} {g : F.Gas} {y v : F.Breeze}

namespace Debt

theorem wet (m : p.Debt j b g y) : F.Wet g := fun _ _ => (m ..).wet

theorem free (m : p.Debt j b g y) : (p.leg j).Free (p.leg j).opp y :=
  ⟨Ev.all fun _ _ => (m ..).receipt.toControl,Ev.all fun _ _ => (m ..).receipt.solves⟩

variable [ArcTheory]

theorem lab (m : p.Debt j b g y) {T : Type} {u : Paint F T} {i}
    (s : (p.tin u).Safe) (l : (p.tin u).Local i g) (H : ℕ) :
    (p.rack H s).DiffV (.mask {i} 0) ((p.leg j).lab y) (F.single b g) := by
  have h : (p.rack H s).Good (.mask {i} 0) g := .of_ink l.dye
  exact (h.single b).same.congr
    (Area.of_all fun z i x hx => ((m z i).lab x hx).symm) Joint.refl

variable [ElemTheory] [SW.Theory]

theorem missing (m : p.Debt j b g y) (c) (H : ℕ) :
    p.Quote H (p.debtDesk j b c g y) := by
  let s := p.plain_safe m.wet
  have mount := p.mounted H s j
  have r := m.free.response mount (mount.backward (p.slow H s))
    (m.lab s (p.local_plain g) H) c
  refine p.score _ (r.congr Joint.refl ?_) (p.local_plain g).feeds
  exact Area.mp m.wet.err.warm.at fun z i x hol => p.advance j b c g z i x hol

theorem paid [IntegrationTheory] [Tree.Theory] (spark : Spark N H t)
    (h : (p.leg j).Shines f t a y) (m : p.Debt j b g v) (μ ν) :
    p.Quote H (p.feeDesk j a b f g y v μ ν) := by
  let u := p.pair j f g
  have l : (p.tin u).Local true g := rfl
  have e : (p.tin u).Flying (p.leg j) false f := rfl
  have k := p.bright u j
  have s := p.safe fun
    | false => e.color k h.fresh.err
    | true => l.color m.wet.err
  have mount := p.mounted H s j
  have w := m.free.field mount (mount.backward (p.slow H s)).heard (m.lab s l H)
  rw [Route.write_single] at w
  have q := Rack.quad mount (p.slow H s) (h.launch spark s k e) w μ ν
  refine p.score _ (q.congr Joint.refl ?_) ?_
  · exact Area.of_all fun z i _ _ => p.force z i j a b _ _ μ ν
  · refine fun word => ⟨((word true).1, (word false).2),?_⟩
    funext z i x
    simp [feeDesk,Tin.factor,tin,u,pair,markX,Route.markY,Route.along,letter_parts,
      Route.payload,localPay,mul_comm]

end Debt
end Packet

namespace Packet

/-! ### Wedge desks -/

variable (p : Packet F d k N) (e : d.Edge k)

def Open (t : Ticket) (w : d.Part → Fin 2) (f : d.Part → F.Launch)
    (a : d.Part) (y : F.Chart d.Part) :=
  ∀ (z : Zoom) i, Opened N t (F.scene i) (p.rails z i) e w
    (fun j => f j z i) a (fun I => y I z i)

def pieces (f : d.Part → F.Launch) : d.Part → F.Gas :=
  fun j => ((p.spine e).leg j).along (f j)

def missingDesk (w : d.Part → Fin 2) (f : d.Part → F.Launch)
    (a : d.Part) (b : Fin 2) (y : F.Chart d.Part) :
    Desk F ({j // j ≠ a} → List (Fin 2)) where
  response := (p.spine e).due y a b
  lead z i x :=
    ((p.mark z i).s.edge e).action (Function.update w a b) *
      ∏ j : {j // j ≠ a}, p.pieces e f j z i x
  payload o z i x :=
    ∏ j : {j // j ≠ a}, ((p.spine e).leg j).payload (f j) (o j) z i x

def stressDesk (f : d.Part → F.Launch) (y : F.Chart d.Part)
    (μ ν : Fin 4) : Desk F (d.Part → List (Fin 2)) where
  response z i x := (p.spine e).stress y z i x μ ν
  lead := 0
  payload o z i x := ∏ j, ((p.spine e).leg j).payload (f j) (o j) z i x

open scoped Classical in
def tray (f : d.Part → F.Launch) : Paint F d.Part :=
  fun j =>
    let l := (p.spine e).leg j
    if l.Fresh (f j) then l.markY (f j) else F.markX 0

variable {p e} {H : ℕ} {t : Ticket} {f : d.Part → F.Launch}
  {w : d.Part → Fin 2} {a : d.Part} {y : F.Chart d.Part}

theorem tray_flying {j} (h : ((p.spine e).leg j).Fresh (f j)) :
    (p.tin (p.tray e f)).Flying ((p.spine e).leg j) j (f j) :=
  ite_eq_left h

theorem tray_safe [ArcTheory] : (p.tin (p.tray e f)).Safe := by
  refine p.safe fun j => ?_
  by_cases h : ((p.spine e).leg j).Fresh (f j)
  · exact (tray_flying h).color (p.bright _ _) h.err
  · have l : (p.tin (p.tray e f)).Local j 0 := ite_eq_right h
    exact l.color .zero

namespace Open

theorem edit (h : p.Open e t w f a y) (b) : p.Open e t (Function.update w a b) f a y :=
  fun z i => ⟨(h z i).receipt,fun j ne => by rw [Function.update_of_ne ne]; exact (h z i).lit j ne⟩

theorem shines (h : p.Open e t w f a y) {j} (ne : j ≠ a) :
    ((p.spine e).leg j).Shines (f j) t (w j) (y {j}) :=
  ⟨Ev.all fun _ _ => (h ..).receipt.primary j ne,fun z i => (h z i).lit j ne⟩

theorem token (h : p.Open e t w f a y) {j} (ne : j ≠ a) (word) :
    (p.tin (p.tray e f)).token j word = ((p.spine e).leg j).payload (f j) word.2 := by
  have l := tray_flying (h.shines ne).fresh
  unfold Tin.Flying at l
  rw [l]
  funext z i x
  simp [Route.payload,Route.markY,Route.along,letter_parts]

variable [ArcTheory] [ElemTheory] [SW.Theory] [IntegrationTheory]

theorem wedge (h : p.Open e t w f a y) (spark : Spark N H t) :
    (p.rack H (tray_safe (f:=f) (e:=e))).Wedge (p.spine e) w (p.pieces e f) a y := by
  refine ⟨p.bound _ H _,fun z i => (h z i).receipt,fun j ne => ?_⟩
  have s := h.shines ne
  exact s.launch spark _ (p.bright _ _) (tray_flying s.fresh)

variable [Tree.Theory]

theorem stress (h : ∀ a, p.Open e t w f a y) (spark : Spark N H t) (μ ν) :
    p.Quote H (p.stressDesk e f y μ ν) := by
  refine p.score _ (Rack.Wedge.stress (fun a => (h a).wedge spark) μ ν) ?_
  refine fun u => ⟨fun j => (u j).2,?_⟩
  funext z i x
  simp only [Tin.factor,Set.toFinset_univ]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨a,ha⟩ := exists_ne j
  rw [(h a).token (Ne.symm ha)]

theorem missing (h : p.Open e t w f a y) (spark : Spark N H t) (b) :
    p.Quote H (p.missingDesk e w f a b y) := by
  have m := ((h.edit b).wedge spark).due
  rw [Function.update_self] at m
  have e' (x) : x ∈ rest a ↔ x ≠ a := by simp [rest]
  refine p.score _ (m.congr Joint.refl (Area.of_all fun z i x _ => ?_)) ?_
  · dsimp only [missingDesk,Spine.payout]
    rw [p.amp,Finset.prod_subtype _ e']
  · refine fun u => ⟨fun j => (u j).2,?_⟩
    funext z i x
    simp only [Tin.factor, Finset.toFinset_coe, Finset.prod_subtype _ e',missingDesk]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h.token j.property]

end Open
end Packet

/-! ## Filling a tail by universal desks -/

namespace Universal
open Filter

structure Venue (N : ℕ) (d : Dim) (k : Kind) [Zoom] where
  s : Scene
  l : d.Leg k → Rail
  ready : Ready N s l

variable {X : Zoom → Type} (π : ∀ z : Zoom, X z → Venue N d k)

def family : Family where
  Case := X
  scene i := (π _ i).s
  sound i := (π _ i).ready.sound

def packet (pos : 0 < N) : Packet (family π) d k N where
  rails _ i := (π _ i).l
  ready _ i := (π _ i).ready
  pos := pos

structure Back (N : ℕ) (d : Dim) (k : Kind) [Zoom] extends Venue N d k where
  g : Pnt → KC
  wet : Taylor.Wet s g

structure Red (N : ℕ) (j : d.Leg k) (b : Fin 2) [Zoom] extends Venue N d k where
  g : Pnt → KC
  v : Wave
  owes : Owes s (l j) b g v

structure Black (N : ℕ) (t : Ticket) (j : d.Leg k) (a b : Fin 2) [Zoom]
    extends Red N j b where
  f : KV 2 → KC
  y : Wave
  primary : s.Primary s.w (l j).p y
  lit : Lit N t s (l j) a f y

structure Bundle (N : ℕ) (t : Ticket) (e : d.Edge k) (w : d.Part → Fin 2)
    (A : Set d.Part) [Zoom] extends Venue N d k where
  f : d.Part → KV 2 → KC
  y : Finset d.Part → Wave
  ok (a) : a ∈ A → Opened N t s l e w f a y

variable (pos : 0 < N)

theorem back (d k) :
    let π := fun (_ : Zoom) (i : Back N d k) => i.toVenue
    (family π).Wet (fun _ i => i.g) :=
  fun _ i => i.wet

theorem red (j : d.Leg k) (b) :
    (packet (fun (_ : Zoom) (i : Red N j b) => i.toVenue) pos).Debt j b
      (fun _ i => i.g) (fun _ i => i.v) :=
  fun _ i => i.owes

theorem black (t : Ticket) (j : d.Leg k) (a b) :
    let p := packet (fun (_ : Zoom) (i : Black N t j a b) => i.toVenue) pos
    (p.leg j).Shines (fun _ i => i.f) t a (fun _ i => i.y) ∧
    p.Debt j b (fun _ i => i.g) (fun _ i => i.v) :=
  ⟨⟨Ev.all fun _ i => i.primary,fun _ i => i.lit⟩, fun _ i => i.owes⟩

theorem bundle (t : Ticket) (e : d.Edge k) (w A a) (h : a ∈ A) :
    (packet (fun (_ : Zoom) (i : Bundle N t e w A) => i.toVenue) pos).Open e t w
      (fun j _ i => i.f j) a (fun J _ i => i.y J) :=
  fun _ i => i.ok a h

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [SW.Theory] [Tree.Theory]
  {H : ℕ} {t : Ticket}

theorem fill (pos : 0 < N) (spark : Spark N H t) (d : Dim) (k : Kind) :
    ∃ (P : Tail d k (Minor.Knob d k)) (c : ℕ), Tickets N H t P c := by
  choose bh ph using (packet _ pos).metric (back d k) H
  choose km pkm using fun (j : d.Leg k) b c => (red pos j b).missing c H
  choose ka pka using fun (j : d.Leg k) a b =>
    (black pos t j a b).2.paid spark (black pos t j a b).1
  choose wm pwm using fun (e : d.Edge k) w a =>
    (bundle pos t e w {a} a rfl).missing spark
  choose wa pwa using fun (e : d.Edge k) w =>
    Packet.Open.stress (fun a => bundle pos t e w Set.univ a trivial) spark
  let P : Tail d k (Minor.Knob d k) :=
    { allH := bh, missK := fun i _ => km i, allK := ka, missW := wm, allW := wa }
  simp only [← eventually_all] at ph pkm pka pwm pwa
  obtain ⟨c,h,k1,k2,w1,w2⟩ := (ph.and (pkm.and (pka.and (pwm.and pwa)))).exists
  refine ⟨P,c,?_⟩
  intro z s l ready wide
  let venue := (⟨s,l,ready⟩ : Venue N d k)
  constructor
  · intro e u f i b y o
    exact w1 e u i b z ⟨venue,f,y,by rintro a (rfl : a = i); exact o⟩ wide
  · intro e u f y μ ν o x hx
    rw [← zero_add (P.payW ..)]
    exact w2 e u μ ν z ⟨venue,f,y,fun a _ => o a⟩ wide x hx
  · intro j a b m g v o
    exact k1 j b m z ⟨venue,g,v,o⟩ wide
  · intro j a b f g y v μ ν primary lit owes
    exact k2 j a b μ ν z ⟨⟨venue,g,v,owes⟩,f,y,primary,lit⟩ wide
  · intro a b g μ ν wet
    exact h a b μ ν z ⟨venue,g,wet⟩ wide

end Universal

theorem provide [ArcTheory] [ElemTheory] [IntegrationTheory] [SW.Theory] [Tree.Theory] :
    Taylor.Theory where
  run _ H pos :=
    let ⟨t,spark⟩ := Spark.build pos H
    ⟨t,spark.suitable pos,Universal.fill pos spark⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
