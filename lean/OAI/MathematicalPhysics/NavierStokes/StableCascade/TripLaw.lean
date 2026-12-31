module

public import OAI.Analysis.AsymptoticField.HyperfiniteArray
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmTrace
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit

/-!
# Basic transit laws

* `ExpressLaw`: the method to main, available early.
* `FleetLaw`: methods for the side routes, kept together with their emissions.
* `fare`: laws at a generic leg including `Arrow.Reg`.
* Per-cell action: even in a whole plate of riders, each rides independently.
  This exhibits linearity and locality including at the tangent level and
  allows comparison across re-runs with changed packets.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Point+tangent helpers -/

namespace StableCascade.Asymptotic.NIOn
open RegularStages

variable {X Y Z : Type} {X₀ Y₀ Z₀ : RepresentativeSequence Type}
  [Model X X₀] [Model Y Y₀] [Model Z Z₀] {S : Set X}

lemma playPair {f : X → Dot Y} {g : X → Dot Z}
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => ⦗f x, g x⦘) S :=
  (hf.fst.prod hg.fst).prod (hf.snd.prod hg.snd)

lemma playL {f : X → Dot (Y × Z)} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).l) S :=
  hf.fst.fst.prod hf.snd.fst

lemma playR {f : X → Dot (Y × Z)} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => (f x).r) S :=
  hf.fst.snd.prod hf.snd.snd

end StableCascade.Asymptotic.NIOn

namespace StableCascade.CascadeTransport
open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

variable [Scale]

section

open Set Function

variable {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)]
  {E : RepresentativeSequence Type} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {s : Set Z}

def dget (x : Dot (ColArray ι E)) (j : Ultra ι) : Dot (DCol E) :=
  (cget x.val j, cget x.vel j)

lemma dget_sub (x y : Dot (ColArray ι E)) (j) :
    dget (x - y) j = dget x j - dget y j :=
  Prod.ext (cget_sub ..) (cget_sub ..)

lemma norm_dget (x : Dot (ColArray ι E)) (j) : ‖dget x j‖ ≤ ‖x‖ :=
  max_le_max (norm_cget_le ..) (norm_cget_le ..)

lemma ni_dget {x : Z → Dot (ColArray ι E)} {j : Z → Ultra ι}
    (hx : NearlyInternalOn x s) (hj : NearlyInternalOn j s) :
      NearlyInternalOn (fun z => dget (x z) (j z)) s :=
  without_expected_type
    (ni_cget.after (hx.fst.prod hj)).prod (ni_cget.after (hx.snd.prod hj))

def tile (f : Ultra ι → Dot (DCol E)) : Dot (ColArray ι E) :=
  (ColArray.ofFn (fun i => (f i).1), ColArray.ofFn (fun i => (f i).2))

variable [∀ i, Nonempty (ι i)]

lemma dget_tile {f : Ultra ι → Dot (DCol E)} (h : NearlyInternal f) (i) : dget (tile f) i = f i :=
  Prod.ext (congrFun (ColArray.cget_ofFn h.fst) i) (congrFun (ColArray.cget_ofFn h.snd) i)

lemma niOn_tile {f : Z → Ultra ι → Dot (DCol E)} (h : NearlyInternalOn (uncurry f) (s ×ˢ univ)) :
    NearlyInternalOn (fun u => tile (f u)) s :=
  (ColArray.niOn_ofFn h.fst).prod (ColArray.niOn_ofFn h.snd)

end

/-! ## Actions by lane

With exterior and its variation held fixed, a lane acts by a first-order
family of linear maps. Also used for the hall meters.
-/

/-- Sends a signal to output and output tangent (with zero signal tangent). -/
abbrev Action (X Y : Type) [AddCommMonoid X] [AddCommMonoid Y] [Module 𝓡 X] [Module 𝓡 Y] :=
  X →ₗ[𝓡] Dot Y

/-- Full action on signal+tangent, like extension to the dual numbers. -/
def Action.run {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] [Module 𝓡 X] [Module 𝓡 Y]
    (a : Action X Y) : Dot X →ₗ[𝓡] Dot Y :=
  let u := (LinearMap.fst ..).comp a
  let v := (LinearMap.snd ..).comp a
  (u.comp (.fst ..)).prod (u.comp (.snd ..) + v.comp (.fst ..))

def dscale {R V : Type} [SMul R V] [Add V] (a : Dot R) (x : Dot V) : Dot V :=
  (a.val • x.val, a.val • x.vel + a.vel • x.val)

namespace Action

variable {X Y Z : Type} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
  [Module 𝓡 X] [Module 𝓡 Y] [Module 𝓡 Z]

/-- Runs like `L` followed by `dscale c`. -/
def scale (c : Dot 𝓡) (L : X →ₗ[𝓡] Y) : Action X Y :=
  (c.val • L).prod (c.vel • L)

/-- Sequence two actions. -/
def chain (a : Action X Y) (b : Action Y Z) : Action X Z :=
  b.run.comp a

lemma chain_run (a : Action X Y) (b : Action Y Z) (x : Dot X) :
    (a.chain b).run x = b.run (a.run x) := Prod.ext rfl (by
  change _ + (_ + _) = (b ((a x.vel).val + (a x.val).vel)).1 + _
  rw [map_add, Prod.fst_add, add_assoc]
  rfl)

end Action

variable [P : Params] [Width]

abbrev cap : ℝ := Real.exp (Expo.visc * P.S 981) ^ 100

/-- Accuracy of through-travel at low order. -/
abbrev accuracy : ℝ := Real.exp (-0.18 * Expo.visc)

/-- One packet cell. -/
abbrev Parcel (d : Dock) := CPkt 1000000 (radius d)

section

variable {E : RepresentativeSequence Type}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

structure PerLane (d : Dock) (k : Crew) (f : Dot (Batch d k).X → Dot (ColArray (Idx k) E))
    (price : Action (Parcel d) (DCol E) → Prop) : Prop where
  lane (j : Ultra (Idx k)) : ∃ a, (∀ x, dget (f x) j = a.run (dget x j)) ∧ price a

namespace PerLane

variable {d k} {f : Dot (Batch d k).X → Dot (ColArray (Idx k) E)} {price}
  (h : PerLane d k f price)
include h

lemma same {x y} (j) (e : dget x j = dget y j) : dget (f x) j = dget (f y) j := by
  obtain ⟨_, a, -⟩ := h.lane j
  rw [a, a, e]

lemma split (j) :
    ∃ a, (∀ x, cget (f x).val j = (a (cget x.val j)).val) ∧
      (∀ x, cget (f x).vel j = (a (cget x.vel j)).val + (a (cget x.val j)).vel) ∧ price a := by
  obtain ⟨a, q, b⟩ := h.lane j
  exact ⟨a, fun x => congrArg Prod.fst (q x), fun x => congrArg Prod.snd (q x), b⟩

lemma send_val (t p) : (f (chad t p, 0)).val = chad t (f (p, 0)).val :=
  ColArray.ext fun j => by
    obtain ⟨a, v, -⟩ := h.split j
    simp only [cget_chad, v, Dot.val, map_smul]
    rfl

lemma val_void : (f 0).val = 0 :=
  ColArray.ext fun j => by
    obtain ⟨a, v, -⟩ := h.split j
    simp only [v, Dot.val, Prod.fst_zero, cget_zero, map_zero]

lemma vel_void (p) : (f (0, p)).vel = (f (p, 0)).val :=
  ColArray.ext fun j => by
    obtain ⟨a, v, q, -⟩ := h.split j
    simp only [q, v, Dot.val, Dot.vel, cget_zero, map_zero, Prod.snd_zero, add_zero]

end PerLane
end

/-! ## Basic laws -/

/-- Price of a ride action: through-travel estimates at full and low grade. -/
structure ThroughPrice (l : Leg) (a : Action (Parcel (embarks l)) (Parcel (lands l))) : Prop where
  le (p) : ‖(a p).val‖ ≤ ‖p‖
  sup_le (p) : ‖Pkt.view 0 (a p).val‖ ≤ ‖Pkt.view 0 p‖
  close (p) : ‖Pkt.view 2 (a p).val - Pkt.view 2 p‖ ≤ accuracy * ‖p‖

variable {l : Leg}

/-- Ride laws on one leg. -/
structure Fare (m : Method l) : Prop where
  reg (k) : (m.ride k).Reg (Budget.fee 929.35)
  ok (k) (x) : (m.ride k).Ok x ↔ m.gate x.1 ∧ ‖x.2‖ ≤ cap
  /-- One action per lane works simultaneously for every possible batch in
  this exterior, even without the cap imposed on the arrow. -/
  acts {a : Dot (Air l).X} (g : m.gate a.val) (k) :
    PerLane (embarks l) k (fun x => (m.ride k).run ⦗a, x⦘) (ThroughPrice l)

/-- Exterior agreement for travel to issue.
No need for agreement on the Main Fax from time 1 on. -/
structure Tie (x y : (Air .issue).X) : Prop where
  climate : x.1.1 = y.1.1
  fax {t} : t ∈ Set.Ico 0 1 → SmTime.trace x.1.2 t = SmTime.trace y.1.2 t
  water : x.2 = y.2

structure SplashLaw {T : VS} (m : Method l) (s : Load l .sign ⇝ T ×ₚ Fax) : Prop where
  reg : s.Reg (Budget.fee 929.39)
  ok (x) : s.Ok x ↔ (m.ride .sign).Ok x
  bound {x} : s.Ok x → ‖s.out x‖ ≤ Budget.fee 929.39
  clips {x} (h : s.Ok x) {t} (ht : t ∉ l.active) :
    SmTime.trace (s.out x).2 t = 0

class ExpressLaw [Express] : Prop where
  thru : Fare Express.thru

class FleetLaw [Fleet] : Prop where
  a : Fare Fleet.a
  s : Fare Fleet.s
  i : Fare Fleet.i
  splash0 : SplashLaw Fleet.a Fleet.splash0
  splash1 : SplashLaw Fleet.s Fleet.splash1
  splash2 : SplashLaw Fleet.i Fleet.splash2
  tie_ride {x y} : Fleet.i.gate x → Fleet.i.gate y → Tie x y →
    ∀ k p, (Fleet.i.ride k).out (x, p) = (Fleet.i.ride k).out (y, p)
  tie_splash {x y p} : Fleet.splash2.Ok (x, p) → Fleet.splash2.Ok (y, p) → Tie x y →
    Fleet.splash2.out (x, p) = Fleet.splash2.out (y, p)

lemma fare [Express] [Fleet] [ExpressLaw] [FleetLaw] (l) : Fare (method l) := by
  cases l
  · exact FleetLaw.a
  · exact ExpressLaw.thru
  · exact FleetLaw.s
  · exact FleetLaw.i

namespace Fare

variable {m : Method l} (h : Fare m) {a : (Air l).X} {k}
include h

private lemma quote (g : m.gate a) (j : Ultra (Idx k)) :
    ∃ f, (∀ p, cget ((m.ride k).out (a, p)) j = (f (cget p j)).val) ∧ ThroughPrice l f := by
  obtain ⟨_, e, -, c⟩ := (h.acts (a := (a, 0)) g k).split j
  exact ⟨_, fun p => e (p, 0), c⟩

lemma le (g : m.gate a) (p) : ‖(m.ride k).out (a, p)‖ ≤ ‖p‖ := by
  apply ColArray.norm_le_iff.mpr
  intro j
  obtain ⟨_, hf, f⟩ := h.quote g j
  rw [hf]
  exact (f.le _).trans (norm_cget_le ..)

lemma difference (g : m.gate a) (p q) :
    ‖Pkt.viewAll 0 ((m.ride k).out (a, p) - (m.ride k).out (a, q))‖ ≤
      ‖Pkt.viewAll 0 (p - q)‖ := by
  apply ColArray.norm_le_iff.mpr
  intro j
  obtain ⟨_, hf, f⟩ := h.quote g j
  apply le_trans _ (norm_cget_le _ j)
  rw [Pkt.cget_viewAll, Pkt.cget_viewAll, cget_sub, hf, hf, cget_sub]
  have e := f.sup_le (cget p j - cget q j)
  rw [map_sub _ (cget p j)] at e
  exact e

lemma close (g : m.gate a) (p) :
    ‖Pkt.viewAll 2 ((m.ride k).out (a, p)) - Pkt.viewAll 2 p‖ ≤ accuracy * ‖p‖ := by
  apply ColArray.norm_le_iff.mpr
  intro j
  obtain ⟨_, hf, f⟩ := h.quote g j
  rw [cget_sub, Pkt.cget_viewAll, Pkt.cget_viewAll, hf]
  exact (f.close _).trans
    (mul_le_mul_of_nonneg_left (norm_cget_le ..) (Real.exp_pos _).le)

end Fare

/-! ## Bundling into a call per leg -/

/-- Laws for simultaneous dispatch (an aggregate, or just one crew). -/
structure Dispatch {X Y : VS} (m : Method l) (f : Air l ×ₚ X ⇝ Y) : Prop where
  reg : f.Reg (Budget.fee 929.35)
  ok (x) : f.Ok x ↔ m.gate x.1 ∧ ‖x.2‖ ≤ cap
  le {a} (g : m.gate a) (p) : ‖f.out (a, p)‖ ≤ ‖p‖
  ext {a b} (h : ∀ k p, (m.ride k).out (a, p) = (m.ride k).out (b, p)) (p) :
    f.out (a, p) = f.out (b, p)

lemma Fare.dispatch {m : Method l} (h : Fare m) (k) : Dispatch m (m.ride k) :=
  ⟨h.reg k, h.ok k, h.le, fun e => e k⟩

open Arrow in
omit [Params] [Width] in
lemma reg_both {A B C D E : VS} {f : A ×ₚ B ⇝ D} {g : A ×ₚ C ⇝ E} {L}
    (hf : f.Reg L) (hg : g.Reg L) : (both f g).Reg L := by
  let l : A ×ₚ B ×ₚ C ⇝ A ×ₚ B := fst.prod (fst.comp snd)
  let r : A ×ₚ B ×ₚ C ⇝ A ×ₚ C := fst.prod (snd.comp snd)
  have hl : l.Reg 1 := reg_fst.prod reg_snd.fst
  have hr : r.Reg 1 := reg_fst.prod reg_snd.snd
  have h : both f g = (f.comp l).prod (g.comp r) := by
    simp [both, prod, comp, l, r, fst, snd]
  rw [h]
  simpa only [mul_one] using (hf.comp hl).prod (hg.comp hr)

lemma Dispatch.both {B C D E : VS} {f : Air l ×ₚ B ⇝ D} {g : Air l ×ₚ C ⇝ E}
    {m : Method l} (hf : Dispatch m f) (hg : Dispatch m g) :
      Dispatch m (CascadeTransport.both f g) where
  reg := reg_both hf.reg hg.reg
  ok x := by
    change f.Ok _ ∧ g.Ok _ ↔ _ ∧ max _ _ ≤ _
    rw [hf.ok, hg.ok, max_le_iff]
    exact ⟨fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, a, c⟩⟩
  le h p := max_le_max (hf.le h p.1) (hg.le h p.2)
  ext h p := congrArg₂ Prod.mk (hf.ext h p.1) (hg.ext h p.2)

section
variable {m : Method l}

lemma Fare.side (h : Fare m) : Dispatch m m.side :=
  ((h.dispatch _).both ((h.dispatch _).both (h.dispatch _))).both
    ((h.dispatch _).both (h.dispatch _))

lemma Fare.sideQ (h : Fare m) : Dispatch m m.sideQ :=
  h.side.both (h.dispatch _)

lemma Fare.direct (h : Fare m) : Dispatch m m.direct :=
  ((h.dispatch _).both (h.dispatch _)).both ((h.dispatch _).both (h.dispatch _))
end

lemma dispatchM [Express] [ExpressLaw] : Dispatch Express.thru shipM :=
  ExpressLaw.thru.direct

section
variable [Fleet] [FleetLaw]

lemma dispatch0 : Dispatch Fleet.a ship0 := FleetLaw.a.side
lemma dispatch1 : Dispatch Fleet.s ship1 := FleetLaw.s.sideQ
lemma dispatch2 : Dispatch Fleet.i ship2 := FleetLaw.i.sideQ

lemma ship2_tie {x y p} (hx : ship2.Ok (x, p)) (hy : ship2.Ok (y, p)) (h : Tie x y) :
    ship2.out (x, p) = ship2.out (y, p) :=
  dispatch2.ext (FleetLaw.tie_ride ((dispatch2.ok _).mp hx).1 ((dispatch2.ok _).mp hy).1 h) p

end

/-! ### Reading and constructing bundles by crew -/

namespace Method

variable (m : Method l)

structure SideAt (a : Dot (Air l).X) (x : Dot (Side (embarks l)).X)
    (y : Dot (Side (lands l)).X) : Prop where
  late : (m.ride (.bank .late)).At ⦗a, x.l.l⦘ y.l.l
  early : (m.ride (.bank .early)).At ⦗a, x.l.r.l⦘ y.l.r.l
  data : (m.ride .data).At ⦗a, x.l.r.r⦘ y.l.r.r
  mic : (m.ride .mic).At ⦗a, x.r.l⦘ y.r.l
  sign : (m.ride .sign).At ⦗a, x.r.r⦘ y.r.r

structure SideQAt (a : Dot (Air l).X) (x : Dot (SideQ (embarks l)).X)
    (y : Dot (SideQ (lands l)).X) : Prop extends m.SideAt a x.l y.l where
  queue : (m.ride .queue).At ⦗a, x.r⦘ y.r

lemma side_at {x y} : m.side.At x y ↔ m.SideAt x.l x.r y := by
  simp only [side, both_at, Dot.l_pair, Dot.r_pair]
  constructor
  · rintro ⟨⟨a, b, c⟩, d, e⟩
    exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨⟨a, b, c⟩, d, e⟩

lemma sideQ_at {x y} : m.sideQ.At x y ↔ m.SideQAt x.l x.r y := by
  rw [sideQ, both_at, side_at]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toSideAt, h.queue⟩⟩

structure DirectAt (a : Dot (Air l).X) (x : Dot (Direct (embarks l)).X)
    (y : Dot (Direct (lands l)).X) : Prop where
  early : (m.ride (.bank .early)).At ⦗a, x.l.l⦘ y.l.l
  data : (m.ride .data).At ⦗a, x.l.r⦘ y.l.r
  analog : (m.ride .analog).At ⦗a, x.r.l⦘ y.r.l
  seed : (m.ride .seed).At ⦗a, x.r.r⦘ y.r.r

lemma direct_at {x y} : m.direct.At x y ↔ m.DirectAt x.l x.r y := by
  simp only [direct, both_at, Dot.l_pair, Dot.r_pair]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨a, b⟩, c, d⟩

end Method

lemma shipM_at [Express] {x y} :
    shipM.At x y ↔ Express.thru.DirectAt x.l x.r y :=
  Express.thru.direct_at

lemma ship0_at [Fleet] {x y} :
    ship0.At x y ↔ Fleet.a.SideAt x.l x.r y :=
  Fleet.a.side_at

lemma ship1_at [Fleet] {x y} :
    ship1.At x y ↔ Fleet.s.SideQAt x.l x.r y :=
  Fleet.s.sideQ_at

lemma ship2_at [Fleet] {x y} :
    ship2.At x y ↔ Fleet.i.SideQAt x.l x.r y :=
  Fleet.i.sideQ_at

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
