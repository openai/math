module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lattice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Address
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OTuningCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll

/-!
# Signal leases

The pens used to make corrections are already in a fixed solver layout.
At one step one inputs fresh programs, qualifying also for cumulative
steps. This file:

* What is a bid component: `Item` addressed to one wing of one fresh batch.
* What eligibility must it have: `Sticker` with price and **charge**
  stamped at each lane.
* The lease structure (pricing the spatial, angular and pose-offset
  widths at which to reinvoke a full solver certification).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

open Pen.Print
open scoped ComplexConjugate

/-! ### Raw component and ink -/

/-- Weighted tone clocks. -/
abbrev Dials := Fin 5 → K

/-- Field, in order: spectator, tone clocks, (launch offset, spacetime). -/
abbrev Signal := K → Dials → K × K4 → KC

/-- Component of a bid. Meant for a single address. Field for each lane
form in the batch (forms of wrong solo flag ignored), and each sign. -/
abbrev Item (y : Year) := Form y.menu → Bool → Signal

abbrev Panel := K → Dials → Pen.Ink K KC

def channel (p : Panel) (lane : ℕ) (wing neg : Bool) : Signal :=
  fun v X => p v X lane wing neg

variable {y : Year}

/-- Read the batch in address types. -/
abbrev laneBatch (y : Year) (l : (staff y.menu).Lane) : Batch y :=
  (staff y.menu).batch l

omit [Zoom] in
theorem laneBatch_lane (b : Fin (size y.menu)) (q : Form y.menu) :
    laneBatch y (lane y.menu b q) = (q.isSolo, b) := batch_lane y.menu b q

namespace Item

/-- Ink, populating just the intended fields. -/
def ink (a : Addr y) (f : Item y) : Panel :=
  fun v X lane wing neg =>
  if h : lane < (staff y.menu).lanes then
    let l := (⟨lane, h⟩ : (staff y.menu).Lane)
    if laneBatch y l = a.batch ∧ wing = a.wing then
      f (shape y.menu l) neg v X
    else 0
  else 0

variable (a : Addr y) (f g : Item y)

theorem channel_ink (l : (staff y.menu).Lane) (wing neg : Bool) :
    channel (ink a f) l wing neg =
    if laneBatch y l = a.batch ∧ wing = a.wing then f (shape y.menu l) neg
    else 0 := by
  funext v X
  simp only [channel, ink, dite_eq_left l.isLt]
  split <;> rfl

theorem ink_lane (v X) (l : (staff y.menu).Lane) (wing neg : Bool) :
    ink a f v X l wing neg =
    if laneBatch y l = a.batch ∧ wing = a.wing then f (shape y.menu l) neg v X
    else 0 := by
  simp [ink, l.isLt]

theorem channel_same (q : Form y.menu) (neg : Bool) (h : q.isSolo = a.task.solo) :
    channel (ink a f) (lane y.menu a.batch.2 q) a.wing neg = f q neg := by
  have h' : laneBatch y (lane y.menu a.batch.2 q) = a.batch := by
    rw [laneBatch_lane, h]; rfl
  rw [channel_ink, ite_eq_left ⟨h',rfl⟩, shape_lane]

theorem ink_zero : ink a 0 = 0 := by
  funext v X l e neg
  simp [ink]

theorem ink_add : ink a (f+g) = ink a f + ink a g := by
  funext v X l e neg
  simp only [Pi.add_apply, ink]
  split
  · split <;> simp
  · exact (zero_add _).symm

end Item

/-! ### Symmetries -/

def Signal.Turns (g : Lattice) (f : Signal) : Prop :=
  ∀ ⦃v v' t z⦄, g.Jump v v' t z → ∀ X r x, f v' X (r, (Rotate.Iso.az t z).pos x) = f v X (r,x)

structure Reflected (g : Lattice) (f : Bool → Signal) : Prop where
  turns (neg) : Signal.Turns g (f neg)
  conj_eq (neg v X z) : conj (f neg v X z) = f (!neg) v X z

omit [Request] [Design] [Forecast] in
theorem Reflected.zero (g : Lattice) : Reflected g 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => map_zero _⟩

omit [Request] [Design] [Forecast] in
theorem Reflected.add {g : Lattice} {f f' : Bool → Signal}
    (h : Reflected g f) (h' : Reflected g f') : Reflected g (f + f') :=
  ⟨fun neg _ _ _ _ s X r x => congrArg₂ (· + ·) (h.turns neg s X r x) (h'.turns neg s X r x),
   fun neg v X z =>
     (map_add _ ..).trans (congrArg₂ (· + ·) (h.conj_eq neg v X z) (h'.conj_eq neg v X z))⟩

/-- Require on all forms (put zero on unused forms). -/
def Item.Mirror (g : Lattice) (f : Item y) : Prop :=
  ∀ q, Reflected g (f q)

theorem Item.Mirror.add {g : Lattice} {f f' : Item y}
    (h : Mirror g f) (h' : Mirror g f') : Mirror g (f + f') :=
  fun q => (h q).add (h' q)

/-! ### Lease and pace

An eligibility lease is easier to meet if spatial or offset width-fees
are raised. It is also easier if more keys (for tone badge charges) are
unlocked: we allow those keys in Morph, and the solver supports them
at a possibly slightly worse effective angular width-fee. The last
dimension is `air`: we will use a fixed shape through a pass but at
entry with a quiet tone we can even afford to have `air` empty.

These changes in eligibility **don't change the outputs**; we can
easily compare isolated signatures computed by one user on a stricter
lease to usages on a more relaxed lease.
-/

structure Lease where
  /-- Offset width-fee. -/
  u : ℝ
  /-- Spatial width-fee. -/
  S : ℝ
  /-- Through step: keys with strictly lower step available. -/
  h : ℕ
  /-- Where the tone may sound. -/
  air : K → Set K4

def Lease.keys (l : Lease) (y : Year) : Set (Keys y) :=
  {k | k.2.2.val < l.h}

structure Lease.Widens (l l' : Lease) : Prop where
  u : l.u ≤ l'.u
  S : l.S ≤ l'.S
  h : l.h ≤ l'.h
  air (v) : l.air v ⊆ l'.air v

namespace Lease

theorem Widens.keys {l l' : Lease} (h : l.Widens l') : l.keys y ⊆ l'.keys y :=
  fun _ hk => lt_of_lt_of_le hk h.h

end Lease

/-! ### Charges of batch markers -/

def sign (neg : Bool) : ℤ := if neg then -1 else 1

def Addr.key (a : Addr y) (p : Year.Cell) : Keys y :=
  (p, a.wing, a.step)

def hot (k : Keys y) : Addr y :=
  ⟨k.2.2, k.2.1, .heat⟩

def batchRate (y : Year) (p : Year.Cell) (b : Batch y) (neg : Bool) : Rate y :=
  fun k => if k.1 = p ∧ b = (hot k).batch then sign neg else 0

omit [Zoom] in
theorem batchRate_zero {b : Batch y} (h : ¬reserved y b) (p neg) :
    batchRate y p b neg = 0 := by
  funext k
  have : b ≠ (hot k).batch := fun e => h (e.symm ▸ (hot k).reserved)
  simp [batchRate, this]

omit [Zoom] in
theorem batchRate_addr (a : Addr y) (p neg) (k) :
    batchRate y p a.batch neg k = if a.task = .heat ∧ k = a.key p then sign neg else 0 := by
  have h : k.1 = p ∧ a = hot k ↔ a.task = .heat ∧ k = a.key p := by
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rcases a with ⟨_,_,_⟩
      rintro ⟨h,rfl⟩
      cases h
      exact ⟨rfl,rfl⟩
  simp only [batchRate, Addr.batch_injective.eq_iff, h]

def Addr.rate (a : Addr y) (p : Year.Cell) (neg : Bool) : Rate y :=
  if a.task = .heat then Tuning.mark (a.key p) (sign neg) else 0

omit [Zoom] in
theorem Addr.batchRate (a : Addr y) (p neg) :
    batchRate y p a.batch neg = a.rate p neg := by
  funext k
  rw [batchRate_addr, rate]
  split_ifs with h h'
  · rw [h.2, Tuning.mark_self]
  · exact (h' h.1).elim
  · rw [Tuning.mark_eq_single, Pi.single_eq_of_ne]
    exact fun hh => h ⟨by assumption, hh⟩
  · rfl

/-! ### Sticker -/

structure Desklet (y : Year) where
  j : Year.Rank
  group : Lattice
  scene : K → Tuning.Scene
  badge : Tuning.Badge (Keys y)

/-- Admissible width fees and air contour.
Easier eligibility under `Lease.Widens` is separate. -/
structure Lease.Good (y : Year) (j : Year.Rank) (l : Lease) : Prop where
  u_lo : y.uThin ≤ l.u
  u_hi : l.u ≤ y.uRich
  S_lo : y.aim j 150000 ≤ l.S
  S_hi : l.S ≤ y.aim j 150001
  h : l.h ≤ y.steps
  open_compl (v x) : x ∉ l.air v → NearZ x (l.air v)ᶜ

abbrev Site := K × Dials × K × K4

/-- Evaluate in demodulated coordinates. -/
def demod (scene : K → Tuning.Scene) (f : Signal) : Site → KC :=
  fun (v,X,z,x) => f v (X - (scene v).shift x) (z,x)

structure Look (y : Year) (j : Year.Rank) (l : Lease) (γ : K → Site) : Prop where
  arc : Arc γ
  v ⦃t⦄ : t ∈ delta → High l.S ((γ t).1 - (γ 0).1)
  X ⦃t⦄ : t ∈ delta → High (y.aim j 135000) ((γ t).2.1 - (γ 0).2.1)
  z ⦃t⦄ : t ∈ delta → High l.u ((γ t).2.2.1 - (γ 0).2.2.1)
  x ⦃t⦄ : t ∈ delta → High l.S ((γ t).2.2.2 - (γ 0).2.2.2)

structure Sticker (e : Desklet y) (l : Lease) (tiled : Bool) (r : Rate y) (w : ℝ)
    (f : Signal) : Prop where
  price (v X zx) : Price w (f v X zx)
  dials (v zx) : PeriodicZ fun X => f v X zx
  offset (v X x) : PeriodicZ fun z => f v X (z,x)
  untiled : tiled = false → ∀ v X z x, f v X (z,x) = f v X (0,x)
  lifts : Lifts (demod e.scene f)
  arc ⦃γ⦄ : Look y e.j l γ → Arc (demod e.scene f ∘ γ)
  song (v z x) : Tuning.Song (e.scene v) e.badge (l.keys y) (l.air v) r x
    (fun X => demod e.scene f (v,X,z,x))

namespace Sticker

variable {e : Desklet y} {l : Lease} {tiled : Bool} {r : Rate y} {w : ℝ}
  {f g : Signal}

theorem zero : Sticker e l tiled r w 0 :=
  ⟨fun _ _ _ => Price.zero, by intros; intro; intros; rfl,
   by intros; intro; intros; rfl, by intros; rfl, LiftsOn.const _, by intros; exact Arc.const _,
   fun _ _ _ => Tuning.Song.zero⟩

theorem add (hd : e.badge.Disjoint) (hf : Sticker e l tiled r w f)
    (hg : Sticker e l tiled r w g) : Sticker e l tiled r w (f + g) where
  price v X z := (hf.price v X z).add (hg.price v X z)
  dials v z a b h := congrArg₂ (·+·) (hf.dials v z a b h) (hg.dials v z a b h)
  offset v X x a b h := congrArg₂ (·+·) (hf.offset v X x a b h) (hg.offset v X x a b h)
  untiled h v X z x := congrArg₂ (·+·) (hf.untiled h v X z x) (hg.untiled h v X z x)
  lifts := hf.lifts.add hg.lifts
  arc _ h := (hf.arc h).add (hg.arc h)
  song v z x := Tuning.Song.add hd (hf.song v z x) (hg.song v z x)

theorem budget {w' : ℝ} (hf : Sticker e l tiled r w f) (h : w' ≤ w) :
    Sticker e l tiled r w' f :=
  { hf with price := fun v X z => (hf.price v X z).mono h }

theorem widen {l' : Lease} (hf : Sticker e l tiled r w f) (h : l.Widens l') :
    Sticker e l' tiled r w f := by
  refine { hf with arc := ?_, song := ?_ }
  · intro γ hg
    exact hf.arc ⟨hg.arc, fun _ ht => (hg.v ht).mono h.S, fun _ ht => hg.X ht,
      fun _ ht => (hg.z ht).mono h.u, fun _ ht => (hg.x ht).mono h.S⟩
  · intro v z x
    have hm := hf.song v z x
    refine ⟨fun t => ?_, fun hx => hm.mute (fun h' => hx (h.air v h'))⟩
    rcases hm.morph t with h0|⟨j,hj,hf⟩
    · exact .inl h0
    refine .inr ⟨j,?_,hf⟩
    rcases hj with hj|⟨i,hi,hj⟩
    · exact .inl hj
    · exact .inr ⟨i,h.keys hi,hj⟩

end Sticker

namespace Item

def Eligible (e : Desklet y) (l : Lease) (tiled : Bool) (p : Year.Cell) (a : Addr y) (w : ℝ)
    (f : Item y) : Prop :=
  ∀ q : Form y.menu, q.isSolo = a.task.solo →
  ∀ neg, Sticker e l tiled (a.rate p neg) w (f q neg)

variable {e : Desklet y} {l : Lease} {tiled : Bool} {p : Year.Cell} {a : Addr y} {w : ℝ}
  {f g : Item y}

theorem Mirror.zero {g : Lattice} : Mirror g (0 : Item y) :=
  fun _ => Reflected.zero g

theorem Eligible.zero : Eligible e l tiled p a w 0 :=
  fun _ _ _ => Sticker.zero

theorem Eligible.add (hd : e.badge.Disjoint) (hf : Eligible e l tiled p a w f)
    (hg : Eligible e l tiled p a w g) :
    Eligible e l tiled p a w (f + g) :=
  fun q h neg => Sticker.add hd (hf q h neg) (hg q h neg)

theorem Eligible.budget {w' : ℝ} (hf : Eligible e l tiled p a w f) (h : w' ≤ w) :
    Eligible e l tiled p a w' f :=
  fun q hq neg => (hf q hq neg).budget h

theorem Eligible.widen {l'} (hf : Eligible e l tiled p a w f) (h : l.Widens l') :
    Eligible e l' tiled p a w f :=
  fun q hq neg => (hf q hq neg).widen h

end Item

/-! ### Whole sheets -/

namespace Panel

def Eligible (e : Desklet y) (l : Lease) (tiled : Bool) (p : Year.Cell) (w : ℝ)
    (f : Panel) : Prop :=
  ∀ lane : (staff y.menu).Lane, ∀ wing neg : Bool,
  Sticker e l tiled (batchRate y p (laneBatch y lane) neg) w (channel f lane wing neg)

def Mirror (y : Year) (g : Lattice) (f : Panel) : Prop :=
  ∀ lane : (staff y.menu).Lane, ∀ wing : Bool, Reflected g (channel f lane wing)

variable {e : Desklet y} {l : Lease} {tiled : Bool} {p : Year.Cell} {w : ℝ} {g : Lattice}
  {f f' : Panel}

theorem Mirror.zero : Mirror y g 0 :=
  fun _ _ => Reflected.zero g

theorem Mirror.add (hf : Mirror y g f) (hf' : Mirror y g f') : Mirror y g (f + f') :=
  fun b s => Reflected.add (hf b s) (hf' b s)

theorem Eligible.zero : Eligible e l tiled p w 0 :=
  fun _ _ _ => Sticker.zero

theorem Eligible.add (hd : e.badge.Disjoint) (hf : Eligible e l tiled p w f)
    (hf' : Eligible e l tiled p w f') :
    Eligible e l tiled p w (f + f') :=
  fun b s n => Sticker.add hd (hf b s n) (hf' b s n)

theorem Eligible.budget {w' : ℝ} (hf : Eligible e l tiled p w f) (h : w' ≤ w) :
    Eligible e l tiled p w' f :=
  fun b s n => (hf b s n).budget h

theorem Eligible.widen {l'} (hf : Eligible e l tiled p w f) (h : l.Widens l') :
    Eligible e l' tiled p w f :=
  fun b s n => (hf b s n).widen h

end Panel

namespace Item

variable {e : Desklet y} {l : Lease} {tiled : Bool} {p : Year.Cell} {a : Addr y} {w : ℝ}
  {f : Item y}

theorem Mirror.ink {g : Lattice} (hf : Mirror g f) (a : Addr y) :
    Panel.Mirror y g (ink a f) := by
  intro b wing
  by_cases h : laneBatch y b = a.batch ∧ wing = a.wing
  · rw [show channel (Item.ink a f) b wing = f (shape y.menu b) from
      funext fun _ => by rw [channel_ink, ite_eq_left h]]
    exact hf _
  · rw [show channel (Item.ink a f) b wing = 0 from
      funext fun _ => by rw [channel_ink, ite_eq_right h]; rfl]
    exact .zero g

theorem Eligible.ink (hf : Eligible e l tiled p a w f) :
    Panel.Eligible e l tiled p w (ink a f) := by
  intro b wing neg
  rw [channel_ink]
  split
  · rename_i h
    rw [h.1, a.batchRate]
    apply hf
    exact congrArg Prod.fst h.1
  · exact .zero

end Item

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
