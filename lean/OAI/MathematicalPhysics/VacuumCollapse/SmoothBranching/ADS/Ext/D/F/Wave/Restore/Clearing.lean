module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore.Opening
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.RestoreLocator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Clearing the emission debt (ADS demit)

After attaining the starting price, we can use the silent rescue service
to absorb the seals in subsequent corrections. A demand is a
divergence-compatible packet in one colour. Compatibility is approximate
and doesn't need to be preserved in a long series of edits: we simply
update to the *actual* new surrogate after each clearance. This file
is that iteration, assuming the solver with controlled seals and the
divergence completion.

The invariant we carry isn't just that a test residual has a certain
price. It's a representation by a packet of this price modulo exact
annihilation by the tests. Consequently the price claim from one
update to the next needn't have spatial exceptions: we manufacture a packet of
good price **everywhere**, to feed the next solve on the correct domains.
See also `Wave.Recover`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc T.Glide Spool Pict
open scoped Matrix ComplexConjugate FastAdd

variable [Request] [Design] [Forecast] [Zoom]

section

open Studio.Rescue

section

/-! ## Economics -/

variable (b : House) (p : ℝ)

abbrev close : ℝ := 100 * b.z.year.P 31
abbrev jump : ℝ := b.z.x * ADS.c 166

/-- Price after an update. -/
def advance : ℝ := min (p + jump b) (close b)

abbrev ask : ℝ := p - b.z.x * ADS.c 120
abbrev keep : ℝ := ask b p - b.z.x * ADS.c 194

theorem solve_keep : keep b p ≤ soft b p := by eprice [b.z.pos]

variable {p}

theorem keep_high (hp : opening b ≤ p) : 41 * b.u ≤ keep b p := by
  unfold keep ask
  apply le_trans _ (sub_le_sub (sub_le_sub hp le_rfl) le_rfl)
  simp only [opening, House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay b.z.pos []

theorem opening_close : opening b ≤ close b := by
  simp only [opening, House.u, close, Year.P, Year.p, Fin.val_zero,
    show (31 : Year.Rank).val = 31 from rfl]
  xpay b.z.pos []

theorem opening_raise (hp : opening b ≤ p) : opening b ≤ advance b p :=
  le_min (by eprice [b.z.pos, hp]) (opening_close b)

theorem warm_ask (hp : opening b ≤ p) : 38 * b.u ≤ ask b p :=
  le_trans (by linarith only [show 0 < b.u from b.p_pos])
    ((keep_high b hp).trans (sub_le_self _ (by eprice [b.z.pos])))

theorem advance_minor (p : ℝ) :
    advance b p ≤ ask b p + b.z.year.x * ADS.c 176 :=
  le_trans (min_le_left _ _) (by eprice [b.z.pos])

theorem advance_cap (p : ℝ) : advance b p ≤ b.z.year.cap :=
  le_trans (min_le_right _ _) (by
    simp only [close, Year.P, Year.p, show (31 : Year.Rank).val = 31 from rfl]
    xpay b.z.pos [])

variable {b}

theorem advance_delta (w : b.Lawful) (p : ℝ) :
    advance b p ≤ min b.z.year.cap (soft b p + 100 * b.tax) := by
  rw [House.tax, ← w.fee]
  exact le_min (advance_cap ..) (le_trans (min_le_left _ _) (by eprice [b.z.pos]))

variable (b)
abbrev turns : ℕ := b.c.m.v 240.9
def tally (i : ℕ) : ℝ := min (opening b + i * jump b) (close b)

theorem tally_ge (i : ℕ) : opening b ≤ tally b i :=
  le_min (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by eprice [b.z.pos])))
    (opening_close b)

theorem tally_succ (i : ℕ) : tally b (i+1) = advance b (tally b i) := by
  rw [advance, tally, tally, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
    ← min_add_add_right, min_assoc, min_eq_right
      (show close b ≤ close b + jump b from le_add_of_nonneg_right (by eprice [b.z.pos]))]

theorem tally_zero : tally b 0 = opening b := by
  simp [tally, opening_close]

variable {b}

theorem tally_turns (w : b.Lawful) : tally b (turns b) = close b := by
  apply min_eq_right
  simp only [close, opening, House.u, Year.P, Year.p, Fin.val_zero,
    show (31 : Year.Rank).val = 31 from rfl]
  xpay b.z.pos [show b.c.m.Next b.z.year.menu from w.page]

/-! ## Booth synchronization -/

abbrev Duo := Fin 2
inductive Link (b : House) : Keys → Keys → Rotate.Iso → Prop where
  | turn (r a v) : Link b (key r (still a + v)) (key r v) a.turn
  | beat (r a v) : (b.frame .emit).beat a →
      Link b (key r (a+v)) (key r v) .ident

def order (b : House) (P : Pict.Cloth Unit Duo) : Order Unit (Lens Duo) where
  sky := lens
  tape := P
  pair i j := Link b i.2 j.2

structure Room (b : House) (U : Set K4) (t : Booth b.active) : Prop where
  hard : HardCard ∅ b.z.year 0 t
  sync {k l φ} : Link b k l φ → t.sync (Pict.sky k) (Pict.sky l) φ
  hard_here (a) {X} : X ∈ U → Hard (t.wing a) X
  tent (a slot) : slot ∈ t.slots → U ⊆ b.tent a slot

theorem links_iff (d : TLine) :
    (∀ ⦃k l φ⦄, Link b k l φ → ∀ X, d l (φ.pos X) = φ.mat (d k X)) ↔
      Sync (b.frame .emit) d := by
  constructor
  · intro h
    exact {
      turn := by
        intro r a v; funext X
        rw [Rotate.Iso.pull, h (.turn ..), Rotate.Iso.unmat_mat]
      beat := by
        intro a ha r v; funext X
        have e := h (.beat r a v ha) X
        rw [Rotate.Iso.mat_ident, Rotate.Iso.pos_ident] at e; exact e.symm
    }
  · intro h k l φ he X
    cases he with
    | turn => rw [h.turn, Rotate.Iso.pull, Rotate.Iso.mat_unmat]
    | beat _ _ _ ha => rw [h.beat ha, Rotate.Iso.mat_ident, Rotate.Iso.pos_ident]

/-! ## Editing and readiness -/

variable {g h : TLine} {v v' : Wire b.active Duo}

theorem voice_add [RawTheory] (a : b.Voice v) (a' : b.Voice v') :
    b.Voice (v+v') where
  pair k i X := by
    simp only [Pi.add_apply, map_add, a.pair k i X, a'.pair k i X]
  price k i := (a.price k i).add (a'.price k i)
  width i := (a.width i).add (a'.width i)
  tent k i X hn := by
    by_cases h : v k i X ≠ 0
    · exact a.tent k i X h
    apply a'.tent
    simpa only [Pi.add_apply, not_ne_iff.mp h, zero_add] using hn
  fresh k i X hn := by
    by_cases h : v k i X ≠ 0
    · exact a.fresh k i h
    apply a'.fresh k i
    simpa only [Function.mem_support, Pi.add_apply, not_ne_iff.mp h, zero_add] using hn
  turn r u s i X := by simp only [Pi.add_apply, a.turn, a'.turn]
  beat ha r u := by simp only [Pi.add_apply, a.beat ha, a'.beat ha]

variable [RawTheory]

theorem financed (w : b.Lawful) (hg : b.Bed .emit g) (hv : b.Voice v) (k : Keys) :
    (b.active.single (Pict.sky k) (g k) (v k)).Fine ∧
    (b.active.single (Pict.sky k) (g k) (v k)).Warm b.z.year := by
  have r := (hg.ready w hv (by simp) (pass k)).charged w.valid (Pict.sky k)
  change b.Charged _ (Pict.sky k) at r
  have h := And.intro r.fine r.warm
  simpa only [Wind.take, hg.metric, hv.program,
    show key (pass k) (Pict.sky k) = k from by funext i; cases i <;> rfl] using h

theorem edit [HullTheory] [Logic.Theory]
    {drive : Wire b.active Duo} {d : TLine}
    (w : b.Lawful)
    (cost : ∀ k, Cost ∅ b.z.year 0 (ask b p) (h k) (drive k))
    (fit : ∀ k, Price (ask b p + b.z.year.x * ADS.c 176)
      (b.active.response ∅ (Pict.sky k) (h k) (drive k) - d k))
    (hg : b.Bed .emit g) (hv : b.Voice v)
    (hg' : b.Bed .emit (g+h)) (hv' : b.Voice (v+drive)) :
    Price (advance b p) (b.sur (g+h) (v+drive) - b.sur g v - d) := by
  intro k
  have ⟨f1,w1⟩ := financed w hg hv k
  have ⟨f2,w2⟩ := financed w hg' hv' k
  have e := w.valid.active.edit f1 w1 f2 w2 (cost k)
    (by simp) (by simp)
  let a := b.active.response ∅ (Pict.sky k) (h k) (drive k)
  simp only [Pi.sub_apply]
  rw [← sub_add_sub_cancel _ a _]
  exact (e.mono (le_trans (advance_minor ..) (by eprice [b.z.pos]))).add
    ((fit k).mono (advance_minor ..))

/-! ## Exit: tests by the closing price suffice -/

variable {f : Gateway}

omit [RawTheory] in
theorem out (w : b.Lawful) (fc : f.c = b.c) (rc : Recovery f) {D s : TLine}
    (cash : b.Cash .emit 0.47 0.57 g v D)
    {n : ℕ} (hn : n ≤ f.c.wall) (pk : Packet f n D)
    {w' : ℝ} (wide : Width w' D) (bd : ∃ a, Price a D)
    (lift : Lifts (Function.uncurry s)) (hs : Price (close b) s) (eqn : Mute f (D - s)) :
    ∀ k X, X ∈ b.roi → Price (b.tier 0.47 X) (b.sur g v k X) := by
  intro k X hX
  have cheap := Cheap.of_sub eqn.cheap (rc.cheap lift hs)
  have ow : f.c.ω ≤ b.u := by
    rw [fc]
    simp only [House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
    xpay b.c.y.pos [show b.c.m.Next b.z.year.menu from w.page, show b.z.year.x = b.c.f from w.fee]
  have hp := b.p_le_P; have up := b.p_pos
  have price : Price (b.tier 0.47 X) (D k X) := by
    rw [Purse.tier]
    split
    · apply (rc.boost w fc (.inl rfl) hn pk wide bd cash.gain cheap k X hX).mono
      apply le_min le_rfl
      unfold close; linarith only [ow,hp,up]
    · apply (rc.boost w fc (.inr rfl) hn pk wide bd cash.gain_outside cheap k X
        ⟨hX, by assumption⟩).mono
      apply le_min le_rfl
      unfold close; linarith only [ow,hp,up]
  have g := (cash.gap k X hX).mono (b.tier_mono (l := 0.47) (by norm_num) X)
  simpa using price.sub g

theorem linear_cash (w : b.Lawful) (hp : opening b ≤ p)
    (wide : Width b.c.F75 h) (pw : Price (soft b p) h) :
    Price 0 (Pict.lin b.blank h) := by
  have m := w.valid.blank
  have nw : b.c.F75 ≤ b.blank.w := by
    rw [w.width, m.w]; eprice [b.z.pos]
  intro k X
  have v := m.venue_background (Pict.sky k)
  have patch : Raw.Patch b.blank.w (b.blank.venue (Pict.sky k)) X :=
    { nonneg := m.w_pos.le
      hol := (UniformZ.mono (m.venue_uniform _) m.room_le).hol X
      price := fun y _ => (v y).price
      symm := fun y _ => (v y).symmetric
      pos := by simpa using (v X).negative
      low := by simpa using (v X).lower.neg }
  refine (Raw.L_price patch m.price_Λ ((wide.mono nw).freeze k |>.hol X)
    (fun y _ => pw k y)).mono ?_
  apply sub_nonneg.mpr
  apply le_trans _ ((keep_high b hp).trans (solve_keep ..))
  rw [m.w]
  simp only [House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay b.z.pos []

/- Ticket payload bound through all updates. -/

omit [RawTheory] in
theorem room_sum (b : House) :
    b.c.m.v 241.37 * b.c.m.v 241.3 ^ turns b ≤ b.c.m.v 241.4 := by
  eprice []

end
/-! ## Colour clearance -/

variable {b : House} {u : Fan.Ash b.active} {f : Gateway} {n : ℕ} {p : ℝ}

abbrev total (b : House) (u : Fan.Ash b.active) :=
  b.debt (τ := Duo) (entry b u)

/-- An edit has been budgeted to realize this change `d` in the debt,
from any valid version at the current ticket payload. -/
def Edit (b : House) (u : Fan.Ash b.active) (f : Gateway) (n : ℕ) (p : ℝ)
    (d : TLine) : Prop :=
  ∀ ⦃g v⦄, Fund b u f n g v →
    ∃ g' v', Fund b u f n g' v' ∧
      Price (advance b p) (total b u g' v' - total b u g v - d)

theorem edit_of_sur {d : TLine}
    (h : ∀ g v, Fund b u f n g v →
      ∃ g' v', Fund b u f n g' v' ∧ Price (advance b p) (b.sur g' v' - b.sur g v - d)) :
    Edit b u f n p d := by
  intro g v k
  obtain ⟨g',v',k',pw⟩ := h g v k
  exact ⟨g',v',k',by simpa only [total, House.debt, sub_sub_sub_cancel_right] using pw⟩

/-- Edit accumulating in the current ticket and at the demand price. -/
structure Capsule (b : House) (u : Fan.Ash b.active) (f : Gateway)
    (n : ℕ) (p : ℝ) (d : TLine) : Prop where
  note : Note b f n d
  price : Price 0 d
  apply : Edit b u f n p d

namespace Capsule

theorem zero [RawTheory] : Capsule b u f n p 0 where
  note := ⟨.zero, .zero, .zero⟩
  price := .zero
  apply _ _ k := ⟨_,_,k,by rw [sub_self, sub_zero]; exact .zero⟩

theorem add [RawTheory] {d e : TLine}
    (h : Capsule b u f n p d) (h' : Capsule b u f n p e) :
    Capsule b u f n p (d+e) where
  note := h.note.add h'.note
  price := h.price.add h'.price
  apply g v s := by
    obtain ⟨g',v',t,pw⟩ := h.apply s
    obtain ⟨g'',v'',t'',pw'⟩ := h'.apply t
    refine ⟨_,_,t'',?_⟩
    rw [← sub_add_sub_cancel (total b u g'' v'') (total b u g' v'), add_comm d,
      add_sub_add_comm]
    exact pw'.add pw

theorem sum [RawTheory] {I : Type} {s : Finset I} {d : I → TLine}
    (h : ∀ i ∈ s, Capsule b u f n p (d i)) :
    Capsule b u f n p (∑ i ∈ s, d i) :=
  Finset.sum_induction d _ (fun _ _ => add) zero h
end Capsule

theorem pay_update [RawTheory] (w : b.Lawful) (e : Compatible b u f)
    (hp : opening b ≤ p)
    {g h : TLine} {v v' : Wire b.active Duo} (k : Fund b u f n g v)
    (cv : Chord b f n h) (pay : Price (keep b p) h)
    (voice : b.Voice v') (patch : ∀ i, Patch f n (receipt b v' i)) :
    Fund b u f n (g+h) (v+v') where
  bed := by
    refine {
      symm := k.bed.symm.add cv.packet.symm
      real := k.bed.real.add cv.real
      width := k.bed.width.add cv.width
      sync := k.bed.sync.add (e.emit ▸ cv.packet.sync)
      price := ?_
    }
    rw [add_sub_right_comm]
    refine k.bed.price.add (pay.mono (le_trans ?_ (keep_high b hp)))
    simp only [House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
    xpay b.z.pos []
  voice := voice_add k.voice voice
  wires i := (k.wires i).add (patch i)
  increment := by rw [add_sub_right_comm]; exact k.increment.add cv.packet
  price := by
    rw [add_sub_right_comm]
    refine k.price.add (pay.mono (le_trans ?_ (keep_high b hp)))
    simp only [House.u, Year.p, Fin.val_zero, pow_zero, mul_one]
    xpay b.c.y.pos [w.pages, show b.z.year.x = b.c.f from w.fee]

section
variable [RawTheory]

/-- A belt-supported edit can be bought: charge each studio ticket at
the *same* payload; the cap factor will come later (debt invoice).
The rescue service works at each key, with an armour request to
preserve the belt band and analytic/weather conditions. -/
theorem capsule_of_demand [HullTheory] [Logic.Theory]
    (w : b.Lawful) (comp : Compatible b u f) (hp : opening b ≤ p)
    (ward : Wardrobe b f)
    (hn : n ≤ f.c.wall)
    {U : Set K4} {t : Booth b.active} (r : Room b U t) (belt : Belt f U)
    (star : ∀ F, Actor f n U F → Actor f n U (fun z => conj (F z)))
    {d : TLine} (c : Chord b f n d) (pw : Price (ask b p) d)
    (actor : ∀ i j, Actor f n U (component d i j))
    (compat : ∀ k, Price (ask b p + b.z.x * ADS.c 190)
      (Raw.div (b.active.venue (Pict.sky k)) (d k))) :
    Capsule b u f n p d := by
  refine ⟨c.note w, pw.mono (le_trans ?_ (warm_ask b hp)), ?_⟩
  · exact mul_nonneg (by norm_num) b.p_pos.le
  obtain ⟨P,sound,owns⟩ := ward.own belt hn
  let D : Bench Duo → MF := fun k => d k.2
  have demand : HardDemand b.z.year t (order b P) (ask b p) D := by
    refine {
      armor := {
        mild := lens_mild
        sound := sound
        star := ?_
        wide := ?_
        sync := fun h => r.sync h
      }
      support := ?_
      tensor := {
        symm := fun _ => c.packet.symm _
        real := fun _ => c.real _
        rows := fun i j => (owns _).mpr (actor i j)
        rotate := fun h => (links_iff d).mpr (comp.emit ▸ c.packet.sync) h
      }
      price := fun _ => pw.apply _
      compatible := fun _ => compat _
    }
    · intro F a
      exact (owns _).mpr (star _ ((owns _).mp a))
    · intro F a l
      cases l
      have wide := ward.wide belt hn ((owns F).mp a)
      rw [w.width] at wide
      exact wide
    · intro F a l k X ne; cases l
      exact r.hard_here _ (((owns _).mp a).belt k ne)
  obtain ⟨h,v,res⟩ := r.hard.rescue (warm_ask b hp) demand
  let y : TLine := fun k => h ((),k)
  let v' : Wire b.active Duo := fun k => v ((),k)
  have va i : Actor f n U (receipt b v' i) :=
    (owns _).mp (res.signal.fields i)
  have ya i j : Actor f n U (component y i j) :=
    (owns _).mp (res.space.rows i j)
  have cv : Chord b f n y := by
    have sym : Symm y := fun k => res.space.symm ((),k)
    have sync : Sync (b.frame .emit) y := (links_iff y).mp fun k l φ h =>
      res.space.rotate (i := ((),k)) (j := ((),l)) h
    refine ⟨⟨sym, comp.emit.symm ▸ sync, fun i j => (ya i j).toPatch⟩,
      (fun k => res.space.real ((),k)), ?_⟩
    exact uniform_matrix.mpr fun i j => ward.wide belt hn (ya i j)
  have cost : Price (keep b p) y := fun k => (res.cost ((),k)).metric
  have vc : b.Voice v' := by
    refine {
      pair := fun k => res.signal.real ((),k)
      price := ?_
      width := fun i => ward.wide belt hn (va i)
      tent := ?_
      fresh := fun k i => comp.emit ▸ (va i).fresh k
      turn := ?_
      beat := ?_
    }
    · intro k i
      have p' := (res.cost ((),k)).program i
      rw [charge, ite_eq_right (Set.notMem_empty _)] at p'
      exact p'.mono (by change 17 * b.u ≤ keep b p - 24 * b.u; linarith only [keep_high b hp])
    · intro k i X hne
      refine r.tent _ i ?_ ((va i).belt k hne)
      by_contra hi
      exact hne (congrFun (res.signal.outside ((),k) hi) X)
    · intro p a v i X
      exact (res.signal.rotate (i := ((),_)) (j := ((),_)) (.turn p a v) i X).symm
    · intro a ha p v
      funext i X
      have e := res.signal.rotate (i := ((),_)) (j := ((),_)) (.beat p a v ha) i X
      rw [Rotate.Iso.pos_ident] at e
      exact e.symm
  apply edit_of_sur
  intro g v k
  have k' := pay_update w comp hp k cv cost vc (fun i => (va i).toPatch)
  exact ⟨g+y,v+v',k', edit w (fun j => res.cost ((),j)) (fun j => res.fit ((),j))
    k.bed k.voice k'.bed k'.voice⟩

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x

theorem capsule_linear (hp : opening b ≤ p)
    (lo : houseSize b ≤ n) (hi : n ≤ ceiling b)
    {y : TLine} (cv : Chord b f n y) (pay : Price (soft b p) y) :
    Capsule b u f n p (Pict.lin b.blank y) := by
  refine ⟨x.linear lo hi cv ⟨_,pay⟩, linear_cash x.lawful hp cv.width pay,
    edit_of_sur ?_⟩
  intro g v k
  have k' : Fund b u f n (g+y) v := by
    simpa using pay_update x.lawful x.toCompatible hp k cv
      (pay.mono (solve_keep ..)) (v' := 0) House.Voice.zero (fun _ => Patch.zero)
  have pv : Price (soft b p) (g+y-g) := by simpa using pay
  have e := x.ledger.rescue.delta k.bed k'.bed k.voice pv
  rw [add_sub_cancel_left] at e
  exact ⟨_,_,k',e.mono (advance_delta x.lawful p)⟩

end

/-! ## Clearance loop -/

section
variable (b u f)

/-- Representation at the current price (test-modulo clearance).
That is, the test error is represented by a globally cheap note with
the full continuation demanded by the solver. -/
def Live (n : ℕ) (p : ℝ) : Prop :=
  ∃ g v S, Fund b u f n g v ∧ Price 0 (total b u g v) ∧
    Note b f n S ∧ Price p S ∧ Mute f (total b u g v - S)

/-- Seal handling: split by colour, divergence-complete, accumulate.
Witnesses obtained using `capsule_of_demand` per colour.
The only needed agreement of the completed packet with the seals
is in test. -/
def Rescue : Prop :=
  ∀ ⦃p n s⦄, opening b ≤ p → houseSize b ≤ n → n ≤ ceiling b →
    Chord b f n s → Price (soft b p) s → Locked f s →
    ∃ d, Capsule b u f n p d ∧ Mute f (d + s)

/-- Successful exit (the station price). -/
def Cleared : Prop :=
  ∃ g v, Fund b u f (ceiling b) g v ∧
    ∀ k X, X ∈ b.roi → Price (b.tier 0.47 X) (b.sur g v k X)

end

variable {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
include x

theorem start (a : Start b u f) : Live b u f (pen b) (opening b) := by
  obtain ⟨g,d,k,N,hp,h,q⟩ := a.run
  exact ⟨_,_,_,k.mono x.won x.pen_wall (rise_pen b),h,N,hp,q⟩

theorem finish (rc : Recovery f) (lo : houseSize b ≤ n) (hi : n ≤ ceiling b)
    (z : Live b u f n (close b)) : Cleared b u f := by
  obtain ⟨g,v,S,k,pd,N,hp,h⟩ := z
  have total := x.debt lo hi k
  have cash := x.ledger.rescue.cash x.entry_ok k.bed k.voice
  have wall := ((Nat.mul_le_mul_right (factor b) hi).trans (factor_le b)).trans x.high_wall
  exact ⟨_,_,k.mono x.won x.ceiling_wall hi,
    out x.lawful x.chance rc cash wall total.packet total.width ⟨_,pd⟩
      (UniformZ.lifts N.width) hp h⟩

variable [RawTheory]

/-- The solve and the seal absorption together constitute an edit
matching minus the note in test. -/
theorem response (w : Workshop b f) (r : Rescue b u f)
    (lo : houseSize b ≤ n) (hi : n ≤ ceiling b) (hp : opening b ≤ p)
    {S} (N : Note b f n S) (pw : Price p S) :
    ∃ d, Capsule b u f n p d ∧ Mute f (d + S) := by
  obtain ⟨y,sealOut,cy,csealOut,py,psealOut,lock,m⟩ := w.solve lo hi N pw
  obtain ⟨d,e,t⟩ := r hp lo hi csealOut psealOut lock
  refine ⟨_, (capsule_linear x hp lo hi cy py).add e, ?_⟩
  rw [show Pict.lin b.blank y + d + S =
    (Pict.lin b.blank y + S - sealOut) + (d + sealOut) from by abel]
  exact m.add t

theorem step (w : Workshop b f) (r : Rescue b u f)
    (lo : houseSize b ≤ n) (hi : n ≤ ceiling b) (hp : opening b ≤ p)
    (z : Live b u f n p) : Live b u f (n * factor b) (advance b p) := by
  obtain ⟨g,v,S,k,pd,N,hq,m⟩ := z
  obtain ⟨d,e,t⟩ := response x w r lo hi hp N hq
  obtain ⟨g',v',k',h⟩ := e.apply k
  have wall := ((Nat.mul_le_mul_right (factor b) hi).trans (factor_le b)).trans x.high_wall
  have le := Nat.le_mul_of_pos_right n (factor_pos b)
  have N' := ((x.debt lo hi k').sub (x.debt lo hi k)).sub (e.note.mono x.won wall le)
  refine ⟨_,_,_,k'.mono x.won wall le,?_,N',h,?_⟩
  · have low : 0 ≤ advance b p :=
      le_trans (mul_nonneg (by norm_num) b.p_pos.le) (opening_raise b hp)
    simpa using ((h.mono low).add e.price).add pd
  · change Mute f (total b u g' v' - (total b u g' v' - total b u g v - d))
    rw [show total b u g' v' - (total b u g' v' - total b u g v - d) =
      total b u g v - S + (d + S) from by abel]
    exact m.add t

theorem clear (w : Workshop b f) (r : Rescue b u f)
    (a : Start b u f) (rc : Recovery f) : Cleared b u f := by
  let n i := pen b * factor b ^ i
  have lo i : houseSize b ≤ n i :=
    (houseSize_rise b).trans ((rise_pen b).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (factor_pos b) i)))
  have hi i (hi : i ≤ turns b) : n i ≤ ceiling b :=
    le_trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (factor_pos b) hi)) (room_sum b)
  have go i (h : i ≤ turns b) : Live b u f (n i) (tally b i) := by
    induction i with
    | zero => simpa [n,tally_zero] using start x a
    | succ i ih =>
      rw [show n (i+1) = n i * factor b by simp [n,pow_succ,mul_assoc], tally_succ]
      exact step x w r (lo _) (hi _ (Nat.le_of_succ_le h)) (tally_ge ..)
        (ih (Nat.le_of_succ_le h))
  exact finish x rc (lo _) (hi _ le_rfl) ((tally_turns x.lawful) ▸ go _ le_rfl)

end

/-!
## Colours for the divergence completion

Seals are concentrated near one switching depth and well inside the
pen apertures. Partition by pen colour there. We keep supports in
slightly enlarged colour bands (belts), chosen stable through the slow
hoods. These can use clopen sets, with actual liftable partition
multipliers. This is so the hard booth clearance edits each colour
demand together with any of its pen envelopes, throughout its
analytic widths, staying on that pen.
-/

open Filter

def Radial (f : Gateway) (x : K) : Prop :=
  Price (0.28 * f.c.ω) (x - f.center)

/-- Larger zone of aperture seals. -/
def strap (f : Gateway) : Set (K × K) :=
  {p | Radial f p.1 ∧ f.c.d.Ap f.c.b 510 p.2}

/-- Y price for colour broadening. -/
abbrev blur (f : Gateway) := 0.10 * f.c.ω

/-- Hood upper bounds needed here. -/
def Trim (f : Gateway) : Prop :=
  ∀ z v : Place, v ∈ Hem.hood f z →
    Price (0.28 * f.c.ω) (v.2.1 - z.2.1) ∧ Price (blur f) (v.2.2 - z.2.2)

variable {f : Gateway}

namespace Radial

variable {x : K} (hx : Radial f x)
include hx

theorem pos : 0 < x := by
  have e : ExactPrice (f.c.ω * 0.275) f.center := ExactPrice.mon _
  have lt := ((show Price _ _ from hx).high
    (show f.c.ω * 0.275 < _ from by xpay f.c.y.pos [])).abs_lt e.low
  rw [abs_of_pos (show 0 < f.center from mon_pos _)] at lt
  linarith only [(abs_lt.mp lt).1]

theorem cap : x ≤ f.c.emit.width := by
  have e : Price (f.c.ω * 0.275) x := by
    rw [← sub_add_cancel x f.center]
    exact ((show Price _ _ from hx).mono (by xpay f.c.y.pos [])).add
      (ExactPrice.mon _).price
  have y : ExactPrice (f.c.ω * 0.272) f.c.emit.width := ExactPrice.mon _
  have l := (e.high (by xpay f.c.y.pos [])).abs_lt y.low
  rw [abs_of_pos hx.pos, abs_of_pos f.c.emit.width_pos] at l
  exact l.le

theorem work : f.c.emit.workX x := by
  rw [Frame.workX_iff]
  exact ⟨.of_le ((neg_nonpos.mpr hx.pos.le).trans
    (mul_nonneg (by norm_num) f.c.emit.L_pos.le)), .of_le hx.cap⟩

theorem tiny : |x| ≤ 2e-7 * f.c.d.Ldiam :=
  (abs_of_pos hx.pos).le.trans (hx.cap.trans (f.c.emit.width_le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) f.c.emit.L_pos.le)))

theorem bed : f.c.Bed x := by
  have t {a b : K} (h : a ≤ b) : Chance.fog a b :=
    fun _ he => h.trans (le_add_of_nonneg_right
      (mul_nonneg (by simpa using K.real_strictMono.monotone he.le) (abs_nonneg _)))
  exact ⟨t ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mon_pos _).le).trans hx.pos.le),
    t hx.cap⟩

theorem moves {x'} (g : Price (0.28 * f.c.ω) (x'-x)) : Radial f x' := by
  rw [Radial, ← sub_add_sub_cancel _ x]
  exact g.add hx

end Radial

def tint (f : Gateway) (m : K → K) : Set (K × K) :=
  {p | p ∈ strap f ∧ ∃ y, m y ≠ 0 ∧ Price (blur f) (p.2 - y)}

/-- Colour on the chart. -/
def shade (f : Gateway) (m : K → K) : Set K4 :=
  f.c.b.pocketChart '' {u | u ∈ f.c.b.pocketBand ∧ (u 2,u 3) ∈ tint f m}

variable {m : K → K}

theorem tint_step {x y x' y'} (hx : Price (0.28 * f.c.ω) (x'-x))
    (hy : Price (blur f) (y'-y)) (h : (x,y) ∈ tint f m) : (x',y') ∈ tint f m := by
  obtain ⟨⟨rad,ap⟩, v,n,q⟩ := h
  refine ⟨⟨rad.moves hx, ap.perturb f.c.Δ_pos.le f.c.Δ_exact.low
      (hy.high (by xpay f.c.y.pos []))⟩, v,n, ?_⟩
  simpa using hy.add q

theorem trim_tint (trim : Trim f) {z v} (hv : v ∈ Hem.hood f z) :
    v.2 ∈ tint f m ↔ z.2 ∈ tint f m := by
  have ⟨x,y⟩ := trim _ _ hv
  exact ⟨tint_step (by simpa using x.neg) (by simpa using y.neg), tint_step x y⟩

structure Dye (f : Gateway) (m : K → K) : Prop where
  range (y) : m y ∈ Set.Icc 0 1
  deck (y) {t} : Turn t → m (y + f.c.b.a * t) = m y
  wide : UniformZ (blur f / 2) m

namespace Dye
variable (dy : Dye f m)

include dy

theorem turn {x y t} (ht : Turn t) (h : (x,y) ∈ tint f m) :
    (x, y + f.c.b.a * t) ∈ tint f m := by
  obtain ⟨⟨rad,ap⟩,v,n,q⟩ := h
  refine ⟨⟨rad, ap.turn ht⟩, v + _, by rwa [dy.deck _ ht], ?_⟩
  simpa using q

variable (hf : f.c.Valid)
include hf

theorem shade_iff {u} (hu : u ∈ f.c.b.pocketBand) :
    f.c.b.pocketChart u ∈ shade f m ↔ (u 2,u 3) ∈ tint f m := by
  refine ⟨?_,fun h => ⟨u,⟨hu,h⟩,rfl⟩⟩
  rintro ⟨v,⟨hv,h⟩,e⟩
  have r := hf.regular
  have ht := ((r.chart_eq hu hv).mp e.symm).2.2.2
  have t := dy.turn ht h
  rw [← Door.level_chart r hu, ← e, Door.level_chart r hv]
  change (v 2, v 3 + f.c.b.a * (u 3 / f.c.b.a - v 3 / f.c.b.a)) ∈ tint f m at t
  rwa [← sub_div, mul_div_cancel₀ _ r.a.pos.ne', add_sub_cancel] at t

end Dye

variable (r : Floor f)
include r

theorem shade_work {m} : shade f m ⊆ f.c.emit.work := by
  rintro X ⟨u,⟨hu,h⟩,rfl⟩
  have R := r.cabin.sea.good.valid.regular
  change f.c.emit.workX (f.c.b.level _)
  rw [Door.level_chart R hu]
  exact h.1.1.work

theorem shade_near {X Y : K4}
    (d : High (0.28 * f.c.ω + geo f.c.y) (Y-X)) (h : X ∈ shade f m) :
    Y ∈ shade f m := by
  have R := r.cabin.sea.good.valid.regular
  obtain ⟨u,⟨hu,h⟩,rfl⟩ := h
  have d2 := Door.high_level R d
  rw [Door.level_chart R hu] at d2
  have rad := h.1.1.moves d2.price
  have tube : Y ∈ f.c.b.tube := by
    obtain ⟨v,hv,e⟩ := r.cover rad.work
    rw [← e]
    exact R.toCharted.into hv
  obtain ⟨v,hv,e,dv⟩ := Door.chart_near R (by xpay f.c.y.pos []) hu tube d
  let w := f.c.b.unpocket v
  have eq : f.c.b.pocket w = v := R.pocket_unpocket _
  have hw : w ∈ f.c.b.pocketBand := by
    change f.c.b.pocket w ∈ f.c.b.band
    rwa [eq]
  have eqY : f.c.b.pocketChart w = Y := by
    change f.c.b.chart (f.c.b.pocket w) = Y
    rwa [eq]
  rw [← eqY, Door.level_chart R hw] at d2
  refine ⟨w,⟨hw,tint_step d2.price ?_ h⟩,eqY⟩
  rw [← eq] at dv
  have z := high_pi_iff.mp dv 3
  change High _ (w 3 / _ - u 3 / _) at z
  rw [← sub_div] at z
  have l : |w 3 - u 3| ≤ |(w 3 - u 3) / f.c.b.a| := by
    rw [abs_div, abs_of_pos R.a.pos]
    exact le_div_self (abs_nonneg _) R.a.pos R.a_le
  exact (z.of_abs_le l).price.mono (by xpay f.c.y.pos [])

theorem color (trim : Trim f) (dy : Dye f m) :
    Color f (strap f) (tint f m) m (shade f m) where
  select h hm := ⟨h,_,hm,by rw [sub_self]; exact .zero⟩
  lifts := dy.wide.lifts
  deck := by rintro _ _ ⟨_,ht,rfl⟩; exact dy.deck _ ht
  price y := Price.one.of_abs_le (by
    simpa only [abs_one, abs_of_nonneg (dy.range y).1] using (dy.range y).2)
  hol {z} _ := (dy.wide.hol z.2.2).comp Hol.id.snd.snd fun v hv =>
    (trim _ _ hv).2.high (by xpay f.c.y.pos [])
  bed h := h.1.1.bed
  stable h := trim_tint trim h
  send hu h := ⟨_,⟨hu,h⟩,rfl⟩
  cover := by rintro _ ⟨u,⟨-,h⟩,rfl⟩; exact ⟨u,h.1.1.bed,rfl⟩
  closed {X} h := mem_of_superset (disc_mem_nhdsZ (0.28 * f.c.ω + geo f.c.y))
    (fun Y d g => h (shade_near r (by simpa using (show High _ (Y-X) from d).neg) g))

omit r

open Studio.Rescue

/-! ## Pencil box in actual purse data -/

abbrev tip (p : Purse) : ℝ := p.z.x * db p.y.page

structure Pigments (p : Purse) {I : Type} (S : Finset I) (m : I → K → K)
    (t : I → Booth p.active) : Prop where
  range (i) : ∀ y, m i y ∈ Set.Icc 0 1
  deck (i) : ∀ y {d}, Turn d → m i (y + p.h.ann.a * d) = m i y
  wide (i) : UniformZ (tip p) (m i)
  partition {y} : p.z.dial.Ap p.h.ann 250 y → ∑ i ∈ S, m i y = 1
  hard (i) : i ∈ S → HardCard ∅ p.z.year 0 (t i)
  spin (i) (a v) : (t i).sync (still a + v) v a.turn
  beat (i) {a} : Beat .entered p.y.time p.h.mz a → ∀ v, (t i).sync (a+v) v .ident
  cover (i) {y u} : m i y ≠ 0 → High (tip p) (u 3 - y) → u ∈ p.h.ann.pocketBand →
    p.z.dial.Admit p.h.ann 500 (p.h.ann.pocketChart u) →
    |p.h.level (p.h.ann.pocketChart u)| ≤ 2e-7 * p.z.dial.Ldiam →
    ∀ a, Hard ((t i).wing a) (p.h.ann.pocketChart u) ∧
      ∀ j ∈ (t i).slots, p.h.ann.pocketChart u ∈ p.tent a j

def Pencils (p : Purse) : Prop :=
  ∃ (I : Type) (S : Finset I), ∃ m t, Pigments p S m t

private theorem length {s : Slip} {z : K} (hz : High s.dialPrices.δ z) :
    |z| ≤ 0.0011 * Geo.Row.low.ℓ s.dial := by
  have e : ExactPrice s.dialPrices.δ (0.0011 * Geo.Row.low.ℓ s.dial) := by
    have k : ExactPrice 0 (0.0011 : K) := by
      rw [← show K.real 0.0011 = 0.0011 from by
        rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]]
      exact ExactPrice.real (by norm_num)
    simpa only [Geo.Row.fee, zero_add] using k.mul (s.ℓ_price .low)
  simpa [abs_of_pos (mul_pos (by norm_num : (0:K) < 0.0011) (s.ℓ_pos .low))]
    using (hz.abs_lt e.low).le

section
open Clip Silo Stage
attribute [local instance] Scenario.calendar

variable [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem pencils [WalletTheory] [Clip.Valid] : Pencils purse := by
  obtain ⟨m,w⟩ := WalletTheory.shelter
  have d : purse.z.dialPrices.δ = tip purse := WalletTheory.delta
  refine ⟨Year.Cell × Bool, (cabinet false).cells ×ˢ Finset.univ,
    fun i => m i.1 i.2, fun i => booth i.1 i.2, ?_⟩
  refine {
    range := fun _ => w.range _ _
    deck := fun _ => w.turn _ _
    wide := fun i => d ▸ w.uniform i.1 i.2
    partition := fun h => by rw [Finset.sum_product]; exact w.sum h
    hard := fun i h => Clip.Valid.hard (Finset.mem_product.mp h).1 i.2
    spin := fun _ _ _ => Clip.Sync.rotates ..
    beat := fun _ {_} h => Clip.Sync.period h.round h.spin
    cover := ?_
  }
  intro i y u hy du hu ap le a
  rw [← d] at du
  have g := w.highlight hy u hu (length du) ap le
  refine ⟨g.self.hard a, ?_⟩
  intro (j : (cabinet true).Slot) hj
  apply mem_tent.mpr
  rw [hj.1,hj.2]
  exact g
end

variable {b : House} (w : b.Lawful) (fc : f.c = b.c)
variable {I : Type} {S : Finset I} {m' : I → K → K} {t : I → Booth b.active}

namespace Pigments

include fc w

omit w in theorem ann : f.c.b = b.h.ann := fc ▸ rfl
theorem dial : f.c.d = b.z.dial := by rw [fc,w.dial]
theorem tiny : 2 * tip b.toPurse < blur f := by
  unfold blur tip
  rw [fc,w.fee]
  change 2 * (b.c.f * db b.c.m) < _
  xpay b.c.y.pos []

variable (P : Pigments b.toPurse S m' t)
include P

theorem dye [RawTheory] (i) : Dye f (m' i) where
  range := P.range i
  deck := by rw [ann fc]; exact P.deck i
  wide := UniformZ.mono (P.wide i) (by linarith only [tiny w fc])

theorem partitioned {z} (hz : z ∈ strap f) : ∑ i ∈ S, m' i z.2 = 1 := by
  apply P.partition
  rw [← ann fc, ← dial w fc]
  exact hz.2.mono f.c.Δ_pos.le (by norm_num)

include r

theorem lit (i) {X} (h : X ∈ shade f (m' i)) (a) :
    Hard ((t i).wing a) X ∧ ∀ j ∈ (t i).slots, X ∈ b.tent a j := by
  obtain ⟨u,⟨hu,⟨rad,ap⟩,y,my,py⟩,rfl⟩ := h
  have R := r.cabin.sea.good.valid.regular
  have tx : 0 ≤ blur f := by xpay f.c.y.pos []
  have depth : |f.c.b.level (f.c.b.pocketChart u)| ≤ 2e-7 * f.c.d.Ldiam := by
    rw [Door.level_chart R hu]; exact rad.tiny
  have h : f.c.d.Admit f.c.b 500 (f.c.b.pocketChart u) :=
    (Dial.admit_pocket R hu).mpr (ap.mono f.c.Δ_pos.le (by norm_num))
  rw [dial w fc] at depth h
  rw [ann fc] at depth h hu ⊢
  exact P.cover i my (py.high (by linarith only [tx,tiny w fc])) hu h depth a
end Pigments

/-! ## Belt edit -/

include r in
theorem Dye.belt (dy : Dye f m) : Belt f (shade f m) where
  work := shade_work r
  box hu h := by
    obtain ⟨⟨rad,ap⟩,_⟩ := (dy.shade_iff r.cabin.sea.good.valid hu).mp h
    exact ⟨r.sun rad.bed rad.pos.le, ap.mono f.c.Δ_pos.le (by norm_num)⟩
  stable hu hv d h := by
    rw [dy.shade_iff r.cabin.sea.good.valid (r.box hu)] at h
    rw [dy.shade_iff r.cabin.sea.good.valid (r.box hv)]
    exact tint_step ((d.apply 2).mono (by xpay f.c.y.pos []))
      ((d.apply 3).mono (by xpay f.c.y.pos [])) h

include w fc r in
theorem Pigments.room (P : Pigments b.toPurse S m' t) {i} (hi : i ∈ S) :
    Room b (shade f (m' i)) (t i) where
  hard := P.hard i hi
  sync link := by
    cases link with
    | turn => exact P.spin ..
    | beat _ _ _ ha => exact P.beat i (w.valid.refine.back ha) _
  hard_here a {_} h := (P.lit r w fc i h a).1
  tent a j hj _ h := (P.lit r w fc i h a).2 j hj

variable {n : ℕ} {U : Set K4}

theorem costume (won : f.Won) (G : Sweep.Score) (a : Actor f n U G) :
    Actor f n U (fun z => conj (G z)) where
  toPatch := a.toPatch.star won.keyed
  belt k := fun X h => a.belt k (fun e => h (by simp [e]))
  tight hu τ θ α := by
    change f.road.proj (star (Sweep.slice G τ)) 0 _ = 0
    rw [won.keyed.proj_star, neg_zero, a.tight hu, map_zero]

include w fc in
theorem venue (bu : Belt f U) (α : Sky) (X) (h : X ∈ U) :
    b.active.venue α =ᶠ[nhdsZ X] Soft.venue f.c.emit := by
  have h0 := bu.work h
  rw [fc] at h0 ⊢
  have y := b.work_carriage .emit h0
  exact (disc_mem_nhdsZ _).mono (fun _ h => w.venue_carriage (w.carriage_width y h) α)

theorem Ask.actor {p q d} (a : Ask f n U p q d) (i j) :
    Actor f n U (component d i j) where
  toPatch := a.packet.patch i j
  belt k := fun _ h => a.support k (fun e => h (congrArg (fun v : KM => v i j) e))
  tight hu τ θ α := congrArg (fun v : KM => v i j) (a.tight τ θ α _ hu)

include w fc in
theorem fee_ask (p) : ask b p ≤ earned f (soft b p) := by
  rw [ask, earned, soft, fc, w.fee]
  have y : b.c.f * ADS.c 80 + b.c.ω + b.c.Hfreq + b.c.ω ≤ b.c.f * ADS.c 120 := by
    xpay b.c.y.pos []
  simpa only [sub_add_eq_sub_sub] using (sub_le_sub le_rfl y : p - _ ≤ p - _)

variable {u : Fan.Ash b.active}

include w in
theorem Ask.capsule [RawTheory] [HullTheory] [Logic.Theory]
    (comp : Compatible b u f) (won : f.Won)
    (ward : Wardrobe b f) (hn : n ≤ f.c.wall)
    {tp} (rt : Room b U tp) (bu : Belt f U)
    {p d} (hp : opening b ≤ p)
    (a : Ask f n U (earned f (soft b p)) (ask b p + b.z.x * ADS.c 190) d) :
    Capsule b u f n p d :=
  capsule_of_demand w comp hp ward hn rt bu (costume won)
    ⟨a.packet,a.real,comp.chance ▸ a.width⟩
    (a.price.mono (fee_ask w comp.chance p)) a.actor
    (fun _ => a.compatible _ _ (venue w comp.chance bu _))

theorem negative {s} (c : Chord b f n s) (lock : Locked f s) :
    Print f n (strap f) (-s) where
  packet := by simpa using Packet.zero.sub c.packet
  real := by simpa using Pair.zero.sub c.real
  support k v hv h := lock.support k v hv (by simpa using h)
  tight τ θ α v hv := by
    apply Matrix.ext
    intro i j
    change f.road.proj (- Sweep.slice (component s i j) τ) 0 (f.road.point θ α v) = 0
    rw [← neg_one_smul KC, Road.proj, Road.mode_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ (lock.tight i j hv τ θ α)

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Geo.MeridianTheory] [RawTheory] [HullTheory] [Logic.Theory]

include r

/-- Seal clearance from the booth partition, completing
divergence before editing. -/
theorem colored (trim : Trim f)
    {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
    (ward : Wardrobe b f) (k : Pencils b.toPurse) :
    Rescue b u f := by
  obtain ⟨I,S,m,t,Y⟩ := k
  have dye := Y.dye x.lawful x.chance
  intro p n s hp _ hi c pw lock
  have hn := hi.trans x.ceiling_wall
  obtain ⟨D,a,g⟩ := ready
    (fun i _ => color r trim (dye i))
    (fun _ => Y.partitioned x.lawful x.chance) r hn
    (negative c lock) pw.neg (ask b p + b.z.x * ADS.c 190)
  refine ⟨∑ i ∈ S, D i, Capsule.sum ?_, ?_⟩
  · intro i hi
    exact (a i hi).capsule x.lawful x.toCompatible x.won ward hn
      (Y.room r x.lawful x.chance hi) ((dye i).belt r) hp
  · simpa using g.neg

/-- The era clearance criterion. -/
theorem cleared (trim : Trim f)
    {s : Slipway b f} {P : Shelf} (x : Account b u f s P)
    (k : Pencils b.toPurse) (rc : Recovery f)
    (shop : Workshop b f) (a : Start b u f) :
    Cleared b u f :=
  clear x shop (colored r trim x shop.wardrobe k) a rc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Restore
