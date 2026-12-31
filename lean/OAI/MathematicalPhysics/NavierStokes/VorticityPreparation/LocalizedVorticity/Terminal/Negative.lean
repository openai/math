module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Calibration
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.TileShiftProof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic


open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Terminal

open Set
open scoped FastVector Finance Book.Fees Earnings

/-!
## Local photography studio

Prepare for constructing our lamps from cables.
The machinery is local (at the origin; with badge B available
to help pay for perturbations outside the work ball).
We shift lamps to the actual working location — score, validity
and output properties all transport.
-/

section

variable {ι : Type}

structure Depot (c : Caps) (l : Reel) : Prop extends Book.Winches c l where
  room : 2 ≤ l.m
  reel : l.Good c
  smelt : c.Smelter

open ForReels in
theorem depots [BackendTheory] [Wash.API] [SlotMove.API] [Quad.API] :
    ForReels Depot :=
  (((Book.winches.and (margin 2)).and good).and (of_caps (@BackendTheory.library _))).mono
    fun _ _ ⟨⟨⟨parts, room⟩, hl⟩, lib⟩ => ⟨parts, room, hl, lib.toSmelter⟩

/-- Local producing conditions. Sufficient margin, geometry, services available. -/
structure Studio (c : Caps) (l : Reel) (z : R3) (R E : ℝ) (B : Set R3)
    [Fintype ι] (x : ι → R3) : Prop extends Depot c l, l.Clears c z R E B where
  bank : Bank (c.cell E B) R x

abbrev here (z : R3) (x : ι → R3) (i) := z + x i
def there (z : R3) (B : Set R3) := {x | -z + x ∈ B}

variable {c : Caps} {l : Reel} {R E f : ℝ} {z : R3} {B : Set R3}
  {x : ι → R3}

theorem Depot.studio [Fintype ι] (d : Depot c l) (hc : l.Clears c z R E B)
    (hx : Bank (c.cell E) R x) : Studio c l z R E B x :=
  ⟨d, hc, ⟨hx.inside, hx.snapped, ⟨hx.seated.inside, hx.seated.sep, hx.seated.sparse,
    hx.seated.card, hx.seated.mass⟩⟩⟩

theorem Dear.shifted {e : Env} {k I} (h : Dear c E k I e) (z : R3) :
    Dear c E k I (e.shifted z) :=
  ⟨h.1, h.2.1, fun t ht => by
    have eq : (e.shifted z).w t = fun y => e.w t (-z + y) :=
      funext fun y => congrArg (e.w t) (by rw [sub_eq_add_neg, add_comm])
    rw [eq]
    exact (h.2.2 t ht).shift _⟩

section
variable {κ σ : Type} {T : Tile ι κ σ}

theorem Trial.shift {e g α}
    (a : Trial c E (there z B) f (T.shifted z) e g α) :
    Trial c E B f T (e.shifted (-z)) g α :=
  ⟨⟨a.has, a.sup⟩, a.spring.shifted (fun _ h => h), a.marks⟩

variable [Finite ι] [Finite κ] [c.Funds] [KernelTheory] [Chamber.ExistCore]

theorem Lamp.move {e g α} (h : Lamp c E B f T)
    (a : Trial c E (there z B) f (T.shifted z) e g α) :
    T.Moved c e z g α E :=
  (h.fires a.shift).move h.ready.grade (a.spring.calm h.allows)

theorem Lamp.shift (h : Lamp c E B f T)
    (ha : ∀ i, ‖z + (T.A.port i).center‖ ≤ c.L / 8)
    (hb : ∀ i, ‖z + (T.B.port i).center‖ ≤ c.L / 8) :
    Lamp c E (there z B) f (T.shifted z) where
  allows := h.allows
  fee := h.fee
  ready := h.ready.shifted ha hb
  inlet := h.inlet
  outlet := h.outlet
  fires a := (h.move a).fires
  bound a := (h.move a).out_eq.symm ▸ h.bound a.shift

theorem Focus.shift {T : Tile ι ι ι} {H} (h : Focus c E B f H T)
    (ha : ∀ i, ‖z + (T.A.port i).center‖ ≤ c.L / 8)
    (hb : ∀ i, ‖z + (T.B.port i).center‖ ≤ c.L / 8) :
    Focus c E (there z B) f H (T.shifted z) where
  toLamp := h.toLamp.shift ha hb
  offset a := (h.move a).out_eq.symm ▸ h.offset a.shift
  leap a h₁ hd := (h.move a).out_eq.symm ▸ h.leap a.shift h₁ (hd.shifted _)

end

namespace Studio
open Metric

variable [Fintype ι] (s : Studio c l z R E B x)
include s

theorem margin : R + 1 ≤ l.seat R := by
  have hm : 2 ≤ l.m ^ 10 := (by norm_num : (2 : ℝ) ≤ 2 ^ 10).trans
    (pow_le_pow_left₀ (by norm_num) s.room _)
  have := mul_le_mul_of_nonneg_left hm (by linarith only [s.fits.1] : 0 ≤ R)
  unfold Reel.seat
  linarith only [s.fits.1, this]

theorem buffer (i) : ‖here z x i‖ + 1 ≤ c.outer :=
  by linarith only [s.margin, s.fits.2, s.bank.inside i, norm_add_le z (x i)]

variable [rsv : c.Funds]

theorem edge (i) : ‖z + x i‖ ≤ c.L / 8 :=
  by linarith only [s.buffer i, rsv.outer.2]

theorem rim {r} (hf : f ∈ tariff c E) (hr : r ∈ input c) :
    (board c E x f r).OK c ∧ (board c E x f r).Apart := by
  have hx i : ‖0 + x i‖ ≤ c.L / 8 := by
    rw [zero_add]
    linarith only [s.margin, s.fits.2, s.bank.inside i, norm_nonneg z, rsv.outer.2]
  simpa only [zero_add] using! Book.board s.allows s.bank.seated hx
    ⟨hf.1, hf.2.trans (by finance [s.allows])⟩ ⟨hr.1, hr.2.trans (by pay)⟩

theorem sub : closedBall z (l.seat R) ⊆ c.pay.seat := by
  rw [rsv.round]
  exact closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm]; exact s.fits.2.le)

theorem cabin {r} (hr : r ∈ input c) :
    (board c E (here z x) f r).Within (closedBall z (l.seat R)) := by
  intro i
  apply closedBall_subset_closedBall'
  change r * (c.cell E).h + dist (z + x i) z ≤ _
  rw [dist_eq_norm, add_sub_cancel_left, add_comm]
  exact (add_le_add (s.bank.inside i) (by finance [hr.2, s.allows])).trans s.margin

theorem within {r} (hr : r ∈ input c) :
    (board c E (here z x) f r).Within c.pay.seat :=
  fun i => (s.cabin hr i).trans s.sub

theorem collect {a b S} (h : Paid c l z R a b S) : S.Performs c.pay :=
  h.2.2.seat c s.sub

theorem grade {S : MotionSchedule}
    (hp : S.Performs (l.rig c z R).pay) (hd : S.b - S.a ∈ Book.Dial.times c) :
    Grade c S :=
  Grade.of_shifted ((s.reel.shift s.fits hp).grade ⟨(le_trans (by pay) hd.1), hd.2⟩)

end Studio

/-! ### Budgets -/

variable [c.Funds]

theorem group_box : (c.cell E B).groupBudget ≤ c.box := by
  let : (c.cell E B).Knob := Book.knob
  have w : Book.Wide c E B := rfl
  rw [← Cell.charges_one]
  exact w.charges (by unfold Cell.chargeCap; omega)

theorem box_canister : c.box ≤ c.canister := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [Caps.box, Caps.canister] <;> finance

theorem pair_canister : c.box.seq c.box ≤ c.canister := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [Caps.box, Caps.canister, Budget.seq]
  · rw [max_self]; pay
  all_goals finance

theorem duration {d} (hd : Book.Length c d) : d ∈ Book.Dial.times c :=
  ⟨le_trans (by pay) hd.1, hd.2⟩

end

/-!
## From negative to positive

Contract for a photographic cable in the studio; `Negative`.
`develop` promotes it to a focused tile at location.
-/

section

variable {ι : Type}

/-- Port fee ramp $g → f$. -/
structure Ramp (c : Caps) (E g f : ℝ) : Prop where
  input : g ∈ tariff c E
  rises : g ≤ f
  output : f ∈ tariff c E

/-- Cable inlet contract. -/
structure Dispatch (p : Cell) (g f r : ℝ) (w : Wire ι) : Prop
    extends w.Valid p r (p.E ^ (1e-10 : ℝ)) where
  raised (b i) : ‖(↑(f / g) : ℂ) * w.ink b i‖ ≤ p.E ^ (1e-10 : ℝ) * p.unit

/-- Cable outlet contract, including sharp price. -/
structure Hit (c : Caps) (E g f : ℝ) (H : ι → VF → VF) (S : MotionSchedule) (e : Env)
    (w y : Wire ι) : Prop where
  ink (b i) : y.ink b i = (↑(f / g) : ℂ) * w.ink b i
  packet (i) : IsPacket (c.N ^ (0.17 : ℝ)) (y.f i)
  sup (i) : SupLe (y.f i) (c.V ^ (0.5 : ℝ))
  near (i) : SupLe (y.f i - H i (w.f i)) (E ^ (-2.5 : ℝ))
  sharp {k i} : Dear c E k S.I e → (∀ j, w.c j = 0) → SupLe (w.f i) 1 →
    Jets k (c.N ^ (0.004 : ℝ)) (y.f i)

/-- All studio cables use same wiring, pay and workstations. -/
abbrev Shoots (c : Caps) (l : Reel) (z : R3) (R E : ℝ) (B : Set R3)
    [Fintype ι] (x : ι → R3) (b : Budget) (D : Wire ι → Prop) :=
  let p := c.cell E B
  let r := l.rig c z R
  Cable.Works p r.pay r.work b (p.port ∘ x) (p.port ∘ x) D

structure Negative (c : Caps) (l : Reel) (z : R3) (R E : ℝ) (B : Set R3)
    [Fintype ι] (x : ι → R3) (g f r : ℝ) (H : ι → VF → VF) (M : Cable ι ι) : Prop where
  works : Shoots c l z R E B x c.canister (Dispatch (c.cell E B) g f r) M
  hits {e w} : Env.Allowed (c.cell E B) M.score.I e → Dispatch (c.cell E B) g f r w →
    Hit c E g f H M.score e w (M.out e w)

variable {c : Caps} {E g f : ℝ}

theorem flat (hf : f ∈ tariff c E) : Ramp c E f f := ⟨hf, le_rfl, hf⟩

namespace Ramp
variable (ramp : Ramp c E g f)
include ramp

theorem pos : 0 < g := by finance [ramp.input.1]

theorem level [c.Funds] (he : c.Allows E) : f / g ∈ Book.rangeQ c :=
  ⟨by finance [ramp.rises, ramp.pos], by finance [ramp.input.1, ramp.output.2, he]⟩

theorem transfer (a : ℂ) : (↑(f / g) : ℂ) * (a * g) = a * f := by
  rw [mul_left_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ ramp.pos.ne']

theorem dispatch [c.Funds] (he : c.Allows E) {κ : Type} {T : Tile ι κ ι} {B e x α χ r}
    (trial : Trial c E B f T e x α) (fee : ∀ i, T.A.fee i = g)
    (rad : ∀ i, T.A.rad i = r) (hχ : ∀ i, ‖χ i‖ ≤ 1) :
    Dispatch (c.cell E B) g f r (T.inquiry x α χ) := by
  have pf := ramp.pos.le.trans ramp.rises
  have bound (b : Bool) (i) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ f) :
      ‖(if b then χ else α) i * (d : ℂ)‖ ≤ bill c E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    apply le_trans (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))
    split
    · exact (mul_le_of_le_one_left pf (hχ i)).trans ramp.output.2
    exact trial.marks i
  have margin : bill c E ≤ E ^ (1e-10 : ℝ) * (c.cell E B).unit := by finance [he]
  refine ⟨⟨fun i => rad i ▸ trial.has i, fun i => (trial.sup i).mono (by pay [he]), ?_⟩, ?_⟩ <;>
    intro b i <;> refine le_trans ?_ margin <;> dsimp only [Tile.inquiry] <;> rw [fee]
  · exact bound b _ ramp.pos.le ramp.rises
  rw [ramp.transfer]
  exact bound b _ pf le_rfl

end Ramp

abbrev slide (c : Caps) (E : ℝ) (x : ι → R3) (g f r t : ℝ) :=
  panel (board c E x g r) (board c E x f t)

namespace Negative

variable [Fintype ι] {l : Reel} {z : R3} {R : ℝ} {B : Set R3} {x : ι → R3}
  {r t : ℝ} {M : Cable ι ι} {H : ι → VF → VF}
  (n : Negative c l z R E B x g f r H M)
  (s : Studio c l z R E B x) (ramp : Ramp c E g f)
include n s ramp

theorem local_focus [c.Funds] (ht : radius c ≤ t) :
    let T := slide c E x g f r t M.score
    T.Ready c → Focus c E B f H T := by
  intro T hr
  have state {e w α} (a : Trial c E B f T e w α) {χ} (hχ : ∀ i, ‖χ i‖ ≤ 1) :
      let v := T.inquiry w α χ
      Hit c E g f H M.score e v (M.out e v) :=
    n.hits (a.spring.allowed s.allows)
      (ramp.dispatch s.allows a (fun _ => rfl) (fun _ => rfl) hχ)
  have melted {e w α} (a : Trial c E B f T e w α) :
      T.Melted c e w α E M := by
    refine s.smelt.simple s.allows hr a.spring a.has
      (fun i => (a.sup i).mono (by finance [s.allows])) rfl n.works
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ?_
    intro χ hχ
    exact ⟨ramp.dispatch s.allows a (fun _ => rfl) (fun _ => rfl) hχ,
      fun i => ((state a hχ).packet i).mono (show _ ≤ 1 / 2 * t by finance [ht]),
      fun i => ((state a hχ).ink true i).trans (ramp.transfer _)⟩
  have light (i) := Tile.norm_select (id : ι → ι) (T.dst i)
  exact {
    allows := s.allows
    fee := ramp.output
    ready := hr
    inlet _ := ramp.rises
    outlet _ := rfl
    fires a := (melted a).fires
    bound a i :=
      have h := state a (light i)
      (fill ((melted a).close i) (h.sup i)).mono (by finance)
    offset a i :=
      have h := state a (light i)
      (((melted a).close i).trans (h.near i)).mono (by finance [s.allows])
    leap a h₁ hd i :=
      have h := state a (light i)
      ⟨_, h.sharp hd (fun j => zero_mul _) (h₁ i), (melted a).close i⟩
  }

theorem develop [KernelTheory] [Chamber.ExistCore] [c.Funds]
    (hd : M.score.b - M.score.a ∈ Book.Dial.times c)
    (hr : r ∈ input c) (ht : t ∈ input c) (hrad : radius c ≤ t) :
    ∃ S, Focus c E (there z B) f H (slide c E (here z x) g f r t S) ∧
      Paid c l z R M.score.a M.score.b S := by
  have hp := n.works.performs
  refine ⟨M.score.shifted z, ?_, rfl, rfl, s.reel.shift s.fits hp⟩
  have ha := (s.rim ramp.input hr).1
  obtain ⟨hb, apart⟩ := s.rim ramp.output ht
  exact (n.local_focus s ramp hrad
    ⟨s.grade hp hd, ha, hb, apart, ha.card.trans (by pay)⟩).shift s.edge s.edge

end Negative

end

/-!
## Eraser

Broadcast with no children. Wash, translate all to erase docks,
wash. Though no output specification is needed, there remains the
task of accounting for each passenger when melting to a tile!
-/

section

variable {ι : Type} [Fintype ι]

namespace Erase

abbrev offset (p : Cell) := Dock.erase.offset p.N
abbrev step (p : Cell) := p.h • offset p
abbrev dst (p : Cell) (x : ι → R3) (i) := x i + step p

variable {p : Cell} {R : ℝ} {x : ι → R3}

theorem ports (hx : Gate.Ready p R x) (hh : p.h ≠ 0) :
    WashPorts p p.N (dst p x) (Empty.elim : Empty → R3)
      (fun _ => .erase) Empty.elim Empty.elim where
  anchor i := by
    rw [dst, step, smul_add, inv_smul_smul₀ hh, offset, add_sub_cancel_right]
    exact hx.sink i
  keep i := i.elim
  unique i b h := (Finset.notMem_empty b h).elim
  output i := i.elim

theorem seat (bank : Bank p R x) (hs : ‖step p‖ ≤ R) :
    Seated p R (dst p x) := {
  bank.seated with
  inside i := (norm_add_le ..).trans (by rw [two_mul]; exact add_le_add (bank.inside i) hs)
  sep i j e := by simpa only [dst, dist_add_right] using bank.seated.sep i j e
  sparse y := by
    have eq i : dist (dst p x i) y = dist (x i) (y - step p) := by
      rw [← dist_add_right (x i) _ (step p), sub_add_cancel, dst]
    simp_rw [eq]
    exact bank.seated.sparse _
}

theorem offset_norm (p : Cell) : ‖offset p‖ = |p.N| := by
  simp [offset, Dock.offset, norm_smul]

variable {c : Caps} [c.Funds] {l : Reel} {z : R3} {E : ℝ} {B : Set R3}

/-- Broadcast on the empty output. -/
theorem run (s : Studio c l z R E B x)
    {a b} (hd : b - a ∈ Book.Dial.times c) :
    let p := c.cell E B
    let t := l.rig c z R
    Executable p t.pay t.work a b c.box (p.port ∘ x) (Board.empty (ι := Empty)).port
      (Gate.broadcast p c.kit Empty.elim Empty.elim) := by
  intro p _
  rw [Subsingleton.elim (Board.empty (ι := Empty)).port (p.port ∘ Empty.elim)]
  let : p.Knob := Book.knob
  have w : Book.Wide c E B := rfl
  have : Gate.Cash p := Book.cash s.allows
  have hr := s.bank.ready
  have hs : ‖step p‖ ≤ R := by
    rw [step, norm_smul, offset_norm]
    finance [s.allows, s.fits.1]
  refine w.exec hd ⟨3, ⟨by decide, by unfold Cell.chargeCap; omega⟩, ?_⟩
  exact (s.parts s.toClears).send hr (seat s.bank hs)
    (s.bank.route_add (z := 0) (by rw [offset_norm, abs_of_nonneg (by finance [s.allows])]) (by simp))
    (ports hr (by finance [s.allows])) (fun i => i.elim)

theorem empty_ok (c : Caps) [c.Funds] : (Board.empty (ι := Empty)).OK c :=
  ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, by
    rw [Nat.card_eq_fintype_card, Fintype.card_empty, Nat.cast_zero]
    pay⟩

omit [Fintype ι] [c.Funds] in
theorem eraser_shift (f r S) :
    (eraser c E x f r S).shifted z =
      eraser c E (here z x) f r (S.shifted z) := by
  have eq (a b : Board Empty) : a = b := by
    cases a; cases b; congr <;> apply Subsingleton.elim
  unfold Tile.shifted eraser
  dsimp only
  rw [eq (Board.empty.shifted z) Board.empty]
  rfl

end Erase

variable {R : ℝ} {x : ι → R3} {c : Caps} [c.Funds]
  {l : Reel} {z : R3} {E : ℝ} {B : Set R3}

/-- Focus-free development for cables with no output. -/
theorem Studio.erasure {g f r} (s : Studio c l z R E B x)
    {M : Cable ι Empty} (hr : r ∈ input c) (ramp : Ramp c E g f)
    (hw : M.Works (c.cell E B) (l.rig c z R).pay (l.rig c z R).work c.canister
      ((c.cell E B).port ∘ x) Board.empty.port (Dispatch (c.cell E B) g f r))
    (hd : M.score.b - M.score.a ∈ Book.Dial.times c) :
    let T := eraser c E x g r M.score
    Lamp c E B f T ∧
    ∀ {e y α}, Trial c E B f T e y α → ∀ t ∈ T.score.I,
      SupLe (T.emit c e y α t - M.record e (T.inquiry y α 0) t) (c.j 8400)⁻¹ := by
  intro T
  have rim := (s.rim ramp.input hr).1
  have ready : T.Ready c :=
    ⟨s.grade hw.performs hd, rim, Erase.empty_ok _, fun i => i.elim, rim.card.trans (by pay)⟩
  have melt {e y α} (u : Trial c E B f T e y α) : T.Melted c e y α E M :=
    s.smelt.simple s.allows ready u.spring u.has
      (fun i => (u.sup i).mono (by finance [s.allows])) rfl hw
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ fun _ hχ =>
        ⟨ramp.dispatch s.allows u (fun _ => rfl) (fun _ => rfl) hχ,
         fun i => i.elim, fun i => i.elim⟩
  exact ⟨⟨s.allows, ramp.output, ready, fun _ => ramp.rises, fun i => i.elim,
    fun u => (melt u).fires, fun _ i => i.elim⟩, fun u => (melt u).near⟩

namespace Erase

theorem erase [KernelTheory] [Chamber.ExistCore] (s : Studio c l z R E B x)
    {a b f r} (hd : b - a ∈ Book.Dial.times c) (hf : f ∈ tariff c E) (hr : r ∈ input c) :
    ∃ S, Lamp c E (there z B) f (eraser c E (here z x) f r S) ∧ Paid c l z R a b S := by
  obtain ⟨M, rfl, rfl, hw, _⟩ := run s hd
  refine ⟨M.score.shifted z, ?_, rfl, rfl, s.reel.shift s.fits hw.performs⟩
  rw [← eraser_shift]
  refine Lamp.shift ?_ s.edge (fun i => i.elim)
  refine (s.erasure hr (flat hf) ((hw.restrict ?_).mono box_canister) hd).1
  exact fun _ d => d.mono (by finance [s.allows]) hr.2 (by pay [s.allows])

end Erase

end

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes
