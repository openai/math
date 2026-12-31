module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.BoilerDeflate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Inflate

/-!
# The axial era oscillator

Proof of the core solver APIs of Furnace and After. Context:
ADS (axial reduction); F D2–3 (clock and labels),
D4 (projected equations).

* Finishing, given the oscillations.
* Wave space and metric feedback; iteration; bare linearization.
* Analyticity and linearization at any load.
* Solving; the two APIs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Boiler

set_option autoImplicit false

noncomputable section
open scoped RealArith

/-!
## Finishing in an inflated grammar

Proof of the grammar and optical conclusions for the finishing step of
the axial oscillator (ADS dann).

Once we have the oscillatory metric (`y`), oracle fields from it
immediately have the right frame grades. We can apply the
single-axis solver, starting the averaging frame at the
unloaded Hamiltonian on the metric without oscillation.
All of this works with auxiliary variables.

Here the price accounting from that solver is also done. It doesn't
require the subsequent linearization or vacuum feedback estimates.
-/

section

open ZoomCalc Raw

variable [Zoom] {i ρ : Type}
variable {h : Hearth i} {f : Furnace i} {l : Load}

variable [Finite i] [Finite ρ]

theorem width (hw : h.Warm f l) {y} (hy : h.Has y) (a) :
    UniformZ f.oracle.w (y a) :=
  (UniformZ.matrix (h := Function.uncurry y) (fun b c => hw.full.width (hy b c))).fix_fst a

theorem ready (hw : h.Warm f l) {g y} (hd : h.Done f l g y) (a θ) :
    f.oracle.Ready l a (g a + freeze (y a) θ) := by
  have hg := hd.metric.2 a
  refine ⟨fun x => (hg.symm x).add (hd.symm ..),
    hg.width.add' ((width hw hd.has a).fix_fst θ), ?_⟩
  rw [add_sub_right_comm]
  exact hg.price.add (fun _ => hd.price a _)

/-! ### The frame calculation -/

section

open Avg

variable {R : Space (Aux ρ)}
variable (hw : h.Warm f l) (hr : R.Full f.oracle.w)
include hw hr

/-- The oracle call with an inflated argument, extending its ether
to that of the hearth. -/
theorem preserve {m} (ready : f.oracle.FrameReady l m) (hm : (R.tensor h.space).Matrix m) :
    (R.tensor h.space).Matrix (f.oracle.densities l m) ∧
    TintAux f.oracle.Ω h.ether (R.tensor h.space) (f.oracle.rays l m) := by
  obtain ⟨hd, ht⟩ := hw.valid.preserve (hw.steam hr).aura ready hm
  exact ⟨hd, Lucid.Shade.mono ht fun _ v =>
    v.mono (fun _ ⟨_, _, c, b, e⟩ => ⟨_, _, hw.ether _ c, b, e⟩)⟩

theorem serve_light {g y} (hd : ∀ t, h.Done f l (g t) (y t))
    (hg : h.MetAux R g) (hy : h.HasAux R y) :
    h.HasAux R (fun t => f.serve l (g t) (y t)) ∧
    h.NiceAux f R (fun t => f.light l (g t) (y t)) :=
  preserve hw hr (m := fun (t, a, θ, x) => g t a x + y t a (θ, x))
    (fun t => ready hw (hd t)) (fun b c => Hull.add (hg b c) (hy b c))

theorem Q {g} (hb : ∀ t, h.Accepts f .bare (g t)) (hg : h.MetAux R g) :
    h.NiceAux f R (fun t a => inert (Score.Q (g t a))) := by
  suffices h.NiceAux f R (fun t a => inert (f.oracle.light .bare a (g t a))) by
    simpa only [hw.valid.ray] using this
  exact (preserve hw.bare hr (m := fun (t, a, _, x) => g t a x)
    (fun t a _ => (hb t).2 a) hg).2

end

section
open Avg

/-! Here work on the panel rather than curried; degree membership
is immaterial since we have a constant grading. -/

variable {R : Space (Aux ρ)} (hm : (h.frame f R).Master)

omit [Finite ρ]
include hm
section
omit [Finite i]

theorem subtract {u v} (a : (h.frame f R).G 0 u) (b : (h.frame f R).G 0 v) :
    (h.frame f R).G 0 (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul KC]
  exact hm.add trivial a (hm.smul trivial b _)

theorem start {q u}
    (hq : (h.frame f R).G 0 (fun p => inert (q p))) (hu : (h.frame f R).G 0 u)
    (hp : ∀ p, PriceOn f.oracle.Ω (-f.oracle.w) (q p)) :
    (h.frame f R).Start q (fun p => Furnace.start (q p) (u p)) where
  ok n _ := by
    simp only [Furnace.start]
    split
    · exact hq
    split
    · exact subtract hm hu hq
    · exact hm.zero trivial
  lead _ _ _ := by simp [Furnace.start]
  price := hp

theorem evaluate {X : Type} [AddCommMonoid X] {app : X → OP i}
    (zero : app 0 = 0) (add : ∀ x y, app (x + y) = app x + app y)
    {F : Aux ρ × Air → Series Unit X}
    (ok : ∀ n, (h.frame f R).G 0 (fun p => app (F p n))) (d) :
    (h.frame f R).G 0 (fun p => app ((F p).eval d)) := by
  classical
  unfold Series.eval
  generalize (MI.cap d : Finset (MI Unit)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero]
    exact hm.zero trivial
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn, add]
    exact hm.add trivial (ok n) ih

end

theorem turn_passage {d B q H}
    (hs : (h.frame f R).Solved d B q H) (m : ℕ) :
    (h.frame f R).G 0 (fun p => inert (((d p).turn (H p)).eval m)) ∧
    (∀ ℓ, (h.frame f R).G 0 (fun p => ((d p).passage m (H p)).G ℓ)) ∧
    (∀ ℓ, (h.frame f R).G 0 (fun p => inert (((d p).passage m (H p)).V ℓ))) := by
  refine ⟨?_, fun ℓ => ?_, fun ℓ => ?_⟩
  · exact evaluate hm (app := inert) (F := fun p => (d p).turn (H p))
      rfl (fun _ _ => rfl) (fun n => hs.turn.ok n trivial) _
  · simp only [Device.passage]; split
    · exact evaluate hm (app := id) (F := fun p => (d p).gen (H p) ℓ)
        rfl (fun _ _ => rfl) (fun n => hs.gen ℓ n trivial) _
    · exact hm.zero trivial
  · simp only [Device.passage]; split
    · exact evaluate hm (app := inert) (F := fun p => flux (H p) ((d p).gen (H p)) ℓ)
        rfl (fun _ _ => rfl) (fun n => hs.flux ℓ n trivial) _
    · exact hm.zero trivial

end

/-- The averaging session used by one output. -/
abbrev Session (h : Hearth i) (f : Furnace i) (l : Load)
    (g : Air → MF) (y : Air → MP i) (a : Air) : Prop :=
  (f.dev a).Session Set.univ f.oracle.Ω f.oracle.w h.gain (h.guard a)
    (Score.Q (g a))
    (Furnace.start (Score.Q (g a)) (f.light l g y a))

theorem amplify [Avg.SolverTheory]
    (hw : h.Warm f l) {R : Space (Aux ρ)} (hr : R.Full f.oracle.w)
    {g y} (hd : ∀ t, h.Done f l (g t) (y t))
    (hg : h.MetAux R g) (hy : h.HasAux R y) :
    h.Amplified f R (fun t => f.finish l (g t) (y t)) ∧
    ∀ t a, Session h f l (g t) (y t) a := by
  have hb (t) := (hw.done_bare (hd t)).metric
  have s := (hw.steam hr).single g hb
  obtain ⟨hf, hu⟩ := serve_light hw hr hd hg hy
  have st := start s.master
    (q := fun p => Score.Q (g p.1 p.2))
    (u := fun p => f.light l (g p.1) (y p.1) p.2)
    (Q hw hr hb hg) hu (fun p => hw.valid.price_Q ((hb p.1).2 _))
  have sl := s.solve st
  obtain ⟨j, gen, v⟩ := turn_passage s.master sl f.cap
  exact ⟨⟨hy, hf, (hw.steam hr).mean hf, hu, j, gen, v⟩, fun t a => sl.session (t, a)⟩

/-! ### Price of optics -/

open Avg
variable {g : Air → MF} {y : Air → MP i}

section
omit [Finite i]

variable {n : MI Unit}

omit [Zoom] in
theorem size_one : n.size = 1 ↔ n = MI.basis () := by
  constructor
  · intro h
    obtain ⟨_, he⟩ := MI.exists_basis_le (MI.size_pos.mp (by omega : 0 < n.size))
    exact (MI.eq_of_le_size he (by simp [h])).symm
  · exact fun e => e ▸ MI.size_basis _

theorem eval_start {m : ℕ} (hm : 1 ≤ m) (q : OH) (u : OP i) :
    (Furnace.start q u).eval m = u := by
  have c (n : MI Unit) :
      Furnace.start q u n =
        (if n = 0 then inert q else 0) +
        (if n = MI.basis () then u - inert q else 0) := by
    by_cases hn : n = 0
    · simp [Furnace.start, hn, Ne.symm (MI.basis_ne_zero _)]
    · simp [Furnace.start, hn, size_one]
  simp [Series.eval, c, Finset.sum_add_distrib, hm]

theorem pays {Ω : Port} {T : PayScale Unit} {q : OH} {u : OP i}
    (hp : Above Ω (T.fee (MI.basis ())) (u - inert q)) :
    T.Pays (over Ω) (Furnace.start q u) := by
  intro n _ hn
  simp only [Furnace.start, ite_eq_right hn, size_one]
  split
  · subst n; exact hp
  · exact PriceOn.zero

end

theorem passes [SolverTheory] {c r} (hm : 1 ≤ f.cap)
    (hs : ∀ a, Session h f l g y a)
    (hc : 0 ≤ c) (hr : 100 * f.oracle.w ≤ r)
    (hp : ∀ a, Above f.oracle.Ω (c + r + 1000 * f.oracle.w)
      (f.light l g y a - inert (Score.Q (g a)))) :
    h.Passes f c r (f.finish l g y) := by
  have e (a) := (hs a).eval (m := f.cap) (fun _ _ => trivial) le_rfl hr hc
    (pays (by simpa [PayScale.linear] using hp a))
  exact
    { claim := fun a => by simpa only [eval_start hm] using! (e a).claim
      lateG := fun a ℓ => mul_comm _ c ▸ (e a).priceG ℓ
      lateV := fun a ℓ => mul_comm _ c ▸ (e a).priceV ℓ }

section
variable {X : Type} {U : Set X} {s t : Series Unit (X → KC)} {m : ℕ} {p : ℝ}

theorem eval_rest {u} (he : Set.EqOn (s 0) u U)
    (h : ∀ n, n ≠ 0 → PriceOn U p (s n)) :
    PriceOn U p (s.eval m - u) := by
  rw [Series.eval, ← Finset.sum_erase_add _ _ (a := 0) (by simp)]
  intro x hx
  rw [Pi.sub_apply, Pi.add_apply, he hx, add_sub_cancel_right, Finset.sum_apply]
  exact Price.sum (fun n hn => h n (Finset.mem_erase.mp hn).1 x hx)

theorem eval_zero (he : Set.EqOn (s 0) 0 U)
    (h : ∀ n, n ≠ 0 → PriceOn U p (s n)) :
    PriceOn U p (s.eval m) := by
  rw [← sub_zero (s.eval m)]
  exact eval_rest he h

theorem eval_difference (he : PriceOn U p (s 0 - t 0))
    (h : ∀ n, n ≠ 0 → PriceOn U p (s n - t n)) :
    PriceOn U p (s.eval m - t.eval m) := by
  rw [Series.eval, Series.eval, ← Finset.sum_sub_distrib]
  intro x hx
  rw [Finset.sum_apply]
  refine Price.sum fun n _ => ?_
  by_cases hn : n = 0
  · subst n; exact he x hx
  · exact h n hn x hx

theorem free {u v : X → KC} (a : Set.EqOn u 0 U) (b : Set.EqOn v 0 U) :
    PriceOn U p (u - v) := by
  intro x hx
  rw [Pi.sub_apply, a hx, b hx, sub_self]
  exact Price.zero
end

section

/-- Constant positive-degree tariff: enough for rough bounds and stability. -/
def flat (w p : ℝ) : PayScale Unit :=
  ⟨Set.univ, fun _ => p, 100 * w, w⟩

variable {w p : ℝ}

omit [Zoom] in
theorem fits (hp : 100 * w ≤ p) : (flat w p).Fits Set.univ w :=
  ⟨⟨trivial, fun _ _ => trivial⟩, Set.Subset.rfl, le_rfl, le_rfl,
    fun _ _ _ => add_le_add (le_refl p) hp⟩

variable {d : Device i} {Ω : Port} {B : Guard i} {ε : ℝ} {q q' : OH} {u u' : OP i}

variable [SolverTheory]

/-- Paying for the optics over a flat baseline. -/
theorem optics_base
    (hs : d.Session Set.univ Ω w ε B q (Furnace.start q u))
    (hp : 100 * w ≤ p) (hu : Above Ω p (u - inert q)) (m : ℕ) :
    let s := Furnace.start q u
    let r := d.passage m s
    PriceOn Ω (p - 10 * w) ((d.turn s).eval m - q) ∧
    (∀ ℓ, Above Ω (p - 10 * w) (r.G ℓ)) ∧
    (∀ ℓ, PriceOn Ω (p - 10 * w) (r.V ℓ)) := by
  have hw := hs.ε_pos.trans_le hs.ε_le
  have paid := hs.pay (fits hp) (pays hu)
  refine ⟨eval_rest hs.lead_turn (fun n hn =>
    (paid.turn n trivial hn).mono (by change _ ≤ p; rarith [hw])),
    fun ℓ => ?_, fun ℓ => ?_⟩
  · simp only [Device.passage]; split
    · exact eval_zero (hs.gen.tailG _ _ trivial (by simp)) (fun n => paid.gen ℓ n trivial)
    · exact PriceOn.zero
  · simp only [Device.passage]; split
    · exact eval_zero (hs.gen.tail_flux _ _ trivial (by simp))
        (fun n hn => (paid.flux ℓ n trivial hn).mono (by simp only [flat]; rarith [hw]))
    · exact PriceOn.zero

theorem optics_stability
    (hs : d.Session Set.univ Ω w ε B q (Furnace.start q u))
    (hs' : d.Session Set.univ Ω w ε B q' (Furnace.start q' u'))
    (hu : Above Ω (100 * w) (u - inert q)) (hu' : Above Ω (100 * w) (u' - inert q'))
    (h0 : PriceOn Ω p (q - q')) (h1 : Above Ω p (u - u')) (m : ℕ) :
    let s := Furnace.start q u
    let r := d.passage m s
    let s' := Furnace.start q' u'
    let r' := d.passage m s'
    PriceOn Ω (p - 10 * w) ((d.turn s).eval m - (d.turn s').eval m) ∧
    (∀ ℓ, Above Ω (p - 10 * w) (r.G ℓ - r'.G ℓ)) ∧
    (∀ ℓ, PriceOn Ω (p - 10 * w) (r.V ℓ - r'.V ℓ)) := by
  have delta : (flat w (100*w)).Delta (over Ω) (p - 100*w)
      (Furnace.start q u) (Furnace.start q' u') := by
    refine ⟨pays hu, pays hu', ?_, fun n _ hn => ?_⟩
    · simpa [flat, Furnace.start] using! h0.inert (Θ := Clock i)
    · simp only [Furnace.start, ite_eq_right hn, flat, add_sub_cancel]
      split
      · rw [sub_sub_sub_comm]
        exact h1.sub h0.inert
      · rw [sub_self]; exact PriceOn.zero
  have hw := hs.ε_pos.trans_le hs.ε_le
  have lip := hs.lip hs' (fits le_rfl) delta
  refine ⟨eval_difference (lip.turn.head.mono ?_)
    (fun n hn => (lip.turn.pos n trivial hn).mono ?_), fun ℓ => ?_, fun ℓ => ?_⟩
  · simp only [flat]; rarith [hw]
  · simp only [flat]; rarith [hw]
  · simp only [Device.passage]; split
    · exact eval_difference
        (free (hs.gen.tailG _ _ trivial (by simp)) (hs'.gen.tailG _ _ trivial (by simp)))
        (fun n hn => (lip.gen ℓ n trivial hn).mono (by simp only [flat]; rarith [hw]))
    · rw [sub_self]; exact PriceOn.zero
  · simp only [Device.passage]; split
    · exact eval_difference
        (free (hs.gen.tail_flux _ _ trivial (by simp)) (hs'.gen.tail_flux _ _ trivial (by simp)))
        (fun n hn => (lip.flux ℓ n trivial hn).mono (by simp only [flat]; rarith [hw]))
    · rw [sub_self]; exact PriceOn.zero

end

/-! ### Pricing the unloaded comparisons -/

/-- Budget below the costs of introducing loads up to l.
There are at most three toggles. -/
abbrev Budget (r : Oracle) (l : Load) (p : ℝ) : Prop :=
  l = .bare ∨ p ≤ min (r.cost l) (min (r.cost l.prev) (r.cost l.prev.prev))

section
variable {r : Oracle} (v : r.Valid)
include v

theorem budget_twice (l : Load) : Budget r l (2 * r.floor l) := by
  have h (k) := (mul_le_mul_of_nonneg_left (v.floor_le l) (by norm_num)).trans (v.high k)
  exact .inr (le_min (h _) (le_min (h _) (h _)))

theorem budget (l : Load) : Budget r l (r.floor l) :=
  (budget_twice v l).imp_right (le_trans (by rarith [v.floor_pos l]))

variable {a : Air} {m m' : MF} {p : ℝ}

theorem excess (hm : r.Ready l a m) (hp : Budget r l p) :
    Price p (r.serve l a m - E r.Λ m) ∧
    PriceOn r.Ω p (r.light l a m - Score.Q m) := by
  rcases hp with rfl|hp
  · rw [v.bare, v.ray, sub_self, sub_self]
    exact ⟨.zero, .zero⟩
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hp
  have e : l.prev.prev.prev = .bare := by cases l <;> rfl
  obtain ⟨u₁, v₁⟩ := v.toggle hm
  obtain ⟨u₂, v₂⟩ := v.toggle (v.prev_ready hm)
  obtain ⟨u₃, v₃⟩ := v.toggle (v.prev_ready (v.prev_ready hm))
  rw [e, v.bare] at u₃
  rw [e, v.ray] at v₃
  exact ⟨(u₁.mono h₁).sub_trans ((u₂.mono h₂).sub_trans (u₃.mono h₃)),
    (v₁.mono h₁).sub_trans ((v₂.mono h₂).sub_trans (v₃.mono h₃))⟩

variable [RawTheory]

theorem patch (hm : r.Ready l a m) (x) : Patch r.w m x := by
  have b := v.patch a x
  rw [← add_sub_cancel (r.venue a) m]
  exact patch_add b ((hm.width.hol x).sub b.hol)
    (fun y hy => (hm.symm y).sub (b.symm _ hy)) (priceOn_of_price hm.price)
    (by rarith [v.floor_large l, v.pos])

theorem lip_E (hm : r.Ready l a m) (hm' : r.Ready l a m') (hd : Price p (m - m')) :
    Price (p - 10000 * r.w) (E r.Λ m - E r.Λ m') :=
  fun x => E_sub (patch v hm x) (patch v hm' x) v.lambda (priceOn_of_price hd)

theorem heat_one (hm : r.Ready l a m) (hm' : r.Ready l a m')
    (hd : Price p (m - m')) (hp : Budget r l p) :
    Price (p - 10000 * r.w) (r.serve l a m - E r.Λ m') ∧
    PriceOn r.Ω (p - 100 * r.w) (r.light l a m - Score.Q m') :=
  let c := excess v hm hp
  ⟨(c.1.mono (by rarith [v.pos])).sub_trans (lip_E v hm hm' hd),
   (c.2.mono (by rarith [v.pos])).sub_trans
    (v.lip_Q (v.bare_ready hm) (v.bare_ready hm') hd)⟩

end

section
variable [RawTheory] {p : ℝ}

theorem mean_price {v : MP i} (hv : Lifts v) (hp : Price p v) :
    Price p (Clock.mean v) :=
  fun x => clockMean_price ((LiftsOn.id.pair (.const x)).post hv) (fun _ => hp _)

variable (hw : h.Warm f l) (hd : h.Done f l g y)
include hw hd

theorem heat (hy : Price p y) (hp : Budget f.oracle l p) :
    Price (p - 10000 * f.oracle.w)
      (f.serve l g y - fun a => inert (E f.oracle.Λ (g a))) ∧
    ∀ a, Above f.oracle.Ω (p - 100 * f.oracle.w)
      (f.light l g y a - inert (Score.Q (g a))) := by
  have e (a θ) := heat_one hw.valid (ready hw hd a θ) (hd.metric.2 a)
    (by rw [add_sub_cancel_left]; exact fun x => hy a _) hp
  exact ⟨fun a z => (e a z.1).1 z.2, fun a z => (e a z.1).2 z.2⟩

theorem heat_margin (a) :
    Above f.oracle.Ω (100 * f.oracle.w)
      (f.light l g y a - inert (Score.Q (g a))) :=
  ((heat hw hd hd.price (budget hw.valid l)).2 a).mono
    (by rarith [hw.valid.floor_large l, hw.valid.pos])

/-- Even pricing at low p, we can sacrifice reserve after passing
through the optical solver: `heat_margin` is always available. -/
theorem close [SolverTheory]
    (hs : ∀ a, Session h f l g y a) (hf : h.Has (f.serve l g y))
    (hy : Price p y) (hp : Budget f.oracle l p) :
    (f.finish l g y).Close f.oracle.Ω (p - 20000 * f.oracle.w)
      (Output.base f.oracle.Λ g) := by
  obtain ⟨vp, up⟩ := heat hw hd hy hp
  have hw0 := hw.valid.pos
  have fv := vp.mono (by rarith [hw0] : p - 20000 * f.oracle.w ≤ _)
  let t := max (p - 100 * f.oracle.w) (100 * f.oracle.w)
  have ht : p - 100 * f.oracle.w ≤ t := le_max_left _ _
  have eq (a) := optics_base (hs a) (p := t) (le_max_right ..) (by
    unfold t
    rcases max_choice (p - 100 * f.oracle.w) (100 * f.oracle.w) with e|e
    · exact e.symm ▸ up a
    · rw [e]
      exact heat_margin hw hd a) f.cap
  have hq : p - 20000 * f.oracle.w ≤ t - 10 * f.oracle.w := by rarith [hw0, ht]
  refine
    { y := ?_
      F := fv
      eff := ?_
      H := fun a => (up a).mono (by rarith [hw0])
      J := fun a => (eq a).1.mono hq
      G := fun ℓ a => ?_
      V := fun ℓ a => ?_ }
  · exact (hy.mono (by rarith [hw0])).sub Price.zero
  · intro a
    change Price _ (Clock.mean (f.serve l g y a) - Clock.mean (inert (E f.oracle.Λ (g a))))
    rw [← Clock.mean_sub]
    intro x
    refine clockMean_price ?_ (fun t => fv a (t, x))
    exact ((width hw hf a).fix_snd x).lifts.sub (.const (E f.oracle.Λ (g a) x))
  · exact (((eq a).2.1 ℓ).mono hq).sub PriceOn.zero
  · exact (((eq a).2.2 ℓ).mono hq).sub PriceOn.zero

end

/-! ### Finished properties -/

variable [HullTheory] [RawTheory] [SolverTheory]

theorem hot (hw : h.Warm f l) (hd : h.Done f l g y) : h.Hot f l g (f.finish l g y) := by
  obtain ⟨R, hr⟩ := exists_full f.oracle.w
  have s := hw.full.stable
  obtain ⟨amp, ses⟩ := amplify hw hr (fun _ => hd)
    (hd.metric.1.constant s hr.one) (hd.has.constant s hr.one)
  have hf := amp.F.specialize s 0
  exact
    { ready := ready hw hd
      y := hd.has
      F := hf
      eff := amp.eff.specialize s 0
      H := amp.H.specialize s 0
      J := amp.J.specialize s 0
      G := fun ℓ => (amp.G ℓ).specialize s 0
      V := fun ℓ => (amp.V ℓ).specialize s 0
      session := ses 0
      heat := heat hw hd
      close := close hw hd (ses 0) hf
      pass := passes hw.cap (ses 0) }

/-- Passing known prices to the rest of the optics. -/
theorem transfer {l' g' y' p} (hw : h.Warm f l) (hd : h.Done f l g y)
    (hw' : h.Warm f l') (hd' : h.Done f l' g' y')
    (hg : Price p (g - g')) (hy : Price p (y - y'))
    (hf : Price p (f.serve l g y - f.serve l' g' y'))
    (hu : ∀ a, Above f.oracle.Ω p (f.light l g y a - f.light l' g' y' a)) :
    (f.finish l g y).Close f.oracle.Ω (p - 110 * f.oracle.w) (f.finish l' g' y') := by
  have o := hot hw hd
  have o' := hot hw' hd'
  have hw0 := hw.valid.pos
  have s (a) := optics_stability (o.session a) (o'.session a)
    (heat_margin hw hd a) (heat_margin hw' hd' a)
    (hw.valid.lip_Q (hw.valid.bare_ready (hd.metric.2 a))
      (hw'.valid.bare_ready (hd'.metric.2 a)) (hg a))
    ((hu a).mono (by rarith [hw0])) f.cap
  have w : p - 110 * f.oracle.w ≤ p := by rarith [hw0]
  have u : p - 110 * f.oracle.w ≤ p - 100 * f.oracle.w - 10 * f.oracle.w := by rarith
  refine
    { y := hy.mono w
      F := hf.mono w
      eff := ?_
      H := fun a => (hu a).mono w
      J := fun a => (s a).1.mono u
      G := fun ℓ a => ((s a).2.1 ℓ).mono u
      V := fun ℓ a => ((s a).2.2 ℓ).mono u }
  intro a
  unfold Output.eff
  rw [Pi.sub_apply, ← Clock.mean_sub]
  exact mean_price ((width hw o.F a).lifts.sub (width hw' o'.F a).lifts) (hf.mono w a)

theorem toggle_finish (hw : h.Warm f l) (hd : h.Done f l g y)
    (hw' : h.Warm f l.prev) :
    (f.finish l g y).Close f.oracle.Ω (f.oracle.cost l - 110 * f.oracle.w)
      (f.finish l.prev g y) :=
  let t := fun a θ => hw.valid.toggle (ready hw hd a θ)
  transfer hw hd hw' (hw.done_prev hd)
    (by rw [sub_self]; exact .zero) (by rw [sub_self]; exact .zero)
    (fun a z => (t a z.1).1 z.2)
    (fun a z => (t a z.1).2 z.2)

end

/-!
## Metric feedback and iteration in an axial oscillator

ADS dann. We prepare for the vacuum solve here: closed linear
properties of the inputs and feedback equation, propagation
of weights, then convergence and robustness of iteration.
Since we also want a purely linear solve, iteration is done
abstractly for any update satisfying the right bounds.
-/

section

open ZoomCalc Raw

variable [Zoom] {i : Type}
variable {h : Hearth i} {f : Furnace i} {l : Load}

open Filter Function
variable {g : Air → MF} {x y : Air → MP i} {p q : ℝ}

section

variable {X T : Type} [Prices X] [Reps X T] {P : Space X} (s : P.Stable) {u v : X → KM}
include s

theorem matrix_zero : P.Matrix 0 :=
  fun _ _ => s.zero

theorem matrix_sub (a : P.Matrix u) (b : P.Matrix v) : P.Matrix (u - v) :=
  fun i j => Butterfly.stable_sub s (a i j) (b i j)

theorem matrix_add (a : P.Matrix u) (b : P.Matrix v) : P.Matrix (u + v) :=
  fun i j => Butterfly.stable_add s (a i j) (b i j)

theorem matrix_approx (h : ∀ p, ∃ v, P.Matrix v ∧ Price p (v - u)) :
    P.Matrix u := by
  intro i j
  refine s.approx (f := fun _ x => u x i j) fun _ p _ => ?_
  obtain ⟨v, hv, e⟩ := h p
  exact ⟨fun _ x => v x i j, hv i j, fun _ _ x _ => (e.apply x).entry i j⟩

end

/-! ### The admissible space of waves -/

variable [Finite i]

theorem mean_smul (c : KC) (u : MP i) :
    Clock.mean (c • u) = c • Clock.mean u :=
  funext fun z => Clock.mean_map (fun _ => c • (LinearMap.id : KM →ₗ[K] KM)) u z

theorem osc_smul (c : KC) (u : MP i) :
    Clock.osc (c • u) = c • Clock.osc u := by
  rw [Clock.osc, mean_smul, Clock.osc, smul_sub]; rfl

section

variable (hw : h.Warm f l)
include hw

theorem has_zero : h.Has 0 :=
  matrix_zero hw.full.stable

theorem has_add (a : h.Has x) (b : h.Has y) : h.Has (x + y) :=
  matrix_add hw.full.stable a b

theorem has_sub (a : h.Has x) (b : h.Has y) : h.Has (x - y) :=
  matrix_sub hw.full.stable a b

theorem has_smul (a : h.Has x) (c : KC) : h.Has (c • x) :=
  fun i j => Butterfly.stable_smul hw.full.stable c (a i j)

theorem has_approx (h' : ∀ p, ∃ v, h.Has v ∧ Price p (v - y)) : h.Has y :=
  matrix_approx hw.full.stable fun p =>
    let ⟨v, hv, e⟩ := h' p
    ⟨uncurry v, hv, fun z => (e.apply z.1).apply z.2⟩

theorem has_limit {s} (hs : ∀ n, h.Has (s n)) (hc : Convs s y) : h.Has y :=
  has_approx hw fun p =>
    let ⟨n, hn⟩ := (hc p).exists
    ⟨_, hs n, hn⟩

variable [RawTheory]

theorem price_osc (a' : h.Has y) (hp : Price p y) (a) :
    Price p (Clock.osc (y a)) :=
  (hp.apply a).sub (fun z => (mean_price (width hw a' a).lifts (hp.apply a)).apply z.2)

theorem driver_price (hg : ∀ a, f.oracle.Ready l a (g a)) (hy : h.Has y)
    (hp : Price p y) :
    Price (p - 10000 * f.oracle.w) (driver f.oracle.Λ g y) := by
  intro a z
  exact RawTheory.L_price (Y := freeze (y a) z.1)
    (patch hw.valid (hg a) z.2) hw.valid.lambda (((width hw hy a).fix_fst z.1).hol _)
    (fun x _ => (hp.apply a).apply _)

end

variable (hl : h.Lit f l)
include hl

-- We include elementary wave closure here to keep dependencies low.

theorem wave_zero : h.Wave 0 :=
  ⟨has_zero hl.warm, fun _ => Clock.mean_zero, fun _ => .zero⟩

theorem wave_sub (hx : h.Wave x) (hy : h.Wave y) : h.Wave (x - y) :=
  ⟨has_sub hl.warm hx.has hy.has,
   fun a => by rw [Pi.sub_apply, Clock.mean_sub, hx.mean, hy.mean, sub_self],
   fun a => (hx.sliced a).sub (hy.sliced a)⟩

theorem wave_add (hx : h.Wave x) (hy : h.Wave y) : h.Wave (x + y) := by
  simpa using wave_sub hl hx (wave_sub hl (wave_zero hl) hy)

theorem basic_mean {a} {u : MP i} (hu : (h.plan a).Basic u) :
    Clock.mean u = 0 := by
  rw [← Clock.mode_DC]; exact hu.spectrum 0 .zero (hl.dc a)

theorem sane (hy : h.Wave y) (a) : (h.plan a).zone.saneY (y a) :=
  ⟨hl.wave_fine hy a, hy.sliced a⟩

section
variable [Axis.Theory]

theorem wave_smul (hx : h.Wave x) (c : KC) : h.Wave (c • x) :=
  ⟨has_smul hl.warm hx.has c,
   fun _ => by rw [Pi.smul_apply, mean_smul, hx.mean, smul_zero],
   fun a => Axis.Theory.sliced_smul (hx.sliced a) c⟩

theorem basic_osc (hy : h.Has y) (a) : (h.plan a).Basic (Clock.osc (y a)) :=
  (hl.fine hy a).fineM_basic

theorem wave_C [HullTheory] (hy : h.Wave y) :
    h.Wave (fun a => (f.ops a).C (y a)) := by
  have r a := hl.C a (hl.wave_fine hy a).fineM_basic
  exact ⟨by simpa only [hy.osc] using has_C hl hy.has,
    fun a => basic_mean hl (r a).1, fun a => (r a).2⟩

theorem wave_T [HullTheory] (hy : h.Has y) :
    h.Wave (fun a => (f.ops a).T (Clock.osc (y a))) :=
  have r a := hl.T a (basic_osc hl hy a)
  ⟨has_T hl hy, fun a => basic_mean hl (r a).1, fun a => (r a).2⟩

theorem wave_limit [RawTheory] {s} (hs : ∀ n, h.Wave (s n)) (hc : Convs s y) :
    h.Wave y := by
  have hy := has_limit hl.warm (fun n => (hs n).has) hc
  refine ⟨hy, fun a => ?_, fun a => ?_⟩
  · apply zero_of_price
    intro p
    obtain ⟨n, hn⟩ := (hc p).exists
    have sub := has_sub hl.warm hy (hs n).has
    simpa only [Pi.sub_apply, Clock.mean_sub, (hs n).mean, sub_zero] using
      mean_price (width hl.warm sub a).lifts (hn.sub_symm.apply a)
  · exact Axis.Theory.sliced_limit
      (fun n => (width hl.warm (hs n).has a).lifts)
      (width hl.warm hy a).lifts (fun n => (hs n).sliced a)
      (fun p => (hc p).mono fun _ hp => hp.apply a)

end

/-! ### Measuring costs with the plan's weights -/

def Weight (h : Hearth i) (p : ℝ) (y : Air → MP i) : Prop :=
  ∀ a, h.wt a p (y a)

namespace Weight

theorem price (hy : Weight h p y) : Price p y :=
  fun a => (hl.contracts a).pay (hy a)

theorem mono (hy : Weight h p y) (he : q ≤ p) : Weight h q y :=
  fun a => (hl.contracts a).mono (hy a) he

theorem of_price (hy : Price (p + f.oracle.w) y) : Weight h p y :=
  fun a => (hl.contracts a).of_pay (hy.apply a)

theorem zero : Weight h p 0 := of_price hl .zero

theorem add (hx : Weight h p x) (hy : Weight h p y) : Weight h p (x + y) :=
  fun a => (hl.contracts a).add (hx a) (hy a)

theorem sub (hx : Weight h p x) (hy : Weight h p y) : Weight h p (x - y) :=
  fun a => (hl.contracts a).sub (hx a) (hy a)

theorem T (hy : ∀ a, (h.plan a).Basic (y a))
    (hp : Price (p + f.oracle.w) y) :
    Weight h p (fun a => (f.ops a).T (y a)) :=
  fun a => (hl.contracts a).T (hy a) (hp.apply a)

theorem oscT [Axis.Theory] [RawTheory] (hy : h.Has y)
    (hp : Price (p + f.oracle.w) y) :
    Weight h p (fun a => (f.ops a).T (Clock.osc (y a))) :=
  T hl (y := fun a => Clock.osc (y a)) (basic_osc hl hy) (price_osc hl.warm hy hp)

theorem contract (hg : h.Accepts f .bare g) (hy : h.Wave y) (hp : Weight h p y) :
    Weight h (p + h.gain) (fun a => (f.ops a).C (y a) -
      (f.ops a).T (driver f.oracle.Λ g y a)) :=
  fun a => (hl.contracts a).contract (hl.background hg a) (sane hl hy a) (hp a)

end Weight

theorem basic_driver (hg : h.Accepts f .bare g) (hy : h.Wave y) (a) :
    (h.plan a).Basic (driver f.oracle.Λ g y a) :=
  (hl.contracts a).sane (hl.background hg a) (sane hl hy a)

/-- Continuity on waves via the linearized combination. This is why
an accepted metric is needed in `limit_feedback`. -/
theorem C_price [RawTheory] (hg : h.Accepts f .bare g)
    (hy : h.Wave y) (hp : Price (p + 10001 * f.oracle.w) y) (a) :
    Price p ((f.ops a).C (y a)) := by
  have w := hl.valid.pos
  have e := Weight.contract hl hg hy (p := p) (.of_price hl (hp.mono (by rarith [w])))
  have t := Weight.T hl (p := p) (basic_driver hl hg hy)
    ((driver_price hl.bare.warm hg.2 hy.has hp).mono (by rarith [w]))
  have e := (e.mono hl (le_add_of_nonneg_right hl.gain.le)).add hl t
  simpa using (e.price hl).apply a

theorem accepts_bare (hg : h.Accepts f l g) : h.Accepts f .bare g :=
  ⟨hg.1, fun a => hl.valid.bare_ready (hg.2 a)⟩

/-! ### Linear feedback -/

section
variable {s F s' y' F' : Air → MP i}

theorem zero_feedback : h.Feedback f 0 0 0 :=
  ⟨wave_zero hl, wave_zero hl, has_zero hl.warm,
   fun a => by rw [Pi.zero_apply, Clock.osc_zero, (hl.linearC a).map_zero,
     (hl.linearT a).map_zero, add_zero, sub_zero]⟩

theorem add_feedback (e : h.Feedback f s y F) (e' : h.Feedback f s' y' F') :
    h.Feedback f (s + s') (y + y') (F + F') := by
  refine ⟨wave_add hl e.seed e'.seed, wave_add hl e.wave e'.wave,
    has_add hl.warm e.has e'.has, fun a => ?_⟩
  simp only [Pi.add_apply, Clock.osc_add, (hl.linearC a).map_add, (hl.linearT a).map_add]
  exact (congrArg₂ (· + ·) (e.fixed a) (e'.fixed a)).trans (by abel)

variable [Axis.Theory]

theorem smul_feedback (e : h.Feedback f s y F) (c : KC) :
    h.Feedback f (c • s) (c • y) (c • F) :=
  ⟨wave_smul hl e.seed _, wave_smul hl e.wave _, has_smul hl.warm e.has _,
   fun a => by
    simp only [Pi.smul_apply, osc_smul, (hl.linearC a).map_smul, (hl.linearT a).map_smul]
    rw [← smul_add, ← smul_sub, ← e.fixed]⟩

theorem limit_feedback [RawTheory] (hg : h.Accepts f l g)
    {sn yn Fn : ℕ → Air → MP i}
    (e : ∀ n, h.Feedback f (sn n) (yn n) (Fn n))
    (cs : Convs sn s) (cy : Convs yn y) (cF : Convs Fn F) :
    h.Feedback f s y F := by
  have hy := wave_limit hl (fun n => (e n).wave) cy
  have hF := has_limit hl.warm (fun n => (e n).has) cF
  refine ⟨wave_limit hl (fun n => (e n).seed) cs, hy, hF, fun a => eq_of_price fun p => ?_⟩
  obtain ⟨n, ps, py, py', pF⟩ := ((cs p).and ((cy p).and
    ((cy (p + 10001 * f.oracle.w)).and (cF (p + f.oracle.w))))).exists
  apply (py.sub_symm.apply a).sub_trans
  change Price _ (yn n a - _)
  rw [(e n).fixed, sub_sub_sub_comm, add_sub_add_comm,
    ← (hl.linearC a).map_sub, ← (hl.linearT a).map_sub, ← Clock.osc_sub]
  exact ((ps.apply a).add
    (C_price hl (accepts_bare hl hg) (wave_sub hl (e n).wave hy) py' a)).sub
    (((Weight.oscT hl (has_sub hl.warm (e n).has hF) pF).price hl).apply a)

end

/-! ### Iteration

The update improves weights on the admissible domain (a wave space
and price threshold). Invariance of a smaller domain, using the
same threshold for the weights instead, follows from checking the
update at zero. Thus we can iterate there and use completeness.
Robustness still holds on the larger domain.
-/

structure Loop (h : Hearth i) (b : ℝ) (j : (Air → MP i) → Air → MP i) : Prop where
  start : Weight h b (j 0)
  wave {x : _} : h.Wave x → Price b x → h.Wave (j x)
  lockstep {x y : _} {p : _} : h.Wave x → Price b x → h.Wave y → Price b y →
    Weight h p (x - y) → Weight h (p + h.gain) (j x - j y)

structure Node (h : Hearth i) (b : ℝ) (y : Air → MP i) : Prop where
  wave : h.Wave y
  bound : Weight h b y

variable {b : ℝ}

theorem Node.price (hy : Node h b y) : Price b y := hy.bound.price hl

theorem Node.zero : Node h b 0 := ⟨wave_zero hl, .zero hl⟩

namespace Loop

variable {j : (Air → MP i) → Air → MP i} (r : Loop h b j)
include r

theorem next (hx : Node h b x) : Node h b (j x) := by
  refine ⟨r.wave hx.wave (hx.price hl), ?_⟩
  have e := r.lockstep hx.wave (hx.price hl) (wave_zero hl) .zero
    (by simpa using hx.bound : Weight _ b _)
  simpa using (e.mono hl (le_add_of_nonneg_right hl.gain.le)).add hl r.start

theorem nodes (hx : Node h b x) (n : ℕ) : Node h b (j^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact r.next hl ih

theorem together (hx : Node h b x) (hy : Node h b y) (n : ℕ) :
    Weight h (b + n * h.gain) (j^[n] x - j^[n] y) := by
  induction n with
  | zero =>
    simpa using hx.bound.sub hl hy.bound
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, iterate_succ_apply', iterate_succ_apply']
    have X := r.nodes hl hx n
    have Y := r.nodes hl hy n
    exact r.lockstep X.wave (X.price hl) Y.wave (Y.price hl) ih

omit r in
theorem late (b p : ℝ) : ∀ᶠ n : ℕ in atTop, p ≤ b + n * h.gain :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((p - b) / h.gain))).mono
    fun _ hn => sub_le_iff_le_add'.mp ((div_le_iff₀ hl.gain).mp hn)

theorem error (hx : Node h b x) (hy : Node h b y) (ey : j y = y) (n : ℕ) :
    Price (b + n * h.gain) (j^[n] x - y) := by
  have e := (r.together hl hx hy n).price hl
  rwa [(IsFixedPt.iterate ey n).eq] at e

theorem tends (hx : Node h b x) (hy : Node h b y) (ey : j y = y) :
    Convs (fun n => j^[n] x) y :=
  fun p => (late hl b p).mono fun n hn => (r.error hl hx hy ey n).mono hn

theorem robust (hx : h.Wave x) (px : Price b x)
    (hy : Node h b y) (ey : j y = y)
    (hp : Price p (x - j x)) : Price (p - f.oracle.w) (x - y) := by
  have hy' := hy.price hl
  apply Weight.price hl
  refine bootstrap (fun t => Weight h t (x - y)) hl.gain
    ⟨b - f.oracle.w, .of_price hl (by rw [sub_add_cancel]; exact px.sub hy')⟩ ?_
  intro t ht
  have e := r.lockstep hx px hy.wave hy' ht
  rw [ey] at e
  have a : Weight h (p - f.oracle.w) (x - j x) := .of_price hl (by rwa [sub_add_cancel])
  simpa using (a.mono hl (min_le_left _ _)).add hl (e.mono hl (min_le_right _ _))

theorem lip : PriceLip (-f.oracle.w) j {x | Node h b x} := by
  rintro x (hx : Node h b x) y (hy : Node h b y) p hp
  rw [← sub_eq_add_neg]
  have w : Weight h (p - f.oracle.w) (x - y) := .of_price hl (by rwa [sub_add_cancel])
  have e := r.lockstep hx.wave (hx.price hl) hy.wave (hy.price hl) w
  exact (e.price hl).mono (le_add_of_nonneg_right hl.gain.le)

theorem fixed [Axis.Theory] [RawTheory] :
    ∃ y, Node h b y ∧ j y = y := by
  have m := r.nodes hl (.zero hl)
  have c : PriceCauchy (fun n => j^[n] 0) := by
    refine priceCauchy_of_succ (fun p => (late hl b p).mono fun n hn => ?_)
    exact ((r.together hl (m 1) (.zero hl) n).price hl).mono hn
  obtain ⟨y, hy⟩ := c.complete
  have s : Node h b y := by
    refine ⟨wave_limit hl (fun n => (m n).wave) hy, ?_⟩
    obtain ⟨n, hn⟩ := (hy (b + f.oracle.w)).exists
    simpa using (Weight.of_price hl hn.sub_symm).add hl (m n).bound
  refine ⟨y, s, ((r.lip hl).convs m s hy).uniq ?_⟩
  simpa only [iterate_succ_apply'] using (hy.limZ.comp (tendsto_add_atTop_nat 1)).convs

end Loop

omit hl

/-! ### Bare linearization

Here the price estimate is direct from the Einstein operator. It also
gives grammar membership for the driver, by difference quotients, and
therefore permits an actual linear solve using the same grammar.
-/

theorem has_ksmul (hw : h.Warm f l) (a : h.Has x) (c : K) : h.Has (c • x) := by
  simpa only [algebraMap_smul] using has_smul hw a (algebraMap K KC c)

theorem done_zero (hw : h.Warm f l) (hg : h.Accepts f l g) : h.Done f l g 0 :=
  ⟨hg, has_zero hw, fun _ _ => Matrix.isSymm_zero, .zero⟩

theorem has_serve [HullTheory] [RawTheory] [Avg.SolverTheory]
    (hw : h.Warm f l) (hd : h.Done f l g y) : h.Has (f.serve l g y) :=
  (hot hw hd).F

theorem driver_smul [Cal.ZoomTheory] (hw : h.Warm f l)
    (hy : h.Has y) (Λ : KC) (g : Air → MF) (c : K) :
    driver Λ g (c • y) = c • driver Λ g y := by
  rw [← algebraMap_smul KC c, ← algebraMap_smul KC c]
  funext a z
  exact (EE.Spot.linDensity_linear ..).smul (algebraMap K KC c) (h := freeze (y a) z.1)
    (Cal.niceM_zoom.mpr ⟨_, ((width hw hy a).fix_fst z.1).hol z.2⟩)

variable [RawTheory]

omit [Finite i] in
theorem driver_zero (Λ : KC) (g : Air → MF) :
    driver Λ g (0 : Air → MP i) = 0 :=
  funext fun a => funext fun z => congrFun (L_zero Λ (g a)) z.2

theorem driver_sub (hw : h.Warm f l) (hx : h.Has x) (hy : h.Has y)
    (Λ : KC) (g : Air → MF) :
    driver Λ g (x - y) = driver Λ g x - driver Λ g y :=
  funext fun a => funext fun z => congrFun
    (RawTheory.L_sub ((width hw hx a).fix_fst z.1)
      ((width hw hy a).fix_fst z.1) Λ (g a)) z.2

omit [Finite i] [RawTheory] in
theorem bare_eval (v : f.oracle.Valid) (g : Air → MF) (y : Air → MP i)
    (a z) :
    f.serve .bare g y a z =
      E f.oracle.Λ (g a + freeze (y a) z.1) z.2 :=
  congrFun (v.bare ..) _

omit [Finite i] [RawTheory] in
theorem solo_eval (v : f.oracle.Valid) (g : Air → MF) (a) :
    f.serve .bare g 0 a = inert (E f.oracle.Λ (g a)) := by
  funext z
  rw [bare_eval v, Pi.zero_apply, freeze_zero, add_zero]; rfl

theorem bare_remainder {g' r} (hw : h.Warm f l)
    (d : h.Done f l g x) (d' : h.Done f l g' y)
    (hr : 100 * f.oracle.w < r) (hx : Price r x) (hy : Price r y)
    (pg : Price p (g - g')) (py : Price p (x - y)) :
    Price (p + r - 10000 * f.oracle.w)
      ((f.serve .bare g x - f.serve .bare g 0) -
        (f.serve .bare g' y - f.serve .bare g' 0) -
        driver f.oracle.Λ g (x - y)) := by
  intro a z
  simp only [Pi.sub_apply, solo_eval hw.valid, bare_eval hw.valid]
  exact E_sub_sub (patch hw.valid (d.metric.2 a) _) (patch hw.valid (d'.metric.2 a) _)
    hw.valid.lambda (((width hw d.has a).fix_fst z.1).hol _)
    (((width hw d'.has a).fix_fst z.1).hol _)
    (fun _ _ => hx a _) (fun _ _ => hy a _) hr
    (fun _ _ => pg a _) (fun _ _ => py a _)

variable [HullTheory] [Avg.SolverTheory] [Cal.ZoomTheory]

/-- Approximate by a difference quotient of bare `serve`, using
exact linearity under scaling plus `bare_remainder` for accuracy. -/
theorem has_driver (hw : h.Warm f l) (hg : h.Accepts f .bare g) (hy : h.Has y)
    (sym : ∀ a z, (y a z).IsSymm) (hp : Price p y) :
    h.Has (driver f.oracle.Λ g y) := by
  refine has_approx hw fun q => ?_
  let s := max (f.oracle.floor .bare - p) (q - 2 * p + 10000 * f.oracle.w)
  have lo : f.oracle.floor .bare ≤ s + p := sub_le_iff_le_add.mp (le_max_left ..)
  have hi : q - 2 * p + 10000 * f.oracle.w ≤ s := le_max_right ..
  have u := (Price.mon s).smul hp
  have d : h.Done f .bare g (mon s • y) :=
    ⟨hg, has_ksmul hw hy _, fun a z => (sym a z).smul (mon s), u.mono lo⟩
  have z := done_zero hw.bare hg
  refine ⟨_, has_ksmul hw (has_sub hw (has_serve hw.bare d) (has_serve hw.bare z))
    (mon (-s)), ?_⟩
  have r : 100 * f.oracle.w < s + p := by
    rarith [lo, hw.valid.floor_large .bare, hw.valid.pos]
  have e := bare_remainder (p := s + p) hw.bare d z r u .zero
    (by rw [sub_self]; exact .zero) (by rw [sub_zero]; exact u)
  rw [sub_self, sub_zero, sub_zero, driver_smul hw hy] at e
  have e' := (Price.mon (-s)).smul e
  rw [smul_sub, mon_neg, inv_smul_smul₀ (mon_pos _).ne', ← mon_neg] at e'
  exact e'.mono (by rarith [hi])

variable [Axis.Theory]
include hl

theorem wave_driver (hg : h.Accepts f .bare g) (hy : h.Wave y) (hp : Price p y) :
    h.Has (driver f.oracle.Λ g y) :=
  has_driver hl.warm hg hy.has (hl.wave_symm hy) hp

omit [RawTheory] [HullTheory] [Avg.SolverTheory] [Cal.ZoomTheory] [Axis.Theory] in
theorem driver_mean (hg : h.Accepts f .bare g) (hy : h.Wave y) (a) :
    Clock.mean (driver f.oracle.Λ g y a) = 0 :=
  basic_mean hl (basic_driver hl hg hy a)

theorem linear_loop {u} (hg : h.Accepts f .bare g) (hu : h.Has u)
    (hz : ∀ a, Clock.mean (u a) = 0) (hp : Price p u) :
    Loop h (p - f.oracle.w) (f.linearStep g u) where
  start := by
    have e := Weight.oscT hl hu (p := p - f.oracle.w)
      (by rw [sub_add_cancel]; exact hp)
    intro a
    rw [Furnace.linearStep, Pi.zero_apply, (hl.linearC a).map_zero, driver_zero,
      Pi.zero_apply, zero_sub, zero_sub, (hl.linearT a).map_neg, neg_neg,
      ← Clock.osc_of_mean_zero (hz a)]
    exact e a
  wave {y} hy py := by
    refine wave_sub hl (wave_C hl hy) ?_
    have e := wave_T hl (has_sub hl.warm (wave_driver hl hg hy py) hu)
    simpa only [Pi.sub_apply, Clock.osc_sub,
      Clock.osc_of_mean_zero (driver_mean hl hg hy _), Clock.osc_of_mean_zero (hz _)] using e
  lockstep {x y} _ hx _ hy _ w := by
    have e := Weight.contract hl hg (wave_sub hl hx hy) w
    intro a
    rw [Pi.sub_apply, Furnace.linearStep, Furnace.linearStep, sub_sub_sub_comm,
      ← (hl.linearC a).map_sub, ← (hl.linearT a).map_sub, sub_sub_sub_cancel_right]
    simpa only [driver_sub hl.warm hx.has hy.has, Pi.sub_apply] using e a

theorem linear_solve {u} (hg : h.Accepts f .bare g) (hu : h.Has u)
    (hz : ∀ a, Clock.mean (u a) = 0) (hp : Price p u) :
    let j := f.linearStep g u
    ∃ y, h.Wave y ∧ y = j y ∧ Price (p - f.oracle.w) y ∧
      Convs (fun n => j^[n] 0) y ∧ ∀ n, h.Wave (j^[n] 0) := by
  have r := linear_loop hl hg hu hz hp
  obtain ⟨y, hy, ey⟩ := r.fixed hl
  exact ⟨y, hy.wave, ey.symm, hy.price hl, r.tends hl (.zero hl) hy ey,
    fun n => (r.nodes hl (.zero hl) n).wave⟩

end

/-!
## Analyticity and linearization in an axial oscillator

We use auxiliary variables to capture analytic dependence
and apply price Schwarz directly to a finished output minus
its bare counterpart. Thus we get a linearization gain, essential
to the contraction even when the oracle itself results from
other solves.
-/

section

open ZoomCalc Raw

variable [Zoom] {i : Type}
variable {h : Hearth i} {f : Furnace i} {l : Load}

variable [Finite i]

section
open Butterfly Butterfly.Spin

/-! ### Arcs by inflation

Pull an arc back along a knob hitting a smaller disc while staying
in a fixed positive price ball. Interpolation puts the result in
the inflated tensor grammar. Removing the knob recovers an arc
criterion.
-/

def hit (r : ℝ) (u : Aux Unit) : K :=
  mon r * clip (u ())

theorem hit_price (r : ℝ) (u : Aux Unit) : Price r (hit r u) := by
  simpa [hit] using (Price.mon r).mul (clip_price (u ()))

open Polynomial in
theorem arc_k {v : K → K} (h : ∀ r, 0 < r → Arc (fun t => v (mon r * t))) :
    Arc v := by
  apply (arc_k_iff _).mpr
  intro r hr p
  have hs : 0 < r/2 := half_pos hr
  obtain ⟨P, e⟩ := (arc_k_iff _).mp (h _ hs) _ hs p
  refine ⟨P.comp (C (mon (-(r/2))) * X), fun t ht => ?_⟩
  have b := e _ (((Price.mon (-(r/2))).mul ht).mono (by rarith))
  rw [eval_comp, eval_mul, eval_C, eval_X]
  rwa [← mul_assoc, mon_neg, mul_inv_cancel₀ (mon_pos _).ne', one_mul, ← mon_neg] at b

theorem arc_recover {v : K → KC}
    (h : ∀ r, 0 < r → Puff Unit (fun u => v (hit r u))) :
    Arc v := by
  have a (r) (hr : 0 < r) : Arc (fun t => v (mon r * t)) := by
    refine ((h r hr).hol 0 (g := fun t _ => t) (fun _ => Arc.id) ?_).congr ?_
    · intro t ht
      obtain ⟨p, hp, ht⟩ := ht
      rw [disc, Set.mem_ofPred, sub_zero]
      exact ⟨p, hp, fun _ => ht⟩
    · intro t ht
      show v (mon r * clip t) = _
      rw [clip_id ht]
  exact ⟨arc_k (fun r hr => (a r hr).re), arc_k (fun r hr => (a r hr).im)⟩

variable [HullTheory]

theorem arc_recover_has {y : K → Air → MP i}
    (b : ∀ r, 0 < r → h.HasAux (Puff Unit) (fun u => y (hit r u))) :
    Arc y :=
  fun a z j k => arc_recover fun r hr =>
    tensor_slice (puff_full le_rfl).stable (h := h) (b r hr j k) (a, z)

theorem arc_recover_nice {y : K → Air → OP i}
    (b : ∀ r, 0 < r → h.NiceAux f (Puff Unit) (fun u => y (hit r u)))
    (a θ z) (hz : z ∈ f.oracle.Ω) :
    Arc (fun t => y t a (θ, z)) :=
  arc_recover fun r hr =>
    tint_slice (puff_full le_rfl).stable (b r hr) (z := (a, θ, z)) hz

theorem arc_recover_output {o : K → Output i}
    (b : ∀ r, 0 < r → h.Amplified f (Puff Unit) (fun u => o (hit r u))) :
    Output.OneArc o f.oracle.Ω where
  y := arc_recover_has (fun r hr => (b r hr).y)
  F := arc_recover_has (fun r hr => (b r hr).F)
  eff a x := arc_recover_has (y := fun t a => inert ((o t).eff a)) (fun r hr => (b r hr).eff)
    a (0, x)
  H := arc_recover_nice (fun r hr => (b r hr).H)
  J a := arc_recover_nice (y := fun t a => inert ((o t).J a)) (fun r hr => (b r hr).J) a 0
  G ℓ := arc_recover_nice (fun r hr => (b r hr).G ℓ)
  V ℓ a := arc_recover_nice (y := fun t a => inert ((o t).V ℓ a)) (fun r hr => (b r hr).V ℓ) a 0

variable [ElemTheory]

open Polynomial in
theorem puff_eval (r : ℝ) (P : Polynomial K) :
    Puff Unit (fun u => algebraMap K KC (P.eval (hit r u))) := by
  have b : Puff Unit (fun u => algebraMap K KC (hit r u)) := by
    simp only [hit, map_mul]
    exact puff_mul (full_const (puff_full le_rfl) _) (puff_clip ())
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact full_const (puff_full le_rfl) _
  | add _ _ a d =>
    simp only [eval_add, map_add]
    exact stable_add (puff_full le_rfl).stable a d
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [eval_mul, eval_X, map_mul] at ih ⊢
    exact puff_mul ih b

variable [ArcTheory]

theorem puff_mem (s : h.space.Stable) {v : Site i → K → KC}
    (a : ∀ x, Arc (v x)) (b : ∀ t ∈ delta, ∃ q, ∀ x, Price q (v x t))
    (e : ∀ t ∈ delta, h.space (fun x => v x t)) (r) (hr : 0 < r) :
    (Puff Unit).tensor h.space (fun z => v z.2 (hit r z.1)) := by
  have R : ((Puff Unit).tensor h.space).Stable := Hull.stable
  refine R.approx (f := fun _ z => v z.2 (hit r z.1)) fun _ p _ => ?_
  obtain ⟨n, t, P, ht, _, ev⟩ := ArcTheory.arc_interp a b hr p
  let term (j : Fin n) (_ : Unit) (z : Aux Unit × Site i) :=
    algebraMap K KC ((P j).eval (hit r z.1)) * v z.2 (t j)
  refine ⟨∑ j, term j, R.sum (fun j _ => ?_), fun _ _ z _ => Price.sub_symm ?_⟩
  · exact Space.tensor_of_stable (puff_full le_rfl).stable s
      (puff_eval _ _) (e _ ((ht j).high hr))
  · simpa only [Finset.sum_apply, term, Algebra.smul_def] using ev z.2 _ (hit_price r z.1)

theorem puff_has (s : h.space.Stable) {y : K → Air → MP i}
    (a : Arc y) (q : ℝ) (b : ∀ t ∈ delta, Price q (y t))
    (e : ∀ t ∈ delta, h.Has (y t)) (r) (hr : 0 < r) :
    h.HasAux (Puff Unit) (fun u => y (hit r u)) :=
  fun j k =>
    puff_mem s (v := fun z t => y t z.1 z.2 j k) (fun z => a z.1 z.2 j k)
      (fun t ht => ⟨q, fun z => (((b t ht).apply z.1).apply z.2).entry j k⟩)
      (fun t ht => e t ht j k) r hr

variable [RawTheory]

theorem puff_met (hw : h.Warm f l) {g}
    (a : Arc g) (e : ∀ t ∈ delta, h.Accepts f l (g t)) (r) (hr : 0 < r) :
    h.MetAux (Puff Unit) (fun u => g (hit r u)) :=
  puff_has hw.full.stable (y := fun t i => inert (g t i)) (fun i z => a i z.2)
    (-f.oracle.w) (fun t ht i z =>
      (patch hw.valid ((e t ht).2 i) z.2).price _ mem_disc_self)
    (fun t ht => (e t ht).1) r hr

theorem arc_finish [Avg.SolverTheory] (hw : h.Warm f l) {g y}
    (ag : Arc g) (ay : Arc y) (d : ∀ t ∈ delta, h.Done f l (g t) (y t)) :
    Output.OneArc (fun t => f.finish l (g t) (y t)) f.oracle.Ω :=
  arc_recover_output (h := h) fun r hr =>
    (amplify hw (puff_full hw.valid.pos.le) (fun u => d _ ((hit_price r u).high hr))
      (puff_met hw ag (fun t ht => (d t ht).metric) r hr)
      (puff_has hw.full.stable ay _ (fun t ht => (d t ht).price)
        (fun t ht => (d t ht).has) r hr)).1

theorem arc_solve [BoilerTheory] (hl : h.Lit f l) {k}
    (a : Arc k) (d : ∀ t ∈ delta, h.Paid f l (k t)) :
    Output.OneArc (fun t => f.solve l (k t)) f.oracle.Ω :=
  arc_recover_output (h := h) fun r hr =>
    hl.inflate (puff_full hl.valid.pos.le) (fun u => d _ ((hit_price r u).high hr))
      (puff_met hl.warm a.fst (fun t ht => (d t ht).metric) r hr)
      (puff_has hl.full.stable a.snd _ (fun t ht => (d t ht).price)
        (fun t ht => (d t ht).wave.has) r hr)

end

/-! ### Linearization -/

variable {g g' g₀ : Air → MF} {y y' : Air → MP i} {p : ℝ}

section
omit [Finite i]

theorem overlay_price (pg : Price p (g - g')) (py : Price p (y - y')) :
    Price p (overlay g y - overlay g' y') := by
  intro a z
  change Price _ ((g a z.2 + _) - (g' a z.2 + _))
  rw [add_sub_add_comm]
  exact ((pg.apply a).apply z.2).add ((py.apply a).apply z)

theorem patch_pair {r : Oracle} {a m m₀} (d : r.Ready l a m) (d₀ : r.Ready l a m₀) :
    Price (r.floor l) (m - m₀) :=
  d.price.sub_trans d₀.price.sub_symm

theorem linear_E [RawTheory] {r : Oracle} (v : r.Valid) {a m m' m₀}
    (d : r.Ready l a m) (d' : r.Ready l a m') (d₀ : r.Ready l a m₀)
    (hp : Price p (m - m')) :
    Price (p + r.floor l - 10000 * r.w) (E r.Λ m - E r.Λ m' - L r.Λ m₀ (m - m')) := by
  intro x
  have e := E_sub_sub (p := p) (Y := m - m₀) (Y' := m' - m₀)
    (patch v d₀ x) (patch v d₀ x) v.lambda
    ((d.width.hol x).sub (d₀.width.hol x))
    ((d'.width.hol x).sub (d₀.width.hol x))
    (priceOn_of_price (patch_pair d d₀)) (priceOn_of_price (patch_pair d' d₀))
    (by rarith [v.floor_large l, v.pos])
    (by rw [sub_self]; exact .zero)
    (by rw [sub_sub_sub_cancel_right]; exact priceOn_of_price hp)
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, add_sub_cancel, add_sub_cancel] at e

end

theorem overlay_has (hw : h.Warm f l) (d : h.Done f l g y) :
    h.Has (overlay g y) :=
  has_add hw (x := fun a => inert (g a)) d.metric.1 d.has

omit [Finite i] in
theorem overlay_symm (d : h.Done f l g y) (a z) : (overlay g y a z).IsSymm :=
  ((d.metric.2 a).symm z.2).add (d.symm a z)

/-- Arc control on grammar-admissible inputs lets us use
the analytic Lipschitz criterion in the metric variable. -/
theorem schwarz [ArcTheory] (hw : h.Warm f l)
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (φ : (Air → MP i) → B)
    (bound : ∀ {g y}, h.Done f l g y → Price (2 * f.oracle.floor l) (φ (overlay g y)))
    (arc : ∀ {g y}, Arc y → (∀ t ∈ delta, h.Done f l g (y t)) →
      Arc (fun t => φ (overlay g (y t)))) :
    PriceLip (f.oracle.floor l) φ {x | ∃ g y, h.Done f l g y ∧ overlay g y = x} := by
  have e : f.oracle.floor l = 2 * f.oracle.floor l - f.oracle.floor l := by rarith
  rw [e]
  apply priceLip_of_line
  · rintro _ ⟨_, _, d, rfl⟩
    exact bound d
  rintro _ ⟨g, y, d, rfl⟩ _ ⟨g', y', d', rfl⟩ s _ hp
  let v := mon (-s) • (overlay g y - overlay g' y')
  have good (t) (ht : t ∈ delta) : h.Done f l g' (y' + t • v) := by
    refine ⟨d'.metric, has_add hw d'.has ?_, ?_, d'.price.add ?_⟩
    · exact has_ksmul hw (has_ksmul hw
        (has_sub hw (overlay_has hw d) (overlay_has hw d')) _) _
    · exact fun a z => (d'.symm a z).add
        ((((overlay_symm d a z).sub (overlay_symm d' a z)).smul (mon (-s))).smul t)
    · exact ((High.price ht).smul ((Price.mon (-s)).smul hp)).mono (by rarith)
  have line (t : K) : overlay g' y' + t • v = overlay g' (y' + t • v) :=
    funext fun _ => add_assoc ..
  refine ⟨fun t ht => ⟨_, _, good t ht, (line t).symm⟩, ?_⟩
  change Arc (fun t => φ (overlay g' y' + t • v))
  simp only [line]
  exact arc (fun a z => (Arc.const _).add (.smul .id (.const (v a z)))) good

theorem serve_bound (hw : h.Warm f l) (d : h.Done f l g y) :
    Price (2 * f.oracle.floor l) (f.serve l g y - f.serve .bare g y) := by
  intro a z
  rw [Pi.sub_apply, Pi.sub_apply, bare_eval hw.valid]
  exact (excess hw.valid (ready hw d a z.1) (budget_twice hw.valid l)).1 z.2

omit [Finite i] in
theorem light_bare (v : f.oracle.Valid) (a θ z) :
    f.light .bare g y a (θ, z) = Score.Q (g a + freeze (y a) θ) z :=
  congrFun (v.ray ..) _

theorem light_bound (hw : h.Warm f l) (d : h.Done f l g y) (a θ z)
    (hz : z ∈ f.oracle.Ω) :
    Price (2 * f.oracle.floor l) (f.light l g y a (θ, z) - f.light .bare g y a (θ, z)) := by
  rw [light_bare hw.valid]
  exact (excess hw.valid (ready hw d a θ) (budget_twice hw.valid l)).2 _ hz

variable [HullTheory] [ElemTheory] [Avg.SolverTheory] [RawTheory] [ArcTheory]
variable (hw : h.Warm f l) (d : h.Done f l g y) (d' : h.Done f l g' y')
include hw d d'

/-- Gain for the load residual: itself of price at least twice the
floor; analytic over variations priced down to the floor. -/
theorem jump_F (hp : Price p (overlay g y - overlay g' y')) :
    Price (p + f.oracle.floor l)
      (f.serve l g y - f.serve l g' y' - (f.serve .bare g y - f.serve .bare g' y')) := by
  rw [sub_sub_sub_comm]
  intro a z
  exact (schwarz hw
    (fun v => f.oracle.serve l a (freeze (v a) z.1) z.2 -
      f.oracle.serve .bare a (freeze (v a) z.1) z.2)
    (fun dm => serve_bound hw dm a z)
    (fun ay dm => ((arc_finish hw (.const _) ay dm).F a z).sub
      ((arc_finish hw.bare (.const _) ay (fun t ht => hw.done_bare (dm t ht))).F a z))
    ) (overlay g y) ⟨_, _, d, rfl⟩ (overlay g' y') ⟨_, _, d', rfl⟩ p hp

theorem jump_H (hp : Price p (overlay g y - overlay g' y')) (a θ z)
    (hz : z ∈ f.oracle.Ω) :
    Price (p + f.oracle.floor l)
      (f.light l g y a (θ, z) - f.light l g' y' a (θ, z) -
        (f.light .bare g y a (θ, z) - f.light .bare g' y' a (θ, z))) := by
  rw [sub_sub_sub_comm]
  exact (schwarz hw
    (fun v => f.oracle.light l a (freeze (v a) θ) z -
      f.oracle.light .bare a (freeze (v a) θ) z)
    (fun dm => light_bound hw dm a θ z hz)
    (fun ay dm => ((arc_finish hw (.const _) ay dm).H a θ z hz).sub
      ((arc_finish hw.bare (.const _) ay (fun t ht => hw.done_bare (dm t ht))).H a θ z hz))
    ) (overlay g y) ⟨_, _, d, rfl⟩ (overlay g' y') ⟨_, _, d', rfl⟩ p hp

theorem linearization (d₀ : ∀ a, f.oracle.Ready l a (g₀ a))
    (hp : Price p (overlay g y - overlay g' y')) :
    Price (p + f.oracle.floor l - 10000 * f.oracle.w)
      (f.serve l g y - f.serve l g' y' - driver f.oracle.Λ g₀ (overlay g y - overlay g' y')) := by
  apply ((jump_F hw d d' hp).mono (by rarith [hw.valid.pos])).sub_trans
  intro a z
  simp only [Pi.sub_apply, bare_eval hw.valid]
  exact linear_E hw.valid (ready hw d a z.1) (ready hw d' a z.1) (d₀ a)
    (fun x => hp a (z.1, x)) z.2

theorem serve_lip (hp : Price p (overlay g y - overlay g' y')) :
    Price (p - 10000 * f.oracle.w) (f.serve l g y - f.serve l g' y') := by
  have e := (jump_F hw d d' hp).mono
    (show p - 10000 * f.oracle.w ≤ _ by rarith [hw.valid.pos, hw.valid.floor_pos l])
  have e' : Price (p - 10000 * f.oracle.w) (f.serve .bare g y - f.serve .bare g' y') := by
    intro a z
    simp only [Pi.sub_apply, bare_eval hw.valid]
    exact lip_E hw.valid (ready hw d a z.1) (ready hw d' a z.1)
      (fun x => hp a (z.1, x)) z.2
  simpa using e.add e'

theorem stability_finish (pg : Price p (g - g')) (py : Price p (y - y')) :
    (f.finish l g y).Close f.oracle.Ω (p - 10110 * f.oracle.w) (f.finish l g' y') := by
  have pos := hw.valid.pos
  have hp := overlay_price pg py
  refine (transfer hw d hw d' (pg.mono (by rarith [pos])) (py.mono (by rarith [pos]))
    (serve_lip hw d d' hp) ?_).mono (by rarith)
  rintro a ⟨θ, z⟩ hz
  have e := jump_H hw d d' hp a θ z hz
  rw [light_bare hw.valid, light_bare hw.valid] at e
  have e' := hw.valid.lip_Q (hw.valid.bare_ready (ready hw d a θ))
    (hw.valid.bare_ready (ready hw d' a θ)) (fun x => hp a (θ, x)) z hz
  have est := (e.mono (by rarith [pos, hw.valid.floor_pos l])).add e'
  rw [Pi.sub_apply, sub_add_cancel] at est
  exact est.mono (by rarith [pos])

def net (f : Furnace i) (l : Load) (g : Air → MF) (y : Air → MP i) :=
  f.serve l g y - f.serve .bare g 0

/-- Subtract the bare response at the original metric. Then the linear
term when comparing only needs the difference of oscillations.
Thus for zero-mean oscillations it vanishes on averaging; the
effective density correction enjoys a gain. -/
theorem net_sub (pg : Price p (g - g')) (py : Price p (y - y')) :
    Price (p + f.oracle.floor l - 10000 * f.oracle.w)
      (net f l g y - net f l g' y' - driver f.oracle.Λ g (y - y')) := by
  have e := (bare_remainder hw d d'
    (by rarith [hw.valid.floor_large l, hw.valid.pos]) d.price d'.price pg py)
  have s := jump_F hw d d' (overlay_price pg py)
  unfold net
  rw [sub_sub_sub_comm]
  rw [sub_sub_sub_comm] at e
  have v := (s.mono (by rarith [hw.valid.pos])).add e
  rwa [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at v

omit d' [ArcTheory] [ElemTheory] in
theorem has_net : h.Has (net f l g y) :=
  has_sub hw (has_serve hw d) (has_serve hw.bare (done_zero hw.bare (hw.done_bare d).metric))

omit d d' [ArcTheory] [Avg.SolverTheory] [HullTheory] [ElemTheory] [RawTheory] in
theorem net_mean (g : Air → MF) (y : Air → MP i) (a) :
    Clock.mean (net f l g y a) = (f.finish l g y).rebate f.oracle.Λ g a := by
  rw [net, Pi.sub_apply, solo_eval hw.valid, Clock.mean_sub, Clock.mean_inert]
  rfl

theorem rebate_finish [Cal.ZoomTheory] (pg : Price p (g - g')) (py : Price p (y - y'))
    (m : ∀ a, Clock.mean (y a) = 0) (m' : ∀ a, Clock.mean (y' a) = 0) :
    Price (p + f.oracle.floor l - 10000 * f.oracle.w)
      ((f.finish l g y).rebate f.oracle.Λ g - (f.finish l g' y').rebate f.oracle.Λ g') := by
  have hsub := has_sub hw d.has d'.has
  have hf := has_sub hw (has_sub hw (has_net hw d) (has_net hw d'))
    (has_driver hw (hw.done_bare d).metric hsub
      (fun a z => (d.symm a z).sub (d'.symm a z)) py)
  intro a
  have z : Clock.mean (driver f.oracle.Λ g (y - y') a) = 0 := by
    rw [driver, RawTheory.clockMean_lin (width hw hsub a), Pi.sub_apply, Clock.mean_sub,
      m, m', sub_self, L_zero]
  have e := mean_price (width hw hf a).lifts ((net_sub hw d d' pg py).apply a)
  rwa [Pi.sub_apply, Pi.sub_apply, Clock.mean_sub, Clock.mean_sub, net_mean hw,
    net_mean hw, z, sub_zero] at e

end

/-!
## The axial era solver

Finish the proof of `BoilerTheory` and `AfterTheory` (ADS dann).

* A weighted contraction for the metric oscillations, using the
  linearization gain from Schwarz plus the contraction for the linear
  operator. We take its fixed point. In particular, we have robustness
  with error measured in the ordinary price.
* Inflate the solve by induction on the iteration and passage
  to limit, using the error bounds.
* Cost of changing inputs (or toggling the load) via robustness,
  followed by comparing the fields in the finishing procedure.
-/

section
open ZoomCalc Raw Function

section Iteration

variable [Zoom] {i : Type} [Finite i] {h : Hearth i} {f : Furnace i} {l : Load}
variable {k k' : Fuel i} {y : Air → MP i} {p : ℝ}

theorem stage_eq (n) : f.stage l k n = (f.step l k)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Furnace.stage_next, ih, iterate_succ_apply']

variable (hl : h.Lit f l)
include hl

theorem initial (k : Fuel i) : f.step l k 0 = k.2 := by
  funext a
  have s : f.serve l k.1 0 a = inert (f.oracle.serve l a (k.1 a)) := by
    funext z
    rw [Furnace.serve, Pi.zero_apply, freeze_zero, add_zero]
    rfl
  rw [Furnace.step, Pi.zero_apply, (hl.linearC a).map_zero, s, Clock.osc_inert,
    (hl.linearT a).map_zero, add_zero, sub_zero]

variable [Axis.Theory] [HullTheory] [Avg.SolverTheory] [RawTheory] [Cal.ZoomTheory]
  [ElemTheory] [ArcTheory]

variable (paid : h.Paid f l k)
include paid

/-- For two oscillations, the difference of densities agrees with
the driver up to a high price. Paying for T on this discrepancy
is easy in weights; what remains is exactly the plan's contraction. -/
theorem contraction : Loop h (f.oracle.floor l) (f.step l k) where
  start := by rw [initial hl]; exact .of_price hl paid.price
  wave {y} hy py :=
    wave_sub hl (wave_add hl paid.wave (wave_C hl hy))
      (wave_T hl (has_serve hl.warm (hl.done paid.metric hy py)))
  lockstep {y y' p} hy py hy' py' w := by
    have d := hl.done paid.metric hy py
    have d' := hl.done paid.metric hy' py'
    have hg := accepts_bare hl paid.metric
    have s := wave_sub hl hy hy'
    have e : overlay k.1 y - overlay k.1 y' = y - y' :=
      funext fun _ => add_sub_add_left_eq_sub ..
    have lip := linearization hl.warm d d' paid.metric.2 (p := p)
      (by rw [e]; exact w.price hl)
    rw [e] at lip
    have hard := has_sub hl.warm
      (has_sub hl.warm (has_serve hl.warm d) (has_serve hl.warm d'))
      (wave_driver hl hg s (w.price hl))
    have both := (Weight.contract hl hg s w).sub hl
      (Weight.oscT hl hard (lip.mono
        (by rarith [hl.valid.floor_large l, hl.valid.pos, hl.le])))
    intro a
    specialize both a
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      Clock.osc_sub, Clock.osc_of_mean_zero (driver_mean hl hg s a),
      Clock.osc_sub, (hl.linearT a).map_sub, sub_sub_sub_cancel_right,
      (hl.linearT a).map_sub, (hl.linearC a).map_sub] at both
    rw [Pi.sub_apply, Furnace.step, Furnace.step, sub_sub_sub_comm,
      add_sub_add_left_eq_sub]
    exact both

theorem result :
    Node h (f.oracle.floor l) (f.solve l k).y ∧
    f.step l k (f.solve l k).y = (f.solve l k).y ∧
    Convs (f.stage l k) (f.solve l k).y := by
  have r := contraction hl paid
  obtain ⟨y, hy, ey⟩ := r.fixed hl
  have c : Convs (f.stage l k) y := by
    rw [funext stage_eq]
    exact r.tends hl (.zero hl) hy ey
  have e := (Classical.epsilon_spec (p := Convs (f.stage l k)) ⟨_, c⟩).uniq c
  rw [Furnace.solve_y, e]
  exact ⟨hy, ey, c⟩

theorem stage (n) : Node h (f.oracle.floor l) (f.stage l k n) := by
  rw [stage_eq]
  exact (contraction hl paid).nodes hl (.zero hl) n

theorem stage_error (n : ℕ) :
    Price (f.oracle.floor l + n * h.gain) (f.stage l k n - (f.solve l k).y) := by
  rw [stage_eq]
  exact (contraction hl paid).error hl (.zero hl)
    (result hl paid).1 (result hl paid).2.1 n

theorem done : h.Done f l k.1 (f.solve l k).y :=
  hl.done paid.metric (result hl paid).1.wave ((result hl paid).1.price hl)

theorem success : h.Hot f l k.1 (f.solve l k) := by
  rw [Furnace.solve_finish]
  exact hot hl.warm (done hl paid)

theorem robust (hy : h.Wave y) (py : Price (f.oracle.floor l) y)
    (e : Price p (y - f.step l k y)) :
    Price (p - f.oracle.w) (y - (f.solve l k).y) :=
  (contraction hl paid).robust hl hy py (result hl paid).1 (result hl paid).2.1 e

theorem ticket : h.Ticket f l k (f.solve l k) := by
  have v := success hl paid
  have r := result hl paid
  have s (p) (hp : Price (p + f.oracle.w) k.2) : Price p (f.solve l k).y := by
    have e : Price (p + f.oracle.w) (0 - f.step l k 0) := by
      rw [initial hl]; exact Price.zero.sub hp
    simpa only [sub_zero, add_sub_cancel_right] using
      (robust hl paid (wave_zero hl) .zero e).sub_symm
  refine
    { graded := ⟨r.1.wave, v.F, v.eff, v.H, v.J, v.G, v.V⟩
      feedback := ⟨paid.wave, r.1.wave, v.F, fun a => ?_⟩
      ready := v.ready
      y_price := s
      heat := fun hp => v.heat (s _ hp)
      pass := v.pass }
  rw [Furnace.solve_F]
  exact congrFun r.2.1.symm a

theorem orbit (hy : h.Wave y) (py : Price (f.oracle.floor l + f.oracle.w) y) :
    let v := fun n => (f.step l k)^[n] y
    (∀ n, h.Wave (v n) ∧ Price (f.oracle.floor l) (v n)) ∧ Convs v (f.solve l k).y := by
  have r := contraction hl paid
  have s : Node h _ y := ⟨hy, .of_price hl py⟩
  exact ⟨fun n => ⟨(r.nodes hl s n).wave, (r.nodes hl s n).price hl⟩,
    r.tends hl s (result hl paid).1 (result hl paid).2.1⟩

omit paid

/-! ### Inflation -/

/-- At every stage, propagate the inflation using amplification
of the finish step and membership after C and T. Pass to the
limit using the error bound uniform in fuel. -/
theorem inflate {ρ : Type} [Finite ρ] {R : Space (Aux ρ)} {u : Aux ρ → Fuel i}
    (hr : R.Full f.oracle.w) (hu : ∀ t, h.Paid f l (u t))
    (hm : h.MetAux R (fun t => (u t).1)) (hs : h.HasAux R (fun t => (u t).2)) :
    h.Amplified f R (fun t => f.solve l (u t)) := by
  have s : (R.tensor h.space).Stable := Hull.stable
  have e (n) : h.HasAux R (fun t => f.stage l (u t) n) := by
    induction n with
    | zero =>
      simp only [Furnace.stage_zero]
      exact matrix_zero s
    | succ n ih =>
      have d (t) :=
        hl.done (hu t).metric (stage hl (hu t) n).wave ((stage hl (hu t) n).price hl)
      have t := (hl.amp hr).T (amplify hl.warm hr d hm ih).1.F
      have c := (hl.amp hr).C ih
      simp only [(stage hl (hu _) n).wave.osc] at c
      simp only [Furnace.stage_next]
      exact matrix_sub s (matrix_add s hs c) t
  rw [funext (fun t => f.solve_finish l (u t))]
  refine (amplify hl.warm hr (fun t => done hl (hu t)) hm ?_).1
  refine matrix_approx s fun p => ?_
  obtain ⟨n, hn⟩ := (Loop.late hl (f.oracle.floor l) p).exists
  exact ⟨_, e n, fun z => ((stage_error hl (hu z.1) n).mono hn) z.2.1 z.2.2⟩

/-! ### Stability of the solve -/

include paid

theorem change_of_finish {l'} (hl' : h.Lit f l') (paid' : h.Paid f l' k')
    (d' : h.Done f l' k'.1 (f.solve l k).y)
    (seed : Price p (k.2 - k'.2))
    (e : (f.solve l k).Close f.oracle.Ω p (f.finish l' k'.1 (f.solve l k).y)) :
    (f.solve l k).Close f.oracle.Ω (p - 20000 * f.oracle.w) (f.solve l' k') := by
  have pos := hl.valid.pos
  -- Test the old oscillatory solution as a candidate for the new load.
  have err : Price (p - f.oracle.w) ((f.solve l k).y - f.step l' k' (f.solve l k).y) := by
    have u := has_sub hl.warm (success hl paid).F (hot hl'.warm d').F
    have T := (Weight.oscT hl u (p := p - f.oracle.w)
      (by rw [sub_add_cancel]; exact e.F)).price hl
    intro a
    replace T := T.apply a
    rw [Pi.sub_apply, Clock.osc_sub, (hl.linearT a).map_sub] at T
    rw [Pi.sub_apply, (ticket hl paid).feedback.fixed, Furnace.step, sub_sub_sub_comm,
      add_sub_add_right_eq_sub]
    exact ((seed.apply a).mono (by rarith [pos])).sub T
  have y := robust hl' paid' (result hl paid).1.wave d'.price err
  apply (e.mono (by rarith [pos])).trans
  rw [f.solve_finish l' k']
  exact (stability_finish hl'.warm d' (done hl' paid')
    (by rw [sub_self]; exact .zero) y).mono (by rarith [pos])

theorem toggle (hl' : h.Lit f l.prev) :
    (f.solve l k).Close f.oracle.Ω (f.oracle.cost l - 10^5 * f.oracle.w)
      (f.solve l.prev k) := by
  refine (change_of_finish hl paid hl' (hl.paid_prev paid)
    (hl.warm.done_prev (done hl paid)) (by rw [sub_self]; exact .zero)
    (p := f.oracle.cost l - 110 * f.oracle.w) ?_).mono (by rarith [hl.valid.pos])
  nth_rw 1 [f.solve_finish l k]
  exact toggle_finish hl.warm (done hl paid) hl'.warm

theorem compare (paid' : h.Paid f l k') (hp : Price p (k - k')) :
    (f.solve l k).Close f.oracle.Ω (p - 40000 * f.oracle.w) (f.solve l k') := by
  have pos := hl.valid.pos
  have d' := hl.done paid'.metric (result hl paid).1.wave (done hl paid).price
  refine (change_of_finish hl paid hl paid' d'
    (p := p - 10110 * f.oracle.w) (hp.2.mono (by rarith [pos])) ?_).mono (by rarith [pos])
  nth_rw 1 [f.solve_finish l k]
  exact stability_finish hl.warm (done hl paid) d' hp.1 (by rw [sub_self]; exact .zero)

theorem rebate (paid' : h.Paid f l k') (hp : Price p (k - k')) :
    Price (p + f.oracle.floor l - 10^5 * f.oracle.w)
      ((f.solve l k).rebate f.oracle.Λ k.1 - (f.solve l k').rebate f.oracle.Λ k'.1) := by
  rw [f.solve_finish l k, f.solve_finish l k']
  have pos := hl.valid.pos
  exact (rebate_finish hl.warm (done hl paid) (done hl paid')
    (hp.1.mono (by rarith [pos])) (compare hl paid paid' hp).y
    (result hl paid).1.wave.mean (result hl paid').1.wave.mean).mono (by rarith [pos])

end Iteration

/-! ### The two APIs -/

public theorem boiler [Axis.Theory] [HullTheory] [Avg.SolverTheory] [RawTheory]
    [Cal.ZoomTheory] [ElemTheory] [ArcTheory] : BoilerTheory where
  ticket hl := fun hp => ticket hl hp
  inflate hl := inflate hl
  converges hl := fun hp => (result hl hp).2.2
  stage_wave hl := fun hp n => (stage hl hp n).wave
  stage_price hl := fun hp n => (stage hl hp n).price hl
  robust hl := fun hp => robust hl hp
  anchor hl := fun hp => (success hl hp).close (done hl hp).price (budget hl.valid _)
  stability hl := fun hp => fun hp' e => (compare hl hp hp' e).mono (by rarith [hl.valid.pos])
  rebate hl := fun hp => rebate hl hp
  toggle hl hl' := fun hp => fun _ he => (toggle hl hp hl').mono (by rarith [he])
  zero_feedback hl := zero_feedback hl
  add_feedback hl := add_feedback hl
  smul_feedback hl := smul_feedback hl
  limit_feedback hl := fun hg => limit_feedback hl hg

public theorem aftermath [Axis.Theory] [HullTheory] [Avg.SolverTheory] [RawTheory]
    [Cal.ZoomTheory] [ElemTheory] [ArcTheory] [BoilerTheory] : AfterTheory where
  hot hw := fun d => hot hw d
  steam_finish hw := fun hr d m s => (amplify hw hr d m s).1
  stability_finish hw := fun d => fun d' pg py => (stability_finish hw d d' pg py).mono
    (by rarith [hw.valid.pos])
  toggle_finish hw := fun d hw' => (toggle_finish hw d hw').mono (by rarith [hw.valid.pos])
  toggle_solve hl hl' := fun hp => toggle hl hp hl'
  orbit_solve hl := fun hp => orbit hl hp
  arc_finish hw := arc_finish hw
  arc_solve hl := arc_solve hl
  linearization hw := fun d => fun d' g p =>
    (linearization hw d d' g p).mono (by rarith [hw.valid.pos])
  has_driver hw := has_driver hw
  linear_solve hl := linear_solve hl

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.Boiler.boiler
  SmoothBranching.ADS.Ext.D.E.Engine.Boiler.aftermath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Boiler
