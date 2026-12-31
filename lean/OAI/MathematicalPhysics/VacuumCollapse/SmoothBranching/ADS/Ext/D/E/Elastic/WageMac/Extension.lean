module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticWageMacFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor.Wallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Extension to joint profiles

For axial reduction (F D5/8). This file:
* Ticket launch prescription.
* Missing responses on joint profiles (`Net`).
* Full responses on joint profiles (`Revenue`).

Working from separated operations we extend both responses and all
the linear, aperture, pricing and regularity information needed to
run the compact solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

/-!
# Paying with launch tickets

For each mode on one intercept slot of the layout, the needed trace
on the ray section is supplied by a *ticket* (the finite stencil
of the compact transaction expansion). Here we enable its use over
the whole extended profile system with passive variables, periods,
variation parameters and samples.

A ticket is almost the identity inclusion into one polarization component;
the rest is a small differential polynomial with polynomial (active-variable)
coefficients. It respects:
* the profile spaces and price,
* visibility under change of variation parameters,
* linearity including through table sums,
* simultaneous liftability and slow dependence.

In particular, even though the coefficient knobs may know the passive
parameters, no new active width is lost.
-/

section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Tensor Taylor ScopeGlass Stencil Place.Voltage Engine.Aurora Filter Function
open scoped Matrix

/-- Composition, elaborating the lifts before matching the resulting function. -/
@[elab_without_expected_type]
theorem pull {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T] {U : Set A}
    {f : B → C} {g : A → B} (hf : Lifts f) (hg : LiftsOn g U) :
    LiftsOn (fun x => f (g x)) U :=
  hg.post hf

/-! ## Profiles through active derivatives -/

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
    {n : Node b.page} {i : Leg n.kind} {p : PS a} {f : YT → KC} {q : ℝ}

abbrev FitsY {a : Atlas b} (n : Node b.page) (i : Leg n.kind) := Fit ((layout a n).Y i)

abbrev FitsX {a : Atlas b} (n : Node b.page) := Fit (layout a n).X

abbrev atTV {X : Type} (f : X × TV → KC) (t : TV) : X → KC := fun x => f (x, t)

theorem width (a : Atlas b) (n : Node b.page) :
    max (layout a n).widths.x (layout a n).widths.b ≤ b.i 50 := by
  have w := widths (shift n)
  exact (max_le (le_add_of_nonneg_right w.clock.le) le_rfl).trans
    (w.narrow.trans w.budget).le

theorem FitsY.hol (hf : FitsY n i p f) (t y) :
    Hol (atTV f t) (disc (b.i 50) y) :=
  (hf.hol_y t y).mono (fun _ hz => (mem_disc.mp hz).mono (width a n))

theorem FitsX.hol {g} (hg : FitsX n p g) (t x) :
    Hol (atTV g t) (disc (b.i 50) x) :=
  (hg.hol_x t x).mono (fun _ hz => (mem_disc.mp hz).mono (width a n))

def jet (f : YT → KC) (l : List (Fin 2)) (z : YT) :=
  partsD (atTV f z.2) z.1 l

omit [Request] [Design] [Forecast] in
theorem jet_cons (f j l z) :
    jet f (j::l) z = difZ (atTV (jet f l) z.2) z.1 (Pi.single j 1) :=
  rfl

private theorem shrinkY {y y' : Y2} {t}
    (hd : Price (b.i 50) (y - y'))
    (hy' : ((layout a n).Y i).fits p (y', t)) :
    ((layout a n).Y i).fits p (y, t) := by
  refine ⟨fun j => ?_, trivial⟩
  dsimp only
  rw [← sub_add_sub_cancel _ (y' j)]
  refine .add ((hd.apply j).mono ?_) (hy'.1 j)
  have w := widths (shift n)
  fin_cases j
  · exact (w.py_lt.trans (w.pulse.trans w.budget)).le
  · exact (w.pulse.trans w.budget).le

section Jet

variable [TransferTheory] [FilterTheory]

theorem lift_jet {J J' : Type} [Reps J J'] {p : J → PS a} {f : J → YT → KC}
    (hf : ∀ j, FitsY n i (p j) (f j))
    (lf : Lifts (uncurry f)) {z : J → YT} (lz : Lifts z) (l) :
    Lifts (fun j => jet (f j) l (z j)) :=
  lifts_partsD (f := fun j => atTV (f j) (z j).2)
    (fun j => (hf j).hol _ _)
    (pull lf (.pair (.fst .id) (.pair (.snd .id) (pull lz.snd (.fst .id)))))
    lz.fst l

variable [ArcTheory]

theorem FitsY.for_jet (hf : FitsY n i p f) (l) : FitsY n i p (jet f l) := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
    constructor
    · exact lift_jet (f := fun _ => f) (fun _ => hf) (pull hf.lift (.snd .id)) .id _
    · intro z hz
      apply ArcTheory.arc_of_limZ _
        (fun t _ => (((ih.hol (z t).2 (z t).1).at_disc mem_disc_self).hasDifZ _).limZ)
      exact .of_forall fun s => .smul (.const _) (.sub (ih.arc
        ⟨fun k => ⟨(hz.1 k).1.add (.const _), fun t ht => by
          simp only [Pi.add_apply, add_sub_add_right_eq_sub]
          exact (hz.1 k).2 t ht⟩, hz.2⟩)
        (ih.arc hz))
    · rintro ⟨y, t⟩ ⟨y', t'⟩ ⟨rfl, h⟩
      rw [jet_cons, jet_cons]
      have e : atTV (jet f l) t = atTV (jet f l) t' :=
        funext fun _ => ih.tie ⟨rfl, h⟩
      simp only [e]
    · rintro ⟨y, t⟩
      contrapose!
      intro h
      rw [jet_cons]
      suffices e : atTV (jet f l) t =ᶠ[nhdsZ y] fun _ => 0 by
        simpa only [difZ_const] using difZ_congr e (Pi.single j 1)
      filter_upwards [eventually_high_nhdsZ (b.i 50)] with y' hy'
      by_contra hne
      exact h (shrinkY hy'.price.sub_symm (ih.supp hne))

theorem FitsY.price_jet (hf : FitsY n i p f) (pf : Price q f) (l) :
    Price (q - l.length * b.i 50) (jet f l) := by
  induction l with
  | nil => simpa only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
  | cons j l ih =>
    intro z
    rw [jet_cons]
    have v : Price 0 (Pi.single j 1 : Y2) := price_pi_iff.mpr fun k => by
      rw [Pi.single_apply]
      split <;> [exact .one; exact .zero]
    convert ((hf.for_jet l).hol z.2 z.1).price_difZ_disc
      (fun y _ => ih.apply (y, z.2)) mem_disc_self v using 1
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub, add_zero]

end Jet

/-! ## Slow dependence under differentiation -/

/-- The closure input for polynomial approximation on the cup. -/
def Diet (b : Book) : Prop :=
  ∀ {f : ℕ → b.cup.set → KC} {g : b.cup.set → KC},
    (∀ n, Delicious (f n)) → (∀ t, Convs (fun n => f n t) (g t)) → Delicious g

namespace Diet

variable (d : Diet b)
include d

/-- Differentiate a pointwise-slow family of holomorphic functions. -/
theorem dif [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : b.cup.set → A → KC} {x : A}
    (hf : ∀ t, HolAt (f t) x) (slow : ∀ y, Delicious (fun t => f t y)) (v : A) :
    Delicious (fun t => difZ (f t) x v) := by
  obtain ⟨s, hs⟩ := exists_seq_tendsto (puncturedZ (0 : K))
  apply d _ (fun t => (((hf t).hasDifZ v).limZ.comp hs).convs)
  intro j
  have sub : Delicious (fun t => f t (x + s j • v) - f t x) := by
    simp only [sub_eq_add_neg]
    exact (slow _).add (slow _).neg
  simp only [Algebra.smul_def]
  exact Delicious.mul (Trolley.const (KC.ofK (s j)⁻¹)) sub

theorem jet_slow [TransferTheory] [FilterTheory] [ArcTheory]
    {p : b.cup.set → PS a} {f : b.cup.set → YT → KC}
    (hf : ∀ t, FitsY n i (p t) (f t)) (slow : ∀ z, Delicious (fun t => f t z))
    (l) (z) :
    Delicious (fun t => jet (f t) l z) := by
  induction l generalizing z with
  | nil => exact slow _
  | cons j l ih =>
    exact d.dif
      (fun t => (((hf t).for_jet l).hol z.2 z.1).at_disc mem_disc_self)
      (fun y => ih (y, z.2)) _

end Diet

/-! ## Applying a ticket -/

variable (t : Ticket) (n : Node b.page) (p : PS a) (i : Leg n.kind)

abbrev stage := a.scene p.1.cell n p.1.cash

abbrev line := a.rail p.1.cell (n.ray i) (p.1.pay n p.2)

abbrev knob := (line n p i).knows (stage n p) Rung.freq

abbrev overhead (y : Y2) := (line n p i).atRef (stage n p) y

def tweak (α β : Fin 2) (f : YT → KC) (z : YT) :=
  t.spark Rung.freq (stage n p) (line n p i) α (atTV f z.2) z.1 β

theorem tweak_eq (α β f z) :
    tweak t n p i α β f z = (if α = β then f z else 0) +
      KC.ofK a.lamp.τ *
        (t α β).eval (knob n p i) (overhead n p i z.1) (fun l => jet f l z) :=
  rfl

theorem tweak_see (p') (hp : p.1 = p'.1) (hk : knob n p i = knob n p' i) (α β) :
    tweak t n p i α β = tweak t n p' i α β := by
  have oh : overhead n p i = overhead n p' i := by
    rcases p with ⟨s, r⟩
    rcases p' with ⟨s', r'⟩
    cases hp
    rfl
  funext f z
  rw [tweak_eq, tweak_eq, hk, oh]

variable {p n i}

/-- Common to arc, slow, lifts. -/
private theorem tweak_map (α β)
    {J : Type} {p : J → PS a} {z : J → YT} {f : J → YT → KC}
    (P : (J → KC) → Prop)
    (const : ∀ c, P (fun _ => c))
    (add : ∀ {g h}, P g → P h → P (fun j => g j + h j))
    (mul : ∀ {g h}, P g → P h → P (fun j => g j * h j))
    (k : ∀ v, P (fun j => knob n (p j) i v))
    (o : ∀ v, P (fun j => overhead n (p j) i (z j).1 v))
    (hf : ∀ l, P (fun j => jet (f j) l (z j))) :
    P (fun j => tweak t n (p j) i α β (f j) (z j)) := by
  simp only [tweak_eq]
  apply add
  · split
    · exact hf []
    · exact const _
  apply mul (const _)
  unfold Stencil.Rule.eval
  induction (t α β : List Ticket.Term) with
  | nil => exact const _
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add (mul ?_ (hf _)) ih
    clear ih
    induction u.2 using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval₂_C]
      exact const _
    | add _ _ h h' =>
      simp only [MvPolynomial.eval₂_add]
      exact add h h'
    | mul_X _ v h =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      apply mul h
      cases v with
      | inl v => exact k _
      | inr v => exact o _

theorem overhead_arc {y : K → Y2} (hy : Arc y) (v) :
    Arc (fun r => overhead n p i (y r) v) := by
  fin_cases v
  · exact (hy.apply 1).add (.const _)
  · exact (hy.apply 0).add (.const _)
  · exact .const _

section

variable {J J' : Type} [Reps J J'] {p : J → PS a}

theorem overhead_lifts {y : J → Y2}
    (hr : Lifts (fun j => (stage n (p j)).sRef))
    (hk : ∀ v, Lifts (fun j => knob n (p j) i v))
    (hy : Lifts y) (v) :
    Lifts (fun j => overhead n (p j) i (y j) v) := by
  have c : Lifts (fun j => (line n (p j) i).cost) := by
    simp only [Taylor.Rail.cost, div_eq_mul_inv]
    exact (((hk .z).pow 2).add ((hk .x).pow 2)).mul (.const _)
  have t' : Lifts (fun j => (line n (p j) i).tilt (stage n (p j))) :=
    (hk .z).sub ((.const (a.lamp.τ ^ 3) : Lifts _).mul c)
  fin_cases v
  · exact (hy.apply 1).add (t'.mul hr)
  · exact (hy.apply 0).add ((hk .x).mul hr)
  · exact hr

variable [TransferTheory] [FilterTheory]

theorem tweak_lifts (α β)
    {f : J → YT → KC} {z : J → YT}
    (hr : Lifts (fun j => (stage n (p j)).sRef))
    (hk : ∀ v, Lifts (fun j => knob n (p j) i v))
    (hf : ∀ j, FitsY n i (p j) (f j))
    (lf : Lifts (uncurry f)) (lz : Lifts z) :
    Lifts (fun j => tweak t n (p j) i α β (f j) (z j)) :=
  tweak_map t _ _ Lifts (fun _ => .const _) LiftsOn.add LiftsOn.mul
    (fun v => (hk v).ofK)
    (fun v => (overhead_lifts hr hk lz.fst v).ofK)
    (lift_jet hf lf lz)

end

section

variable [TransferTheory] [FilterTheory] [ArcTheory]

set_option backward.isDefEq.respectTransparency.types false in
theorem FitsY.tweak (hf : FitsY n i p f) (α β) :
    FitsY n i p (tweak t n p i α β f) where
  lift := tweak_lifts t α β (.const _) (fun _ => .const _) (fun _ => hf)
    (pull hf.lift (.snd .id)) .id
  arc {z} hz := tweak_map t _ _ Arc Arc.const Arc.add Arc.mul (fun _ => .const _)
    (fun _ => (overhead_arc (arc_pi_iff.mpr fun j => (hz.1 j).1) _).ofK)
    (fun l => (hf.for_jet l).arc hz)
  tie {z z'} hz := by
    have e : z.1 = z'.1 := hz.1
    rw [tweak_eq, tweak_eq, e, hf.tie hz, funext (fun l => (hf.for_jet l).tie hz)]
  supp {z} := by
    contrapose!
    intro hz
    have e : (fun l => jet f l z) = 0 :=
      funext fun l => by_contradiction fun h => hz ((hf.for_jet l).supp h)
    have fz : f z = 0 := congrFun e []
    rw [tweak_eq, e, fz, ite_self, zero_add]
    apply mul_eq_zero_of_right
    simp [Stencil.Rule.eval]

theorem tweak_slow (d : Diet b) (α β)
    {p : b.cup.set → PS a} {f : b.cup.set → YT → KC}
    (hp : (tracks a).plot p)
    (hk : ∀ v, Delicious (fun j => knob n (p j) i v))
    (hf : ∀ j, FitsY n i (p j) (f j))
    (slow : ∀ z, Delicious (fun j => f j z)) (z) :
    Delicious (fun j => tweak t n (p j) i α β (f j) z) := by
  obtain ⟨s, _, _, rfl⟩ := hp
  exact tweak_map t _ _ Delicious Trolley.const Trolley.add Delicious.mul hk
    (fun v => Trolley.const (overhead n (s, 0) i z.1 v)) (fun l => d.jet_slow hf slow l z)

end

/-! ### Slot linearity -/

variable (n p i)

private theorem tweak_cap (α β) (z) :
    Endcap (fun g => (if α = β then g [] else 0) +
      KC.ofK a.lamp.τ * (t α β).eval (knob n p i) (overhead n p i z) g) :=
  .plus ((Endcap.get []).cond _) (.mul _ ((t α β).eval_cap _ _))

theorem tweak_mul (α β) (f : YT → KC) (c : KC) (z) :
    tweak t n p i α β (c • f) z = c * tweak t n p i α β f z := by
  have e : (fun l => jet (c • f) l z) = fun l => c * jet f l z :=
    funext fun l => partsD_cmul (atTV f z.2) z.1 c l
  rw [tweak_eq, e]
  exact (tweak_cap t n p i α β z.1).cmul c (fun l => jet f l z)

theorem tweak_tab [TransferTheory] [FilterTheory] [ArcTheory]
    [GenericTheory] [IntegrationTheory]
    (α β) {J J' : Type} [Reps J J'] [Tabular J] {f : J → YT → KC}
    (lf : Lifts (uncurry f)) (hf : ∀ j, FitsY n i p (f j)) (z) :
    tweak t n p i α β (fun y => ∫ᶻ j, f j y ∂tabZ J) z =
      ∫ᶻ j, tweak t n p i α β (f j) z ∂tabZ J := by
  have e : (fun l => jet (fun y => ∫ᶻ j, f j y ∂tabZ J) l z) =
      fun l => ∫ᶻ j, jet (f j) l z ∂tabZ J :=
    funext fun l => partsD_tab (fun j => (hf j).hol z.2 z.1)
      (pull lf (.pair (.fst .id) (.pair (.snd .id) (.const _)))) l
  rw [tweak_eq, e]
  exact (tweak_cap t n p i α β z.1).tab (fun j l => jet (f j) l z)

/-! ### Ticket prices -/

theorem fpos (b : Book) : 0 < b.f := by eprice [b.yr.pos]

theorem dpos (b : Book) : 0 < b.d := by eprice [fpos b]

theorem ipos21 (b : Book) : 0 < b.i 21 := by eprice [fpos b]

theorem ipos (b : Book) : 0 < b.i 50 := by eprice [fpos b]

theorem cpay21 (b : Book) : (c 16 : ℝ) * b.i 21 ≤ b.i 50 := by eprice [fpos b]

theorem cpay (b : Book) : (c 16 : ℝ) * b.i 50 ≤ 0.01 * b.d := by eprice [fpos b]

theorem cstrict (b : Book) {C : ℕ} (h : C ≤ c 16) :
    (C : ℝ) * b.i 50 < b.d :=
  lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (ipos b).le).trans (cpay b)) (by linarith only [dpos b])

open MvPolynomial in
omit [Request] [Design] [Forecast] in
private theorem price_coeff {σ : Type} (P : MvPolynomial σ ℂ) (x : σ → KC)
    {d : ℝ} {m : ℕ} (hd : 0 ≤ d) (hx : ∀ i ∈ P.vars, Price (-d) (x i))
    (hm : P.totalDegree ≤ m) :
    Price (-(m * d)) (eval₂ KC.complex x P) := by
  rw [eval₂_eq]
  refine .sum fun j hj => ((Price.complex _).mul
    (.prod (fun i hi => (hx i ((mem_vars_iff_mem_support i).mpr ⟨_, hj, hi⟩)).pow (j i)))).mono ?_
  rw [zero_add, ← Finset.sum_mul, ← Nat.cast_sum, mul_neg]
  gcongr
  exact (le_totalDegree hj).trans hm

omit [Request] [Design] [Forecast] in
private theorem price_rule {α σ : Type} (r : List (α × MvPolynomial (σ ⊕ Fin 3) ℂ))
    (w : σ → K) (x : X3) (g : α → KC) {m : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ e ∈ r, (∀ i ∈ e.2.vars, Price (-d) (Sum.elim w x i)) ∧
      e.2.totalDegree ≤ m ∧ Price q (g e.1)) :
    Price (-(m * d) + q) (Stencil.Rule.eval r w x g) := by
  induction r with
  | nil => exact .zero
  | cons e l ih =>
    obtain ⟨hv, hm, hp⟩ := h e List.mem_cons_self
    unfold Stencil.Rule.eval
    rw [List.map_cons, List.sum_cons]
    exact ((price_coeff _ _ hd (fun i hi => (hv i hi).ofK) hm).mul hp).add
      (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

section

variable [FrameTheory]

/-- Assumptions for price at one parameter. -/
structure Quote : Prop where
  read : Reading b (stage n p) (line n p i)
  mark : Price 0 ((layout a n).mark i p)
  ref : Price 0 (stage n p).sRef
  fee : t.fee ≤ c 16

namespace Quote

variable {t n p i} (r : Quote t n p i)
include r

theorem head {z : YT} (hz : ((layout a n).Y i).fits p z) :
    Price 0 (overhead n p i z.1) := by
  have w := widths (shift n)
  have zy : Price 0 z.1 :=
    price_pi_iff.mpr fun j => by
      rw [← sub_add_cancel (z.1 j) ((layout a n).mark i p j)]
      refine .add ((hz.1 j).mono ?_) (r.mark.apply j)
      fin_cases j
      · exact w.py.le
      · exact (w.py.trans w.py_lt).le
  have narrow := ((w.py.trans w.py_lt).trans w.pulse).le
  rw [price_pi_iff]
  intro v
  fin_cases v
  · exact (zy.apply 1).add ((r.read.tilt.mul r.ref).mono (by simpa using narrow))
  · exact (zy.apply 0).add ((r.read.x.mul r.ref).mono (by simp))
  · exact r.ref

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem error (hf : FitsY n i p f) (pf : Price q f) (α β z) :
    Price (q + 0.1 * b.d)
      (tweak t n p i α β f z - (if α = β then f z else 0)) := by
  by_cases hz : ((layout a n).Y i).fits p z
  case neg =>
    have h : f z = 0 := by_contradiction fun h => hz (hf.supp h)
    have h' : tweak t n p i α β f z = 0 :=
      by_contradiction fun h => hz ((hf.tweak t α β).supp h)
    rw [h, h', ite_self, sub_zero]
    exact .zero
  rw [tweak_eq, add_sub_cancel_left]
  have tau : Price (b.d / 5) a.lamp.τ := r.read.sound.tau.price
  refine (tau.ofK.mul (price_rule (m := c 16) (q := q - c 16 * b.i 50)
    _ _ _ _ (ipos b).le ?_)).mono ?_
  · intro e he
    obtain ⟨hl, hdeg, hg⟩ := t.bound (a := α) (b := β) he
    refine ⟨?_, hdeg.trans r.fee, ((hf.price_jet pf e.1).apply z).mono ?_⟩
    · rintro (v|j) hv
      · have vt : toll v ≤ t.fee := by
          cases v
          · exact hg _ hv
          all_goals exact t.fee_pos
        exact (r.read.knows v).mono (neg_le_neg
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (vt.trans r.fee))
            (ipos21 b).le).trans (cpay21 b)))
      · exact ((r.head hz).apply j).mono (neg_nonpos.mpr (ipos b).le)
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hl.trans r.fee)) (ipos b).le) _
  · linarith only [cpay b, dpos b]

theorem price (hf : FitsY n i p f) (pf : Price q f) (α β z) :
    Price q (tweak t n p i α β f z) := by
  have d := dpos b
  rw [← sub_add_cancel (tweak t n p i α β f z) (if α = β then f z else 0)]
  refine ((r.error hf pf α β z).mono (le_add_of_nonneg_right (by positivity))).add ?_
  split <;> [exact pf.apply z; exact .zero]

end Quote

end

/-! ### Issuing the launch -/

def back (z : KV 4) : YT :=
  (![z 0, z 1] + (layout a n).mark i p, ![z 2, z 3])

/-- Ticketed primary trace issued for an intercept profile. -/
def issue (α : Fin 2) (f : YT → KC) : Spark :=
  fun z β => tweak t n p i α β f (back n p i z)

/-- Evaluating the launch on a booth. -/
abbrev atRay (z : Booth) :=
  tuple a p.1.cell (n.ray i) (Atlas.tile z.1) (z.2 0) (z.2 1)

abbrev score (z : Booth) := a.scores p.1.cell (n.ray i) z

theorem back_ray (z : Booth) :
    back n p i (atRay n p i z) = score n p i z := by
  apply Prod.ext
  · funext j
    fin_cases j
    · exact sub_add_cancel _ _
    · simp [score, Atlas.scores, back, atRay, tuple, row, Engine.Aurora.slope, vert,
        Atlas.tile, layout]
  · funext j
    fin_cases j <;> rfl

theorem issue_ray (α f z β) :
    issue t n p i α f (atRay n p i z) β = tweak t n p i α β f (score n p i z) := by
  simp only [issue, back_ray]

theorem issue_spark (α f z) :
    issue t n p i α f (atRay n p i z) =
      t.spark Rung.freq (stage n p) (line n p i) α (atTV f z.2)
        ((line n p i).Y (stage n p) z.1) :=
  funext (issue_ray t n p i α f z)

theorem issue_see (p') (hp : p.1 = p'.1) (hk : knob n p i = knob n p' i) (α) :
    issue t n p i α = issue t n p' i α := by
  rcases p with ⟨s, r⟩
  rcases p' with ⟨s', r'⟩
  cases hp
  funext f z β
  unfold issue
  rw [tweak_see t n (s, r) i (s, r') rfl hk]
  rfl

theorem issue_smul (α f) (c : KC) :
    issue t n p i α (c • f) = c • issue t n p i α f :=
  funext fun _ => funext fun _ => tweak_mul ..

variable {p n i}

theorem back_lifts {J J' : Type} [Reps J J'] {p : J → PS a} {z : J → KV 4}
    (hm : Lifts (fun j => (layout a n).mark i (p j))) (hz : Lifts z) :
    Lifts (fun j => back n (p j) i (z j)) := by
  refine .pair (.add (.pi ?_) hm) (.pi ?_)
  · intro k; fin_cases k
    · exact hz.apply 0
    · exact hz.apply 1
  · intro k; fin_cases k
    · exact hz.apply 2
    · exact hz.apply 3

theorem back_period {v u} (h : b.DeckT v u) (z) :
    ((layout a n).Y i).tests.tie
      (back n p i (z + ![0, 0, u, v])) (back n p i z) := by
  constructor
  · change (back ..).1 = _
    simp [back]
  · change b.DeckT _ _
    simpa [back]

theorem back_support (z)
    (h : ((layout a n).Y i).fits p (back n p i z)) :
    Price (b.py (n.date.val + 0.2)) (z 0) ∧
    Price (b.pp (n.date.val + 0.2) + b.clock) (z 1) := by
  constructor
  · simpa only [back, Pi.add_apply, add_sub_cancel_right] using! h.1 0
  · simpa only [back, Pi.add_apply, add_sub_cancel_right] using! h.1 1

abbrev atDay (n : Node b.page) := Engine.Aurora.Widths.day b (n.date.val + 0.2)

theorem back_walk {z : K → KV 4} {z₀} (hz : Arc z)
    (hm : Set.MapsTo z delta (box ((atDay n).spark b) z₀)) :
    ((layout a n).Y i).tests.walk (fun t => back n p i (z t)) := by
  have h (k) : (Tests.discK ((atDay n).spark b k)).walk (fun t => z t k) := by
    refine ⟨hz.apply k, fun t ht => ?_⟩
    rw [← box_eq (hm zero_mem_delta)] at hm
    exact mem_box.mp (hm ht) k
  have h' (k) (u) :
      (Tests.discK ((atDay n).spark b k)).walk (fun t => z t k + u) :=
    ⟨(h k).1.add (.const _), fun t ht => by
      rw [add_sub_add_right_eq_sub]; exact (h k).2 t ht⟩
  constructor
  · intro j; fin_cases j
    · exact h' 0 ((layout a n).mark i p 0)
    · exact h' 1 ((layout a n).mark i p 1)
  · intro j; fin_cases j
    · exact h 2
    · exact h 3

variable [TransferTheory] [FilterTheory]

theorem issue_lifts {J J' : Type} [Reps J J'] {p : J → PS a}
    {f : J → YT → KC} {z : J → KV 4} (α)
    (hr : Lifts (fun j => (stage n (p j)).sRef))
    (hk : ∀ v, Lifts (fun j => knob n (p j) i v))
    (hm : Lifts (fun j => (layout a n).mark i (p j)))
    (hf : ∀ j, FitsY n i (p j) (f j))
    (lf : Lifts (uncurry f)) (lz : Lifts z) :
    Lifts (fun j => issue t n (p j) i α (f j) (z j)) :=
  .pi fun _ => tweak_lifts t _ _ hr hk hf lf (back_lifts hm lz)

theorem FitsY.launch_lift (hf : FitsY n i p f) (α) :
    Lifts (issue t n p i α f) :=
  issue_lifts t _ (.const _) (fun _ => .const _) (.const _) (fun _ => hf)
    (pull hf.lift (.snd .id)) .id

variable [ArcTheory]

theorem FitsY.launch_shape (hf : FitsY n i p f) (α) :
    Spark.Shape b (b.py (n.date.val + 0.2)) (b.pp (n.date.val + 0.2)) (atDay n)
      0 (issue t n p i α f) where
  hol z₀ := by
    rw [Spark.slow_off]
    exact fun _ hz hm => arc_pi_iff.mpr fun β =>
      (hf.tweak t α β).arc (back_walk hz hm)
  support z hz := by
    obtain ⟨β, hβ⟩ : ∃ β, issue t n p i α f z β ≠ 0 :=
      not_forall.mp (fun h => hz (funext h))
    exact back_support z ((hf.tweak t α β).supp hβ)
  period z _ _ h := funext fun β => (hf.tweak t α β).tie (back_period h z)

theorem issue_slow (d : Diet b)
    {p : b.cup.set → PS a} {f : b.cup.set → YT → KC}
    (hp : (tracks a).plot p)
    (hk : ∀ v, Delicious (fun j => knob n (p j) i v))
    (hf : ∀ j, FitsY n i (p j) (f j))
    (slow : ∀ z, Delicious (fun j => f j z)) (α z β) :
    Delicious (fun j => issue t n (p j) i α (f j) z β) := by
  have hp' := hp
  obtain ⟨s, _, _, rfl⟩ := hp'
  exact tweak_slow t d α β hp hk hf slow (back n (s, 0) i z)

theorem Quote.price_issue [FrameTheory] {t : Ticket} (r : Quote t n p i)
    (hf : FitsY n i p f) (pf : Price q f) (α) :
    Price q (issue t n p i α f) :=
  price_pi_iff.mpr fun z => price_pi_iff.mpr fun β => r.price hf pf α β (back n p i z)

theorem issue_tab [GenericTheory] [IntegrationTheory]
    (α) {J J' : Type} [Reps J J'] [Tabular J] {f : J → YT → KC}
    (lf : Lifts (uncurry f)) (hf : ∀ j, FitsY n i p (f j)) :
    issue t n p i α (fun y => ∫ᶻ j, f j y ∂tabZ J) =
      fun z => ∫ᶻ j, issue t n p i α (f j) z ∂tabZ J := by
  funext z β
  rw [integralZ_apply]
  exact tweak_tab t n p i α β lf hf _

end

/-!
# The joint missing-response net

The compact system's open-slot residual is made of two terms.
The first is the tensor extension of a missing-leg response of
a wedge; the second is the extension in a debt and an open leg.
The output is to have exactly the same slot type as the debt.

We build it here starting at the separated profiles; each response
is naturally a *vacancy* (one leg still to be inserted). Thus we
fill that leg by its profile itself before tensor extension. Use
the extension theory for this and for the resulting operator's
structural, linear and price bounds. The sparsity mechanism will
also enable the patchwise solve.
-/

section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Tensor

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b} {n : Node b.page}
    {U : Set (Session a)} {p : PS a} {q : ℝ}

abbrev Word := Part → Fin 2
abbrev Spot := XT × YT

abbrev tap (b : Book) := 100 * b.i 1

theorem tap_cost (b : Book) : tap b ≤ b.i 11 / 100 := by eprice [fpos b]

theorem tap_many (b : Book) : tap b * dims.order ≤ b.i 11 / 100 := by
  simp only [dims, Rung.order, Nat.cast_mul]
  eprice [fpos b]

theorem entropy (b : Book) : b.i 11 / 100 ≤ b.d / 100 := by eprice [fpos b]

abbrev Setup (a : Atlas b) (n : Node b.page) :=
  Tensor.Setup (layout a n) (tap b)

def till (U : Set (Session a)) : Set (PS a) := {p | p.1 ∈ U}

theorem wallet (n : Node b.page) (lift : Lifts (· ∈ U)) :
    Wallet (layout a n).tests (till U) where
  lift := pull lift (.fst .id)
  plots := by rintro _ ⟨_, _, _, rfl⟩ _ _ h; exact h

namespace OK

variable {x : Pairing a n}

theorem fw (h : OK n U x) (p) (e α) :
    Fit ((layout a n).W e) p (x.1 e α p) :=
  (h.1.1 e α).fit p

theorem fk (h : OK n U x) (p) (i α β) :
    Fit ((layout a n).M i) p (x.2 i α β p) :=
  (h.2.1 i α β).fit p

end OK

theorem pw {x : Pairing a n} (h : Price q x) (p) (e α) :
    Price q (x.1 e α p) := h.1 e α p

theorem pk {x : Pairing a n} (h : Price q x) (p) (i α β) :
    Price q (x.2 i α β p) := h.2 i α β p

structure Net (a : Atlas b) (n : Node b.page) where
  askW : Edge n.kind → Word → Part → Fin 2 → PS a → XT → KernelW dims
  askK : Leg n.kind → Fin 2 → Fin 2 → PS a → XT → (XT → KC) → KC

namespace Net

variable (v : Net a n)

def rowW (e : Edge n.kind) (α : Word) (d : Part) (c : Fin 2) (p : PS a) (z : Spot) :
    KernelW dims :=
  fun f => v.askW e α d c p z.1 f * f d z.2

def rowK (i : Leg n.kind) (β c : Fin 2) (p : PS a) (z : Spot) : KernelK :=
  fun f g => v.askK i β c p z.1 g * f z.2

def miss (x : Pairing a n) : Due a n :=
  fun i α c p z =>
    (∑ e, ∑ o : Word, if dims.On e i ∧ o (dims.part i) = α then
      extW (layout a n) p e (v.rowW e o (dims.part i) c p z) (x.1 e o p)
      else 0) +
    ∑ β, extK (layout a n) p i (v.rowK i β c p z) (x.2 i α β p)

variable {x : Pairing a n}

theorem mask (hx : OK n U x) (hp : p.1 ∉ U) (i α c) :
    v.miss x i α c p = 0 := by
  funext z
  simp [miss, hx.1.2 _ _ _ hp, hx.2.2 _ _ _ _ hp]

theorem cling (i) (hg : x.2 i = 0) (hw : ∀ e, dims.On e i → x.1 e = 0) :
    v.miss x i = 0 := by
  funext α c p z
  simp [miss, hg]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun o _ => ?_
  split
  · rename_i h
    simp [hw e h.1]
  · rfl

structure Clean (U : Set (Session a)) : Prop where
  setup : Setup a n
  lift : Lifts (· ∈ U)
  wedge (e o d c) : ActionW (layout a n) (till U) e (v.rowW e o d c)
  debt (i β c) : ActionK (layout a n) (till U) i (v.rowK i β c)
  formW (e o d c) :
    TidyW (layout a n) (till U) e ((layout a n).M (dims.hit e d)) (v.rowW e o d c)
  formK (i β c) : TidyK (layout a n) (till U) i ((layout a n).M i) (v.rowK i β c)

namespace Clean

variable {v} (h : v.Clean U)
include h

theorem sw (hp : p.1 ∈ U) (e o d c z) :
    SoundW (layout a n) p e (v.rowW e o d c p z) :=
  (h.wedge ..).sound hp z

theorem sk (hp : p.1 ∈ U) (i β c z) :
    SoundK (layout a n) p i (v.rowK i β c p z) :=
  (h.debt ..).sound hp z

variable [Tensor.Theory] [GenericTheory]

theorem add {y} (hx : OK n U x) (hy : OK n U y) :
    v.miss (x + y) = v.miss x + v.miss y := by
  funext i α c p z
  simp only [Pi.add_apply]
  by_cases hp : p.1 ∈ U
  · simp only [miss, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      fun e o d => (h.sw hp e o d c z).ext_add h.setup (hx.fw p e o) (hy.fw p e o),
      fun β => (h.sk hp i β c z).ext_add h.setup (hx.fk p i α β) (hy.fk p i α β),
      ite_add_zero, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  · simp [v.mask hx hp, v.mask hy hp, v.mask (hx.add hy) hp]

omit [Request] [Design] [Forecast] h [Tensor.Theory] [GenericTheory] in
theorem comfy_summation {P X P' X' ι : Type} [Reps P P'] [Reps X X'] [Fintype ι]
    {s : Tracks P} {t : Box P X} {f : P → X → ι → KC}
    (hf : ∀ i, Comfy s t (fun p x => f p x i)) :
    Comfy s t (fun p x => ∑ i, f p x i) := by
  convert Comfy.sum Finset.univ (fun i _ => hf i) using 1
  funext p x
  simp only [Finset.sum_apply]

theorem clings [IntegrationTheory] : Clings U v.miss where
  add := h.add
  cling _ := v.cling
  ok hx := by
    constructor
    · intro i α c
      unfold miss
      have plus {f g} (hf : Comfy (layout a n).tests ((layout a n).M i) f)
          (hg : Comfy (layout a n).tests ((layout a n).M i) g) :
          Comfy (layout a n).tests ((layout a n).M i) (fun p x => f p x + g p x) :=
        hf.add hg
      refine plus (comfy_summation fun e => comfy_summation fun o => ?_)
        (comfy_summation fun β => ?_)
      · split
        · rename_i he
          have hw := (h.wedge e o (dims.part i) c).comfy h.setup (wallet n h.lift)
            (h.formW ..) (hx.1.1 e o) (hx.1.2 e o)
          rw [show dims.hit e (dims.part i) = i from he.1] at hw
          exact hw
        · exact Comfy.zero
      · exact (h.debt ..).comfy h.setup (wallet n h.lift) (h.formK ..)
          (hx.2.1 i α β) (hx.2.2 i α β)
    · exact fun _ _ _ _ hp => v.mask hx hp ..

end Clean

structure Fast (U : Set (Session a)) (gain : ℝ) : Prop where
  w {p e f} : p.1 ∈ U → Fits (layout a n) p e f → Price 0 f →
    ∀ o d c X, Price gain (v.askW e o d c p X f)
  k {p g q} : p.1 ∈ U → FitsX n p g → Price q g →
    ∀ i β c X, Price (q + gain) (v.askK i β c p X g)

structure Close (v' : Net a n) (U : Set (Session a)) (gain : ℝ) : Prop where
  w {p e f} : p.1 ∈ U → Fits (layout a n) p e f → Price 0 f →
    ∀ o d c X, Price gain (v.askW e o d c p X f - v'.askW e o d c p X f)
  k {p g q} : p.1 ∈ U → FitsX n p g → Price q g →
    ∀ i β c X, Price (q + gain) (v.askK i β c p X g - v'.askK i β c p X g)

namespace Clean

variable [Tensor.Theory] [GenericTheory]
variable {v} (h : v.Clean U) {gain : ℝ}
include h

theorem price (hx : OK n U x) (px : Price q x) (hf : v.Fast U gain) :
    Price (q + gain - b.i 11 / 100) (v.miss x) := by
  intro i α c p z
  by_cases hp : p.1 ∈ U
  case neg =>
    rw [v.mask hx hp]
    exact .zero
  refine .add (.sum fun e _ => .sum fun o _ => ?_) (.sum fun β _ => ?_)
  · split
    · refine ((h.sw hp ..).price h.setup (hx.fw p e o) (pw px _ _ _) ?_).mono
        (sub_le_sub_left (tap_many b) (q + gain))
      intro f hf' pf
      exact ((hf.w hp hf' pf ..).mul ((pf.apply _).apply _)).mono (add_zero _).ge
    · exact .zero
  · refine ((h.sk hp ..).price h.setup (hx.fk p i α β) (pk px _ _ _ _) ?_).mono
      (sub_le_sub_left (tap_cost b) (q + gain))
    intro f g _ hg pf pg
    exact ((hf.k hp hg pg ..).mul (pf.apply _)).mono (add_zero _).ge

theorem diff {v'} (h' : v'.Clean U) (hx : OK n U x) (px : Price q x)
    (hc : v.Close v' U gain) :
    Price (q + gain - b.i 11 / 100) (v.miss x - v'.miss x) := by
  intro i α c p z
  simp only [Pi.sub_apply]
  by_cases hp : p.1 ∈ U
  case neg =>
    rw [v.mask hx hp, v'.mask hx hp, sub_self]
    exact .zero
  simp only [miss, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine .add (.sum fun e _ => .sum fun o _ => ?_) (.sum fun β _ => ?_)
  · split
    · refine ((h.sw hp ..).price_diff h.setup (h'.sw hp ..) (hx.fw p e o)
        (pw px p e o) ?_).mono (sub_le_sub_left (tap_many b) (q + gain))
      intro f hf pf
      rw [rowW, rowW, ← sub_mul]
      exact ((hc.w hp hf pf ..).mul ((pf.apply _).apply _)).mono (add_zero _).ge
    · exact .sub .zero .zero
  · refine ((h.sk hp ..).price_diff h.setup (h'.sk hp ..) (hx.fk p i α β)
      (pk px p i α β) ?_).mono (sub_le_sub_left (tap_cost b) (q + gain))
    intro f g _ hg pf pg
    rw [rowK, rowK, ← sub_mul]
    exact ((hc.k hp hg pg ..).mul (pf.apply _)).mono (add_zero _).ge

end Clean

theorem Clean.vanish [Tensor.Theory]
    {v : Net a n} (h : v.Clean U) {w} (hw : SpanOK n U w)
    (hf : White n w)
    (hz : ∀ p : PS a, p.1 ∈ U → ∀ e, dims.Feature e →
      ∀ f, Fits (layout a n) p e f → ∀ d c X, v.askW e 0 d c p X f = 0) :
    v.miss (w, 0) = 0 := by
  funext i α c p z
  by_cases hp : p.1 ∈ U
  case neg => rw [v.mask ⟨hw, .zero⟩ hp]; rfl
  simp [miss]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun o _ => ?_
  split
  swap
  · rfl
  by_cases hwo : w e o = 0
  · simp [hwo]
  obtain ⟨he, rfl⟩ := hf _ _ hwo
  obtain ⟨_, had⟩ := h.setup.samplers
  have := had.neBot
  have fit := (hw.1 e 0).fit p
  obtain ⟨s, hs⟩ := (had.fitW fit).exists
  rw [(h.sw hp ..).formula h.setup fit hs]
  exact tabInt_zero fun j => by rw [rowW, hz p hp e he _ (s.fits e p j), zero_mul, mul_zero]

end Net

/-! ## Coupon sampling -/

omit [Request] [Design] [Forecast] [Zoom] in
@[elab_without_expected_type]
theorem pick {I R X T A S : Type} [Reps I R] [Countable I] [Nonempty I] [DiscreteZ I]
    [Reps X T] [Reps A S] {U : Set A} {j : A → I} {f : I → A → X}
    (hj : LiftsOn j U) (hf : ∀ i, LiftsOn (f i) U) :
    LiftsOn (fun z => f (j z) z) U := by
  refine .glue (fun i z => j z = i) (fun i => (hj.eq (.const i)).detect)
    (fun z _ => ⟨_, rfl⟩) fun i => ?_
  exact ((hf i).mono (fun _ h => h.1)).congr fun z h => by rw [h.2]

abbrev Roll (a : Atlas b) (n : Node b.page) := Sampler (layout a n)

open Filter

variable (s : Roll a n)

structure Match (x : Pairing a n) : Prop where
  card : Price (-tap b) (tabCard s.J)
  w (p e o) : SampW s p e (x.1 e o p)
  k (p i α β) : SampK s p i (x.2 i α β p)

theorem many {x} (hx : OK n U x) {u : Filter (Roll a n)} (h : Adequate (tap b) u) :
    ∀ᶠ s in u, Match s x := by
  have w : ∀ᶠ s in u, ∀ e o p, SampW s p e (x.1 e o p) :=
    eventually_all.mpr fun e => eventually_all.mpr fun o => h.comfyW (hx.1.1 e o)
  have k : ∀ᶠ s in u, ∀ i α β p, SampK s p i (x.2 i α β p) :=
    eventually_all.mpr fun i => eventually_all.mpr fun α =>
      eventually_all.mpr fun β => h.comfyK (hx.2.1 i α β)
  filter_upwards [h.card, w, k] with s hc hw hk
  exact ⟨hc, fun p e o => hw e o p, fun p i α β => hk i α β p⟩

theorem matching [Tensor.Theory] (st : Setup a n) {x} (hx : OK n U x) :
    ∃ s, Match s x :=
  let ⟨_, h⟩ := st.samplers
  have := h.neBot
  (many hx h).exists

abbrev Band : Tablet := Tablet.of (Fin 2 × s.J)

theorem Match.band_card {s : Roll a n} {x} (h : Match s x) :
    Price (-tap b) (tabCard (Band s)) := by
  change Price _ (tabCard (Fin 2 × s.J))
  rw [tabCard_prod, tabCard_fin]
  exact ((Price.natCast 2).mul h.card).mono (zero_add _).ge

theorem band_ne : Nonempty (Band s) := ⟨(0, s.nonempty.some)⟩

omit [Forecast] [Zoom] in
def hue {A : Type} (j : Part → Fin 2 × A) : Word := fun d => (j d).1

omit [Forecast] [Zoom] in
def key {A : Type} (j : Part → Fin 2 × A) : Part → A := fun d => (j d).2

omit [Forecast] [Zoom] in
def fold {A : Type} (o : Word) (j : Part → A) : Part → Fin 2 × A :=
  fun d => (o d, j d)

/-- Wedge coupon weight: sample of the span coefficient. -/
def rate (w : Sw a n) (e : Edge n.kind) (p : PS a) (j : Part → Band s) : KC :=
  w e (hue j) p (s.nodes e p (key j))

/-- Debt coupon as an open-leg slice. -/
def slice (g : Due a n) (i : Leg n.kind) (β : Fin 2) (p : PS a)
    (j : Band s) (X : XT) : KC :=
  g i j.1 β p (X, s.node i p j.2)

variable {J R : Type} [Reps J R]

theorem rate_lift {w} (hw : SpanOK n U w) (e)
    {p : J → PS a} {j : J → Part → Band s}
    (hp : Lifts p) (hj : Lifts j) : Lifts (fun z => rate s w e (p z) (j z)) := by
  have lf : Lifts (fun z => hue (j z)) := .pi fun d => (hj.apply d).fst
  have lg : Lifts (fun z => key (j z)) := .pi fun d => (hj.apply d).snd
  exact pick lf (fun o => pull (hw.1 e o).lift (hp.pair (s.lift_nodes e hp lg)))

theorem rate_slow (st : Setup a n) {w} (hw : SpanOK n U w) (e j)
    {p} (hp : (tracks a).plot p) : Delicious (fun z => rate s w e (p z) j) :=
  s.slowW st (hw.1 ..) _ hp

theorem slice_lift {g} (hg : OpenOK n U g) (i β)
    {p : J → PS a} {j : J → Band s} {X : J → XT}
    (hp : Lifts p) (hj : Lifts j) (hx : Lifts X) :
    Lifts (fun z => slice s g i β (p z) (j z) (X z)) :=
  pick hj.fst (fun α => pull (hg.1 i α β).lift
    (hp.pair (hx.pair (s.lift_at i hp hj.snd))))

theorem slice_comfy (st : Setup a n) {g} (hg : OpenOK n U g) (i β j) :
    Comfy (tracks a) (layout a n).X (fun p => slice s g i β p j) :=
  s.slice st (hg.1 i j.1 β) j.2

section Fold

variable [GenericTheory]
variable {X T : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup T] [Module ℝ T] [Reps X T] [RepsCart X T]

open Function

theorem band_sum (F : Band s → X) (g : Fin 2 → s.J → X) (lg : ∀ α, Lifts (g α))
    (eq : ∀ α j, g α j = F (α, j)) :
    (∑ α, ∫ᶻ j, g α j ∂tabZ _) = ∫ᶻ j, F j ∂tabZ _ := by
  have lift : Lifts (uncurry g) :=
    pick (.fst .id) fun α => pull (lg α) (.snd .id)
  rw [← tabInt_fintype, ← tabInt_prod' lift]
  exact tabInt_congr (fun _ => eq ..)

theorem band_words (F : (Part → Band s) → X) (g : Word → (Part → s.J) → X)
    (lg : ∀ o, Lifts (g o)) (eq : ∀ o j, g o j = F (fold o j)) :
    (∑ o, ∫ᶻ j, g o j ∂tabZ _) = ∫ᶻ j, F j ∂tabZ _ := by
  have lift : Lifts (uncurry g) :=
    pick (.fst .id) fun o => pull (lg o) (.snd .id)
  rw [← tabInt_fintype, ← tabInt_prod' lift]
  let e : Word × (Part → s.J) ≃ (Part → Band s) :=
    ⟨uncurry fold, fun j => (hue j, key j), fun _ => rfl, fun _ => rfl⟩
  have el : Lifts e :=
    .pi fun d => .pair ((LiftsOn.id.fst).apply d) ((LiftsOn.id.snd).apply d)
  exact tabInt_bij el e.bijective lift (fun _ => eq ..)

end Fold

/-- Exact coupon formula at a node of a common sampler. The conjunction
of testing *all* joint intercepts in the net lets us single out the
response for each mode in an actual wedge interaction. -/
theorem Net.Clean.at_node [Tensor.Theory] [GenericTheory]
    {v : Net a n} (h : v.Clean U)
    {x} (hx : OK n U x) (m : Match s x) (hp : p.1 ∈ U)
    (i) (j : Band s) (c X) :
    v.miss x i j.1 c p (X, s.node i p j.2) =
      (∑ e ∈ Finset.univ.filter (dims.On · i),
        ∫ᶻ k : Part → Band s,
          if k (dims.part i) = j then rate s x.1 e p k *
            v.askW e (hue k) (dims.part i) c p X (s.modes e p (key k))
          else 0 ∂tabZ _) +
      ∑ β, v.askK i β c p X (slice s x.2 i β p j) := by
  rw [Finset.sum_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun e _ => ?_))
    (Finset.sum_congr rfl (fun β _ => ?_))
  swap
  · rw [(h.sk hp ..).formula h.setup (hx.fk ..) (m.k p i _ _)]
    exact evalK_node s p i (fun _ g => v.askK i β c p X g) _ _
  by_cases he : dims.On e i
  swap
  · simp [he]
  rw [ite_eq_left he]
  let d := dims.part i
  let z := (X, s.node i p j.2)
  let g (o : Word) (k) :=
    if o d = j.1 then x.1 e o p (s.nodes e p k) *
      v.rowW e o d c p z (s.modes e p k)
    else 0
  refine Eq.trans (b := ∑ o, ∫ᶻ k, g o k ∂tabZ _) (Finset.sum_congr rfl ?_)
    (band_words s _ g ?_ ?_)
  · intro o _
    by_cases ho : o d = j.1
    · rw [ite_eq_left ⟨he, ho⟩, (h.sw hp ..).formula h.setup (hx.fw ..) (m.w p e o)]
      simp only [g, ho, ↓reduceIte]
      rfl
    · rw [ite_eq_right (fun h => ho h.2)]
      simp [g, ho]
  · intro o
    unfold g
    split
    · exact (h.sw hp ..).lift_eval s (hx.fw ..)
    · exact .const _
  · intro o k
    have ev : s.modes e p k d z.2 = if k d = j.2 then 1 else 0 := by
      unfold Sampler.modes
      rw [show dims.hit e d = i from he]
      exact s.cardinal ..
    have hc : (fold o k (dims.part i) : Band s) = j ↔ o d = j.1 ∧ k d = j.2 :=
      Prod.ext_iff
    unfold g
    rw [Net.rowW, ev]
    simp only [hc]
    by_cases ho : o d = j.1
    · by_cases hk : k d = j.2
      · simp only [ho, hk, true_and, ↓reduceIte, mul_one]
        rfl
      · simp [ho, hk]
    · simp [ho]

/-! ## Matching stencils on a strip -/

abbrev area (a : Atlas b) (n : Node b.page) (p : PS a) (X : XT) :=
  a.Wax p.1.cell n (n.date.val + 0.2) X

section Comparison

open Stencil

variable {k : Kind} (m : Strip n.kind k) {V : Type}

namespace Net

/-- Test at one point of a strip. This criterion only asks about
separated profiles in individual slots.
`M` is the full gain, before sampler costs. -/
structure Test (v : Net a n) (t : Tail dims k V) (z : Stamp dims k V)
    (p : PS a) (X : XT) (M : ℝ) : Prop where
  w (e o d c) {f} : Fits (layout a n) p (m.edge e) f → Price 0 f →
    Price M (v.askW (m.edge e) o d c p X f -
      t.mendW z X.1 e o d c (fun r =>
        ∏ j : {j // j ≠ d}, jet (f j) (r j) (z.hit e X.1 j, X.2)))
  k (i α β c) {g} : FitsX n p g → Price 0 g →
    Price M (v.askK (m.leg i) β c p X g -
      t.mendK z X.1 i α β c (partsD (atTV g X.2) X.1))

namespace Clean

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [Tensor.Theory]
variable {v : Net a n} {t : Tail dims k V} {z : Dept U → Stamp dims k V}
    {P : Dept U} {X : XT} {M : ℝ} {x : Batten U k}

variable (h : v.Clean U) (hm : m.Proper)
    (test : v.Test m t (z P) (file P) X M)
    (hx : OK n U (m.push n x)) (px : Price q (m.push n x))

include h hm test hx px

private theorem wcmp (e o d c y) :
    Price (q + M - b.i 11 / 100)
      (extW (layout a n) (file P) (m.edge e)
        (v.rowW (m.edge e) o d c (file P) (X, y))
        ((m.push n x).1 (m.edge e) o (file P)) -
        t.mendSpan (z P) e o
          (fun u => x.1 e o P (fun j => (u j, if j = d then y.2 else X.2))) d c
          (X.1, y.1)) := by
  have eqa : (m.push n x).1 (m.edge e) o (file P) = x.1 e o P := by
    simp only [Strip.push, hm.pushW_edge, spread_file]
  rw [← eqa]
  refine (compare_mendW t (z P) e o (h.sw P.1.2 ..) h.setup
    (hx.fw ..) (pw px _ _ _) d c (X, y) ?_).mono
      (sub_le_sub_left (tap_many b) (q + M))
  intro f hf pf
  rw [rowW, ← sub_mul]
  exact ((test.w e o d c hf pf).mul ((pf.apply d).apply y)).mono (add_zero _).ge

private theorem kcmp (i α β c y) :
    Price (q + M - b.i 11 / 100)
      (extK (layout a n) (file P) (m.leg i)
        (v.rowK (m.leg i) β c (file P) (X, y))
        ((m.push n x).2 (m.leg i) α β (file P)) -
        t.mendDebt (z P) i α β
          (fun u => x.2 i α β P ((u.1, X.2), (u.2, y.2))) c (X.1, y.1)) := by
  have eqi : (m.push n x).2 (m.leg i) α β (file P) = x.2 i α β P := by
    simp only [Strip.push, hm.pushM_leg, spread_file]
  rw [← eqi]
  refine (compare_mendK t (z P) i α β (h.sk P.1.2 ..) h.setup
    (hx.fk ..) (pk px _ _ _ _) c (X, y) ?_).mono
      (sub_le_sub_left (tap_cost b) (q + M))
  intro f g _ hg pf pg
  rw [rowK, ← sub_mul]
  exact ((test.k i α β c hg pg).mul (pf.apply y)).mono (add_zero _).ge

theorem compare_of_push (i α c y) :
    Price (q + M - b.i 11 / 100)
      (m.pullM n U (v.miss (m.push n x)) i α c P (X, y) -
        t.mend z x.1 x.2 i α c P (X, y)) := by
  simp only [Strip.pullM, shrink, miss, hm.part, Tail.mend, Tail.lack]
  rw [hm.sum]
  · simp only [hm.on, add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine .add (.sum fun e _ => .sum fun o _ => ?_)
      (.sum fun β _ => h.kcmp m hm test hx px i α β c y)
    split
    · exact h.wcmp m hm test hx px ..
    · exact .sub .zero .zero
  · intro e he
    simp [Strip.push, m.pushW_off _ _ he]

end Clean
end Net
end Comparison

end

/-!
# Full responses; probing the revenue

As for the missing responses, but with no vacancy now. We extend
all packet coordinates separately. Any other linear probe compatible
with the sampling (also after restricting to certain types of inputs)
commutes with the extension. This will let us pass between physical
coordinates and particular ray readouts.

Here:
* define the packet revenue, its joint lift and linearity;
* compute it on coupons;
* probing principle;
* matching a stencil on a strip as for missing responses.
-/

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Tensor Engine Engine.Kiln Function
variable [Request] [Design] [Forecast] [Zoom] [E.Size]

section Package

variable {m : Menu} {J J' : Type} [Reps J J']

abbrev Park (m : Menu) := Site (Fin (G.dim m))

/-- Test coordinate for construction. -/
def spot (μ ν : Fin 4) (z : Park m) (u : Packet m) : KC := u z.1 z.2 μ ν

theorem packet_ext {u v : Packet m} (h : ∀ μ ν z, spot μ ν z u = spot μ ν z v) :
    u = v := by
  funext r y
  ext μ ν : 1
  exact h μ ν (r, y)

def collect [Tabular J] (f : J → Packet m) : Packet m :=
  fun r y => ∫ᶻ j, f j r y ∂tabZ J

structure Closed (P : Packet m → Prop) : Prop where
  zero : P 0
  add {u v} : P u → P v → P (u + v)
  mul (c : KC) {u} : P u → P (c • u)
  tab (I : Tablet) {f : I → Packet m} : LiftsPacket f → (∀ j, P (f j)) → P (collect f)

structure ProbeLaw (P : Packet m → Prop) (r : Packet m → KC) : Prop extends Closed P where
  plus {u v} : P u → P v → r (u + v) = r u + r v
  smul (c : KC) {u} : P u → r (c • u) = c * r u
  lifts (I : Tablet) {f : I → Packet m} :
    LiftsPacket f → (∀ j, P (f j)) → Lifts (fun j => r (f j))
  through (I : Tablet) {f : I → Packet m} :
    LiftsPacket f → (∀ j, P (f j)) → r (collect f) = ∫ᶻ j, r (f j) ∂tabZ I

theorem collect_at [Tabular J] (μ ν z) (f : J → Packet m) :
    spot μ ν z (collect f) = ∫ᶻ j, spot μ ν z (f j) ∂tabZ J := by
  let L : Matrix (Fin 4) (Fin 4) KC →ₗ[K] KC :=
    ⟨⟨fun x => x μ ν, by intros; rfl⟩, by intros; rfl⟩
  exact map_integralZ (tabZ J) (fun j => f j z.1 z.2) L

theorem collect_sum [Tabular J] {I : Type} (t : Finset I) (f : I → J → Packet m) :
    collect (fun j => ∑ i ∈ t, f i j) = ∑ i ∈ t, collect (f i) := by
  funext r y
  simp only [collect, Finset.sum_apply, integralZ_sum]

variable {P : Packet m → Prop} {r : Packet m → KC}

theorem Closed.sum (h : Closed P) {I : Type} {f : I → Packet m}
    (hf : ∀ i, P (f i)) (t : Finset I) : P (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert _ _ hn ih => rw [Finset.sum_insert hn]; exact h.add (hf _) ih

theorem ProbeLaw.nil (h : ProbeLaw P r) : r 0 = 0 := by simpa using h.smul 0 h.zero

theorem ProbeLaw.sum (h : ProbeLaw P r) {I : Type} {f : I → Packet m}
    (hf : ∀ i, P (f i)) (t : Finset I) :
    r (∑ i ∈ t, f i) = ∑ i ∈ t, r (f i) := by
  induction t using Finset.induction_on with
  | empty => simpa using h.nil
  | @insert _ _ hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, h.plus (hf _) (h.toClosed.sum hf _), ih]

theorem Closed.spot (h : Closed P) (μ ν z) : ProbeLaw P (spot μ ν z) where
  toClosed := h
  plus _ _ := rfl
  smul _ _ _ := rfl
  lifts _ _ l _ := pull (l.entry μ ν) (.pair .id (.const z))
  through _ _ _ _ := collect_at μ ν z _

theorem probe_spot (μ ν) (z : Park m) : ProbeLaw (fun _ => True) (spot μ ν z) :=
  Closed.spot (P := fun _ => True) (by constructor <;> intros <;> trivial) μ ν z

theorem ProbeLaw.scale (h : ProbeLaw P r) (c : KC) : ProbeLaw P (fun u => c * r u) where
  toClosed := h.toClosed
  plus hu hv := by rw [h.plus hu hv, mul_add]
  smul _ _ hu := by rw [h.smul _ hu, mul_left_comm]
  lifts I _ l p := LiftsOn.mul (.const _) (h.lifts I l p)
  through I _ l p := by rw [h.through I l p, i_mul_left]

theorem spot_sum {I : Type} (t : Finset I) (f : I → Packet m) (μ ν z) :
    spot μ ν z (∑ i ∈ t, f i) = ∑ i ∈ t, spot μ ν z (f i) :=
  (probe_spot μ ν z).sum (fun _ => trivial) t

theorem spot_add (f g : Packet m) (μ ν z) :
    spot μ ν z (f + g) = spot μ ν z f + spot μ ν z g := rfl

theorem packet_lifts_mul {c : J → KC} {f : J → Packet m}
    (lc : Lifts c) (lf : LiftsPacket f) :
    LiftsPacket (fun j => c j • f j) :=
  LiftsOn.smul (pull lc (.fst .id)) lf

end Package

/-! ## Kernel assumptions -/

variable {b : Book} {a : Atlas b} {n : Node b.page} {U : Set (Session a)}
    {p : PS a} {x : Pairing a n}

structure Rack {A R : Type} [Reps A R] (box : Box (PS a) A) (p : PS a)
    (F : (A → KC) → Packet b.page) : Prop where
  mul {f} : Fit box p f → ∀ c : KC, F (c • f) = c • F f
  tab (I : Tablet) {f : I → A → KC} : Lifts (uncurry f) → (∀ j, Fit box p (f j)) →
    F (fun x => ∫ᶻ j, f j x ∂tabZ I) = collect (fun j => F (f j))

structure Revenue (a : Atlas b) (n : Node b.page) where
  wedge : Edge n.kind → Word → PS a → (Part → YT → KC) → Packet b.page
  debt : Leg n.kind → Fin 2 → Fin 2 → PS a → (YT → KC) → (XT → KC) → Packet b.page

namespace Revenue

variable (v : Revenue a n)

structure Clean (U : Set (Session a)) : Prop where
  setup : Setup a n
  lift : Lifts (· ∈ U)
  rad {p e f} : p.1 ∈ U → Fits (layout a n) p e f → ∀ o d,
    Rack ((layout a n).Y (dims.hit e d)) p
      (fun g => v.wedge e o p (update f d g))
  left {p g} : p.1 ∈ U → FitsX n p g → ∀ i α β,
    Rack ((layout a n).Y i) p (fun f => v.debt i α β p f g)
  right {p i f} : p.1 ∈ U → FitsY n i p f → ∀ α β,
    Rack (layout a n).X p (v.debt i α β p f)
  lw (I : Tablet) {p : I → PS a} {e} {f : Part → I → YT → KC} :
    Lifts p → (∀ j, (p j).1 ∈ U) → (∀ d, Lifts (uncurry (f d))) →
    (∀ j, Fits (layout a n) (p j) e (fun d => f d j)) →
    ∀ o, LiftsPacket (fun j => v.wedge e o (p j) (fun d => f d j))
  lk (I : Tablet) {p : I → PS a} {i} {f : I → YT → KC} {g : I → XT → KC} :
    Lifts p → (∀ j, (p j).1 ∈ U) → Lifts (uncurry f) → Lifts (uncurry g) →
    (∀ j, FitsY n i (p j) (f j)) → (∀ j, FitsX n (p j) (g j)) →
    ∀ α β, LiftsPacket (fun j => v.debt i α β (p j) (f j) (g j))

def CoversW (p : PS a) (P : Packet b.page → Prop) (e o) :=
  ∀ f, Fits (layout a n) p e f → P (v.wedge e o p f)

def CoversK (p : PS a) (P : Packet b.page → Prop) (i α β) :=
  ∀ f g, FitsY n i p f → FitsX n p g → P (v.debt i α β p f g)

structure Covers (p : PS a) (P : Packet b.page → Prop) (x : Pairing a n) : Prop where
  w (e o) : x.1 e o p ≠ 0 → v.CoversW p P e o
  k (i α β) : x.2 i α β p ≠ 0 → v.CoversK p P i α β

section
variable (p : PS a) (r : Packet b.page → KC)

def rowW (e : Edge n.kind) (o : Word) : KernelW dims := fun f => r (v.wedge e o p f)

def rowK (i : Leg n.kind) (α β : Fin 2) : KernelK := fun f g => r (v.debt i α β p f g)

end

variable {v} {P : Packet b.page → Prop} {r : Packet b.page → KC}

private theorem rack_slot {A R : Type} [Reps A R] {box : Box (PS a) A}
    {F : (A → KC) → Packet b.page} (h : Rack box p F) (hr : ProbeLaw P r)
    (cov : ∀ f, Fit box p f → P (F f))
    (l : ∀ I : Tablet, ∀ {f : I → A → KC}, Lifts (uncurry f) →
      (∀ j, Fit box p (f j)) → LiftsPacket (fun j => F (f j))) :
    Tensor.Slot box p (fun f => r (F f)) where
  mul hf c := by rw [h.mul hf c, hr.smul _ (cov _ hf)]
  tab I _ lf hf := by
    rw [h.tab I lf hf, hr.through I (l I lf hf) (fun j => cov _ (hf j))]

namespace Clean

variable (h : v.Clean U)
include h

theorem sw (hp : p.1 ∈ U) (hr : ProbeLaw P r) {e o} (hc : v.CoversW p P e o) :
    SoundW (layout a n) p e (v.rowW p r e o) where
  slot {f} hf d := by
    refine rack_slot (h.rad hp hf o d) hr (fun g hg => hc _ (hf.update hg)) ?_
    intro I g lg hg
    refine h.lw I (f := fun u j => update f d (g j) u) (.const _) (fun _ => hp) ?_
      (fun j => hf.update (hg j)) o
    intro u
    by_cases he : u = d
    · simpa only [he, update_self] using lg
    · simp only [update_of_ne he]
      exact pull (hf u).lift (.snd .id)
  lifts I _ lf hf := hr.lifts I
    (h.lw I (.const _) (fun _ => hp) lf hf o) (fun j => hc _ (hf j))

theorem sk (hp : p.1 ∈ U) (hr : ProbeLaw P r) {i α β} (hc : v.CoversK p P i α β) :
    SoundK (layout a n) p i (v.rowK p r i α β) where
  left hg := rack_slot (h.left hp hg i α β) hr (fun _ hf => hc _ _ hf hg)
    (fun I _ lf hf => h.lk I (.const _) (fun _ => hp) lf (pull hg.lift (.snd .id)) hf
      (fun _ => hg) α β)
  right hf := rack_slot (h.right hp hf α β) hr (fun _ hg => hc _ _ hf hg)
    (fun I _ lg hg => h.lk I (.const _) (fun _ => hp) (pull hf.lift (.snd .id)) lg
      (fun _ => hf) hg α β)
  lifts I _ _ lf lg hf hg := hr.lifts I
    (h.lk I (.const _) (fun _ => hp) lf lg hf hg α β)
    (fun j => hc _ _ (hf j) (hg j))

theorem actionW (e o μ ν) :
    ActionW (layout a n) (till U) e (fun p z => v.rowW p (spot μ ν z) e o) where
  slot hp hf z := (h.sw hp (probe_spot μ ν z) (o := o) (fun _ _ => trivial)).slot hf
  lifts I _ _ lp hp lf hf := (h.lw I lp hp lf hf o).entry μ ν

theorem actionK (i α β μ ν) :
    ActionK (layout a n) (till U) i (fun p z => v.rowK p (spot μ ν z) i α β) where
  left hp hg z :=
    (h.sk hp (probe_spot μ ν z) (fun _ _ _ _ => trivial)).left hg
  right hp hf z :=
    (h.sk hp (probe_spot μ ν z) (fun _ _ _ _ => trivial)).right hf
  lifts I _ _ _ lp hp lf lg hf hg := (h.lk I lp hp lf lg hf hg α β).entry μ ν

end Clean

/-! ## Extending -/

variable (v)

def tagW (x : Pairing a n) (p : PS a) (e : Edge n.kind) (o : Word) : Packet b.page :=
  fun r y => Matrix.of fun μ ν =>
    extW (layout a n) p e (v.rowW p (spot μ ν (r, y)) e o) (x.1 e o p)

def tagK (x : Pairing a n) (p : PS a) (i : Leg n.kind) (α β : Fin 2) : Packet b.page :=
  fun r y => Matrix.of fun μ ν =>
    extK (layout a n) p i (v.rowK p (spot μ ν (r, y)) i α β) (x.2 i α β p)

def pay (x : Pairing a n) (p : PS a) : Packet b.page :=
  (∑ e, ∑ o, v.tagW x p e o) +
  ∑ i, ∑ α, ∑ β, v.tagK x p i α β

theorem spotW (x p e o μ ν z) :
    spot μ ν z (v.tagW x p e o) =
      extW (layout a n) p e (v.rowW p (spot μ ν z) e o) (x.1 e o p) := rfl

theorem spotK (x p i α β μ ν z) :
    spot μ ν z (v.tagK x p i α β) =
      extK (layout a n) p i (v.rowK p (spot μ ν z) i α β) (x.2 i α β p) := rfl

theorem nilW {e o} (he : x.1 e o p = 0) : v.tagW x p e o = 0 :=
  packet_ext fun _ _ _ => by rw [spotW, he, extW_zero]; rfl

theorem nilK {i α β} (he : x.2 i α β p = 0) : v.tagK x p i α β = 0 :=
  packet_ext fun _ _ _ => by rw [spotK, he, extK_zero]; rfl

theorem mask (hx : OK n U x) (hp : p.1 ∉ U) : v.pay x p = 0 := by
  simp [pay, fun e o => v.nilW (hx.1.2 e o p hp), fun i α β => v.nilK (hx.2.2 i α β p hp)]

variable {v}
variable [Tensor.Theory]

namespace Clean

variable (h : v.Clean U)
include h

theorem pay_add [GenericTheory] {y} (hx : OK n U x) (hy : OK n U y) :
    v.pay (x + y) = v.pay x + v.pay y := by
  funext p
  rw [Pi.add_apply]
  by_cases hp : p.1 ∈ U
  · apply packet_ext
    intro μ ν z
    simp only [pay, spot_add, spot_sum, spotW, spotK, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, fun e o => ((h.actionW e o μ ν).sound hp z).ext_add h.setup
        (hx.fw p e o) (hy.fw p e o),
      fun i α β => ((h.actionK i α β μ ν).sound hp z).ext_add h.setup
        (hx.fk p i α β) (hy.fk p i α β), Finset.sum_add_distrib]
    exact add_add_add_comm ..
  · rw [v.mask hx hp, v.mask hy hp, v.mask (hx.add hy) hp, add_zero]

theorem pay_lifts [GenericTheory] (hx : OK n U x) :
    LiftsPacket (v.pay x) := by
  refine LiftsOn.matrix fun μ ν => ?_
  change Lifts (fun z : PS a × Park b.page => spot μ ν z.2 (v.pay x z.1))
  simp only [pay, spot_add, spot_sum, spotW, spotK]
  refine .add (.sum fun e _ => .sum fun o _ => ?_) (.sum fun i _ =>
    .sum fun α _ => .sum fun β _ => ?_)
  · exact (h.actionW ..).lift h.setup (wallet n h.lift) (hx.1.1 e o) (hx.1.2 e o)
  · exact (h.actionK ..).lift h.setup (wallet n h.lift) (hx.2.1 i α β) (hx.2.2 i α β)

end Clean

/-! ## Paying the coupons -/

section Table

variable (v) (s : Roll a n) (x : Pairing a n) (p : PS a)

def cutW (e : Edge n.kind) (o : Word) (j : Part → s.J) : Packet b.page :=
  x.1 e o p (s.nodes e p j) • v.wedge e o p (s.modes e p j)

def cutK (i : Leg n.kind) (α β : Fin 2) (j : s.J) : Packet b.page :=
  v.debt i α β p (s.mode i p j) (fun X => x.2 i α β p (X, s.node i p j))

end Table

namespace Clean

variable (s : Roll a n) (h : v.Clean U) (hx : OK n U x) (hp : p.1 ∈ U)
include h hx hp

omit [Tensor.Theory] in
theorem cutW_lift (e o) : LiftsPacket (v.cutW s x p e o) :=
  packet_lifts_mul (pull (hx.fw p e o).lift (s.lift_nodes e (.const p) .id))
    (h.lw (Tablet.of (Part → s.J)) (f := fun d j => s.modes e p j d)
      (.const p) (fun _ => hp) (fun d => s.lift_modes e d (.const _) (.fst .id) (.snd .id))
      (s.fits e p) o)

omit [Tensor.Theory] in
theorem cutK_lift (i α β) : LiftsPacket (v.cutK s x p i α β) :=
  h.lk s.J (g := fun j X => x.2 i α β p (X, s.node i p j)) (.const p) (fun _ => hp)
    (s.lift_val i (.const p) (.fst .id) (.snd .id))
    (pull (hx.fk p i α β).lift (.pair (.snd .id) (s.lift_at i (.const _) (.fst .id))))
    (s.fit i p) (fun _ => (hx.fk ..).slice _) α β

variable {s} (m : Match s x)
include m

theorem tableW (e o) : v.tagW x p e o = collect (v.cutW s x p e o) := by
  apply packet_ext
  intro μ ν z
  rw [spotW, collect_at]
  exact ((h.actionW ..).sound hp _).formula h.setup (hx.fw p e o) (m.w p e o)

theorem tableK (i α β) : v.tagK x p i α β = collect (v.cutK s x p i α β) := by
  apply packet_ext
  intro μ ν z
  rw [spotK, collect_at]
  exact ((h.actionK ..).sound hp _).formula h.setup (hx.fk p i α β) (m.k p i α β)

theorem coupons [GenericTheory] :
    v.pay x p =
      (∑ e, collect fun j : Part → Band s =>
        rate s x.1 e p j • v.wedge e (hue j) p (s.modes e p (key j))) +
      ∑ i, collect fun j : Band s =>
        ∑ β, v.debt i j.1 β p (s.mode i p j.2) (slice s x.2 i β p j) := by
  simp only [pay, h.tableW hx hp m, h.tableK hx hp m]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · apply packet_ext
    intro μ ν z
    simp only [spot_sum, collect_at]
    exact band_words s _ _ (fun o => pull (h.cutW_lift s hx hp e o |>.entry μ ν)
      (.pair .id (.const z))) (fun _ _ => rfl)
  · rw [collect_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    apply packet_ext
    intro μ ν z
    simp only [spot_sum, collect_at]
    exact band_sum s _ _ (fun α => pull (h.cutK_lift s hx hp i α β |>.entry μ ν)
      (.pair .id (.const z))) (fun _ _ => rfl)

omit m

/-! ## Readout by probes -/

theorem packW (c : Closed P) (cov : v.Covers p P x) (e o) :
    P (v.tagW x p e o) := by
  by_cases hz : x.1 e o p = 0
  · rw [v.nilW hz]; exact c.zero
  obtain ⟨s, m⟩ := matching h.setup hx
  rw [h.tableW hx hp m]
  exact c.tab (Tablet.of (Part → s.J)) (h.cutW_lift s hx hp e o)
    (fun j => c.mul _ (cov.w e o hz _ (s.fits e p j)))

theorem packK (c : Closed P) (cov : v.Covers p P x) (i α β) :
    P (v.tagK x p i α β) := by
  by_cases hz : x.2 i α β p = 0
  · rw [v.nilK hz]; exact c.zero
  obtain ⟨s, m⟩ := matching h.setup hx
  rw [h.tableK hx hp m]
  exact c.tab s.J (h.cutK_lift s hx hp i α β)
    (fun j => cov.k i α β hz _ _ (s.fit i p j) ((hx.fk ..).slice _))

theorem pack (c : Closed P) (cov : v.Covers p P x) : P (v.pay x p) :=
  c.add (c.sum (fun e => c.sum (h.packW hx hp c cov e) _) _)
    (c.sum (fun i => c.sum (fun α => c.sum (h.packK hx hp c cov i α) _) _) _)

theorem probeW (hr : ProbeLaw P r) (cov : v.Covers p P x) (e o) :
    r (v.tagW x p e o) = extW (layout a n) p e (v.rowW p r e o) (x.1 e o p) := by
  by_cases hz : x.1 e o p = 0
  · rw [v.nilW hz, hr.nil, hz, extW_zero]
  obtain ⟨s, m⟩ := matching h.setup hx
  have c := cov.w e o hz
  have pc := fun j => c _ (s.fits e p j)
  rw [h.tableW hx hp m, (h.sw hp hr c).formula h.setup (hx.fw ..) (m.w p e o),
    hr.through (Tablet.of (Part → s.J)) (h.cutW_lift s hx hp e o)
      (fun j => hr.mul _ (pc j))]
  exact tabInt_congr fun j => hr.smul _ (pc j)

theorem probeK (hr : ProbeLaw P r) (cov : v.Covers p P x) (i α β) :
    r (v.tagK x p i α β) =
      extK (layout a n) p i (v.rowK p r i α β) (x.2 i α β p) := by
  by_cases hz : x.2 i α β p = 0
  · rw [v.nilK hz, hr.nil, hz, extK_zero]
  obtain ⟨s, m⟩ := matching h.setup hx
  have c := cov.k i α β hz
  rw [h.tableK hx hp m, (h.sk hp hr c).formula h.setup (hx.fk ..) (m.k p i α β)]
  exact hr.through s.J (h.cutK_lift s hx hp i α β)
    (fun j => c _ _ (s.fit i p j) ((hx.fk ..).slice _))

theorem probe (hr : ProbeLaw P r) (cov : v.Covers p P x) :
    r (v.pay x p) =
      (∑ e, ∑ o, extW (layout a n) p e (v.rowW p r e o) (x.1 e o p)) +
      ∑ i, ∑ α, ∑ β, extK (layout a n) p i (v.rowK p r i α β) (x.2 i α β p) := by
  have c := hr.toClosed
  have we := h.packW hx hp c cov
  have we' := fun e => c.sum (we e) Finset.univ
  have ke := h.packK hx hp c cov
  have ke' := fun i α => c.sum (ke i α) Finset.univ
  have ke'' := fun i => c.sum (ke' i) Finset.univ
  rw [pay, hr.plus (c.sum we' _) (c.sum ke'' _)]
  simp only [hr.sum we', fun e => hr.sum (we e), hr.sum ke'',
    fun i => hr.sum (ke' i), fun i α => hr.sum (ke i α),
    h.probeW hx hp hr cov, h.probeK hx hp hr cov]

end Clean
end Revenue

theorem Revenue.covers_white {v : Revenue a n} {P : Packet b.page → Prop}
    (cover : ∀ e, dims.Feature e → v.CoversW p P e 0)
    {w} (hf : White n w) : v.Covers p P (w, 0) := by
  constructor
  · intro e o hne
    have ne : w e o ≠ 0 := by
      intro h'
      apply hne
      change w e o p = 0
      rw [h', Pi.zero_apply]
    obtain ⟨he, rfl⟩ := hf _ _ ne
    exact cover e he
  · intro i α β hne; exact (hne rfl).elim

namespace Revenue.Clean

variable {v : Revenue a n} {P : Packet b.page → Prop} {r : Packet b.page → KC}
    [Tensor.Theory] [GenericTheory]
variable (h : v.Clean U)
include h

/-- With only feature inputs and no debt, a probe estimate at leading
order (point evaluation) transfers directly to the full response. -/
theorem leading (hp : p.1 ∈ U) (hr : ProbeLaw P r)
    (cover : ∀ e, dims.Feature e → v.CoversW p P e 0)
    {w q} (hw : SpanOK n U w) (hf : White n w) (pq : Price q w)
    (M : ℝ) (coef : Edge n.kind → KC) (y : Edge n.kind → Part → YT)
    (cmp : ∀ e, dims.Feature e → ∀ f, Fits (layout a n) p e f → Price 0 f →
      Price M (r (v.wedge e 0 p f) - coef e * ∏ d, f d (y e d))) :
    Price (q + M - b.i 11 / 100) (r (v.pay (w, 0) p) -
      ∑ e ∈ Finset.univ.filter dims.Feature, w e 0 p (y e) * coef e) := by
  have white (e o) (hne : w e o p ≠ 0) : dims.Feature e ∧ o = 0 :=
    hf _ _ (by intro h'; rw [h', Pi.zero_apply] at hne; contradiction)
  rw [h.probe ⟨hw, .zero⟩ hp hr (covers_white cover hf), Finset.sum_filter]
  simp only [Pi.zero_apply, extK_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib]
  refine .sum fun e _ => ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · split
    · rename_i he
      rw [mul_comm]
      exact ((h.sw hp hr (cover e he)).approx_point h.setup
        ((hw.1 e 0).fit p) (pq e 0 p) (y e) (coef e) (cmp e he)).mono
        (sub_le_sub_left (tap_many b) _)
    · rename_i he
      have e0 : w e 0 p = 0 := by_contradiction fun hne => he (white _ _ hne).1
      rw [e0, extW_zero, sub_self]; exact .zero
  · intro o _ ho
    have e0 : w e o p = 0 := by_contradiction fun hne => ho (white _ _ hne).2
    rw [e0, extW_zero]

end Revenue.Clean

/-! ## Matching stencils -/

namespace Revenue

open Stencil

variable {k : Kind} (m : Strip n.kind k) {V : Type}

structure Test (v : Revenue a n) (t : Tail dims k V) (z : Stamp dims k V)
    (p : PS a) (X : XT) (M : ℝ) (P : Packet b.page → Prop)
    (r : Packet b.page → KC) (μ ν : Fin 4) : Prop where
  probe : ProbeLaw P r
  wedge (e o) : v.CoversW p P e o
  debt (i α β) : v.CoversK p P i α β
  w (e o) {f} : Fits (layout a n) p (m.edge e) f → Price 0 f →
    Price M (r (v.wedge (m.edge e) o p f) -
      t.payW z X.1 e o μ ν (fun u =>
        ∏ j, jet (f j) (u j) (z.hit e X.1 j, X.2)))
  k (i α β) {f g} : FitsY n (m.leg i) p f → FitsX n p g → Price 0 f → Price 0 g →
    Price M (r (v.debt (m.leg i) α β p f g) -
      t.payK z X.1 i α β μ ν (fun u =>
        partsD (atTV g X.2) X.1 u.1 * jet f u.2 (z.intercept i X.1, X.2)))

namespace Clean

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [Tensor.Theory]
variable {v : Revenue a n} {t : Tail dims k V} {z : Dept U → Stamp dims k V}
    {Q : Dept U} {X : XT} {M q : ℝ} {x : Batten U k} {P : Packet b.page → Prop}
    {r : Packet b.page → KC} {μ ν : Fin 4}

variable (h : v.Clean U) (hm : m.Proper)
    (test : v.Test m t (z Q) (file Q) X M P r μ ν)
    (hx : OK n U (m.push n x)) (px : Price q (m.push n x))

include h hm test hx px

set_option backward.isDefEq.respectTransparency.types false in
theorem compare_of_push
    (ontoEdge : Surjective m.edge) (ontoLeg : Surjective m.leg)
    (g : Joint.Bulk (Dept U)) (aux : KC)
    (metric : Price (q + M - b.i 11 / 100)
      (aux - ∑ i, ∑ j, t.payMetric (z Q) i j (atTV (g i j Q) X.2) μ ν X.1)) :
    Price (q + M - b.i 11 / 100)
      ((r (v.pay (m.push n x) (file Q)) + aux) -
        t.pay z x.1 x.2 g μ ν Q X) := by
  have cov : v.Covers (file Q) P (m.push n x) :=
    ⟨fun e o _ => test.wedge e o, fun i α β _ => test.debt i α β⟩
  let E := Equiv.ofBijective _ ⟨hm.edge_inj, ontoEdge⟩
  let L := Equiv.ofBijective _ ⟨hm.leg_inj, ontoLeg⟩
  rw [h.probe hx Q.1.2 test.probe cov, ← E.sum_comp, ← L.sum_comp]
  rw [Tail.pay, Tail.stress, add_sub_add_comm]
  refine Price.add ?_ metric
  simp only [E, L, Equiv.ofBijective_apply, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine .add (.sum fun e _ => .sum fun o _ => ?_)
    (.sum fun i _ => .sum fun α _ => .sum fun β _ => ?_)
  · have eq : (m.push n x).1 (m.edge e) o (file Q) = x.1 e o Q := by
      simp only [Strip.push, hm.pushW_edge, spread_file]
    rw [← eq]
    exact (compare_payW t (z Q) e o (h.sw Q.1.2 test.probe (test.wedge _ _))
      h.setup (hx.fw ..) (pw px _ _ _) μ ν X (fun _ => test.w e o)).mono
      (sub_le_sub_left (tap_many b) _)
  · have eq : (m.push n x).2 (m.leg i) α β (file Q) = x.2 i α β Q := by
      simp only [Strip.push, hm.pushM_leg, spread_file]
    rw [← eq]
    exact (compare_payK t (z Q) i α β (h.sk Q.1.2 test.probe (test.debt _ _ _))
      h.setup (hx.fk ..) (pk px _ _ _ _) μ ν X (fun _ _ => test.k i α β)).mono
      (sub_le_sub_left (tap_cost b) _)

end Clean
end Revenue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac
