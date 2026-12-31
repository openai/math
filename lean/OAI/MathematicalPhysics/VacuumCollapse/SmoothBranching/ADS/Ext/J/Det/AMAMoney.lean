module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LiftRay

/-!
# Local comparison at bonds

The comparison tools here are used in computing pole data and
their variations. At a bond with pitches of unit price, losses
are kept particularly small. In particular the cost of handling
the *site* background data in the calculation is small, regardless
of how far away this site is in the original chart.

`Tab` is a comparison of metric leaves, `Slip` (already used in
`flush`) includes the mark variation of a leaf. We give tools for

* lifting and comparing cubic couplings;
* comparing marked cubic actions, via receipts or directly on
  Lagrangian expressions.

Then we price the fees in the model (Model bonds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Bank
open ZoomCalc Actor

variable [Request] [Design] [Forecast] [Zoom]

/-- Basic small loss in local estimates. -/
abbrev penny := Lift.toll

/-- Cost for the inverse of a cubic. -/
abbrev debit (s : Stage) := s.ny (s.v 230.11)

/-- Price allowance on `m` etc. -/
abbrev reserve (s : Stage) := s.ny (s.v 230.115)

theorem cents (s : Stage) :
    0 ≤ s.bandN ∧ 64*s.bandN ≤ penny s ∧ 8192*penny s ≤ debit s ∧
    64*debit s ≤ reserve s :=
  ⟨by eprice [s.weight_pos], by eprice [s.weight_pos],
   by eprice [s.weight_pos], by eprice [s.weight_pos]⟩

theorem penny_nonneg (s : Stage) : 0 ≤ penny s := by linarith only [cents s]

variable {s : Stage} {p : ℝ} {X : K4}

/-- Small window for local comparison. -/
structure Mini (s : Stage) (X : K4) : Prop where
  x : Price (-s.bandN) (X 2)
  Y : Price 0 (X 0)
  U : Price 0 (X 1)
  circ : Price 0 (X 3)

theorem Mini.shop (h : Mini s X) : Shop s X :=
  ⟨h.x.mono (by eprice [s.weight_pos]), Shop.rink_of_price h.Y, h.circ⟩

theorem Mini.disc (h : Mini s X) {Z} (v : Z ∈ disc (penny s) X) : Mini s Z := by
  have a (i) : Price 0 (Z i-X i) :=
    ((show High _ (Z-X) from v).apply i).price.mono (penny_nonneg _)
  constructor
  · simpa using ((a 2).mono (by linarith only [cents s])).add h.x
  · simpa using (a 0).add h.Y
  · simpa using (a 1).add h.U
  · simpa using (a 3).add h.circ

/-- Small support. -/
def Trim (s : Stage) {E : Type} [Zero E] (u : K4 → E) : Prop :=
  ∀ X, u X ≠ 0 → Price (-s.bandN) (X 2)

theorem Trim.off {E : Type} [Zero E] {u : K4 → E} (t : Trim s u)
    (x : ¬Price (-s.bandN) (X 2)) : u X = 0 :=
  by_contra fun e => x (t _ e)

section
variable [IntegrationTheory] [GenericTheory] {f g : K4 → KC}

theorem pay (h : Lifts f) (t : Trim s f) (a : ∀ X, Mini s X → Price p (f X)) :
    Price (p + -s.bandN) (pave f) := by
  rw [← zero_add (p + -s.bandN)]
  refine price_integralZ_finite (μ := unitZ)
    (by rw [unitZ_mass]; exact .one)
    ((lifts_nint_turn h ⟨_, t⟩).restrict _) ?_
  intro z hz
  have eq : p + -s.bandN = p + Nat.card (Cart.Index K)*(-s.bandN) := by
    change _ = p + Nat.card Unit * _
    simp
  rw [eq]
  refine price_volumeZ ((liftsOn_section .id (.const _)).post h) ?_ (fun _ => t _)
  intro x
  by_cases e : f (section4 x (2*K.pi*z)) = 0
  · rw [e]; exact .zero
  refine a _ ⟨t _ e, Price.zero, Price.zero, ?_⟩
  change Price 0 (2*K.pi*z)
  rw [unitZ_set_k] at hz
  have hz' : Price 0 z := Price.one.of_le hz.1 hz.2
  zprice [hz', Price.pi_const]

theorem pave_silk (h : Lifts f) (k : Lifts g) (u : Trim s f) (v : Trim s g)
    {c} (a : ∀ X, Mini s X → Silk p c (f X) (g X)) :
    Silk p (c+s.bandN) (pave f) (pave g) where
  left := by rw [neg_add']; exact pay h u fun X x => (a X x).left
  right := by rw [neg_add']; exact pay k v fun X x => (a X x).right
  diff := by
    rw [← sub_sub, sub_eq_add_neg (p-c), ← pave_sub]
    refine pay (h.sub k) ?_ (fun X x => (a X x).diff)
    intro X e
    by_contra x
    exact e (by dsimp only; rw [u.off x, v.off x, sub_self])

end

/-! ## Comparing metrics and waves -/

/-- Leaf conditions. -/
structure Tag (s : Stage) (u : MF) : Prop where
  trim : Trim s u
  reg : Reg u
  hol (X : K4) : Hol u (disc (penny s) X)

/-- Comparison of two fields (waves or soft). -/
structure Worth (s : Stage) (p : ℝ) (u v : MF) : Prop where
  left (X : K4) : Mini s X → Hol u (disc (penny s) X)
  right (X : K4) : Mini s X → Hol v (disc (penny s) X)
  silk (X : K4) : Mini s X → Silk p (2*penny s) (u X) (v X)

structure Tab (s : Stage) (p : ℝ) (u v : MF) : Prop where
  left : Tag s u
  right : Tag s v
  silk (X : K4) : Mini s X → Silk p (2*penny s) (u X) (v X)

variable {u v : MF}

theorem Tab.worth (t : Tab s p u v) : Worth s p u v :=
  ⟨fun _ _ => t.left.hol _, fun _ _ => t.right.hol _, t.silk⟩

theorem Worth.jet [ArcTheory] (w : Worth s p u v) (x : Mini s X) :
    Silk p (4*penny s) (jet4 u X) (jet4 v X) := by
  rw [show 4*penny s = 2*penny s + 2*penny s by ring]
  exact Web.jet ⟨w.left X x, w.right X x, fun _ e => w.silk _ (x.disc e)⟩ (penny_nonneg s)

theorem Trim.jet_off (h : Trim s u) (x : ¬Price (-s.bandN) (X 2)) :
    jet4 u X = 0 := by
  refine (jet4_congr (g := 0) ?_).trans (by rw [jet4_zero]; rfl)
  refine ⟨-s.bandN, fun Y hy => h.off ?_⟩
  intro y
  have z := y.sub ((show High _ (Y-X) from hy).apply 2).price
  exact x (by simpa using z)

theorem Tag.sized {l} (h : Lift.Sized s l u) : Tag s u :=
  ⟨fun X e => (h.short X e).mono (by linarith only [cents s]), h.profile.reg, h.uniform.hol⟩

theorem Tag.smul (h : Tag s u) (c : KC) : Tag s (c • u) where
  trim X e := h.trim _ (by intro z; exact e (by simp [z]))
  reg := h.reg.const_smul _
  hol X := (Hol.const c).smul' (h.hol X)

theorem tab_sized {l m} (h : Lift.Sized s l u) (g : Lift.Sized s m v)
    (a : Close (p-penny s) (u-v)) : Tab s p u v where
  left := .sized h
  right := .sized g
  silk X x := (Silk.mono ⟨h.price.apply _, g.price.apply _, a _ x.Y x.U x.circ⟩
    (by change penny s ≤ _; linarith only [cents s]))

theorem Tab.trans {w} (a : Tab s p u v) (b : Tab s p v w) : Tab s p u w :=
  ⟨a.left, b.right, fun X x => (a.silk X x).trans (b.silk X x)⟩

theorem Tab.lower {q} (a : Tab s p u v) (e : q ≤ p) : Tab s q u v :=
  ⟨a.left, a.right, fun X x => (a.silk X x).lower e⟩

theorem Tab.from_right (u₀ : Tag s u) (v₀ : Tag s v)
    (hp : 0 ≤ p) (pv : Price (-penny s) v) (h : Close p (u-v)) :
    Tab s p u v :=
  ⟨u₀, v₀, fun X x => .of_right hp ((pv.apply X).mono (by linarith only [cents s]))
    ((h X x.Y x.U x.circ).mono (by linarith only [cents s]))⟩

theorem Tab.smul (a : Tab s p u v) {c : KC} (hc : Price 0 c) :
    Tab s p (c • u) (c • v) :=
  ⟨a.left.smul _, a.right.smul _, fun X x =>
    by simpa using (Silk.free hc).smul (a.silk X x)⟩

/-- Comparing backgrounds. -/
structure Bases (s : Stage) (p : ℝ) (G H : Rest) : Prop where
  left : G.Valid
  right : H.Valid
  silk (X : K4) : Mini s X → Silk p (penny s) (G.base X) (H.base X)

namespace Bases
variable {G H : Rest}

section
variable [ProfileTheory] [PlaneTheory]

theorem same (h : s.Valid) (p : ℝ) : Bases s p s.rest s.rest where
  left := (geometry h).geometry.valid
  right := (geometry h).geometry.valid
  silk X x :=
    .same (((geometry h).fieldTape.tape (cents s).1 x.x 0).base.center.mono (by
      linarith only [cents s]))

/-- Even at a faraway site, actual data can be compared with small cost,
since we have a strong enough comparison with possibly larger cost
and the ideal data themselves have small cost. -/
theorem local_bed (h : s.Valid) (hg : s.Timber G) {y} (hy : Place s y)
    (v : (bed s (s.keys G) y).Valid) (hp : p ≤ s.fy 0.2) :
    Bases s p (bed s (s.keys G) y) s.rest where
  left := v
  right := (geometry h).geometry.valid
  silk X x := by
    refine Silk.lower (.of_right (by eprice [s.weight_pos]) ((same h 0).silk X x).right
      (((Backdrop.local_bed h hg hy).base X x.shop.x).diff.mono (by eprice [s.weight_pos]))) hp

end

variable [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

/-- Comparing unmarked cubic actions. -/
theorem trio (h : Bases s p G H) {a b c d e f}
    (u : Tab s p a d) (v : Tab s p b e) (w : Tab s p c f) :
    Silk p (64*penny s) (G.trio a b c) (H.trio d e f) := by
  let g := h.left.field
  let k := h.right.field
  exact (pave_silk (w.left.reg.eePair (g.reg_D2 u.left.reg v.left.reg)).lifts
    (w.right.reg.eePair (k.reg_D2 u.right.reg v.right.reg)).lifts
    (fun X z => w.left.trim _ (fun i => z (by simp [i, EE.pair])))
    (fun X z => w.right.trim _ (fun i => z (by simp [i, EE.pair])))
    (fun X x => (w.silk X x).pair ((h.silk X x).D2 (penny_nonneg s)
      (u.worth.jet x) (v.worth.jet x)))).mono (by linarith only [cents s])

end Bases
end Bank
end

section
namespace Bank
open ZoomCalc Actor

/-! ## Lifting families of cubic couplings -/
section
variable [Zoom] [ProfileTheory] {E B : Type} [Reps E B] {S : Set E}
         {u v w : E → MF}
open Invoice

theorem kernel_lifts {G : Rest} (hg : G.Valid) {f : Base KC → KC} {d n}
    (c : Coeff d n f) : Lifts (fun X => f (G.base X)) := by
  induction c with
  | zero => exact LiftsOn.const _
  | atom => exact (hg.field.reg_base _).lifts
  | one | half => exact LiftsOn.const _
  | mono _ h i => exact i
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

variable [TransferTheory] [FilterTheory] [ArcTheory] {r : ℝ}

omit [ProfileTheory] in
theorem jet_lifts (hu : LiftsOn (Function.uncurry u) {z | z.1 ∈ S})
    (g : ∀ a ∈ S, ∀ X, Hol (u a) (disc r X)) (b) :
    LiftsOn (fun z : E × K4 => jet4 (u z.1) z.2 b) {z | z.1 ∈ S} := by
  have f (i j) : LiftsOn (Function.uncurry (fun a X => u a X i j)) {z | z.1 ∈ S} :=
    hu.entry i j
  have h (i j a) (ha : a ∈ S) (X) := ((g _ ha X).apply i).apply j
  cases b with
  | v i j => exact f ..
  | d k i j => exact D_lifts (f i j) (h i j) k
  | dd k l i j =>
    exact D_lifts (g := fun a => Cal.D l (fun X => u a X i j)) (p := r) (D_lifts (f i j) (h i j) l)
      (fun _ ha X => (h i j _ ha X).hol_difZ_const (.disc ..) _) k

variable [Request] [Design] [Forecast] {s : Stage}

structure Printed (s : Stage) (S : Set E) (u : E → MF) : Prop where
  tag (a) : a ∈ S → Tag s (u a)
  lifts : LiftsOn (Function.uncurry u) {z | z.1 ∈ S}

theorem D2_lifts {G : Rest} (hg : G.Valid) (hu : Printed s S u) (hv : Printed s S v)
    (i j) :
    LiftsOn (fun z : E × K4 => G.D2 (u z.1) (v z.1) z.2 i j) {z | z.1 ∈ S} := by
  have x := jet_lifts hu.lifts (fun _ ha => (hu.tag _ ha).hol)
  have y := jet_lifts hv.lifts (fun _ ha => (hv.tag _ ha).hol)
  simp_rw [G.expand_D2]
  exact .sum fun a _ => .sum fun b _ =>
    (((LiftsOn.snd .id).post (kernel_lifts hg (kernel_B a b i j).recipe)).mul (x a)).mul (y b)

theorem trio_lifts [IntegrationTheory] [GenericTheory] {G : Rest} (hg : G.Valid)
    (hu : Printed s S u) (hv : Printed s S v) (hw : Printed s S w) :
    LiftsOn (fun a => G.trio (u a) (v a) (w a)) S := by
  unfold Rest.trio couple
  apply pave_lifts (p := -s.bandN)
  · exact .sum (s := Finset.univ) fun i _ => .sum (s := Finset.univ) fun j _ =>
      (hw.lifts.entry i j).mul (D2_lifts hg hu hv i j)
  · exact fun a ha X e => (hw.tag _ ha).trim X (fun z => e (by simp [z, EE.pair]))

end

/-! ## Comparing marked actions

We estimate the Lagrangian expression; no field equation needed
here. In particular this handles varying/restoring cosmological
constant.
-/

abbrev Three := Fin 3

variable [Zoom]

structure Portfolio where
  G : Rest
  change : KC
  test : MF
  leg : Three → Slip

namespace Portfolio
variable (r : Portfolio)

abbrev duel := flush r.G.gc r.test r.leg
abbrev fees : Series (Option Three) KC := rates r.G r.change
@[irreducible] def note := r.G.paper r.fees r.duel bout
@[irreducible] def value := pave r.note

/-- Scaling the test and all the mark entries. -/
def scale (A : KC) : Portfolio :=
  ⟨r.G, A*r.change, A • r.test, fun i => ((r.leg i).1, A • (r.leg i).2)⟩

end Portfolio

variable [Request] [Design] [Forecast] {s : Stage} {r t : Portfolio}

structure Fair (s : Stage) (r : Portfolio) : Prop where
  valid : r.G.Valid
  reg : Reg r.test
  leaf (i) : Tag s (r.leg i).1
  marked (i) : Tag s (r.leg i).2

theorem Fair.scale (h : Fair s r) (A) : Fair s (r.scale A) :=
  ⟨h.valid, h.reg.const_smul _, h.leaf, fun i => (h.marked i).smul A⟩

omit [Request] [Design] [Forecast] in
theorem others (I : Code Three) :
    I = 0 ∨ I = mark ∨ (∃ i, I = leg i) ∨ (∃ i, I = leg i + mark) ∨
      ∀ r : Portfolio, r.duel I = 0 := by
  by_contra! h
  obtain ⟨a, b, c, d, r, e⟩ := h
  exact e (flush_other _ _ _ a b c d)

open Portfolio (duel)

theorem Fair.reg_duel [ProfileTheory] (h : Fair s r) (I) : Reg (r.duel I) := by
  rcases others I with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | z
  · rw [duel, flush_zero]; exact h.valid.field.reg_gc
  · rw [duel, flush_mark]; exact h.reg
  · rw [duel, flush_leg]; exact (h.leaf i).reg
  · rw [duel, flush_marked]; exact (h.marked i).reg
  · rw [z]; exact .zero

theorem Fair.trim_duel (h : Fair s r) {I} (h₀ : I ≠ 0) (hm : I ≠ mark) : Trim s (r.duel I) := by
  rcases ((others I).resolve_left h₀).resolve_left hm with ⟨i, rfl⟩ | ⟨i, rfl⟩ | z
  · rw [duel, flush_leg]; exact (h.leaf i).trim
  · rw [duel, flush_marked]; exact (h.marked i).trim
  · rw [z]; intro X e; exact (e rfl).elim

open Invoice

section
omit [Request] [Design] [Forecast]

abbrev file (r : Portfolio) := r.G.post r.fees r.duel

theorem file_zero (r : Portfolio) (X a) : file r X a 0 = r.G.base X a :=
  (r.G.post_congr (I := 0)
    (show r.fees 0 = r.G.rate 0 by simp [Portfolio.fees, Rest.rate])
    (show r.duel 0 = r.duel 0 from rfl) X a).trans
      (r.G.post_head (flush_zero ..) X a)

theorem file_off (r : Portfolio) (X) {I} (h : I ≠ 0) (a) :
    file r X a I = base (r.fees I) 0 0 (jet4 (r.duel I) X) a := by
  classical
  cases a <;> simp [file, Rest.post, Series.C_apply, h, base]

theorem recipe_reg {m d n} {f : File (Option Three) KC → KC} (h : Recipe m d n f)
    {v : K4 → File (Option Three) KC} (u : ∀ a j, Reg (fun X => v X a j)) :
    Reg (fun X => f (v X)) := by
  induction h with
  | atom => exact u ..
  | zero | one | half => exact .const _
  | mono _ _ i => exact i
  | neg _ i => exact i.neg
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
theorem paper_eq {σ : Type} [Finite σ] (G : Rest) (p g) (I : MI σ) :
    G.paper p g I = fun X => (G.post p g X).lagr I := rfl
theorem file_note (r : Portfolio) : r.note = fun X => (file r X).lagr bout := by
  unfold file Portfolio.note; rw [paper_eq]

end

theorem Fair.reg_note [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (h : Fair s r) : Reg r.note := by
  rw [file_note]
  refine recipe_reg (Invoice.lagr bout) (v := file r) ?_
  intro a I
  by_cases e : I = 0
  · simp_rw [e, file_zero]
    exact h.valid.field.reg_base a
  · simp_rw [file_off r _ e]
    cases a
    case metric k => exact (h.reg_duel I).jet4.apply k
    all_goals exact .const _

theorem Fair.trim_note (h : Fair s r) : Trim s r.note := by
  rw [file_note]
  intro X e; by_contra x
  refine e ((Invoice.lagr bout).vanish (file r X) (some 0) ?_ (by simp [Code.bout_apply]))
  intro I _ hp a
  have z : I ≠ 0 := by rintro rfl; simp at hp
  have v : I ≠ mark := by
    classical
    rintro rfl; simp [mark, MI.basis_apply] at hp
  rw [file_off _ _ z, (h.trim_duel z v).jet_off x, Portfolio.fees, rates_off _ _ z v]
  cases a <;> rfl

open Dial (turn turn_apply gain gain_war)

theorem Fair.value_scale [ProfileTheory] [Cal.ZoomTheory]
    (h : Fair s r) (A) : (r.scale A).value = A * r.value := by
  let z : Option Three → KC := Option.elim' A (fun _ => 1)
  have e : (r.scale A).duel = turn z r.duel := by
    apply Series.ext
    intro I
    rw [turn_apply]
    rcases others I with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | g
    · simp [duel]; rfl
    · rw [duel, duel, flush_mark, flush_mark, mark, Dial.gain_basis]; rfl
    · rw [duel, duel, flush_leg, flush_leg, leg, Dial.gain_basis]
      change _ = (1:KC) • _
      rw [one_smul]; rfl
    · rw [duel, duel, flush_marked, flush_marked, Dial.gain_add, leg, mark,
          Dial.gain_basis, Dial.gain_basis]
      change _ = (1*A) • _
      rw [one_mul]; rfl
    · rw [g, g, smul_zero]
  have b : gain z bout = A := by simp [bout, gain_war, mark, z]
  have q : (r.scale A).note = A • r.note := by
    have g : (r.scale A).G = r.G := rfl
    have f : (r.scale A).fees = rates r.G (z none*r.change) := rfl
    rw [Portfolio.note, Portfolio.note, g, f, e, Dial.paper z r.G
      (Dial.rates z r.G r.change) h.reg_duel, b, Portfolio.fees]
  have p (f : K4 → KC) : pave (A • f) = A * pave f := pave_smul f A
  rw [Portfolio.value, Portfolio.value, q, p]

structure Linked (s : Stage) (p : ℝ) (r t : Portfolio) : Prop where
  bases : Bases s p r.G t.G
  change : Silk p (penny s) r.change t.change
  test : Worth s p r.test t.test
  leaf (i) : Tab s p (r.leg i).1 (t.leg i).1
  marked (i) : Tab s p (r.leg i).2 (t.leg i).2

namespace Linked
variable {p : ℝ} (h : Linked s p r t)
include h

theorem left (reg : Reg r.test) : Fair s r :=
  ⟨h.bases.left, reg, fun i => (h.leaf i).left, fun i => (h.marked i).left⟩

theorem right (reg : Reg t.test) : Fair s t :=
  ⟨h.bases.right, reg, fun i => (h.leaf i).right, fun i => (h.marked i).right⟩

variable [ArcTheory]

theorem compare {X} (x : Mini s X) (I a) :
    Silk p (4*penny s) (file r X a I) (file t X a I) := by
  have e : penny s ≤ 4*penny s := by linarith only [cents s]
  by_cases z : I = 0
  · rw [z, file_zero, file_zero]
    exact ((h.bases.silk _ x).apply a).mono e
  rw [file_off _ _ z, file_off _ _ z]
  cases a
  case metric i =>
    change Silk _ _ (jet4 (r.duel I) X i) (jet4 (t.duel I) X i)
    rcases (others I).resolve_left z with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | g
    · rw [duel, duel, flush_mark, flush_mark]; exact (h.test.jet x).apply _
    · rw [duel, duel, flush_leg, flush_leg]; exact ((h.leaf j).worth.jet x).apply _
    · rw [duel, duel, flush_marked, flush_marked]; exact ((h.marked j).worth.jet x).apply _
    · rw [g, g, jet4_zero]; exact .zero
  case lam =>
    change Silk _ _ (r.fees I) (t.fees I)
    unfold Portfolio.fees
    by_cases i : I = mark
    · rw [i, rates_mark, rates_mark]; exact h.change.mono e
    rw [rates_off _ _ z i, rates_off _ _ z i]
    exact .zero
  all_goals exact .zero

theorem note {X} (x : Mini s X) : Silk p (152*penny s) (r.note X) (t.note X) := by
  have k := Silk.recipe (lagr bout) (by linarith only [cents s]) (h.compare x)
  have n : (bout : Code Three).size = 4 := by simp [bout, Code.size_war, mark, Three]
  rw [n] at k
  have e : (↑(18 + 5 * 4 : ℕ) : ℝ) * (4*penny s) = 152*penny s := by push_cast; ring
  rw [file_note, file_note, ← e]; exact k

theorem value [ProfileTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    (a : Reg r.test) (b : Reg t.test) :
    Silk p (160*penny s) r.value t.value := by
  have u := h.left a
  have v := h.right b
  rw [Portfolio.value, Portfolio.value]
  exact (pave_silk u.reg_note.lifts v.reg_note.lifts u.trim_note v.trim_note
    (fun _ x => h.note x)).mono (by linarith only [cents s])

end Linked

end Bank
end

section
namespace Bank
open ZoomCalc Actor

variable [Request] [Design] [Forecast] [Zoom] {s : Stage}

/-! ## Pricing on the model

We will use a model denominator with exactly matched frequencies
(centered and snapped). For the variation numerator of the fee,
we allow the input reeds to be exactly those of the actual interaction
at the observation site. In particular the model labels there need
not add up to zero.
-/

/-- Three reed slots. -/
abbrev Slots := Three → Reed

def cube (s : Stage) (d : Slots) : KC :=
  s.rest.trio (wave0 s (d 0)) (wave0 s (d 1)) (wave0 s (d 2))

/-- Data for the fee numerator. -/
def purse (s : Stage) (L : MF) (d : Slots) : Portfolio :=
  ⟨s.rest, 0, L, fun i => (wave0 s (d i), var0 s 0 L (d i))⟩

def Local (s : Stage) (d : Slots) : Prop :=
  ∀ i, Lift.Here s (d i)

/-- A stage and its model bounds. -/
structure Office (s : Stage) : Prop where
  valid : s.Valid
  ensemble : Mode.Ensemble s
  bounds : Lift.Bounds s

theorem office [ModeTheory] [LiftTheory] (h : s.Valid) : Office s :=
  ⟨h, ModeTheory.ensemble h, LiftTheory.bounds h⟩

abbrev Fiscal (s : Stage) := Bud s (tag s 0).ell

namespace Office
variable {r : Reed} {L : MF}
variable (h : Office s)
include h

theorem opp (v : Lift.Here s r) : Lift.Here s r.opp where
  test := by
    change s.Tuned _
    rw [Plane.baseNote_opp]
    exact (h.ensemble.ideal.playing v.test).opp
  pitch := neg_div_neg_eq r.B r.q ▸ v.pitch
  level := by change Price 0 (_ / -r.q); rw [div_neg]; exact v.level.neg

theorem printed {E B : Type} [Reps E B] {S : Set E} {u : E → Reed}
    (l : LiftsOn u S) (a : ∀ x ∈ S, Lift.Here s (u x)) :
    Printed s S (fun x => wave0 s (u x)) where
  tag x hx := .sized (h.bounds.wave (a x hx))
  lifts := by
    have b := (lifts_base s).comp l fun x hx => (a x hx).test
    have v : LiftsOn (fun z : E × K4 => (s.baseNote (u z.1), z.2)) {z | z.1 ∈ S} :=
      .pair (b.comp (.fst .id) (fun _ e => e)) (.snd .id)
    have q := h.ensemble.ideal.liftable.X.comp v fun z e => (a z.1 e).test
    exact q

omit h in
theorem ok (s : Stage) : OkTag s 0 := ⟨.zero, .zero⟩

theorem sized (b : Fiscal s L) (a : Lift.Here s r) :
    Lift.Sized s ((s.baseNote r).lab+mute (tag s 0).ell) (var0 s 0 L r) :=
  h.bounds.var (ok s) b a

variable {w : Reed} {p : ℝ}

theorem tab (a : Lift.Here s r) (e : Lift.Here s w) (diff : Price p (r-w)) :
    Tab s p (wave0 s r) (wave0 s w) :=
  tab_sized (h.bounds.wave a) (h.bounds.wave e) (h.bounds.wave_lip a e diff)

theorem tab_var {M} (b : Fiscal s L) (c : Fiscal s M) (cost : Balm p (L-M))
    (a : Lift.Here s r) (e : Lift.Here s w) (d : Price p (r-w)) :
    Tab s p (var0 s 0 L r) (var0 s 0 M w) :=
  tab_sized (h.sized b a) (h.sized c e) (h.bounds.var_lip (ok s) b c a e cost d)

section
omit h
variable {X : K4} {M : MF}

theorem leaf (s : Stage) : leafRate s ≤ penny s :=
  (width s).trans (by linarith only [cents s])

theorem cost (b : Fiscal s L) (x : Mini s X) : Price (-penny s) (L X) :=
  (spread b.twig b.balm (cents s).1 x.x).mono (by push_cast; linarith only [cents s])

theorem hol (b : Fiscal s L) (X) : Hol L (disc (penny s) X) :=
  (b.twig.uniform.hol X).mono (disc_anti (leaf _))

theorem test_silk (b : Fiscal s L) (c : Fiscal s M) (d : Balm p (L-M)) (x : Mini s X) :
    Silk p (penny s) (L X) (M X) :=
  ⟨cost b x, cost c x, (spread (b.twig.sub c.twig) d (cents s).1 x.x).mono
    (by push_cast; linarith only [cents s])⟩

end

variable {d f : Slots} [ProfileTheory] [PlaneTheory]
         [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem cube_silk (a : Local s d) (b : Local s f) (c : Price p (d-f)) :
    Silk p (64*penny s) (cube s d) (cube s f) :=
  have t i := h.tab (a i) (b i) (c.apply i)
  (Bases.same h.valid _).trio (t 0) (t 1) (t 2)

theorem cube_price (a : Local s d) : Price (-(64*penny s)) (cube s d) :=
  (h.cube_silk a a (p := 0) (by simp)).left

variable [TransferTheory] [FilterTheory]

theorem cube_lifts {E B : Type} [Reps E B] {S : Set E} {u : E → Slots}
    (l : LiftsOn u S) (a : ∀ x ∈ S, Local s (u x)) :
    LiftsOn (fun x => cube s (u x)) S := by
  have t i := h.printed (l.apply i) (fun x hx => a x hx i)
  exact trio_lifts (geometry h.valid).geometry.valid (t 0) (t 1) (t 2)

section
omit [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem linked (F : Fiscal s L) (a : Local s d) (b : Local s f) (c : Price p (d-f)) :
    Linked s p (purse s L d) (purse s L f) where
  bases := Bases.same h.valid _
  change := .zero
  test := ⟨fun X _ => hol F X, fun X _ => hol F X, fun _ x =>
    (Silk.same (cost F x)).mono (by linarith only [cents s])⟩
  leaf i := h.tab (a _) (b _) (c.apply i)
  marked i := h.tab_var F F (fun _ _ => by simp) (a _) (b _) (c.apply i)

theorem fair (F : Fiscal s L) (a : Local s d) : Fair s (purse s L d) :=
  (h.linked F a a (p := 0) (by simp)).left F.twig.reg

end

theorem purse_silk (F : Fiscal s L) (a : Local s d) (b : Local s f) (c : Price p (d-f)) :
    Silk p (160*penny s) (purse s L d).value (purse s L f).value :=
  (h.linked F a b c).value F.twig.reg F.twig.reg

end Office
end Bank
end

/-!
# Model bonds

The centered, snapped bond gives the cubic denominator for our
calculations. Here we do the price and lift bookkeeping for this
choice. We derive

* estimates and liftability for the pole-swap model;
* stable fees on local bonds, for three orientations of the marked
  cubic, using centered denominators but unsnapped numerators.
-/

open ZoomCalc
open scoped ComplexConjugate

namespace Actor.Silk

variable {A : Type} [Field A] [Prices A] [PriceMul A] [PriceGroup A] [PriceInv A]
         {p c d : ℝ} {x y : A}

theorem inv (h : Silk p c x y) (a : Low d x) (b : Low d y) :
    Silk p (c+2*d) x⁻¹ y⁻¹ := by
  have e : -c ≤ d := le_of_not_gt fun g => a (h.left.high g)
  refine ⟨a.inv.mono (by linarith only [e]), b.inv.mono (by linarith only [e]), ?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by
    have := a.ne_zero; have := b.ne_zero; field_simp]
  exact (h.symm.diff.div (a.mul b)).mono (by linarith only)

theorem inv_exact (a : ExactPrice d x) (b : ExactPrice d y)
    (v : Price (p+d) (x-y)) : Silk p d x⁻¹ y⁻¹ := by
  simpa only [show -d+2*d = d by ring] using
    inv (p := p) (c := -d) ⟨by simpa using a.1, by simpa using b.1, by simpa⟩ a.2 b.2

variable [Zoom]

theorem re {x y : KC} (h : Silk p c x y) : Silk p c x.re y.re :=
  ⟨h.left.re, h.right.re, by simpa using h.diff.re⟩

theorem normSq {x y : KC} (h : Silk p c x y) : Silk p (c+c) x.normSq y.normSq := by
  have h := h.mul h.conjKC
  rw [KC.mul_conj, KC.mul_conj] at h
  simpa using h.re

end Actor.Silk

namespace Bank
open Actor

variable [Request] [Design] [Forecast] [Zoom]

abbrev tip := feeInput
abbrev net := feePrecision

/-- Stage hypotheses for bonds. -/
structure Table (s : Stage) (t E : ℝ) : Prop extends Office s where
  trueScale : Bond.TrueScale s t
  range : Bond.Range s E

/-- Bond card. -/
structure Card (s : Stage) (t E : ℝ) (z : Bond) : Prop extends Table s t E where
  v : z.Valid s t E

variable {s : Stage} {t E p : ℝ} {z w : Bond}

theorem Table.card (h : Table s t E) (v : z.Valid s t E) : Card s t E z :=
  ⟨h, v⟩

theorem Table.pos (h : Table s t E) : 0 < E := Bond.gap_positive h.range

theorem Table.tip_le (h : Table s t E) : tip s ≤ E :=
  le_trans (by eprice [s.weight_pos]) (Bond.gap_slot h.range)

theorem tip_cost (s : Stage) : net s + reserve s ≤ tip s := by eprice [s.weight_pos]

theorem Table.τ (h : Table s t E) : Price (-penny s) s.τ :=
  h.valid.frame.drift.τ_price.mono (by eprice [s.weight_pos])

theorem Table.τ_low (h : Table s t E) : Low (penny s) s.τ := by
  have d := h.valid.frame.drift
  have p := d.τ_inv_price.inv (inv_ne_zero d.τ_pos.ne')
  rw [inv_inv] at p
  exact p.mono (by eprice [s.weight_pos])

theorem Table.boundsPlane [PlaneTheory] (h : Table s t E) : s.toPlane.Bounds :=
  h.valid.frame.plane.bounds

namespace Card
variable (h : Card s t E z)
include h

theorem there (y) : Card s t E (z.there y) := ⟨h.toTable, h.v.there y⟩

/-! ## Geometry -/

variable [PlaneTheory]

theorem group : Low 0 (s.c*z.1.q*z.2.q) := by
  simpa only [add_zero] using
    (h.boundsPlane.c.exactPrice.low.mul h.v.window₁.low).mul h.v.window₂.low

theorem target_price : Price 0 (z.target s) := (h.v.target_limits h.valid).1.price

theorem target_low : Low s.bandN (z.target s) := by
  have k : Low (2*s.bandN) ((z.target s)^2) := by
    rw [h.v.target_sq h.valid]
    exact ((h.boundsPlane.κ.exactPrice.low.neg.mul h.v.window₃.low).div
      ((h.boundsPlane.c.price.mul h.v.window₁.price).mul h.v.window₂.price)
      h.group.ne_zero).mono (by linarith only)
  have k := k.sqrt (sq_nonneg _)
  rw [K.sqrt_sq_eq_abs] at k
  exact (k.of_abs_le (le_of_eq (abs_abs _))).mono (by linarith only)

theorem shift_ne : z.shift ≠ 0 := by
  intro e
  have v := h.v.gap.price.high h.pos
  rw [Bond.Gap, e] at v
  apply h.boundsPlane.κ.exactPrice.low
  simpa using v

theorem sign_eq : z.sign = z.shift/|z.shift| := by
  rcases lt_or_gt_of_ne h.shift_ne with e | e
  · simp [Bond.sign, not_lt_of_ge e.le, abs_of_neg e, h.shift_ne]
  · simp [Bond.sign, e, abs_of_pos e, h.shift_ne]

theorem solve {x} (sign : ∃ u : K, 0 ≤ u ∧ x = z.sign*u)
    (sq : Price p (x^2-(z.target s)^2)) :
    Price (p-s.bandN) (x-z.target s) := by
  have l : Low s.bandN (x+z.target s) := by
    apply h.target_low.of_abs_le
    obtain ⟨u, hu, rfl⟩ := sign
    rw [Bond.target, ← mul_add, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    exact (le_add_of_nonneg_left hu).trans (le_abs_self _)
  have g := sq.div l
  rwa [sq_sub_sq, mul_div_cancel_left₀ _ l.ne_zero] at g

theorem shift_snap : Price (E - s.bandN - s.bandN) (z.shift - z.target s) := by
  refine h.solve ⟨_, abs_nonneg z.shift, ?_⟩ ?_
  · rw [h.sign_eq, div_mul_cancel₀ _ (abs_ne_zero.mpr h.shift_ne)]
  · rw [h.v.target_sq h.valid]
    have a := (h.v.gap.price.mul h.v.window₃.price).div h.group
    apply Price.mono _ (show E-s.bandN ≤ E+-s.bandN-0 by linarith only)
    convert a using 1
    unfold Bond.Gap
    have := h.v.pos; have := h.v.pos₂; have := h.v.δ_pos; have := h.boundsPlane.c.ne
    field_simp
    ring

end Card

/-- Orientation where a bond's first reed has transverse label zero. -/
def origin (z : Bond) := z.1.B/z.1.q

namespace Card
variable (h : Card s t E z)
include h

theorem first_zero : (z.there (origin z)).1.B = 0 :=
  sub_eq_zero.mpr (div_mul_cancel₀ _ h.v.pos.ne').symm

theorem here : (z.there (origin z)).Here := by
  left; rw [h.first_zero, zero_div]; exact .zero

variable [PlaneTheory]

theorem snap : Price (E-penny s) (z.there (origin z) - z.center s) := by
  have v : (z.there (origin z)).2.B = z.shift*z.2.q := by
    rw [Bond.shift, sub_mul, div_mul_cancel₀ _ h.v.pos₂.ne']
    rfl
  have same {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] (x : A) :
      Price (E-penny s) (x-x) := by simp
  refine ⟨⟨⟨?_, same _⟩, same _⟩, ⟨?_, same _⟩, same _⟩
  · change Price _ ((z.there _).1.B-0)
    rw [h.first_zero]; exact same _
  · change Price _ ((z.there _).2.B-z.target s*z.2.q)
    rw [v, ← sub_mul]
    exact (h.shift_snap.mul h.v.window₂.price).mono (by linarith only [cents s])

theorem center (g : Card s t E w) (side : z.sign = w.sign)
    (a : Price p (z.1.q-w.1.q)) (b : Price p (z.2.q-w.2.q))
    (d : Price p (z.1.2-w.1.2)) (e : Price p (z.2.2-w.2.2)) :
    Price (p-penny s) (z.center s - w.center s) := by
  have le : p-penny s ≤ p := by linarith only [cents s]
  have lt : p-s.bandN ≤ p := by linarith only [cents s]
  have x : Silk p s.bandN z.1.q w.1.q :=
    ⟨h.v.window₁.price, g.v.window₁.price, a.mono lt⟩
  have y : Silk p s.bandN z.2.q w.2.q :=
    ⟨h.v.window₂.price, g.v.window₂.price, b.mono lt⟩
  have T : Price (p-3*s.bandN) (z.target s^2-w.target s^2) := by
    rw [h.v.target_sq h.valid, g.v.target_sq g.valid, div_eq_mul_inv, div_eq_mul_inv]
    exact (((Silk.free h.boundsPlane.κ.price.neg).mul (y.sub x)).mul
      ((((Silk.free h.boundsPlane.c.price).mul x).mul y).inv h.group g.group)).diff.mono
      (by linarith only)
  have U : Silk p (4*s.bandN) (z.target s) (w.target s) := by
    have m : -(4*s.bandN) ≤ 0 := by linarith only [cents s]
    refine ⟨h.target_price.mono m, g.target_price.mono m, ?_⟩
    exact (g.solve ⟨_, K.sqrt_nonneg _, by rw [← side]; rfl⟩ T).mono (by linarith only)

  exact ⟨⟨⟨show Price _ ((0:K)-0) by simp, a.mono le⟩, d.mono le⟩,
    ⟨(U.mul y).diff.mono (by linarith only [cents s]), b.mono le⟩, e.mono le⟩

theorem first (a : z.Here) : Price 0 (origin z) := by
  rcases a with a | a
  · exact a
  have k := a.sub (h.v.shift_limits h.valid h.pos).1.price
  rwa [Bond.shift, sub_sub_cancel] at k

theorem twin_center (g : Card s t E w) (a : z.Here) (b : w.Here)
    (d : Price (tip s) (z-w)) :
    Price (tip s-penny s) (z.center s - w.center s) := by
  have l : tip s-penny s ≤ tip s := by linarith only [cents s]
  have k : Silk (tip s) 0 (origin z) (origin w) := by
    refine ⟨by simpa using h.first a, by simpa using g.first b, ?_⟩
    have v : Price (tip s) ((z.1.B-w.1.B)-origin w*(z.1.q-w.1.q)) :=
      d.1.1.1.sub (((g.first b).mul d.1.1.2).mono (by linarith only))
    convert v.div h.v.window₁.low using 1
    have := h.v.pos; have := g.v.pos
    unfold origin; field_simp; ring
  have step {x y : Reed} (u : Price (tip s) (x-y))
      (l₁ : Price (-s.bandN) x.q) (l₂ : Price (-s.bandN) y.q) :
      Price (tip s-penny s) (localReed (origin z) x - localReed (origin w) y) := by
    refine ⟨⟨?_, u.1.2.mono l⟩, u.2.mono l⟩
    have v : Silk (tip s) s.bandN x.q y.q :=
      ⟨l₁, l₂, u.1.2.mono (by linarith only [cents s])⟩
    change Price _ ((_-_)-(_-_))
    rw [sub_sub_sub_comm]
    exact (u.1.1.mono l).sub ((k.mul v).diff.mono (by linarith only [cents s]))

  have v : Price (tip s-penny s) (z.there (origin z)-w.there (origin w)) :=
    ⟨step d.1 h.v.window₁.price g.v.window₁.price, step d.2 h.v.window₂.price g.v.window₂.price⟩
  have e : tip s-penny s ≤ E-penny s := by linarith only [h.tip_le]
  convert (v.add (g.snap.mono e)).sub (h.snap.mono e) using 1
  abel

end Card

/-! ## Orientations -/

inductive Face
| swap
| rev
| join

section
omit [Request] [Design] [Forecast]

namespace Face

def hand (o : Face) (n₁ n₂ : Note) : Hand :=
  match o with
  | swap => Hand.of n₁ n₂
  | rev => (Hand.of n₁ n₂).opp
  | join => Hand.join n₁ n₂

def slots (o : Face) (z : Bond) : Slots :=
  match o with
  | swap => ![z.1.opp, z.2, z.diff.opp]
  | rev => ![z.1, z.2.opp, z.diff]
  | join => ![z.1, z.diff, z.2.opp]

theorem opp_price {a b : Reed} (h : Price p (a-b)) : Price p (a.opp-b.opp) := by
  have k : Price p (b-a) := by simpa using h.neg
  unfold Reed.opp
  exact ⟨by simpa only [Prod.fst_sub, Prod.snd_sub, neg_sub_neg] using k.1,
    by simpa only [Prod.fst_sub, Prod.snd_sub, neg_sub_neg] using k.2.1, h.2.2⟩

omit [Zoom] in
theorem three {A : Type} {P : Three → A} {Q : A → Prop}
    (a : Q (P 0)) (b : Q (P 1)) (c : Q (P 2)) : ∀ i, Q (P i) := by
  intro i; fin_cases i <;> assumption

theorem price (o : Face) (h : Price p (z-w)) : Price p (o.slots z - o.slots w) := by
  have d : Price p (z.diff-w.diff) := by
    unfold Bond.diff
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub]
    · rw [sub_sub_sub_comm]; exact h.2.1.sub h.1.1
    · rw [sub_self]; exact .zero
    · rw [sub_sub_sub_comm]; exact h.2.2.2.sub h.1.2.2
  cases o
  · exact three (P := _) (Q := Price p) (opp_price h.1) h.2 (opp_price d)
  · exact three (P := _) (Q := Price p) h.1 (opp_price h.2) d
  · exact three (P := _) (Q := Price p) h.1 d (opp_price h.2)

def bar (o : Face) (x : KC) :=
  match o with
  | swap => x
  | rev | join => conj x

theorem silk (o : Face) {x y : KC} {c} (h : Silk p c x y) :
    Silk p c (o.bar x) (o.bar y) := by
  cases o; exact h; exact h.conjKC; exact h.conjKC

theorem low (o : Face) {x : KC} (h : Low p x) : Low p (o.bar x) := by
  cases o; exact h; exact h.conj; exact h.conj

end Face
end

variable [PlaneTheory]

omit [PlaneTheory] in
theorem Office.local_slots (h : Office s) (o : Face)
    (a : Lift.Here s z.1) (b : Lift.Here s z.2) (c : Lift.Here s z.diff) :
    Local s (o.slots z) := by
  cases o
  · exact Face.three (h.opp a) b (h.opp c)
  · exact Face.three a (h.opp b) c
  · exact Face.three a c (h.opp b)

namespace Card
variable (h : Card s t E z)
include h

theorem slots (here : z.Here) (o : Face) : Local s (o.slots z) := by
  have a := h.first here
  have l := h.v.shift_limits h.valid h.pos
  have u (r : Reed) (w : Bond.Window s r.q r.level) (v : r.Valid) (k : Price 0 (r.B/r.q)) :
      Lift.Here s r :=
    ⟨Bond.window_test w v (k.mono (by eprice [s.weight_pos])), k, w.level.price⟩
  refine h.local_slots _ (u _ h.v.window₁ h.v.fst a) (u _ h.v.window₂ h.v.snd ?_)
    (u _ h.v.window₃ h.v.diff_valid ?_)
  · simpa only [Bond.shift, origin, sub_add_cancel] using l.1.price.add a
  · simpa only [← h.v.diff_pitch, origin, sub_add_cancel] using l.2.price.add a

open Face (swap)

theorem snapped : Local s (swap.slots (z.center s)) := by
  obtain ⟨a, b, c⟩ := h.v.centered h.valid
  exact h.local_slots _ ⟨a.test, a.pitch, a.level⟩ ⟨b.test, b.pitch, b.level⟩ ⟨c.test, c.pitch, c.level⟩

theorem denom : z.c₀ s = cube s (swap.slots (z.center s)) := by
  have a : (z.model s).a = s.baseNote (z.center s).1.opp := by rw [Plane.baseNote_opp]; rfl
  rw [Bond.c₀, Hand.c, a, h.v.model_d h.valid, ← Plane.baseNote_opp]
  rfl

omit [PlaneTheory] in
theorem low : Low (debit s) (z.c₀ s) := h.trueScale z E h.range h.v

variable [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem c₀ (g : Card s t E w) (c : Price (p-penny s) (z.center s - w.center s)) :
    Silk p (65*penny s) (z.c₀ s) (w.c₀ s) := by
  rw [h.denom, g.denom]
  have x := h.cube_silk h.snapped g.snapped (swap.price c)
  have e : -(65*penny s) ≤ -(64*penny s) := by linarith only [cents s]
  exact ⟨x.left.mono e, x.right.mono e, x.diff.mono (by linarith only)⟩

theorem m₀ (g : Card s t E w) (c : Price (p-penny s) (z.center s - w.center s))
    (gap : Price (p+E) (z.Gap s - w.Gap s)) :
    Silk p (E+reserve s) (z.m₀ s) (w.m₀ s) := by
  rw [Bond.m₀, Bond.m₀, div_eq_mul_inv, div_eq_mul_inv]
  exact (((h.c₀ g c).normSq.neg.mul (Silk.same h.τ)).mul
    (Silk.inv_exact h.v.gap g.v.gap gap)).mono (by linarith only [cents s])

theorem price :
    Price (-E-reserve s) (z.m₀ s) ∧ Low (-E+reserve s) (z.m₀ s) := by
  constructor
  · exact (h.m₀ h (p := 0) (by simp) (by simp)).left.mono (by linarith only)
  · exact ((h.low.normSq.neg.mul h.τ_low).div h.v.gap.price h.v.gap.low.ne_zero).mono
      (by linarith only [cents s])

theorem lip (g : Card s t E w) (e : z.1.2 = w.1.2) (f : z.2.2 = w.2.2)
    (side : z.sign = w.sign) (a : Price p (z.1.q-w.1.q)) (b : Price p (z.2.q-w.2.q))
    (gap : Price (p+E) (z.Gap s-w.Gap s)) :
    Price (p-E-reserve s) (z.m₀ s - w.m₀ s) :=
  (h.m₀ g (h.center g side a b (by simp [e]) (by simp [f])) gap).diff.mono (by linarith only)

theorem twin (g : Card s t E w) (a : z.Here) (b : w.Here) (c : Price (tip s) (z-w))
    (gap : Price (tip s+E) (z.Gap s-w.Gap s)) :
    Price (net s-E) (z.m₀ s - w.m₀ s) :=
  (h.m₀ g (h.twin_center g a b c) gap).diff.mono (by linarith only [tip_cost s])

end Card

variable [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
         [TransferTheory] [FilterTheory]

/-! ## Liftability -/

theorem Table.lifts (h : Table s t E) :
    LiftsOn (fun z : Bond => z.m₀ s) {z | z.Valid s t E} := by
  let S := {z : Bond | z.Valid s t E}
  have c {z} (a : z ∈ S) := h.card a
  have x : LiftsOn (fun z => z.1) S := .fst .id
  have y : LiftsOn (fun z => z.2) S := .snd .id
  have q := x.fst.snd
  have r := y.fst.snd
  have w : LiftsOn Bond.shift S :=
    (y.fst.fst.div r fun _ a => (c a).v.pos₂.ne').sub
      (x.fst.fst.div q fun _ a => (c a).v.pos.ne')
  have i : LiftsOn Bond.sign S :=
    (w.div w.abs fun _ a => abs_ne_zero.mpr (c a).shift_ne).congr
      fun _ a => (c a).sign_eq.symm
  have d := r.sub q
  have u := ((LiftsOn.const s.c).mul q).mul r
  have g : LiftsOn (fun z => z.Gap s) S :=
    .add (.const _) ((u.div d fun _ a => (c a).v.δ_pos.ne').mul (w.pow 2))
  have v : LiftsOn (fun z => z.target s) S :=
    i.mul (LiftsOn.sqrt (.div (.mul (.const _) d) u fun _ a => (c a).group.ne_zero))
  have j : LiftsOn (fun z => z.center s) S :=
    .pair (.pair (.pair (.const _) q) x.snd) (.pair (.pair (v.mul r) r) y.snd)

  have f : LiftsOn (fun z => (z.center s).diff) S :=
    .pair (j.snd.fst.sub j.fst.fst) (.pair (.const _) (j.snd.snd.snd.sub j.fst.snd.snd))
  have l : LiftsOn (fun z => Face.swap.slots (z.center s)) S := by
    have opp {f : Bond → Reed} (l : LiftsOn f S) : LiftsOn (fun z => (f z).opp) S :=
      .pair l.fst.neg (.pair l.snd.fst.neg l.snd.snd)
    apply LiftsOn.pi
    intro i; fin_cases i
    · exact opp j.fst
    · exact j.snd
    · exact opp f
  have k : LiftsOn (fun z => z.c₀ s) S :=
    (h.cube_lifts l (fun _ a => (c a).snapped)).congr fun _ a => (c a).denom.symm
  exact (k.normSq.neg.mul (.const s.τ)).div g fun _ a => (c a).v.gap.low.ne_zero

/-! ## Fee models -/

/-- Logarithmic response on an orientation. A local model ratio. -/
def Face.fee (o : Face) (s : Stage) (L : MF) (z : Bond) : KC :=
  (purse s L (o.slots z)).value / o.bar (z.c₀ s)

/-- Fee for a swap, using both orientations. -/
def swapFee (s : Stage) (L : MF) (z : Bond) :=
  Face.swap.fee s L z + Face.rev.fee s L z

omit [PlaneTheory] [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] in
/-- Pricing tool for either fee ratio comparison. -/
theorem fee_ratio {x y a b : KC}
    (u : Silk (tip s) (160*penny s) x y)
    (v : Silk (tip s) (65*penny s) a b) (l : Low (debit s) a) (r : Low (debit s) b) :
    Price (-(s.ny (s.v 230.12))) (x/a) ∧ Price (net s) (x/a-y/b) := by
  have k : Silk (tip s) (reserve s) (x/a) (y/b) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (u.mul (v.inv l r)).mono (by linarith only [cents s])
  exact ⟨k.left.mono (by eprice [s.weight_pos]),
    k.diff.mono (by linarith only [tip_cost s])⟩

variable {L : MF}

theorem Table.fee (h : Table s t E) (b : Fiscal s L) (o : Face) :
    Bond.Fee s t E (o.fee s L) := by

  have k {z w : Bond} (f : Card s t E z) (g : Card s t E w) (x : z.Here) (y : w.Here)
      (c : Price (tip s) (z-w)) :=
    fee_ratio (h.purse_silk b (f.slots x _) (g.slots y _) (o.price c))
      (o.silk (f.c₀ g (f.twin_center g x y c))) (o.low f.low) (o.low g.low)
  exact ⟨fun a x => (k (h.card a) (h.card a) x x (by simp)).1,
         fun a d x y c => (k (h.card a) (h.card d) x y c).2⟩

theorem Table.swap_fee (h : Table s t E) (b : Fiscal s L) :
    Bond.Fee s t E (swapFee s L) := by
  have f := h.fee b .swap
  have g := h.fee b .rev
  refine ⟨fun a x => (f.price a x).add (g.price a x), fun a d x y c => ?_⟩
  rw [swapFee, swapFee, add_sub_add_comm]
  exact (f.stable a d x y c).add (g.stable a d x y c)

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
