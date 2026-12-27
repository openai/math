module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Grid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Replacing on a grid via motifs

Pure geometry of one rewrite. For a given metric, `Motif.GoodFor` bounds
a weighted sum of squared demand distances by a constant times the
sum of squared supply distances.
No efficiency fields here.
Scalar data is included to express the prices.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

/-- One fixed demand/supply motif. Wires are labelled; ordered endpoints.
Loops and repeated endpoint pairs allowed. Price desideratum on motif data:
`∑ p*d² ≤ J ∑ d²` (demand/supply, all modular distances).
`J'` includes slack for templates. -/
structure Motif where
  P : Type
  D : Type
  E : Type
  [p_fin : Fintype P]
  [d_fin : Fintype D]
  [e_fin : Fintype E]
  [p_nonempty : Nonempty P]
  [d_nonempty : Nonempty D]
  dem : D → Bool → P
  sup : E → Bool → P
  p : D → ℝ
  J : ℝ
  J' : ℝ
  p_pos : ∀ i, 0 < p i
  J_pos : 0 < J
  slack : J < J'
  connected : ∀ f : P → Bool, (∀ e, f (sup e false) = f (sup e true)) → ∀ x y, f x = f y

attribute [instance] Motif.p_fin Motif.d_fin Motif.e_fin Motif.p_nonempty Motif.d_nonempty

/-- The degenerate motif used in repacking. -/
def Motif.point : Motif where
  P := Unit
  D := Unit
  E := Empty
  dem _ _ := ()
  sup e := e.elim
  p _ := 1
  J := 1
  J' := 2
  p_pos _ := one_pos
  J_pos := one_pos
  slack := one_lt_two
  connected _ _ _ _ := rfl

/-- Price statement at one distance table d. -/
def Motif.GoodFor (m : Motif) (d : m.P → m.P → ℝ) : Prop :=
  ∑ i, m.p i * d (m.dem i false) (m.dem i true) ^ 2 ≤
    m.J * ∑ e, d (m.sup e false) (m.sup e true) ^ 2

/-! ## Graph transition data -/

open Rows
variable {q : ℕ}

/-- Public shape data fixed independently of histories:
* next shape
* Occurrence index set: row × low lanes
* mask of supply wires routed externally (onto arcs), per placement bit
* crowd: upper bound on occurrence images per point/cell
-/
structure Frame (m : Motif) (S : Shape q) where
  dst : Shape q
  O : Type
  [o_fin : Fintype O]
  keep : Bool → m.E → Bool
  crowd : ℕ

attribute [instance] Frame.o_fin

variable {m : Motif} {S : Shape q}

namespace Frame
variable (f : Frame m S)

abbrev Occ := f.O × Binary q
abbrev Dem := m.D × f.Occ
abbrev Sup := m.E × f.Occ
abbrev Role := m.P × f.Occ
end Frame

/-- Destination grid and routing for one placement.
Each wire, bypass or supply, goes to a bank: local cell (`.inl`) or exposed
arc (`.inr`). In Layout, endpoint matching respects order. The kept supplies are exactly
the exposed ones (dependency on placement bit). The conditions relating to
the starting grid are in Layout. -/
structure Routing (f : Frame m S) where
  grid : Grid f.dst
  move : S.Cell → f.dst.Cell
  loc : f.Role → f.dst.Cell
  bypass : S.Arc → f.dst.Bank
  bank : f.Sup → f.dst.Bank
  move_shift : ShiftEq (Binary q) move
  loc_shift : ShiftEq (Binary q) loc
  bypass_shift : ShiftEq (Binary q) bypass
  bank_shift : ShiftEq (Binary q) bank
  supply : ∀ e o i, grid.endAt i (bank (e,o)) = loc (m.sup e i,o)
  crowd : ∀ p v, Nat.card {o // loc (p,o) = v} ≤ f.crowd

/-- One step of rewriting.
`which` identifies each demand wire with an incidence (= end
of an old arc). Both demands on that arc, one at each end, are tied
by the bypass. They can belong to the same or different occurrences.
-/
structure Layout (f : Frame m S) (g : Grid S) where
  which : f.Dem ≃ S.Inc
  rt : Bool → Routing f
  which_shift : ShiftEq (Binary q) which
  near : ∀ b d o, (rt b).move (g.place (which (d,o))) = (rt b).loc (m.dem d false,o)
  far : ∀ b d o, (rt b).grid.endAt (which (d,o)).1 ((rt b).bypass (which (d,o)).2) =
    (rt b).loc (m.dem d true,o)
  exposed : ∀ b e o, ((rt b).bank (e,o)).isRight = f.keep b e

/-! ## Scalar layout costs -/

/-- Price parameters for a regular (non-repack) transition.
* W = allowance on sum 1/p of the two demands of each old arc.
* P = upper bound on fraction of placements in which a supply is exposed.
* D = upper bound on multiplicity of bypasses over any exposed arc.
-/
structure Price where
  W : ℝ
  P : ℝ
  D : ℕ
  W_nn : 0 ≤ W
  P_nn : 0 ≤ P

/-- Bound expected on the regular-step energy coefficient:
`dst.a * price.mult m / S.a`. If there are exposed bypasses,
the cheap bound pays factor two. -/
def Price.mult (price : Price) (m : Motif) :=
  (if price.D = 0 then 1 else 2) * (price.P * m.J' * price.W + price.D)

variable {f : Frame m S} {g : Grid S}

/-- Regular-step incidence/placement price certificate. -/
structure Layout.Pays (L : Layout f g) (price : Price) : Prop where
  allowed : ∀ a : S.Arc, 1 / m.p (L.which.symm (false,a)).1 +
    1 / m.p (L.which.symm (true,a)).1 ≤ price.W
  fraction : ∀ e, ((f.keep false e).toNat : ℝ) + (f.keep true e).toNat ≤ 2 * price.P
  bank_inj : ∀ b a u v, (L.rt b).bank u = .inr a → (L.rt b).bank v = .inr a → u = v
  multiplicity : ∀ b a, Nat.card {e // (L.rt b).bypass e = .inr a} ≤ price.D

/-- Squared-width energy at unnormalized widths w.
Concentration of this energy is addressed by repacking, with tail version. -/
def Energy (S : Shape q) (w : S.Arc → ℕ) : ℝ :=
  S.a * ∑ a, (w a : ℝ)^2

def Tail (S : Shape q) (w : S.Arc → ℕ) (t : ℝ) : ℝ :=
  S.a * ∑ a, max ((w a : ℝ) - t) 0 ^ 2

open scoped Classical in
/-- Outgoing widths from routing bypasses only. -/
def Routing.direct (rt : Routing f) (w : S.Arc → ℕ) (a : f.dst.Arc) : ℕ :=
  ∑ e : {e // rt.bypass e = .inr a}, w e.1

open scoped Classical in
/-- Outgoing widths from routing bypasses and supply wires. -/
def Routing.width (rt : Routing f) (w : S.Arc → ℕ) (u : f.Sup → ℕ)
    (a : f.dst.Arc) : ℕ :=
  rt.direct w a + ∑ e : {e // rt.bank e = .inr a}, u e.1


/-! ## Cardinal bounds -/

theorem Layout.card_dem (L : Layout f g) :
    Fintype.card f.Dem = 2 * S.a :=
  (Fintype.card_congr L.which).trans (by simp [Shape.Inc, Shape.a])

theorem Layout.card_occ_le (L : Layout f g) :
    Fintype.card f.Occ ≤ 2 * S.a := by
  rw [← L.card_dem, Fintype.card_prod m.D]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

namespace Layout

theorem loc_family_card (rt : Routing f) {X : Type} [Fintype X] (π : X → m.P)
    (v : f.dst.Cell) :
    Nat.card {e : X × f.Occ // rt.loc (π e.1,e.2) = v} ≤ Fintype.card X * f.crowd := by
  let F : _ → (x : X) × {o // rt.loc (π x, o) = v} :=
    fun e : {e : X × f.Occ // rt.loc (π e.1,e.2) = v} => ⟨e.val.1, e.val.2, e.prop⟩
  refine (Nat.card_le_card_of_injective F fun a b h =>
    Subtype.ext (congrArg (fun e => (e.fst, e.snd.val)) h)).trans ?_
  rw [Nat.card_sigma]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun x _ => rt.crowd (π x) v)

theorem bank_fiber_card (rt : Routing f) (k : f.dst.Bank) :
    Nat.card {u // rt.bank u = k} ≤ Fintype.card m.E * f.crowd := by
  refine le_trans ?_ (loc_family_card rt (fun e => m.sup e false) (rt.grid.endAt false k))
  exact Nat.card_le_card_of_injective
    (fun u => ⟨u.val, (rt.supply _ _ false).symm.trans (congrArg _ u.prop)⟩)
    (fun a b h => Subtype.ext (by have := congrArg Subtype.val h; exact this))

variable (L : Layout f g)

theorem near_inv (b : Bool) (i : S.Inc) :
    (L.rt b).move (g.place i) =
      (L.rt b).loc (m.dem (L.which.symm i).1 false,(L.which.symm i).2) := by
  obtain ⟨⟨d,o⟩, rfl⟩ := L.which.surjective i
  rw [L.which.symm_apply_apply]
  exact L.near b d o

theorem far_inv (b : Bool) (i : S.Inc) :
    (L.rt b).grid.endAt i.1 ((L.rt b).bypass i.2) =
      (L.rt b).loc (m.dem (L.which.symm i).1 true,(L.which.symm i).2) := by
  obtain ⟨⟨d,o⟩, rfl⟩ := L.which.surjective i
  rw [L.which.symm_apply_apply]
  exact L.far b d o

theorem bypass_fiber_card (b : Bool) (k : f.dst.Bank) :
    Nat.card {u // (L.rt b).bypass u = k} ≤ Fintype.card m.D * f.crowd := by
  refine le_trans ?_ (loc_family_card (L.rt b) (fun d => m.dem d true)
    ((L.rt b).grid.endAt false k))
  refine Nat.card_le_card_of_injective
    (fun u => ⟨L.which.symm (false,u.val),
      (L.far_inv b (false,u.val)).symm.trans (congrArg _ u.prop)⟩) ?_
  intro x y h
  have := L.which.symm.injective (congrArg Subtype.val h)
  exact Subtype.ext (congrArg Prod.snd this)

theorem move_fiber_card (b : Bool) (v : f.dst.Cell) :
    Nat.card {u // (L.rt b).move u = v} ≤ Fintype.card m.D * f.crowd := by
  let c : Fin S.d := ⟨0, S.dpos⟩
  refine le_trans ?_ (loc_family_card (L.rt b) (fun d => m.dem d false) v)
  refine Nat.card_le_card_of_injective
    (fun u => ⟨L.which.symm (false,c,u.val),
      (L.near_inv b (false,c,u.val)).symm.trans u.prop⟩) ?_
  intro x y h
  have := L.which.symm.injective (congrArg Subtype.val h)
  exact Subtype.ext (congrArg Prod.snd (congrArg Prod.snd this))

end Layout

/-! ## Probe calls

Prior to choosing a layout, we can ask for summary statistics on old arc
widths (actual widths are private data). We use this only for repacking.

A probe aligns a fixed list of arcs along their low-lane cosets. At each lane
add the widths. Then expose publicly both sum and sum of squares over lanes.
Probe arc choices fixed, independent even of the history; this fits
repacking by asking full-group loads for each mixer candidate. Repetition of
an arc within or across probes is fine.
-/

structure Probe (S : Shape q) where
  I : Type
  [i_fin : Fintype I]
  count : ℕ
  arcs : I → Fin count → S.Arc

attribute [instance] Probe.i_fin

namespace Probe
variable (p : Probe S)

def laneTotal (w : S.Arc → ℕ) (i : p.I) (l : Binary q) : ℕ :=
  ∑ k, w (Rows.shift (p.arcs i k) l)

def total (w : S.Arc → ℕ) (i : p.I) : ℕ :=
  ∑ l, p.laneTotal w i l

def square (w : S.Arc → ℕ) (i : p.I) : ℕ :=
  ∑ l, p.laneTotal w i l ^ 2

def none (S : Shape q) : Probe S where
  I := Empty
  count := 0
  arcs i := i.elim

end Probe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
