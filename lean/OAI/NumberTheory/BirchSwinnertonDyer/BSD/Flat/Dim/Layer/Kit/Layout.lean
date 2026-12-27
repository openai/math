module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Exchange

/-!
## Canonical slot layout: interface

One short tape, one candidate address permutation. The address gives
a bijection from receiver slots to sender slots; we pair corresponding
slots into tiles. Arrange slots on a grid, on each of sender and receiver
side. Group tiles into paths (running through the phases). Most paths
have a common profile on all their tiles.

A planner specifies such layouts and low-cost hardware for computing
what is needed about them (two oracle tapes). We never need to
compute full paths as lists; even the Grid order doesn't require a
particular choice of rank for addresses. See `Layout`, `Planner` below.

We isolate one hardware step here: backward propagation of metadata,
by the special layout geometry.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section
open Motif
open Fintype (card)

variable (s : Kit)

/-- Path color: exceptional (none) or common profile. -/
abbrev Color := Option s.F.Profile

/-! Views for profiles and colors. -/

def rank {C : Type} [Fintype C] : C ≃ Fin (card C) :=
  Fintype.equivFin C

section
variable {C : Type} [Fintype C]

/-- Thermometer code, convenient bit layout during small-key sorting. -/
def thermometer (x c : C) := decide (rank x ≤ rank c)

theorem thermometer_injective : Function.Injective (thermometer (C := C)) := by
  intro x y h
  have a := congrFun h y
  have b := congrFun h x
  simp [thermometer] at a b
  exact rank.injective (le_antisymm a b)

abbrev thermoView (C : Type) [Fintype C] : View C :=
  View.comap thermometer thermometer_injective

theorem thinThermo : letI := thermoView C; Thin (card C) C :=
  (thinBits _).comap _ _

end

scoped instance {k} (F : Frame k) : View F.Profile := thermoView _
scoped instance {k} (F : Frame k) : View (Option F.Profile) := thermoView _

theorem card_Color : card s.Color = card s.F.Profile + 1 := Fintype.card_option

theorem thinProfile : Thin s.B s.F.Profile :=
  Thin.mono thinThermo s.profile_le

theorem thinColor : Thin (s.B+1) s.Color :=
  Thin.mono thinThermo (by rw [s.card_Color]; exact Nat.add_le_add_right s.profile_le 1)

theorem thinPhase : Thin s.B s.Phase :=
  Thin.fin (s.L_le.trans Nat.lt_two_pow_self.le)

theorem thinLabel : Thin (s.reps*s.bits) s.Label :=
  Thin.mono (thinArr _ (Thin.bitVec s.bits)) (by simp)

theorem thinRaw : Thin s.g s.Raw := Thin.fin le_rfl

/-! Phase helper for the last phase. -/

def last : s.Phase := -1

@[simp] theorem phase_add_zero (j : s.Phase) : j+1 = 0 ↔ j = s.last :=
  eq_neg_iff_add_eq_zero.symm

@[simp] theorem last_add_one : s.last + 1 = 0 :=
  neg_add_cancel _

theorem phase_one : (1 : s.Phase).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt s.length_gt]

theorem last_val : s.last.val = s.F.L - 1 := by
  have h : (1 : s.Phase) ≠ 0 := fun e ↦ by
    have := s.phase_one; rw [e] at this; cases this
  rw [last, Fin.val_neg, _root_.ite_eq_right h, s.phase_one]

theorem step_val {j : s.Phase} (hj : j ≠ s.last) : (j+1).val = j.val+1 := by
  have h : j.val ≠ s.F.L-1 := fun e ↦ hj (Fin.ext (e.trans s.last_val.symm))
  rw [Fin.val_add, s.phase_one, Nat.mod_eq_of_lt (by omega)]

/-- Number of phases left (inclusive). -/
def remaining (j : s.Phase) := s.F.L - j.val

theorem remaining_lt {j : s.Phase} (hj : j ≠ s.last) :
    s.remaining (j+1) < s.remaining j := by
  rw [remaining, remaining, s.step_val hj]
  omega

/-- A layout distinguishes *physical* grid coordinates and *path*
coordinates. Physically we have one grid per side; a neighbor
transfer receiver to sender on successive phases is free except
on wraparound. Path coordinates index tiles by (phase, path index)
with corresponding sender and receiver.

Paths are indexed by the physical stripe on the last phase
at receiver. The colors are for paths.
-/
structure Layout where
  /-- Physical grid to raw slot. -/
  slot : Bool → s.Grid ≃ s.Raw
  /-- Path coordinates to physical grid. -/
  chain : Bool → Equiv.Perm s.Grid
  color : s.Stripe → s.Color
  phase b i : (chain b i).1 = i.1
  final a : chain true (s.last,a) = (s.last,a)
  static {j} (hj : j ≠ s.last) (a) : (chain true (j,a)).2 = (chain false (j+1,a)).2
  bad : pop (fun a ↦ decide (color a = none)) ≤ card s.F.Profile

namespace Layout
variable {s : Kit} (l : s.Layout)

/-- Path coordinates to raw. -/
def entry (b : Bool) := (l.chain b).trans (l.slot b)

/-- Physical to path coordinates. -/
def coord (b : Bool) := (l.chain b).symm

@[simp] theorem coord_chain (b i) : l.coord b (l.chain b i) = i :=
  (l.chain b).symm_apply_apply _

@[simp] theorem chain_coord (b i) : l.chain b (l.coord b i) = i :=
  (l.chain b).apply_symm_apply _

@[simp] theorem coord_phase (b i) : (l.coord b i).1 = i.1 :=
  (l.phase b _).symm.trans (congrArg Prod.fst (l.chain_coord ..))

/-- Physical receiver → paired sender. -/
def tile := (l.coord true).trans (l.chain false)

@[simp] theorem tile_chain (i) :
    l.tile (l.chain true i) = l.chain false i := by simp [tile]

@[simp] theorem coord_tile (i) :
    l.coord false (l.tile i) = l.coord true i := by simp [tile]

@[simp] theorem tile_phase (i) : (l.tile i).1 = i.1 := by simp [tile, l.phase]

/-- Physical sender → previous receiver on same path. -/
def join :=
  (l.coord false).trans
    ((Equiv.prodCongr (Equiv.addRight (-1 : s.Phase)) (Equiv.refl _)).trans (l.chain true))

@[simp] theorem coord_join (i) :
    l.coord true (l.join i) = (i.1 - 1, (l.coord false i).2) := by
  rw [join, Equiv.trans_apply, Equiv.trans_apply, l.coord_chain, sub_eq_add_neg]
  exact Prod.ext (congrArg (· + (-1)) (l.coord_phase ..)) rfl

@[simp] theorem join_chain (j a) :
    l.join (l.chain false (j,a)) = l.chain true (j-1,a) := by
  apply (l.coord true).injective
  simp [l.phase]

@[simp] theorem join_phase (i) : (l.join i).1 = i.1 - 1 := by
  rw [← l.coord_phase true (l.join i), l.coord_join]

theorem join_first (a) :
    l.join (0,a) = (s.last, (l.coord false (0,a)).2) := by
  rw [← l.chain_coord true (l.join _), l.coord_join]
  dsimp
  rw [zero_sub, ← last, l.final]

theorem join_static {j} (hj : j ≠ s.last) (a) :
    l.join (j+1,a) = (j,a) := by
  apply Prod.ext
  · simp
  rw [← l.chain_coord true (l.join _), l.coord_join]
  let i : s.Grid := (j+1,a)
  have h : (j+1,(l.coord false i).2) = l.coord false i :=
    Prod.ext (l.coord_phase false i).symm rfl
  dsimp
  rw [add_sub_cancel_right, l.static hj, h, l.chain_coord]

theorem join_nonzero {i} (hi : i.1 ≠ 0) :
    l.join i = (i.1 - 1, i.2) := by
  have h : i.1 - 1 ≠ s.last :=
    fun e ↦ hi (by simpa using (s.phase_add_zero _).mpr e)
  simpa using l.join_static h i.2

/-- Label array from tiles. -/
def first (μ : s.Raw → s.Label) (b) (i) :=
  μ (l.entry false (l.coord b i))

@[simp] theorem first_sender (μ i) :
    l.first μ false i = μ (l.slot false i) := by simp [first,entry]

/-- Color and label from paths. -/
def second (ν : s.Stripe → s.Label) (b) (i) :=
  (l.color (l.coord b i).2, ν (l.coord b i).2)

/-- Hardware output: physical tile and join addresses, path colors,
and data and labels on each physical grid. -/
def infoOut {X : Type} (x : Bool → s.Raw → X) μ ν :=
  ((fun i ↦ s.raw (l.tile i), fun i ↦ s.raw (l.join i)), l.color,
    (fun b i ↦ x b (l.slot b i)), l.first μ, l.second ν)

end Layout

/-- Spacious pin data width. -/
def wide := s.B^50 * s.v

/-- A way of laying out slots from address permutation and
per-sender profile, ensuring paths pair according to that address;
colors (where `some`) are correct throughout the path; and desired
information is inexpensive to compute. -/
structure Planner where
  plan : Equiv.Perm s.Raw → (s.Raw → s.F.Profile) → s.Layout
  address (σ p i) : σ ((plan σ p).entry true i) = (plan σ p).entry false i
  good (σ p a c) : (plan σ p).color a = some c →
    ∀ j, p ((plan σ p).entry false (j,a)) = c
  learn {Ω X : Type} [View X] {Γ : Info Ω}
    (width : Thin s.wide X)
    (σ : Ω → Equiv.Perm s.Raw)
    {p : Ω → s.Raw → s.F.Profile}
    {x : Ω → Bool → s.Raw → X}
    {μ : Ω → s.Raw → s.Label}
    {ν : Ω → s.Stripe → s.Label}
    (addr : Pay Γ 0 (fun ω i ↦ σ ω i))
    (hp : Pay Γ 0 p) (hx : Pay Γ 0 x) (hμ : Pay Γ 0 μ) (hν : Pay Γ 0 ν) :
    Ask s.g s.v Γ (s.n^50*s.R) 2 (fun _ ↦ 2) (fun ω ↦
      (plan (σ ω) (p ω)).infoOut (x ω) (μ ω) (ν ω))

/-- Given tile addresses, colors and path labels, one query gives
`second` (color/label at each physical slot) and join addresses. -/
theorem learnPaths {Ω : Type} {Γ : Info Ω}
    (l : Ω → s.Layout)
    (tile : Pay Γ 0 (fun ω i ↦ s.raw ((l ω).tile i)))
    (color : Pay Γ 0 (fun ω ↦ (l ω).color))
    {ν : Ω → s.Stripe → s.Label}
    (hν : Pay Γ 0 ν) :
    Ask s.g s.v Γ (6*s.R) 1 (fun _ ↦ 1) (fun ω ↦
      ((fun i ↦ s.raw ((l ω).join i)), (l ω).second (ν ω))) := by
  let msg ω b i :=
    (s.raw (s.last, ((l ω).coord b i).2), (l ω).second (ν ω) b i)
  have width : Thin s.v (s.Raw × s.Color × s.Label) :=
    (s.thinRaw.prod (s.thinColor.prod s.thinLabel)).mono (by kit_bounds s)
  apply Ask.start
  query got := s.backward s.raw (fun ω ↦ (l ω).tile) tile width
    (fun ω ↦ msg ω false) (fun ω ↦ msg ω true)
    (by simp [msg,Layout.second])
    (fun i ↦ s.remaining i.1) (by simp) ?_
  · rintro ⟨j,a⟩
    by_cases hj : j = s.last
    · subst j
      left
      refine ((Pay.const (s.raw (s.last,a))).both ((color.app a).both (hν.app a))).congr ?_
      intro ω
      have h : (l ω).coord true (s.last,a) = (s.last,a) := by
        simpa [Layout.final] using (l ω).coord_chain true (s.last,a)
      simp [msg,Layout.second,h]
    · right
      refine ⟨(j+1,a), fun ω ↦ ?_, s.remaining_lt hj⟩
      have h := (l ω).coord_join (j+1,a)
      rw [(l ω).join_static hj] at h
      simp [msg,Layout.second,h]
  refine .finish (Pay.both (Pay.all fun i ↦ ?_) (Pay.all ?_)) (by simp [Base.R])
  · by_cases h : i.1 = 0
    · obtain ⟨j,a⟩ := i
      change j = 0 at h
      subst j
      exact ((got.fst.app (0,a)).fst).congr fun ω ↦ congrArg s.raw ((l ω).join_first a).symm
    · exact (Pay.const (s.raw (i.1-1,i.2))).congr fun ω ↦ congrArg s.raw ((l ω).join_nonzero h).symm
  · rintro (_|_)
    · exact Pay.all fun i ↦ (got.fst.app i).snd
    · exact Pay.all fun i ↦ (got.snd.app i).snd

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
