module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.Order.CompleteLatticeIntervals

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Set Filter

/-- Real-valued charge on all cuts of a sheet. -/
@[ext] structure Charge (C : Sheet) where
  eval : C.Cut → ℝ
  zero : eval ⊥ = 0
  val (U V) : eval (U ⊓ V) + eval (U ⊔ V) = eval U + eval V
  map (f : C.Arr) {U} (h : U ≤ f.src.full) :
    eval (f.map U) + eval (U ⊓ f.ker) = eval U

variable {C : Sheet}

instance : CoeFun C.Charge (fun _ => C.Cut → ℝ) := ⟨Charge.eval⟩
attribute [simp] Charge.zero

namespace Charge
variable (q : C.Charge)

/-- Charge of an object. -/
def obj (X : C.Ob) : ℝ := q X.full
/-- Charge of (the image of) an arrow. -/
def arr (f : C.Arr) : ℝ := q f.im
/-- Charge gap. -/
def gap (U V : C.Cut) : ℝ := q U - q (U ⊓ V)
/-- Symmetrized gap. -/
def d1 (U V : C.Cut) : ℝ := q.gap U V + q.gap V U

end Charge

/-- Canonical length: real-valued monotone charge. -/
class Length (C : Sheet) extends Charge C where
  mono : Monotone eval

-- Shortcut to ensure synthesizing the order does not accidentally use
-- conditional completeness (and hence acquire length dependencies).
@[reducible, instance] def Cut.partialOrder : PartialOrder C.Cut := inferInstance

variable [C.Length]

/-- The canonical charge. -/
abbrev Length.charge (C : Sheet) [C.Length] : C.Charge := Length.toCharge

instance : ValLat C.Cut where
  len := Length.charge C
  len_mono := Length.mono
  len_val := (Length.charge C).val

/-- Strict length. -/
class Ranked (C : Sheet) [C.Length] : Prop where
  strict : StrictMono (len : C.Cut → ℝ)

instance [C.Ranked] : Strict C.Cut := ⟨Ranked.strict⟩

@[simp] theorem Cut.len_bot : len (⊥ : C.Cut) = 0 :=
  (Length.charge C).zero
theorem Cut.len_nonneg (U : C.Cut) : 0 ≤ len U :=
  len_bot (C := C) ▸ len_mono (bot_le (a := U))

instance : PseudoMetricSpace C.Cut where
  dist := d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle

theorem Cut.dist_eq (U V : C.Cut) : dist U V = d1 U V := rfl

instance [C.Ranked] : MetricSpace C.Cut where
  eq_of_dist_eq_zero := d1_eq_zero.mp

instance [C.Ranked] : SortMetric C.Cut := rankSortMetric _ Cut.dist_eq
instance [C.Ranked] : OrderClosedTopology C.Cut := SortMetric.closed

theorem Cut.len_lipschitz : LipschitzWith 1 (len : C.Cut → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Cut.dist_eq, Real.dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen C.Cut := ⟨Cut.len_lipschitz.continuous⟩

instance : TopologicalLattice C.Cut where
  continuous_inf := by
    change Continuous (Function.uncurry (fun x y : C.Cut => x ⊓ y))
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_inf_right_le x y z
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_inf_left_le z x y
  continuous_sup := by
    change Continuous (Function.uncurry (fun x y : C.Cut => x ⊔ y))
    apply LipschitzWith.continuous (K := 1 + 1)
    apply LipschitzWith.uncurry
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_sup_right_le x y z
    · exact fun z => .of_dist_le_mul fun x y => by
        simpa [Cut.dist_eq] using d1_sup_left_le z x y

/-- Strict length and metric completeness on every lower interval. -/
class Complete (C : Sheet) [C.Length] : Prop extends Ranked C where
  complete (U : C.Cut) : CompleteSpace (Iic U)

instance (U : C.Cut) : ValLat (Iic U) where
  len x := len (x : C.Cut)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : C.Cut) y

instance [C.Complete] (U : C.Cut) : RankLat (Iic U) :=
  let := Complete.complete U
  RankLat.of _ Cut.len_bot (fun _ _ => rfl)

instance (U V : C.Cut) : ValLat (Icc U V) where
  len x := len (x : C.Cut) - len U
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    rw [sub_add_sub_comm, sub_add_sub_comm (len (x : C.Cut))]
    exact congrArg (· - _) (len_val (x : C.Cut) y)

/-- Suprema data chosen independently of length. Only use when bounded above
and `[C.Complete]`. -/
instance : SupSet C.Cut := ⟨fun s => Classical.epsilon (IsLUB s)⟩
/-- Infima data chosen independently of length. Only use for nonempty families
with `[C.Complete]`. -/
instance : InfSet C.Cut := ⟨fun s => Classical.epsilon (IsGLB s)⟩

namespace Cut
variable [C.Complete]

theorem isComplete_Iic (U : C.Cut) : IsComplete (Iic U) :=
  completeSpace_coe_iff_isComplete.mp (Complete.complete U)

theorem isComplete {s : Set C.Cut} (hb : BddAbove s) (hc : IsClosed s) :
    IsComplete s := by
  obtain ⟨U, hU⟩ := hb
  intro f hf hf'
  obtain ⟨x, -, hx⟩ := isComplete_Iic U f hf
    (hf'.trans (principal_mono.mpr (fun _ h => hU h)))
  have := hf.1
  exact ⟨x, hc.mem_of_tendsto (tendsto_id'.mpr hx) (le_principal_iff.mp hf'), hx⟩

theorem isComplete_Icc (U V : C.Cut) : IsComplete (Icc U V) :=
  isComplete bddAbove_Icc isClosed_Icc

private theorem supConv {L : Type*} [Lattice L] [MetricSpace L] [SortMetric L]
    (hc : ∀ a b : L, IsComplete (Icc a b)) : SupConvergenceClass L := by
  constructor
  intro a s h
  rcases (atTop : Filter s).eq_or_neBot with hn | hn
  · simp [hn]
  have := SortMetric.closed (L := L)
  obtain ⟨b⟩ := nonempty_of_neBot (atTop : Filter s)
  have c : CauchySeq (Subtype.val : s → L) :=
    SortMetric.cauchy (fun _ _ => id) (by simpa using h.bddAbove)
  obtain ⟨x, -, hx⟩ := hc b a _ c (le_principal_iff.mpr (mem_map.mpr
    (mem_of_superset (mem_atTop b) (fun y hy => ⟨hy, h.1 y.2⟩))))
  change Tendsto _ _ _ at hx
  have hx' : IsLUB s x := by
    constructor
    · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
    · exact fun y hy => le_of_tendsto' hx fun i => hy i.2
  rwa [h.unique hx']

instance : SupConvergenceClass C.Cut := supConv isComplete_Icc

instance : InfConvergenceClass C.Cut := by
  have hc (a b : C.Cutᵒᵈ) : IsComplete (Icc a b) := by
    have e : Icc a b = (Icc b.ofDual a.ofDual : Set C.Cut) :=
      Set.ext (fun _ => and_comm)
    rw [e]
    exact isComplete_Icc b.ofDual a.ofDual
  exact ⟨(supConv hc).tendsto_coe_atTop_isLUB⟩

theorem isLUB_sSup_bdd {s : Set C.Cut} (h : BddAbove s) :
    IsLUB s (sSup s) := by
  apply Classical.epsilon_spec
  obtain ⟨U, hU⟩ := h
  let g (x : s) : Iic U := ⟨x.val, hU x.2⟩
  refine ⟨(iSup g).val, ?_, ?_⟩
  · exact fun x hx => le_iSup g ⟨x, hx⟩
  · intro V hV
    apply le_trans _ (inf_le_left (b := U))
    change iSup g ≤ ⟨_, show V ⊓ U ≤ U from inf_le_right⟩
    apply iSup_le
    intro x
    exact le_inf (hV x.2) (hU x.2)

instance : ConditionallyCompleteLattice C.Cut where
  isLUB_csSup _ _ := isLUB_sSup_bdd
  isGLB_csInf s hs _ :=
    Classical.epsilon_spec <| by
      obtain ⟨x, hx⟩ := hs
      exact ⟨_, isLUB_lowerBounds.mp (isLUB_sSup_bdd ⟨x, fun _ h => h hx⟩)⟩

omit [C.Complete] in
lemma gap_Icc {U V : C.Cut} (x y : Icc U V) :
    gap x y = gap (x : C.Cut) y :=
  sub_sub_sub_cancel_right ..

instance (U V : C.Cut) [Fact (U ≤ V)] : RankLat (Icc U V) where
  len_bot := sub_self _
  dist_eq_d1 x y := by rw [Subtype.dist_eq, dist_eq, d1, d1, gap_Icc, gap_Icc]
  strict := ⟨fun _ _ h => sub_lt_sub_right (Ranked.strict h) _⟩
  complete := (isComplete_Icc U V).completeSpace_coe

end Cut

/-- Object rank. -/
def Ob.rk (X : C.Ob) : ℝ := len X.full

/-- Arrow length: rank of the image. -/
instance : Len C.Arr := ⟨fun f => len f.im⟩

@[simp] theorem Ob.len_full (X : C.Ob) : len X.full = X.rk := rfl
@[simp] theorem Arr.len_im (f : C.Arr) : len f.im = len f := rfl

theorem Ob.rk_nonneg (X : C.Ob) : 0 ≤ X.rk := X.full.len_nonneg
theorem Arr.len_nonneg (f : C.Arr) : 0 ≤ len f := f.im.len_nonneg

theorem Arr.len_map_add (f : C.Arr) {U} (h : U ≤ f.src.full) :
    len (f.map U) + len (U ⊓ f.ker) = len U :=
  (Length.charge C).map f h

end OAI.NumberTheory.BSD.RADCOM.Sheet
