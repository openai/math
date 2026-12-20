module

public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Strict

/-!
# Local length on a sheet: definitions

Positive additive charge on a part of a sheet, namely on cuts satisfying
a predicate closed under subcuts, finite joins, images, and preimages
by monos. Examples include the torsion part of a coherent sheet, or
its local torsion part with evaluated length.

`ℓ U`, `ℓ.obj X`, `ℓ.arr f` denote lengths of cuts, objects, and arrow images.
`ℓ.Local` marks where this is meaningful; `ℓ.Dom` is these cuts, as
a pseudometric valuation lattice; `ℓ.Strict` if the length strictly
detects order there. (Evaluated lengths need not be strict.)

See other LocLen modules for API.
-/

@[expose] public section
noncomputable section
open Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Additive positive charge on a part (`Local`) of a sheet. -/
structure LocLen (C : Sheet) where
  eval : C.Cut → ℝ
  Local : C.Cut → Prop
  local_bot : Local ⊥
  local_mono {U V} : Local V → U ≤ V → Local U
  local_sup {U V} : Local U → Local V → Local (U ⊔ V)
  local_map (f : C.Arr) {U} : Local U → Local (f.map U)
  local_comap (f : C.Arr) {U} : f.Mono → Local U → Local (f.comap U)
  zero : eval ⊥ = 0
  mono {U V} : Local V → U ≤ V → eval U ≤ eval V
  val {U V} : Local U → Local V →
    eval (U ⊓ V) + eval (U ⊔ V) = eval U + eval V
  map (f : C.Arr) {U} : Local U → U ≤ f.src.full →
    eval (f.map U) + eval (U ⊓ f.ker) = eval U

namespace LocLen

variable {C : Sheet} (ℓ : C.LocLen) {U V : C.Cut}

instance : CoeFun C.LocLen (fun _ => C.Cut → ℝ) := ⟨eval⟩

def obj (X : C.Ob) : ℝ := ℓ X.full
def arr (f : C.Arr) : ℝ := ℓ f.im
def gap (U V : C.Cut) : ℝ := ℓ U - ℓ (U ⊓ V)
def d1 (U V : C.Cut) : ℝ := ℓ.gap U V + ℓ.gap V U

/-- Length detects proper subcuts. -/
class Strict : Prop where
  strict {U V : C.Cut} : ℓ.Local V → U < V → ℓ U < ℓ V

attribute [simp] local_bot zero

theorem nonneg (h : ℓ.Local U) : 0 ≤ ℓ U :=
  ℓ.zero ▸ ℓ.mono h bot_le

namespace Local
variable {ℓ}
theorem of_le (h : ℓ.Local V) (le : U ≤ V) : ℓ.Local U := ℓ.local_mono h le
theorem inf_left (h : ℓ.Local U) : ℓ.Local (U ⊓ V) := h.of_le inf_le_left
theorem inf_right (h : ℓ.Local V) : ℓ.Local (U ⊓ V) := h.of_le inf_le_right
theorem sup (h : ℓ.Local U) (h' : ℓ.Local V) : ℓ.Local (U ⊔ V) := ℓ.local_sup h h'
theorem map (h : ℓ.Local U) (f : C.Arr) : ℓ.Local (f.map U) := ℓ.local_map _ h
theorem comap (h : ℓ.Local U) {f : C.Arr} (hf : f.Mono) : ℓ.Local (f.comap U) := ℓ.local_comap _ hf h
end Local

@[simp] theorem local_sup_iff : ℓ.Local (U ⊔ V) ↔ ℓ.Local U ∧ ℓ.Local V :=
  ⟨fun h => ⟨h.of_le le_sup_left, h.of_le le_sup_right⟩, fun h => h.1.sup h.2⟩

/-- Lattice of local cuts. -/
@[ext] structure Dom where
  val : C.Cut
  isLocal : ℓ.Local val

variable {ℓ}
namespace Dom

instance : CoeOut ℓ.Dom C.Cut := ⟨val⟩

instance : Lattice ℓ.Dom where
  __ := PartialOrder.lift val (fun _ _ => Dom.ext)
  inf x y := ⟨x.val ⊓ y.val, x.isLocal.inf_left⟩
  sup x y := ⟨x.val ⊔ y.val, x.isLocal.sup y.isLocal⟩
  inf_le_left x y := @inf_le_left _ _ x.val y.val
  inf_le_right x y := @inf_le_right _ _ x.val y.val
  le_sup_left x y := @le_sup_left _ _ x.val y.val
  le_sup_right x y := @le_sup_right _ _ x.val y.val
  le_inf x y z := @le_inf _ _ x.val y.val z.val
  sup_le x y z := @sup_le _ _ x.val y.val z.val

instance : OrderBot ℓ.Dom where
  bot := ⟨⊥, ℓ.local_bot⟩
  bot_le x := bot_le (a := x.val)

@[simp] theorem val_bot : (⊥ : ℓ.Dom).val = ⊥ := rfl
@[simp] theorem val_inf (x y : ℓ.Dom) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_sup (x y : ℓ.Dom) : (x ⊔ y).val = x.val ⊔ y.val := rfl

instance : ValLat ℓ.Dom where
  len x := ℓ x.val
  len_mono x y := ℓ.mono (U := x.val) y.isLocal
  len_val x y := ℓ.val x.isLocal y.isLocal

instance [ℓ.Strict] : OAI.NumberTheory.HeckeWeil.AR.Strict ℓ.Dom :=
  ⟨fun {x y} => Strict.strict (U := x.val) y.isLocal⟩

instance : PseudoMetricSpace ℓ.Dom where
  dist := OAI.NumberTheory.HeckeWeil.AR.d1
  dist_self := d1_self
  dist_comm := d1_comm
  dist_triangle := d1_triangle

instance [ℓ.Strict] : MetricSpace ℓ.Dom where
  eq_of_dist_eq_zero := d1_eq_zero.mp

instance [ℓ.Strict] : SortMetric ℓ.Dom := rankSortMetric _ (fun _ _ => rfl)
instance [ℓ.Strict] : OrderClosedTopology ℓ.Dom := SortMetric.closed

theorem len_eq (x : ℓ.Dom) : len x = ℓ x.val := rfl
theorem gap_eq (x y : ℓ.Dom) : OAI.NumberTheory.HeckeWeil.AR.gap x y = ℓ.gap x.val y.val := rfl
theorem dist_eq (x y : ℓ.Dom) : dist x y = ℓ.d1 x.val y.val := rfl
@[simp] theorem len_bot : len (⊥ : ℓ.Dom) = 0 := ℓ.zero

instance (x : ℓ.Dom) : ValLat (Iic x) where
  len y := len (y : ℓ.Dom)
  len_mono _ _ h := len_mono h
  len_val y z := len_val (y : ℓ.Dom) z

end Dom

variable (ℓ)

/-- Complete interval in the lattice of local cuts. -/
structure CompleteOn (U : C.Cut) : Prop where
  isLocal : ℓ.Local U
  complete : IsComplete (Iic (⟨U,isLocal⟩ : ℓ.Dom))

variable {ℓ}

instance [ℓ.Strict] (x : ℓ.Dom) [Fact (ℓ.CompleteOn x.val)] : RankLat (Iic x) :=
  have : CompleteSpace (Iic x) :=
    (Fact.out (p := ℓ.CompleteOn x.val)).complete.completeSpace_coe
  RankLat.of _ Dom.len_bot (fun _ _ => rfl)

theorem CompleteOn.of_le [ℓ.Strict] (h : ℓ.CompleteOn V) (hUV : U ≤ V) : ℓ.CompleteOn U where
  isLocal := h.isLocal.of_le hUV
  complete := by
    intro f hf hf'
    obtain ⟨x,-,hx⟩ := h.complete f hf
      (hf'.trans (Filter.principal_mono.mpr (Iic_subset_Iic.mpr hUV)))
    have := hf.1
    exact ⟨x, isClosed_Iic.mem_of_tendsto (Filter.tendsto_id'.mpr hx)
      (Filter.le_principal_iff.mp hf'), hx⟩

end LocLen

namespace Length
variable {C : Sheet} [C.Length]

/-- Global length as local length, with every cut local. -/
def loc (C : Sheet) [C.Length] : C.LocLen where
  eval := len
  Local _ := True
  local_bot := trivial
  local_mono _ _ := trivial
  local_sup _ _ := trivial
  local_map _ _ _ := trivial
  local_comap _ _ _ _ := trivial
  zero := Cut.len_bot
  mono _ h := len_mono h
  val _ _ := len_val _ _
  map f _ _ h := f.len_map_add h

instance [C.Ranked] : (loc C).Strict := ⟨fun _ h => strictMono_len h⟩

@[simp] theorem loc_local (U : C.Cut) : (loc C).Local U := trivial
@[simp] theorem loc_apply (U : C.Cut) : loc C U = len U := rfl
@[simp] theorem loc_obj (X : C.Ob) : (loc C).obj X = X.rk := rfl
@[simp] theorem loc_arr (f : C.Arr) : (loc C).arr f = len f := rfl
@[simp] theorem loc_gap (U V : C.Cut) : (loc C).gap U V = gap U V := rfl
@[simp] theorem loc_d1 (U V : C.Cut) : (loc C).d1 U V = dist U V := rfl

end Length
end OAI.NumberTheory.BSD.RADCOM.Sheet
