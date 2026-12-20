module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.View
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.View
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Anchors
open Sheet OAI.NumberTheory.BSD.RADCOM.Log Carpet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {I : Type 1} (A : W.Anchors I) (M : Expr I → Set W.G.Cut)

/-- Sublattices stable under wire images, right cylinders, and limits. -/
public structure Sublattices : Prop where
  le {x u} : u ∈ M x → u ≤ A.top x
  top (x) : A.top x ∈ M x
  bot (x) : ⊥ ∈ M x
  sup {x u v} : u ∈ M x → v ∈ M x → u ⊔ v ∈ M x
  inf {x u v} : u ∈ M x → v ∈ M x → u ⊓ v ∈ M x
  map {x y u} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : u ∈ M x → (A.arr f).map u ∈ M y
  right {x u} : u ∈ M x → ∀ y, u * A.top y ∈ M (x*y)
  closed (x) : IsClosed (M x)

@[expose] public def DenseIn : Prop :=
  ∀ x, M x ⊆ closure {u | u ∈ M x ∧ W.Reg (A.bun x) u}

/-- The indicated sublattices are represented by this carpet. -/
public structure Subcarpet (P : Carpet (studio I)) (v : P.View A) : Prop where
  range (x) : Set.range (v.cut (x := x)) = M x
  reg {x} (u : P.Cut x) : W.Reg (A.bun x) (v.cut u) → P.Reg u
  pure : P.Pure
  integral {x y} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : P.Integral f
  ready : A.DenseIn M → P.Ready

namespace Sublattices
open Split Tail

variable {x y : Expr I} {P : Carpet (studio I)}

section Reduce

variable [W.Strict]

private theorem fiber_id : gen (1 : W.C.Ob) = 1 := W.η.ob_one

private theorem target_id (x : Expr I) : target A 1 x = A.host x := by
  rw [target, fiber_id, mul_one]

private theorem arrow_id (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : arrow A 1 f = A.arr f := by
  rw [arrow, fiber_id, Ob.id_one, mul_one]

private theorem right_id {u} (hu : u ≤ A.top x) (y) :
    Tail.right A 1 x u y = u * A.top y := by
  rw [Tail.right, fiber_id]
  simpa only [Ob.full_one, mul_one] using cyl_prod hu (le_rfl (a := (1 : W.G.Ob).full)) (A.host y)

end Reduce

/-- In particular the full lattices. -/
public theorem univ [W.Strict] :
    A.Sublattices (fun x => Set.Iic (A.top x)) where
  le h := h
  top _ := Set.mem_Iic.mpr le_rfl
  bot _ := Set.mem_Iic.mpr bot_le
  sup := fun h k => Set.mem_Iic.mpr (sup_le h k)
  inf := fun h _ => Set.mem_Iic.mpr (inf_le_left.trans h)
  map _ _ := A.map_le _ _
  right h _ := A.mul_le h le_rfl
  closed _ := isClosed_Iic

variable [W.Strict] {A M} (h : A.Sublattices M)
include h

public theorem left {u} (hu : u ∈ M x) (y) : A.top y * u ∈ M (y*x) := by
  have e : A.arr (.swap x y) = (A.host x).swap (A.host y) := by
    simp [A.arr_eq, A.host_eq]
  have hu' := h.map (.swap x y) (h.right hu y)
  rwa [e, Ob.map_swap_mul (h.le hu) le_rfl] at hu'

private theorem stable : Stable A 1 M where
  top x := by rw [target_id]; exact h.top x
  le hu := by rw [target_id]; exact h.le hu
  bot := h.bot
  sup := h.sup
  inf := h.inf
  map _ hu := by rw [arrow_id]; exact h.map _ hu
  left _ hu := h.left hu _

public theorem comap (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) {u} (hu : u ∈ M y) :
    (A.arr f).comap u ∈ M x := by
  rw [← arrow_id]; exact h.stable.comap f hu

private theorem stable_reg : Stable A 1 (fun x => {u | u ∈ M x ∧ W.Reg (A.bun x) u}) where
  top x := by
    rw [target_id]; exact ⟨h.top x, (A.bundle x).reg_full⟩
  le hu := h.stable.le hu.1
  bot x := ⟨h.bot x, (A.bundle x).reg_bot⟩
  sup hu hv := ⟨h.sup hu.1 hv.1, hu.2.sup hv.2⟩
  inf hu hv := ⟨h.inf hu.1 hv.1, hu.2.inf hv.2⟩
  map {x y} _ f hu := by
    rw [arrow_id]
    exact ⟨h.map _ hu.1, hu.2.map (A.bundle y) (Hom.on_eval _ f)⟩
  left {y} _ x hu := ⟨h.left hu.1 x, by
    rw [A.bun_mul]
    exact (A.bundle x).reg_full.mul hu.2⟩

variable [W.Metric]

private def system : System A 1 where
  bundle := W.bundle_one
  rk := by rw [fiber_id, Ob.rk_one]
  M := M
  N x := {u | u ∈ M x ∧ W.Reg (A.bun x) u}
  ms := h.stable
  ns := h.stable_reg
  sub := fun hu => hu.1
  closed := h.closed
  reg hu := by rw [mul_one]; exact hu.2
  usc x := by
    simp only [mul_one, Set.mem_ofPred, and_assoc]
    exact ((h.closed x).preimage continuous_fst).inter (Metric.closed (A.bundle x))

private def viewOf (v : Tail.View h.system P) : P.View A where
  cut := v.cut
  le q := h.le (v.mem q)
  top x := by rw [v.top, target_id]
  bot := v.bot
  inf := v.inf
  sup := v.sup
  map f q := by rw [v.map, arrow_id]
  comap f q := by rw [v.comap, arrow_id]
  right q y := by rw [v.right, right_id A (h.le (v.mem q))]
  len_cut := v.len_cut
  reg hq := ((v.reg _).mp hq).2
  deg {_} q _ := by rw [v.deg, mul_one]

end Sublattices

section FromView

variable [W.Strict] {A} {P : Carpet (studio I)} (u : P.View A)
include u

private theorem pure_of_view : P.Pure where
  len_box q r := by
    rw [← u.len_cut, ← u.len_cut q, ← u.len_cut r, u.box]
    exact Cut.len_mul (u.le _) (u.le _)

private theorem grid_of_view
    (reg : ∀ {x} (q : P.Cut x), W.Reg (A.bun x) (u.cut q) → P.Reg q) :
    P.Grid := by
  have regBox {x y} {q : P.Cut x} {r : P.Cut y} (hq : P.Reg q) (hr : P.Reg r) :
      P.Reg (P.box q r) :=
    reg _ (by rw [u.box, A.bun_mul]; exact (u.reg hq).mul (u.reg hr))
  refine ⟨regBox, ?_, ?_⟩
  · intro x y q r hq hr
    rw [← u.deg (regBox hq hr), u.box, A.bun_mul, (u.reg hq).deg_mul (u.reg hr),
      u.deg hq, u.deg hr, u.len_cut, u.len_cut]
    exact add_comm ..
  · intro x y q r hq hr
    have hrq : P.Reg (P.right q y) :=
      reg _ (by rw [u.right, A.bun_mul]; exact (u.reg hq).mul (A.bundle y).reg_full)
    have hlr : P.Reg (P.left x r) :=
      reg _ (by rw [u.left, A.bun_mul]; exact (A.bundle x).reg_full.mul (u.reg hr))
    rw [← u.deg ((P.full _).sup hrq hlr), ← u.deg hrq, ← u.deg hlr, ← u.deg (regBox hq hr),
      u.sup, u.box, u.right, u.left, A.bun_mul]
    exact (u.reg hq).deg_bend (A.bundle x).reg_full (u.le q) (u.reg hr)
      (A.bundle y).reg_full (u.le r)

end FromView

namespace Sublattices
open Split Tail
variable [W.Strict] [W.Metric]
variable {A M} (h : A.Sublattices M)

private theorem of_system {P : Carpet (studio I)} (v : Tail.View h.system P) :
    A.Subcarpet M P (h.viewOf v) := by
  have reg {x} (q : P.Cut x) (hr : W.Reg (A.bun x) ((h.viewOf v).cut q)) :
      P.Reg q := (v.reg q).mpr ⟨v.mem q, hr⟩
  have pure := pure_of_view (h.viewOf v)
  exact {
    range := fun x => Set.ext fun _ =>
      ⟨by rintro ⟨q, rfl⟩; exact v.mem q, fun h => v.surj h⟩
    reg := reg
    pure := pure
    integral := v.integral
    ready := v.ready pure (grid_of_view _ reg)
  }

/-- Realize the chosen sublattices by an abstract carpet, pure and
ready (if sufficiently many regular cuts). -/
public theorem exists_subcarpet (h : A.Sublattices M) :
    ∃ P : Carpet (studio I), ∃ v : P.View A, A.Subcarpet M P v :=
  ⟨h.system.carpet, _, h.of_system (System.view _)⟩

end Sublattices

/-- For the full lattices, get a view surjective on each anchor, i.e.
an exact view. -/
public theorem exists_full_carpet [W.Strict] [W.Metric] :
    ∃ P : Carpet (studio I), P.Pure ∧ ∃ v : P.View A, v.Exact := by
  obtain ⟨P, v, hv⟩ := (Sublattices.univ A).exists_subcarpet
  refine ⟨P, hv.pure, v, ?_, hv.reg⟩
  intro x u hu
  change u ∈ Set.range (v.cut (x := x))
  exact (hv.range x).symm ▸ Set.mem_Iic.mpr hu

end OAI.NumberTheory.BSD.RADCOM.Coh.Anchors
