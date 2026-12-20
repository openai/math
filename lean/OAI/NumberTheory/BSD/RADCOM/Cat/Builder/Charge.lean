module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireTests
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build

/-!
# Charges on simulations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Wires
variable {C : Sheet}

/-- Rank-nullity for wires implies rank-nullity in the whole sheet. -/
theorem nullity (w : Wires C) (e : C.Ob → C.Cut → ℝ)
    (wire : ∀ f, w.Has f → ∀ U, U ≤ f.src.full →
      e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)
    (f : C.Arr) (U : C.Cut) (hu : U ≤ f.src.full) :
    e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U := by
  obtain ⟨V,a,b,wa,wb,h⟩ := w.exists_cover f
  let L := V ⊓ a.comap U
  have le : L ≤ a.src.full := inf_le_left.trans h.full
  have A : a.map L = U := by
    rw [show L = _ from rfl, map_inf_comap, h.surj, inf_eq_right.mpr hu]
  have B : b.map L = f.map U := (h.map hu).symm
  have K : a.map (L ⊓ b.ker) = U ⊓ f.ker := by
    dsimp only [L]
    rw [inf_right_comm, map_inf_comap, inf_comm U, Arr.ker, ← h.comap]; rfl
  have Z : L ⊓ b.ker ⊓ a.ker = L ⊓ a.ker := by
    rw [inf_right_comm]
    exact inf_eq_left.mpr ((inf_le_inf inf_le_left le_rfl).trans h.ker)
  rw [← K, ← B, ← h.src, ← h.tgt, ← A]
  apply add_right_cancel (b := e a.src (L ⊓ a.ker))
  rw [wire a wa L le, add_assoc, ← Z, wire a wa _ (inf_le_left.trans le),
    h.mid, wire b wb L (h.mid ▸ le)]

end Wires

namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)

/-- A (not necessarily positive) valuation with rank-nullity. -/
structure Value (s : Seed P Cut) where
  val {A} : Cut A → ℝ
  modular {A} (x y : Cut A) : val (x ⊓ y) + val (x ⊔ y) = val x + val y
  nullity {A B} (f : Hom A B) (x : Cut A) :
    val (s.map f x) + val (x ⊓ s.comap f ⊥) = val x

namespace Display.Simulation
variable {F} (h : F.Simulation) (v : s.Value)

include h

theorem exists_charge : ∃ q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = v.val x := by
  let e (X : C.Ob) (U : C.Cut) := v.val (h.back (h.label X) U)
  have cut {A} (x : Cut A) : e (F.obj A) (F.cut x) = v.val x := by
    unfold e; rw [label_obj, ExactCopy.back_cut]
  refine ⟨Charge.ofFiber e ?_ ?_, fun _ x =>
    (Charge.ofFiber_eval (F.cut_full x)).trans (cut x)⟩
  · intro X U V hu hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, ← F.cut_sup, cut, cut, cut, cut, v.modular]
  · apply h.wires.nullity
    rintro _ ⟨A,B,f,rfl⟩ U hu
    rw [F.src_arr] at hu
    obtain ⟨x,rfl⟩ := h.cut_surj hu
    rw [F.src_arr, F.tgt_arr, ← F.cut_map, F.ker_arr,
      ← F.cut_inf, cut, cut, cut, v.nullity]

open OAI.NumberTheory.HeckeWeil.AR

theorem exists_length (strict : ∀ A, StrictMono (v.val (A := A))) :
    ∃ _ : C.Length, C.Ranked ∧ ∀ A (x : Cut A), len (F.cut x) = v.val x := by
  obtain ⟨q,hq⟩ := h.exists_charge v
  have sq : StrictMono q := by
    apply q.strict_of_fiber
    intro X U V lt hv
    obtain ⟨A,rfl⟩ := h.obj_bij.2 X
    obtain ⟨x,rfl⟩ := h.cut_surj (lt.le.trans hv)
    obtain ⟨y,rfl⟩ := h.cut_surj hv
    rw [lt_iff_le_not_ge, h.cut_le, h.cut_le, ← lt_iff_le_not_ge] at lt
    rw [hq,hq]
    exact strict A lt
  let l : C.Length := { toCharge := q, mono := sq.monotone }
  exact ⟨l, ⟨sq⟩, hq⟩

end Display.Simulation
end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
