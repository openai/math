module

public import OAI.NumberTheory.BSD.C06.Transfer.State.Consistent
public import OAI.NumberTheory.BSD.Cat.Cyl.API

/-!
# Flat states

We call a normalized model flat when conditioning any cell yields
exact proportionality of ranks. Then the models obtained by
conditioning on cells forming a short exact sequence themselves form
a pure short exact sequence. Hence rectangles have product length.

Consequently a flat SynFull model admits tensor reconstruction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BSD.Transfer OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Transfer.Cell.Window

open AddSeed Stage.Obj

variable {S : AddSeed} [S.Tensor] {d : S.Obj} {A B : Cell d} {C : Stage}
  {M L N : S.Model C}

theorem exists_trans (w : A.Window M L) (v : B.Window M N)
    (hl : A.lo ≤ B.lo) (hh : A.hi ≤ B.hi) :
    ∃ t : L.NatTrans N, ∀ x, (w.q x).Sq (v.q x) (M.obj (d ⊗ₚ x)).id (t.app x) := by
  have hex (x) := (w.q x).exists_induced (v.q x) (M.obj (d ⊗ₚ x)).id
    (by rw [Hom.id_map, w.bot, v.bot]; exact Syn.cyl_mono hl x M)
    (by rw [Hom.id_map, w.top, v.top]; exact Syn.cyl_mono hh x M)
  choose t ht using hex
  exact ⟨⟨t, fun f => ((ht _).comp (w.sq f)).unique ((v.sq f).comp (ht _))⟩, ht⟩


theorem exists_short (U : Syn d) (w : (lower U).Window M L) (v : (upper U).Window M N) :
    ∃ (i : L.NatTrans (front M d)) (p : (front M d).NatTrans N),
      (∀ x, (i.app x).Short (p.app x)) ∧
      ∀ x, (i.app x).range = (U.cyl x).eval M := by
  obtain ⟨i,hi⟩ := w.exists_trans (wholeWindow M d) le_rfl le_top
  obtain ⟨p,hp⟩ := (wholeWindow M d).exists_trans v bot_le le_rfl
  simp only [wholeWindow_q] at hi hp
  have hr (x) : (i.app x).range = (U.cyl x).eval M := by
    simpa [Subquot.refl_pull, w.top] using (hi x).pull_range
  refine ⟨i,p,?_,hr⟩
  intro x
  refine ⟨Hom.ker_eq_bot.mp ?_, (hr x).trans ?_, Hom.range_eq_top.mp ?_⟩
  · apply (w.q x).pull_injective
    rw [(hi x).pull_ker]
    simp [Subquot.refl_pull, w.bot]
  · simpa [Subquot.refl_pull, v.bot] using (hp x).pull_ker.symm
  · apply (v.q x).pull_injective
    rw [(hp x).pull_range]
    simp [Subquot.refl_pull, v.top]

end OAI.NumberTheory.BSD.Transfer.Cell.Window


namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

open Cell Stage.Obj

variable {S : AddSeed} [S.Tensor] {C : Stage}


/-- Every conditioning scales ranks. -/
structure FlatState (M : S.Model C) : Prop where
  mass_one : M.mass = 1
  scale {d : S.Obj} {A : Cell d} {L : S.Model C}
    (w : A.Window M L) : M.ScaleTo L (A.mass M)

namespace FlatState

variable {M : S.Model C} (h : M.FlatState)
include h

theorem left (d : S.Obj) : M.ScaleTo (front M d) (M.obj d).vol :=
  mass_whole (d := d) M ▸ h.scale (wholeWindow M d)

theorem right (d : S.Obj) : M.ScaleTo (rear M d) (M.obj d).vol :=
  (h.left d).iso (rearBraid M d).symm

variable [S.Sized] [C.Strict] {x y : S.Obj}

theorem rectangle (U : Syn x) (V : Syn y) :
    len ((U.cyl y).eval M ⊓ V.eval (front M x)) = len (U.eval M) * len (V.eval M) := by
  let w := (lower U).window M
  let v := (upper U).window M
  obtain ⟨i,p,hshort,hr⟩ := w.exists_short U v
  have hp : PureShort i p := ⟨hshort, fun f => by
    rw [(h.left x).rk, (h.scale w).rk, (h.scale v).rk, ← mul_add,
      mass_lower, mass_upper, add_sub_cancel]⟩
  rw [← hr, ← Hom.map_comap, Hom.len_map_of_injective (hshort y).injective,
    hp.comap, (h.scale w).len, mass_lower, mul_comm]


theorem exists_cyl (hf : M.SynFull) : Nonempty M.Cyl := by
  let r (y : S.Obj) {x : S.Obj} (U : (M.obj x).Cut) : (M.obj (x ⊗ₚ y)).Cut :=
    (hf U).choose.eval (rear M y)
  have hr (y : S.Obj) {x : S.Obj} (U : Syn x) :
      r y (U.eval M) = (U.cyl y).eval M :=
    (h.right y).eq (hf (U.eval M)).choose_spec
  exact ⟨{
    right := r
    bot := fun y _ => hr y ⊥
    top := fun y _ => hr y ⊤
    inf := fun y _ U V => by
      obtain ⟨U,rfl⟩ := hf U; obtain ⟨V,rfl⟩ := hf V
      rw [← Syn.eval_inf, hr, hr, hr]
      rfl
    pre := fun y _ _ f U => by
      obtain ⟨U,rfl⟩ := hf U
      rw [← Syn.eval_comap, hr, hr]
      rfl
    natural := fun g _ U => by
      obtain ⟨U,rfl⟩ := hf U
      rw [hr, hr]
      exact U.cyl_respects g M
    assoc := fun y z _ U => by
      obtain ⟨U,rfl⟩ := hf U
      rw [hr y, hr, hr, ← U.cyl_assoc]
      rfl
    right_unit := fun U => by
      obtain ⟨U,rfl⟩ := hf U
      rw [hr]
      exact congrArg (·.eval M) U.cyl_unit
    vol_unit := h.mass_one
    rectangle := fun U V => by
      obtain ⟨U,rfl⟩ := hf U; obtain ⟨V,rfl⟩ := hf V
      rw [hr, hr, ← h.rectangle, ← V.naturalIso (rearBraid M _)]
      rfl
  }⟩

end FlatState

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model
