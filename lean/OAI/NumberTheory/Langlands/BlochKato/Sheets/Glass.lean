module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular

/-!
# Glass through which to install external stencil cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section
open scoped ENNReal

variable {D : DivSys} {F : Fam D} {E : Type} [CompleteLattice E] [Ranked E]

/-- Small scalar-built families as needed beneath tilt stencils. -/
inductive Quiet : F → Prop
| bot : Quiet ⊥
| scalar (d) : Quiet (F.scalar d)
| cut {x} (h : Quiet x) (p) : Quiet (F.cut p x)
| sup {x y} (h : Quiet x) (k : Quiet y) : Quiet (x ⊔ y)
| inf {x y} (h : Quiet x) (k : Quiet y) : Quiet (x ⊓ y)
| iSup {ι : Type} {f : ι → F} (h : ∀ i, Quiet (f i)) (b : F.Small (⨆ i, f i)) :
    Quiet (⨆ i, f i)

namespace Quiet
variable {x : F}

lemma small (h : Quiet x) : F.Small x := by
  induction h with
  | bot => exact (F.small_scalar 0).mono bot_le
  | scalar d => exact F.small_scalar d
  | cut _ _ h => exact h.cut _
  | sup _ _ h k => exact h.sup k
  | inf _ _ h => exact h.mono inf_le_left
  | iSup _ b => exact b

lemma fixed (h : Quiet x) (σ : F.Aut) : σ x = x := by
  induction h with
  | bot => exact map_bot σ.iso
  | scalar d => exact σ.scalar d
  | cut _ _ h => rw [σ.cut,h]
  | sup _ _ h k => rw [map_sup,h,k]
  | inf _ _ h k => rw [map_inf,h,k]
  | iSup _ _ h => rw [map_iSup]; exact iSup_congr h

end Quiet

/-- External cut glass. `cost` only needs lengths for quiet inputs. -/
structure Glass (F : Fam D) (E : Type) [CompleteLattice E] [Ranked E] where
  inc : CompleteLatticeHom E F
  rep (a) : F.rep (F.gen (inc a)) = inc a
  regular (a) : F.Regular (F.gen (inc a))
  rank (a) : rk (F.gen (inc a)) = rk a
  cut (p a) : F.cut p (inc a) = inc a
  cost (w) {x : F} (hx : Quiet x) (a) :
    (F.ell w (x ⊓ inc a) ⊥).toReal = (F.ell w x ⊥).toReal * rk a

namespace Glass

private lemma cancel {x y : F} (h : y ≤ x) (sm : F.Small x)
    (k : ∀ w, (F.ell w x ⊥).toReal = (F.ell w y ⊥).toReal) : x = y := by
  refine le_antisymm (F.reflect (fun w => ?_)) h
  have e := k w
  rw [← (F.ell w).add h bot_le, ENNReal.toReal_add (sm.finite w y).ne
    ((sm.mono h).finite w ⊥).ne] at e
  exact (ENNReal.toReal_eq_zero_iff _).mp (by simpa using e) |>.resolve_right (sm.finite w y).ne

private lemma valuation (w) {x y : F} (a : F.Small x) (b : F.Small y) :
    (F.ell w (x ⊔ y) ⊥).toReal =
      (F.ell w x ⊥).toReal + (F.ell w y ⊥).toReal - (F.ell w (x ⊓ y) ⊥).toReal := by
  let g := F.ell w
  rw [← g.add (le_sup_right (a := x) (b := y)) bot_le,
    ← g.add (inf_le_left (a := x) (b := y)) bot_le, g.sup, g.inf,
    ENNReal.toReal_add (a.finite _ _).ne (b.finite _ _).ne,
    ENNReal.toReal_add (a.finite _ _).ne ((a.mono inf_le_left).finite _ _).ne]
  ring

variable (g : Glass F E) {x y : F}

lemma mono : Monotone (g.inc) := OrderHomClass.monotone _

lemma union (h : Quiet x) (a b : E) :
    x ⊓ g.inc (a ⊔ b) = (x ⊓ g.inc a) ⊔ (x ⊓ g.inc b) := by
  refine cancel (sup_le (inf_le_inf le_rfl (g.mono le_sup_left))
    (inf_le_inf le_rfl (g.mono le_sup_right)))
    (h.small.mono inf_le_left) fun w => ?_
  rw [valuation w (h.small.mono inf_le_left) (h.small.mono inf_le_left),
    inf_inf_inf_comm, inf_idem, ← map_inf]
  simp only [g.cost w h, ← mul_add, ← mul_sub]
  rw [← rk_sup_add_rk_inf, add_sub_cancel_right]

lemma sup (h : Quiet x) (k : Quiet y) (a : E) :
    (x ⊔ y) ⊓ g.inc a = (x ⊓ g.inc a) ⊔ (y ⊓ g.inc a) := by
  refine cancel (sup_le (inf_le_inf le_sup_left le_rfl)
    (inf_le_inf le_sup_right le_rfl))
    ((h.sup k).small.mono inf_le_left) fun w => ?_
  rw [g.cost w (h.sup k), valuation w h.small k.small,
    valuation w (h.small.mono inf_le_left) (k.small.mono inf_le_left),
    inf_inf_inf_comm, inf_idem, g.cost w h,g.cost w k,g.cost w (h.inf k)]
  ring

lemma iSup {ι : Type} {f : ι → F} (h : ∀ i, Quiet (f i)) (a : E) :
    (⨆ i, f i) ⊓ g.inc a = ⨆ i, f i ⊓ g.inc a := by
  classical
  refine le_antisymm ?_ (iSup_le fun i => inf_le_inf (le_iSup _ i) le_rfl)
  have m : Monotone (fun s : Finset ι => s.sup f) := fun _ _ l => Finset.sup_mono l
  have v : (⨆ i, f i) ≤ (⨆ s : Finset ι, s.sup f) := iSup_le fun i =>
    le_iSup_of_le {i} (by simp)
  refine (inf_le_inf v le_rfl).trans ?_
  rw [iSup_inf_dir m.directed_le]
  refine iSup_le fun s => ?_
  suffices u : Quiet (s.sup f) ∧ (s.sup f) ⊓ g.inc a ≤ ⨆ i, f i ⊓ g.inc a from u.2
  induction s using Finset.induction with
  | empty => simpa using (Quiet.bot (F := F))
  | insert i s _ ih =>
    rw [Finset.sup_insert, g.sup (h _) ih.1]
    exact ⟨(h _).sup ih.1, sup_le (le_iSup (fun i => f i ⊓ g.inc a) i) ih.2⟩

end Glass

end OAI.NumberTheory.Langlands.BlochKato.Sheets
