module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Axes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Relabel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject

/-!
# Reduction and relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat

variable (R : Realization)

variable {m n : ℕ}

theorem red_modAction (h : m ∣ n) (g : R.Γ) (x : End (R.Wmod n)) :
    R.red h ((R.modAction n).endPerm g x) = (R.modAction m).endPerm g (R.red h x) := by
  rw [R.red_iff]
  let y := R.red h x
  change ((R.modAction n).endPerm g x).asHom ≫ _ =
    _ ≫ ((R.modAction m).endPerm g y).asHom
  rw [Relabel.Action.endPerm_asHom, Relabel.Action.endPerm_asHom, ← R.conj_trans g h,
      ←Relabel.Iso.conj_comp, ←Relabel.Iso.conj_comp]
  exact congrArg _ ((R.red_iff h x y).mp rfl)

theorem part_W_L (g : R.Γ) : (R.archAction.act g).part R.W.L = R.W.L := by
  erw [Lat.L, Relabel.Iso.part_image ((R.modAction 0).act g), R.conj_incl, map_top]

abbrev wincl : R.Wmod 0 ⟶ R.W.arch.obj := R.W.incl
instance : Mono R.wincl := inferInstanceAs (Mono R.W.incl)

@[reassoc]
theorem trans_red' (h : m ∣ n) (x : End (R.Wmod n)) :
    R.trans h ≫ (R.red h x).asHom = x.asHom ≫ R.trans h :=
  R.trans_red h x

theorem conj_wincl (g : R.Γ) :
    ((R.modAction 0).act g).conj (R.archAction.act g) R.wincl = R.wincl := R.conj_incl g

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
