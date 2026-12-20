module

public import OAI.NumberTheory.BSD.RADCOM.C12.Retract.Split
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import Mathlib.Tactic.Linarith

/-! # Neutrality on retracts -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.IRetract

open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob} {i p : W.G.Arr}
  (R : W.IRetract A B i p)
include R

theorem r : W.r A = len i.im := by
  change (W.η.ob A).rk = len i
  rw [R.gen.mono.len_eq, R.gen.left.src]

theorem deg_comap {U} (h : W.Reg A U) :
    W.deg B (p.comap U) = W.deg A U + (W.d B - W.d A) := by
  have h₁ := h.deg_comap_of_epi R.lift.right R.lift.epi
  have h₂ := R.left.reg_full.deg_comap_of_epi R.lift.right R.lift.epi
  rw [R.proj.eta_lift] at h₁ h₂
  rw [comap_full R.gen.right.tgt, R.gen.right.src, deg_full, deg_full] at h₂
  linarith

theorem reg_ker : W.Reg B p.ker := R.proj.reg_comap R.left.reg_bot

theorem deg_ker : W.deg B p.ker = W.d B - W.d A := by
  change W.deg B (p.comap ⊥) = _
  rw [R.deg_comap R.left.reg_bot, R.left.deg_bot, zero_add]

theorem len_ker : len p.ker = W.r B - W.r A := by
  have := p.len_add_ker
  rw [R.gen.epi.len_eq, R.gen.right.src, R.gen.right.tgt] at this
  unfold Coh.r
  linarith

theorem semi {t} (h : W.Semi B t) : W.Semi A t := by
  refine ⟨R.left, le_antisymm ?_ ?_, fun hu => ?_⟩
  · rw [R.d, R.r]; exact h.le R.reg_im
  · have := h.le R.reg_ker
    rw [R.deg_ker, R.len_ker, h.eq] at this
    linarith
  · have := h.le (R.inc.reg_map hu)
    rwa [R.deg_map hu, R.gen.mono.len_map (by rw [R.gen.left.src]; exact hu.le)] at this

theorem neutral (h : W.Neutral B) : W.Neutral A := R.semi h

end OAI.NumberTheory.BSD.RADCOM.Coh.IRetract
