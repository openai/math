module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Grade
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem

/-!
# Descending EI through products of neutral systems

When each factor is neutral in the ordinary semistable sense, uncharged
energy is zero on it. Hence the zero-Euler EI on the product descends
to each factor: lift any charging flags by taking zero flags elsewhere;
adjustment and charged energies unchanged.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {b : Blocks} {v : Dims b}

public structure Seated {L : Type*} [RankLat L] (d : Deg L (Form v)) : Prop
    extends d.EBase where
  nonpos {x} : d.Reg x → d.deg x ≤ 0
  zero : d.deg ⊤ = 0

namespace Seated
section
variable {L : Type*} [RankLat L] {d : Deg L (Form v)} (h : d.Seated) {X : Form v}
include h

public theorem energy (hX : 0 ≤ X) : (d.test X).energy = 0 := by
  refine le_antisymm (energy_le_iff.mpr fun x hx => ?_) (h.test hX).energy_nonneg
  refine EReal.coe_nonpos.mpr (sub_nonpos.mpr (le_trans (b := 0) ?_ (by positivity)))
  apply MeasureTheory.integral_nonpos
  intro t
  have he := Form.monotone_dot hX (h.nonpos (hx.reg t))
  simpa [slab, test, map, h.zero] using he

public theorem small (hX : 0 ≤ X) : (d.test X).Small := by
  simp [Small, h.energy hX]

end

open OAI.NumberTheory.ShaFiniteness.WProd

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, RankLat (L i)]
  {d : ∀ i, Deg (L i) (Form v)}

private theorem descend (h : ∀ i, (d i).Seated)
    (hprod : (wprod (fun _ => ⟨1,one_pos⟩) d).Ineq 0) (i) :
    (d i).Ineq 0 := by
  classical
  let w : ι → {r : ℝ // 0 < r} := fun _ => ⟨1,one_pos⟩
  intro J fin f hf a b z k compat
  let g : J → F (RProd L) := fun j => WProd.join (Pi.single i (f j))
  have get_i j : get (g j) i = f j := by simp [g, get_join]
  have get_o {i'} (ne : i' ≠ i) j : get (g j) i' = 0 := by
    simp [g, get_join, ne]
  have hg j : (wprod w d).FinReg (g j) := by
    rw [finReg_wprod]
    intro i'
    rcases eq_or_ne i' i with e|ne
    · rw [e, get_i]; exact hf j
    · rw [get_o ne]; exact (h i').finReg_zero
  have hfd j : (wprod w d).fd (g j) = (d i).fd (f j) := by
    rw [(hg j).fd_wprod (fun _ => (h _).toEBase), Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [w, get_i]
    · intro i' _ ne
      rw [get_o ne, (h i').fd_zero, smul_zero]

  have hp j j' : pair (g j) (g j') = pair (f j) (f j') := by
    rw [pair_get, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [get_i]
    · intro i' _ ne
      simp [get_o ne]
  have he {x : Side v J} (hx : 0 ≤ x) :
      ((wprod w d).side g x).energy = ((d i).side f x).energy := by
    rw [wprod_side, energy_wprod _ (fun i => (h i).side _ hx),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [w, get_i]
    · intro i' _ ne
      rw [funext (get_o ne), side_zero_left, (h i').energy hx.1, mul_zero]
  obtain ⟨ha, hb⟩ : 0 ≤ a ∧ 0 ≤ b := by
    cases compat with
    | pure ha hb => exact ⟨ha, hb⟩
    | mixed p q hc => exact ⟨⟨p.sq_nonneg,hc.left⟩, ⟨q.sq_nonneg,hc.right⟩⟩
  change (wprod w d).Ineq 0 at hprod
  simpa only [he ha, he (add_nonneg ha hb), adjust, cross, hfd, hp] using hprod hg compat

public theorem of_prod (h : ∀ i, (d i).Seated)
    (hprod : (wprod (fun _ => ⟨1,one_pos⟩) d).EIGood 0) (i) :
    (d i).EIGood 0 :=
  { eSystem_of_wprod (fun i => (h i).toEBase) hprod.toESystem i with
    symm := hprod.symm
    ineq := descend h hprod.ineq i }

end Seated
end OAI.NumberTheory.BSD.RADCOM.Deg
