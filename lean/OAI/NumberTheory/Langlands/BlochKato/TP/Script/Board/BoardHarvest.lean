module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.GD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CellCert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardBasic

/-!
# Harvest for Boards
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic Compulsory ED Poles
open scoped Scalar
variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable (b : Board C α P V)

abbrev Board.color (p) : Pal (Board.Ar V α) (b.grid.obj p) :=
  fun l => b.lane l.1 l.2 p

namespace Board

variable (j : Job (Ar V α) (α → P))

private def answers (z : Fin j.n → b.grid.Space) : Prop :=
  (∀ c ∈ j.R.eqs, ∑ x, c x • z x = 0) ∧
  ∀ l ∈ j.R.tests, b.line l.1.1 l.1.2 (z ∘ l.2)

private theorem answers_of_cell {a : Fin j.n → b.grid.Actor}
    (hs : ∀ x, (a x).Shifts (j.p x))
    (hh : ∀ u p (h : ∀ x, shift j u x ≤ p),
      (bipro.lift fun x => ((hs x u).mono (h x)).mor).range ≤ cell b.color j h)
    (v : b.grid.Space) :
    answers b j (fun x => a x v) := by
  obtain ⟨u,w,rfl⟩ := b.grid.exists_incl v
  obtain ⟨p,h⟩ := Finite.exists_le (shift j u)
  have hz := hh u p h (show _ ∈ _ from ⟨w,rfl⟩)
  simp only [bipro.lift_apply, cell, Req.mem_sol, proj, bipro.proj_tuple] at hz
  rw [show (fun x => a x (b.grid.incl u w)) =
    (fun x => b.grid.incl p (((hs x u).mono (h x)).mor w)) from
      funext fun x => (((hs x u).mono (h x)).incl_mor _).symm]
  refine ⟨fun c hc => ?_, fun l hl => b.line_of_col (hz.2.2 l hl)⟩
  simp_rw [← Grid.incl_smul, ← map_sum, hz.2.1 _ hc, map_zero]

variable [Measured C] [Division] [TorsionData]
  [Module ℝ P] [Poles P] [AddCommGroup V] [Module Torsion.P V]
  {h : V → ℝ}

private theorem live (hb : b.Valid h) (hf : j.R.Fits valid)
    {u} (z : Fin j.n → b.grid.Space)
    (hw : ∀ x, z x ∈ b.grid.wire (shift j u x))
    (ha : answers b j z) (hn : z j.sel ≠ 0) :
    Live b.color j u := by
  obtain ⟨p,hp⟩ := Finite.exists_le (shift j u)
  obtain ⟨w,hw⟩ := Classical.skolem.mp hw
  let v x := b.grid.inc (hp x) (w x)
  have hz : z = fun x => b.grid.incl p (v x) := funext fun x =>
    ((b.grid.incl_inc (hp x) _).trans (hw x)).symm
  subst z
  refine ⟨p,hp,bipro.tuple v,?_⟩
  simp only [cell, Req.mem_sol, proj, bipro.proj_tuple]
  exact ⟨⟨fun x => ⟨_,rfl⟩,
    fun c hc => Grid.incl_eq_zero.mp (by
      simp_rw [map_sum, Grid.incl_smul]
      exact ha.1 _ hc),
    fun l hl => (hb.line_incl (hf _ hl)).mp (ha.2 _ hl)⟩,
    mt Grid.incl_eq_zero.mpr hn⟩

theorem witnessed_of_harvest {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hb : b.Valid h)
    (hv : Harvest b.color valid (fun n _ => strip (δ n))) :
    b.Witnessed := by
  classical
  obtain ⟨S,hcomm,hS⟩ := hv
  refine ⟨S,hcomm,?_⟩
  intro J K L _ _ _ p a i l s j₀ hl hab
  cases nonempty_fintype K
  cases nonempty_fintype L
  let e := Fintype.equivFin J
  let j : Job (Ar V α) (α → P) := {
    n := Fintype.card J
    p := p ∘ e.symm
    R := {
      eqs := Finset.univ.image (fun k => a k ∘ e.symm)
      tests := Finset.univ.image (fun u => ⟨(i u,l u), e ∘ s u⟩)
    }
    sel := e j₀
  }
  have hf : j.R.Fits valid := by
    intro t ht
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp ht
    exact hl u
  have hv (n) : Live b.color j (fun _ => strip (δ n)) := by
    obtain ⟨z,hw,heq,hl,hne⟩ := hab (δ n) (hδ n)
    refine live b j hb hf (z ∘ e.symm) (fun x => ?_) ⟨?_,?_⟩ ?_
    · rw [shift, add_comm]
      exact hw _
    · intro c hc
      obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hc
      exact (e.symm.sum_comp (fun y => a k y • z y)).trans (heq k)
    · intro t ht
      obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp ht
      simpa [Function.comp_def] using hl u
    · simpa [j]
  obtain ⟨f,hf,hj,hs,hc⟩ := hS j hf hv
  have ha := answers_of_cell b j hs hc
  refine ⟨f ∘ e, fun _ => hf _, fun x => ?_, ?_, ?_, hj⟩
  · simpa [j] using hs (e x)
  · intro k
    apply Grid.Actor.ext
    intro v
    simp only [Grid.Actor.sum_apply, Grid.Actor.smul_apply, Grid.Actor.zero_apply]
    rw [← e.symm.sum_comp]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact (ha v).1 (a k ∘ e.symm) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro u v
    exact (ha v).2 ⟨(i u,l u), e ∘ s u⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
