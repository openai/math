module

public import OAI.NumberTheory.BSD.Cat.DiagSigns
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
import OAI.NumberTheory.BSD.C05.Flags.Width

/-!
# Split approximation from small movement under a family of signs

The version of the sector-sign estimate using idempotent
decompositions and multiplicative sign families.
-/

public section

namespace OAI.NumberTheory.BSD.Diag

open ShaFiniteness Stage Stage.Obj HeckeWeil.AR
open scoped symmDiff

variable {C : Stage} [C.Full] [C.Rational] {X : C.Obj}
    {ι : Type} [Fintype ι] {p : ι → X.End} (hp : Diag p)

theorem pushF_signs_act (r : ι → ℤˣ) (F : X.Flt) :
    pushF (hp.signs.act {i | r i = -1}) F = (hp.sign r).mapF F := by
  have h : (hp.signs.act {i | r i = -1} : X.Cut → X.Cut) = (hp.sign r).map :=
    funext (hp.signs_act_minus r)
  rw [h]
  rfl

variable {α : Type*} [Group α] [Finite α] (w : α → ι → ℤˣ)
    (hw : ∀ a b, w (a * b) = w a * w b)
    (hsep : ∀ i j, (∀ a, w a i = w a j) → i = j)
    {F : X.Flt} {δ : ℝ} (hδ : ∀ a, dist F ((hp.sign (w a)).mapF F) ≤ δ)

include hw hsep hδ

theorem exists_fits : ∃ G, hp.blocks.Fits G ∧ dist F G ≤ δ := by
  let := Fintype.ofFinite α
  let m (a) := {i | w a i = -1}
  have hm (a) : ∃ e : Equiv.Perm α, ∀ b, m (e b) = m a ∆ m b := by
    refine ⟨Equiv.mulLeft a, fun b => ?_⟩
    ext i
    simp only [m, Set.mem_ofPred, Set.mem_symmDiff, Equiv.coe_mulLeft, hw, Pi.mul_apply]
    rcases Int.units_eq_one_or (w a i) with h|h <;>
      rcases Int.units_eq_one_or (w b i) with h'|h' <;>
      rw [h, h'] <;> decide
  have sep (i j) (h : ∀ a, i ∈ m a ↔ j ∈ m a) : i = j := by
    refine hsep i j fun a => ?_
    rw [← tone_minus (w a)]
    unfold tone
    simp only [show {i | w a i = -1} = m a from rfl, h a]
  obtain ⟨G, hg, hd⟩ := hp.signs.exists_fits F m hm id sep
  rw [Blocks.coarsen_id] at hg
  refine ⟨G, hg, (sq_le_sq₀ dist_nonneg (dist_nonneg.trans (hδ 1))).mp (hd.trans ?_)⟩
  refine Finset.expect_le (Finset.univ_nonempty) fun a _ => ?_
  unfold m
  rw [pushF_signs_act]
  exact pow_le_pow_left₀ dist_nonneg (hδ a) _

theorem dist_grF_le [LinearOrder ι] :
    dist F (hp.blocks.grF F) ≤ 2 * δ := by
  obtain ⟨G, hg, hd⟩ := hp.exists_fits w hw hsep hδ
  have h : dist G (hp.blocks.grF F) ≤ dist F G := by
    have h := hp.blocks.dist_sq_grF G F
    rw [hg.grF, dist_comm G F] at h
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp h
  rw [two_mul]
  exact (dist_triangle F G _).trans (add_le_add hd (h.trans hd))

end OAI.NumberTheory.BSD.Diag
