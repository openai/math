module
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Twin
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Base
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltPenalty
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Cylinder with a spectator of rank one

Combining vertical-test freezing with horizontal penalized slope convolution.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

variable [Transfer.IntervalTheorems]
variable (e : J ⊕ K ≃ I) (A : (L.W J).Col) (B : (L.W K).Col)

private theorem horizontal_freeze {n : Type} [Fintype n] {p : Pens n E.D.G.Cut}
    (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ A.total.full) (x) :
    ((L.hor (L.joint e A B) x).penalize (p.map (· * B.total.full))).slope =
      ((L.hor A (L.left e * x)).penalize p).slope * ((L.display.cell B).h (L.right e * x)).slope := by
  have l := L.valid.form_amp (L.hm (L.left e * x)) A
  have r := L.valid.form_amp (L.hm (L.right e * x)) B
  have h := Coh.TiltCompat.penalize_left l.bundle r.bundle hp
    (fun i => by rw [l.eta]; exact le i)
  rw [r.eta] at h
  have s : ((L.display.cell B).h (L.right e * x)).slope = _ := L.slope_display ..
  rw [hor, Realize.horizontal, joint, L.valid.ampObj_split, ← L.hm_left,
      ← L.hm_right, s]
  exact h

private theorem cylinder (C : (L.W I).Col) (idx : (L.joint e A B).I ≃ C.I)
    (rk : B.total.rk = 1) (z : (L.vd B).deg B.total.full = 0) :
    ∃ m, (L.display.cell A).Cylinder (L.display.cell B) (L.display.cell C)
      (L.left e) (L.right e) m := by
  obtain ⟨f,h⟩ := L.twin _ C idx
  have src : f.src = A.total * B.total := h.on.src
  have lenB : len B.total.full = 1 := rk
  let m (u : A.total.Lat) : C.total.Lat :=
    ⟨f.map (u.val * B.total.full), by rw [← h.on.tgt]; exact f.map_le_full _⟩
  have mp {n : Type} (p : Pens n A.total.Lat) :
      (p.map m).map Subtype.val =
        ((p.map Subtype.val).map (· * B.total.full)).map f.map := rfl
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change f.map (⊥ * _) = ⊥
    simp
  · apply Subtype.ext
    change f.map (A.total.full * B.total.full) = C.total.full
    rw [← Ob.full_mul, Arr.map_full src, h.iso.epi.im, h.on.tgt]
  · intro u v
    apply Subtype.ext
    change f.map ((u.val ⊓ v.val) * B.total.full) = _
    rw [Cut.inf_mul_cut u.property v.property le_rfl, h.iso.mono.map_inf]
    rfl
  · intro u v
    apply Subtype.ext
    change f.map ((u.val ⊔ v.val) * B.total.full) = _
    rw [Cut.sup_mul_cut, Arr.map_sup]
    rfl
  · intro u
    change len (f.map (u.val * B.total.full)) = len u.val
    have le : u.val * B.total.full ≤ f.src.full := by
      rw [src, Ob.full_mul]; exact mul_le_mul_left u.property _
    rw [h.iso.mono.len_map le,Cut.len_mul u.property le_rfl,lenB,mul_one]
  · intro u hu
    exact (h.vertical 0).map ((L.boxed_quad e 0).reg_mul hu (L.full B))
  · intro u hu x
    have box := L.boxed_quad e x
    refine ((h.vertical x).degree (box.reg_mul hu (L.full B))).trans
      ((box.deg_mul hu (L.full B)).trans ?_)
    have g : (L.quat.probe (L.right e * x)).deg B B.total.full = 0 := by
      change ((L.vd B).deg _).quad _ = _
      rw [z,HMat.zero_quad]
    rw [g,lenB,mul_one,mul_zero,add_zero]
    rfl
  · intro n _ p Y hp reg hY t
    rw [L.cell_P_test,L.cell_P_test,mp,(h.test _).P,
      L.test_freeze e A B hY (v := p.map Subtype.val) hp reg,rk,mul_one]
  · intro n _ p hp _ x
    rw [L.cell_slope_penalize,L.cell_slope_penalize,mp,(h.horizontal x).slope]
    exact L.horizontal_freeze e A B (p := p.map Subtype.val) hp (fun i => (p.tgt i).property) x

theorem display_base : L.display.Base where
  base := L.base
  cylinder {I J K} _ _ _ _ _ _ _ _ _ e rk z := by
    let B := (L.W K).oneCol
    constructor
    · exact L.cylinder e (L.W J).oneCol B (L.W I).oneCol (Equiv.prodPUnit Unit) rk z
    · intro A
      let C := L.joint e A B
      have card : Nat.card C.I = Nat.card A.I :=
        Nat.card_congr (show C.I ≃ A.I from Equiv.prodPUnit _)
      exact ⟨C, card, L.cylinder e A B C (.refl _) rk z⟩

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
