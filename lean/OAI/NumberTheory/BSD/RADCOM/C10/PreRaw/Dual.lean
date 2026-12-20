module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Cell
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Shift
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Dual law of cells from the same on grown intervals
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
open scoped RealInnerProductSpace

private theorem lift {d D : Deg E.D.G.Cut ℝ} {s : E.D.G.Slice}
    (h : D.Sliced s d) (g : d.Weak) {X} (e : s.obj = X) :
    DualVar.VarLift (fun u : X.Lat => s.pull u.val) (d.comap Subtype.val)
      (D.restrict (fun x => s.lo ≤ x ∧ x ≤ s.hi)) := by
  subst X
  exact {
    weak := g.comap_Iic _
    reg := fun _ hu => ⟨h.pull hu, s.lo_le_pull _, s.pull_le_hi _⟩
    surj := fun y hy => ⟨⟨_,h.valid.push_le y⟩,h.push hy.1 hy.2.1 hy.2.2,
      h.valid.pull_push hy.2.1 hy.2.2⟩
    inf := fun _ _ _ _ => h.valid.pull_inf ..
    sup := fun _ _ _ _ => h.valid.pull_sup ..
    rank := fun x _ => h.valid.len_pull x.property
    deg := fun _ hu => (eq_sub_iff_add_eq.mp (h.deg hu)).symm }

variable (A : (L.W I).Col)

private theorem transfer {p} (h : L.Frame p A) (e)
    (w : (E.S.read (L.tile I) p.y).DualOn L.β.val⁻¹ p.s.lo p.s.hi (L.center I) e) :
    (L.display.cell A).Dual L.β e := by
  let f := fun u : A.total.Lat => p.s.pull u.val
  have b : f ⊤ = p.s.hi := by
    change p.s.pull A.total.full = _
    rw [← h.on.obj, h.on.slice.pull_full]
  unfold Variation.Cell.Dual
  apply DualVar.of_lift (V := fun Y =>
      (((E.S.read (L.tile I) p.y).v Y).shift (-⟪L.center I, Y⟫)).restrict
        fun x => p.s.lo ≤ x ∧ x ≤ p.s.hi)
    (H := fun x => (((E.S.read (L.tile I) p.y).h x).shift (-(L.center I).quad x)).restrict
      fun u => p.s.lo ≤ u ∧ u ≤ p.s.hi) f
    (fun {Y} hY => lift (h.test_slice Y) (L.test_weak A hY) h.on.obj)
    (fun x => lift (h.sliced_h x) (L.full_hor A x).weak h.on.obj)
    (fun _ _ hu x => L.reg (A := A) hu (L.hm x))
  rw [b]
  exact w

theorem dual :
    ∃ z K, Grown L.C E.S.M L.s.y L.s.ends I z K ∧
    ∃ u : E.Φ.Link, u.tgt.rk = Nat.card A.I ∧
    ∀ e,
      (E.S.read (L.tile I) (z * u)).DualOn L.β.val⁻¹
        (K.amp u.tgt).lo (K.amp u.tgt).hi (L.center I) e →
      (L.display.cell A).Dual L.β e := by
  obtain ⟨p,h,z,K,g,u,hr,y,k⟩ := L.exists_frame_grown A
  refine ⟨z,K,g,u,hr,fun e => ?_⟩
  rw [← y, ← k]
  exact transfer L A h e

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
