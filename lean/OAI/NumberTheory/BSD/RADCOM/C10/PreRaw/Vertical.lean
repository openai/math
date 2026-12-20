module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Vertical degrees available on presentations
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Engine
variable [Pack.Theory.{1}] [Coh.ChartTheory]
variable {C C' J A : Type} [Fintype C] [Fintype C'] [Fintype J] [Fintype A]

variable [Nonempty C] [Nonempty A]
open scoped RealInnerProductSpace
open Set Cfg

variable (E : Engine)

abbrev test (p : E.P C) (a : A ↪ C) (g Y : HMat A) :=
  (E.vertical p a g).map fun v => ⟪v, Y⟫

theorem weak_v (a : A ↪ C) (y : E.Φ.Link) {Y} (hY : 0 ≤ Y) :
    ((E.S.read a y).v Y).Weak := by
  obtain ⟨s,x,rfl⟩ := HMat.exists_sum_cov hY
  exact (E.law.read a y).weak_v_sum s x

namespace Live
variable {E}
variable {p : E.P C} {a : A ↪ C} (h : E.Live p a) {u v : E.D.G.Cut}
include h

theorem full : E.Regular p a p.s.obj.full :=
  ⟨le_rfl, h.slice.pull_full.symm ▸ h.hi⟩

theorem vis_inf (hu : E.Vis p u) (hv : E.Vis p v) : E.Vis p (u ⊓ v) :=
  ⟨le_trans inf_le_left hu.1,
    by rw [h.slice.pull_inf]; exact (E.law.read a p.y).visible_inf hu.2 hv.2⟩

theorem vis_sup (hu : E.Vis p u) (hv : E.Vis p v) : E.Vis p (u ⊔ v) :=
  ⟨sup_le hu.1 hv.1,
    by rw [h.slice.pull_sup]; exact (E.law.read a p.y).visible_sup hu.2 hv.2⟩

theorem dense {X : E.D.G.Ob} (e : p.s.obj = X) {x : Iic X.full} (hx : E.Vis p x.val) :
    x ∈ closure {z : Iic X.full | E.Regular p a z.val} := by
  subst X
  have k := E.law.read a p.y
  let f (z) : Iic p.s.obj.full := ⟨p.s.push z, h.slice.push_le _⟩
  have mt : MapsTo f {z | (E.S.read a p.y).OK z} {z | E.Regular p a z.val} := by
    intro z hz
    refine ⟨(f z).property, ?_⟩
    change (E.S.read a p.y).OK (p.s.pull (p.s.push z))
    rw [h.slice.pull_push']
    exact k.ok_sup (k.ok_inf hz h.hi) h.lo
  have e : f (p.s.pull x.val) = x := Subtype.ext (h.slice.push_pull x.property)
  exact e ▸ mt.closure (p.s.continuous_push.subtype_mk _) (k.dense hx.2)

variable (g : HMat A)

theorem test_slice (Y) :
    (((E.S.read a p.y).v Y).shift (-⟪g, Y⟫)).Sliced p.s (E.test p a g Y) := by
  refine ⟨h.slice,h.lo,h.hi,fun _ => Iff.rfl,fun {u} hu => ?_⟩
  dsimp only [test, Deg.map, vertical, Deg.deg_shift, Reading.v, Reading.vertical]
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, h.slice.len_pull hu.1]
  ring

theorem weak_test {Y} (hY : 0 ≤ Y) : (E.test p a g Y).Weak :=
  (h.test_slice g Y).weak ((E.weak_v a p.y hY).relativeLaw.shift _)

theorem weak_quad (x : QCol A) :
    ((E.vertical p a g).map (fun Q => Q.quad x)).Weak := by
  have k : (E.test p a g x.cov).Same ((E.vertical p a g).map (fun Q => Q.quad x)) :=
    ⟨fun _ => Iff.rfl, fun _ => HMat.inner_cov _ x⟩
  exact k.weak (h.weak_test g x.cov_nonneg)

theorem vertical_law : (E.vertical p a g).Law where
  sup := (h.weak_quad g 0).sup
  inf := (h.weak_quad g 0).inf
  bot := (h.weak_quad g 0).bot
  deg_bot := HMat.eq_of_quad fun x => by rw [HMat.zero_quad]; exact (h.weak_quad g x).deg_bot
  supermod hu hv x := by
    rw [HMat.add_quad,HMat.add_quad]
    exact (h.weak_quad g x).supermod hu hv

-- Variant of regularity criterion with center shift.
theorem regular_iff :
    E.Regular p a u ↔ E.Vis p u ∧ ∀ x, (E.D.D (E.obj p (allH (pad a x)) (-g.quad x))).Reg u :=
  ⟨fun hu => ⟨hu.vis, fun x => h.reg (E.atH a x) hu _⟩, fun ⟨hv,hr⟩ =>
    ⟨hv.1,hv.2,fun x =>
      ((E.whole_h p.y a x _).iff _).mp (((h.sliced (E.atH a x) _).reg u).mp (hr x)).2⟩⟩

theorem closed :
    IsClosed {z : E.D.G.Cut × HMat A | E.Regular p a z.1 ∧ z.2 ≤ (E.vertical p a g).deg z.1} := by
  let d x := E.D.D (E.obj p (allH (pad a x)) (-g.quad x))
  have k (x) : (d x).Good := Coh.chart_closed E.D (h.form (E.atH a x) _).bundle
  have cv : IsClosed {u | E.Vis p u} :=
    isClosed_Iic.inter ((E.law.read a p.y).visible_closed.preimage p.s.continuous_pull)
  have eq : {z : E.D.G.Cut × HMat A | E.Regular p a z.1 ∧ z.2 ≤ (E.vertical p a g).deg z.1}
      = {z | E.Vis p z.1} ∩ ⋂ x, {z | (d x).Reg z.1 ∧ z.2.quad x ≤ (d x).deg z.1} := by
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hu,b⟩
      exact ⟨hu.vis, fun x => ⟨h.reg (E.atH a x) hu _, (b x).trans_eq (h.degree (E.atH a x) g hu)⟩⟩
    · rintro ⟨hv,b⟩
      have hu := (h.regular_iff g).mpr ⟨hv, fun x => (b x).1⟩
      exact ⟨hu, fun x => (b x).2.trans_eq (h.degree (E.atH a x) g hu).symm⟩
  rw [eq]
  exact (cv.preimage continuous_fst).inter (isClosed_iInter fun x =>
    (k x).closed.preimage (continuous_fst.prodMk
      (HMat.continuous_quad.comp (continuous_snd.prodMk (continuous_const (y := x))))))

end Live
end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
