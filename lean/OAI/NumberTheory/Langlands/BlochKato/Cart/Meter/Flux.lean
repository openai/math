module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.CellFee
import OAI.NumberTheory.Langlands.BlochKato.Section.FrameResid
import OAI.NumberTheory.Langlands.NeutralRegular
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisGlue

/-!
# Wheel flux and the coupled valve

Flux is the change in price when, on the i-th frame cell,
the base is twisted by f(i) times a divisor.
Understand the change in flux from inserting an axis-room participant
by isolating the Euler term on each frame cell and applying affine twist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent Trace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)
namespace Meter
variable {C} (A : C.Meter) (q : Dial C.Ext)


def tilted (d) (m : F.Model) := (A.wheels q).mix fun i => twist (q.f i • d) m

def flux (d) (m) := χ (A.tilted q d m) - χ m

variable [BasicAPI] [AxisAPI] [RRAPI] [F.Sound]

include A

omit [RRAPI] in
lemma clearWheel (x : C.Ext) : F.Regular (C.hom x) :=
  C.ext.regular_inc (A.std.focused x)

lemma wheelχ (m : q.ι → F.Model) (hm : ∀ i, (m i).Admissible) :
    χ ((A.wheels q).mix m) =
      ∑ i, ((m i).chiOn ⊥ (C.hom (q.frame.cell i))).toReal := by
  unfold χ
  rw [(A.wheels q).chi_mix m (fun i => A.clearWheel (q.frame.cell i)) (fun i => (hm i).finite),
    EReal.toReal_coe]
  rfl

private def edge (m : F.Model) (d : B.D) (x) :=
  ((twist d m).chiOn ⊥ x).toReal - (m.chiOn ⊥ x).toReal

private lemma flux_eq {m} (hm : m.Admissible) (s : (A.wheels q).Splits m) (d) :
    A.flux q d m = ∑ i, edge m (q.f i • d) (C.hom (q.frame.cell i)) := by
  have k := A.wheelχ q _ (fun _ => hm)
  rw [s.mix] at k
  rw [flux,tilted,k,A.wheelχ q _ (fun _ => A.affine.twist hm _),← Finset.sum_sub_distrib]
  rfl

private lemma axis_cell (m : F.Model) (x : C.Ext) (i) :
    m.axis i (C.hom x) = ↑(m.chargesOn ⊥ (C.hom x) i) := by
  rw [F.rr.axis_charge m i (A.clearWheel x)]
  unfold Model.chargesOn
  rw [F.ax.charge_bot,EReal.toReal_zero,sub_zero]
  exact (F.ax.good_charge m i (F.rr.regular_good (A.clearWheel x))).symm

variable [OrdinaryAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
variable (p : Bank B) {m u v : F.Model} {d}
variable (sep : Separate (B.far p.1 p.2) d)
  (nm : Near (B.far p.1 p.2) F.free m) (nu : Near d F.free u)
  (gl : Glue (B.far p.1 p.2) d m u v)
include sep nm nu gl
local notation "L" => lamp F p

private lemma cell_diff (x : C.Ext) (i) :
    v.chargesOn ⊥ (C.hom x) i =
      B.D.deg (B.far p.1 p.2) i * (L).R.J (Score2.ind (C.hom x)) ((L).R.pt m) +
      u.chargesOn ⊥ (C.hom x) i := by
  have s := axis_glue sep nm nu gl i (C.hom x)
  rw [F.ord.axis_J sep.left nm i,A.axis_cell,A.axis_cell,A.axis_cell, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add,EReal.coe_eq_coe_iff] at s
  rw [add_assoc,add_comm (v.chargesOn _ _ i),add_right_inj] at s
  rw [s]
  by_cases e : p.1 = i
  · subst i; rfl
  · have : i = !p.1 := by revert e; cases p.1 <;> cases i <;> decide
    simp [this]

variable (au : u.Admissible) (av : v.Admissible)
include au av

private lemma edge_diff (x : C.Ext) (D) :
    edge v D (C.hom x) - edge u D (C.hom x) =
      B.cross D (B.far p.1 p.2) * (L).R.J (Score2.ind (C.hom x)) ((L).R.pt m) := by
  have r := A.clearWheel x
  have c := F.rr.regular_bot.cell r bot_le
  unfold edge
  rw [A.affine.formula au c,A.affine.formula av c,A.affine.spectral_bot au,
    A.affine.spectral_bot av,A.affine.spectral_axis au av sep.left (B.age_far _ _) gl.2 r,
    B.cross_eq, B.cls_eq_zero.mpr (B.far_mem_pr _ _), inner_zero_right]
  simp only [polar,A.cell_diff p sep nm nu gl x]
  ring

lemma flux_diff [RoomAPI] [SunAPI] (sm : (A.wheels q).Splits m)
    (su : (A.wheels q).Splits u) (sv : (A.wheels q).Splits v) (D) :
    A.flux q D v - A.flux q D u =
      B.cross D (B.far p.1 p.2) * (L).R.J (C.hom.mapScore2 q.up) ((L).R.pt m) := by
  rw [A.flux_eq q av sv,A.flux_eq q au su,← Finset.sum_sub_distrib,
    A.cell_fee _ q nm sm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [A.edge_diff p sep nm nu gl au av, map_smul, LinearMap.smul_apply,smul_eq_mul]
  ring

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
