module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdBuild.SpecBuild
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.NumberTheory.Langlands.BlochKato.Section.Envelope
import OAI.NumberTheory.Langlands.Score2.IndicatorDense

/-!
# Local reading of axis change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open _root_.Filter
open scoped ENNReal

namespace Fam.OrdBuild

variable {D : DivSys} {F : Fam D} {d : D} {o M : F.Model}

def changeAt (d : D) (o M : F.Model) (i) (x : F.Generic) :=
  D.deg d i * (F.axisScope d o i).J (.ind x) ((F.axisScope d o i).pt M)

theorem band_eventually (hd : 0 ≤ d) (h : Near d o M) :
    ∀ᶠ t : ℝ in atTop, twist ((-t) • d) o ≤ M ∧ M ≤ twist (t • d) o := by
  filter_upwards [h.eventually hd] with t k
  exact ⟨by rw [neg_smul]; exact le_twist_iff.mp k.1, k.2⟩

variable [F.Sound] [BasicAPI] [AxisAPI] [Scope.SunAPI]

omit [Scope.SunAPI] in
theorem valid_axis (hd : 0 ≤ d) (o : F.Model) {i} (h : 0 < D.deg d i) :
    (F.axisScope d o i).Valid :=
  valid (isHeight hd o h)

theorem cont_change (hd : 0 ≤ d) (o M : F.Model) (i) :
    Continuous (changeAt d o M i) := by
  rcases (D.deg_nonneg hd i).eq_or_lt with e|e
  · unfold changeAt
    simp [← e, continuous_const]
  exact continuous_const.mul (((valid_axis hd o e).sf.lip_J_left _).continuous.comp Score2.cont_ind)

variable [Scope.RoomAPI]

theorem change_strip (hd : 0 ≤ d) (h : Near d o M) {a b : ℝ} (hab : a ≤ b)
    (ha : twist (a • d) o ≤ M) (hb : M ≤ twist (b • d) o)
    (i) {x} (hx : F.Actual x) :
    changeAt d o M i x =
      (M ⊓ (twist (a • d) o).spec (twist (b • d) o) x).charges i -
        (twist (a • d) o).charges i + D.deg (a • d) i * rk x := by
  rcases (show 0 ≤ D.deg d i from D.deg_nonneg hd i).eq_or_lt with e|e
  · have eq : (twist (a • d) o).charges i =
        (M ⊓ (twist (a • d) o).spec (twist (b • d) o) x).charges i := by
      refine le_antisymm (F.ax.charges_mono (le_inf ha (Model.le_spec ..)) i)
        ((F.ax.charges_mono (inf_le_left.trans hb) i).trans ?_)
      simp [F.ax.charges_twist, ← e]
    rw [eq, sub_self]
    simp [changeAt, ← e]
  let R := F.axisScope d o i
  have k : R.Valid := valid_axis hd o e
  have lo := k.pt_mono (k.sees_base a) h ha
  have hi := k.pt_mono h (k.sees_base b) hb
  rw [k.fm.pt_base] at lo hi
  have see := k.sees_strip hab hx
  change D.deg d i * R.J (.ind x) (R.pt M) =
    (M ⊓ R.strip a b x).charges i - _ + _
  rw [k.sf.J_ind hx lo hi, ← k.fm.pt_inf h see, k.fm.rk_pt (k.sees_inf h see),
    show R.height = F.axisHeight d o i from rfl, axisHeight,
    F.ax.charges_twist, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem axis_J (hd : 0 ≤ d) (h : Near d o M) (i x) :
    M.axis i x = o.axis i x + ↑(changeAt d o M i x) := by
  obtain ⟨t,ht,lo,hi⟩ := ((eventually_ge_atTop 0).and (band_eventually hd h)).exists
  let p y := changeAt d o M i y - D.deg ((-t) • d) i * rk y
  have cp : Continuous p := (cont_change hd o M i).sub (continuous_const.mul continuous_rk)
  have step : M.axis i x = (twist ((-t) • d) o).axis i x + ↑(p x) := by
    rw [F.ax.axis_limit, F.ax.axis_limit]
    refine envelope_add_cont (s := {z | F.Good z}) cp.continuousAt (fun y hy => ?_)
    rw [F.ax.charge_change lo i hy.1]
    unfold p
    rw [change_strip hd h (neg_le_self ht) lo hi i hy.1, add_sub_cancel_right,
      inf_comm M, Model.spec_right lo, inf_eq_right.mpr hi,
      charges_spec, EReal.coe_ennreal_toReal]
    exact (F.basic.beta_finite i (M.small.mono inf_le_left) (Model.large _)).ne
  rw [step, F.ax.axis_twist, add_assoc, ← EReal.coe_add, add_sub_cancel]
section Glue

variable {e : D} {N P Q : F.Model}
  (hde : d ⊓ e = 0) (hmn : Near d M N) (hmp : Near e M P) (hg : Glue d e N P Q)
include hde hmn hmp hg

omit [BasicAPI] [Scope.SunAPI] [Scope.RoomAPI] in
theorem charges_glue : Q.charges + M.charges = N.charges + P.charges := by
  have hd := hde.symm.trans_le inf_le_left
  have he := hde.symm.trans_le inf_le_right
  have i : Near d (Q ⊓ M) (N ⊓ P) := by
    rw [inf_comm]; exact hmn.inf hg.2.symm hd
  have u : Near d (Q ⊔ M) (N ⊔ P) := by
    rw [sup_comm]; exact hmn.sup hg.2.symm hd
  rw [F.ax.charges_modular Q M, F.ax.charges_modular N P,
    i.eq (hg.1.symm.inf hmp he) hde, u.eq (hg.1.symm.sup hmp he) hde]

theorem degree_glue (i) : Q.axis i + M.axis i = N.axis i + P.axis i := by
  have hd := hde.symm.trans_le inf_le_left
  have he := hde.symm.trans_le inf_le_right
  have h := add_nonneg hd he
  have m : Near (d+e) M M := .refl _
  have n := hmn.mono (le_add_of_nonneg_right he)
  have p := hmp.mono (le_add_of_nonneg_left hd)
  have q := hg.near hd he hmn
  have c := cont_change h M
  have eq (x) : changeAt (d+e) M Q i x + changeAt (d+e) M M i x =
      changeAt (d+e) M N i x + changeAt (d+e) M P i x := by
    refine F.ax.dense_good.induction ?_ (isClosed_eq ((c Q i).add (c M i)) ((c N i).add (c P i))) x
    intro y hy
    obtain ⟨t,ht,k,l,u,v⟩ := ((eventually_ge_atTop 0).and ((band_eventually h q).and
      ((band_eventually h m).and ((band_eventually h n).and (band_eventually h p))))).exists
    have ht' := neg_le_self ht
    rw [change_strip h q ht' k.1 k.2 i hy.1, change_strip h m ht' l.1 l.2 i hy.1,
      change_strip h n ht' u.1 u.2 i hy.1, change_strip h p ht' v.1 v.2 i hy.1]
    have eq (X) := congrFun (charges_glue hde (hmn.inf (.refl X) hd)
      (hmp.inf (.refl X) he) (hg.inf (.refl X) hd he)) i
    simp only [Pi.add_apply] at eq
    linarith [eq ((twist ((-t) • (d+e)) M).spec (twist (t • (d+e)) M) y)]
  ext x
  rw [Degree.add_apply, Degree.add_apply]
  conv_lhs => arg 2; rw [axis_J h m]
  rw [axis_J h q, axis_J h n, axis_J h p,
    add_add_add_comm, ← EReal.coe_add, eq, EReal.coe_add, add_add_add_comm]

end Glue

end Fam.OrdBuild

end OAI.NumberTheory.Langlands.BlochKato.Section
