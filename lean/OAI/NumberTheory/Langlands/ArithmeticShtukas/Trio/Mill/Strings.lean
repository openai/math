module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Stitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Cross

/-!
# UL exact insertion sequences
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

variable {a b d : ℝ}

lemma Row.snip_epic {m : c.Mill} (P Q : m.Row) (h : Q ≤ P) (w) (t) :
    (m.k ((P.snip Q).mat w) t).Epic := by
  have e := congrArg (fun f => m.k f t) (Q.incl_mat P h w)
  simp only [k,Wires.coeff_seq,Wires.coeff_aid] at e
  have h' : (aid (m.ev t Q.T)).Epic := (IsoA.refl (m.ev t Q.T)).hom_epic
  exact Mor.Epic.of_seq (e.symm ▸ h')

lemma snip_defect (ha : 0 ≤ a) (hb : a ≤ b) (w t) :
    rk (m.k ((m.snip b a).mat w) t).ker = max t 0 * (b-a) := by
  let f := m.k ((m.snip b a).mat w) t
  have h : f.Epic := (m.whole b).snip_epic _ (m.mono hb) w t
  have e := (len _).ker_add_rk f
  rw [(len _).rk_epic h] at e
  change rk f.ker + len _ (m.ev t (m.T a)) = len _ (m.ev t (m.T b)) at e
  rw [m.worth ha,m.worth (ha.trans hb)] at e
  exact (eq_sub_of_add_eq e).trans (mul_sub ..).symm

lemma insert_monic (ha : 0 ≤ a) (hb : a < b) (w t) :
    (m.k ((m.stitch a b).mat w) t).Monic := by
  rw [Mor.monic_iff_ker]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [show rk (⊥ : Sb (m.ev t (m.T a))) = 0 from (len _).sb_bot _]
  rcases le_or_gt t 0 with ht | ht
  · refine ((len _).sb_mono le_top).trans_eq ((Length.sb_top ..).trans
      ((m.worth ha t).trans ?_))
    rw [max_eq_right ht,zero_mul]
  have e := m.focus.tendsto.const_mul t
  rw [mul_zero] at e
  refine le_of_tendsto_of_tendsto
    (m.cost_lim ((m.stitch a b).tick w) t) e ?_
  exact (m.stitch_cheap ha hb).mono fun _ hi => hi _ ht

lemma from_zero {A} (f : m.E.W.Mat (m.T 0) A) : f = 0 := by
  refine m.E.W.coeff_ext (fun t => ?_)
  rw [Wires.coeff_zero]
  refine (len_faithful _).rk_eq_zero.mp
    (le_antisymm ?_ ((len _).rk_nonneg _))
  exact ((len _).rk_le_src _).trans_eq ((m.worth le_rfl t).trans (mul_zero _))

lemma insert_land (ha : 0 ≤ a) (b) (w) :
    (m.stitch a b).mat w ≫ₐ (m.snip b (b-a)).mat w = 0 := by
  rw [m.insert_cut le_rfl ha (by ring : b-a = (b-a)-0),m.from_zero ((m.stitch _ _).mat _), Mor.seq_zero]

lemma insert_range (ha : 0 ≤ a) (hb : a < b) (w t) :
    (m.k ((m.stitch a b).mat w) t).range =
      (m.k ((m.snip b (b-a)).mat w) t).ker := by
  apply eq_of_le_of_rk_ge
  · rw [Mor.range_le_ker_iff,k,k,← Wires.coeff_seq,m.insert_land ha,Wires.coeff_zero]
  rw [m.snip_defect (sub_nonneg.mpr hb.le) (sub_le_self _ ha), sub_sub_cancel]
  exact le_of_eq (((len _).rk_monic (m.insert_monic ha hb w t)).trans (m.worth ha t)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
