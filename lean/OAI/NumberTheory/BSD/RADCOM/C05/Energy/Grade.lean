module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainFlag

/-!
# Grading degrees

An improvement morphism (`Deg.Improve`) has a rank-preserving grade map
on the cut lattice along which degree is nondecreasing. Underlies
grading and refinement. The improvement applies also to finite flags,
to admissible flags when the target has closed flag hypograph, to
charges, and to scalar energy. We work with weight 1.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {L M : Type*} [RankLat L] [RankLat M]
variable {V : Type*} [NormedAddCommGroup V]

structure Improve [LE V] (d : Deg L V) (e : Deg M V) (f : L → M) : Prop where
  grade : Grade 1 f
  source : d.EBase
  target : e.EBase
  reg : ∀ ⦃x⦄, d.Reg x → e.Reg (f x)
  le_deg : ∀ ⦃x⦄, d.Reg x → d.deg x ≤ e.deg (f x)
  total : d.deg ⊤ = e.deg ⊤

namespace Improve

variable {f : L → M} {x : F L}

section
variable [PartialOrder V] {d : Deg L V} {e : Deg M V} (h : d.Improve e f)
include h

lemma finReg (hx : d.FinReg x) : e.FinReg (pushF f x) := by
  refine ⟨hx.1.pushF h.grade.toPush, fun t => ?_⟩
  rw [h.grade.toPush.cut_pushF]
  exact h.reg (hx.reg t)

variable [NormedSpace ℝ V] [IsOrderedAddMonoid V]

lemma charges [SMulPosMono ℝ V] {ι : Type*} [Fintype ι] (y : ι → F L)
    {a : ι → V} (ha : ∀ i, 0 ≤ a i) :
    (d.charges y a).Improve (e.charges (fun i => pushF f (y i)) a) f where
  grade := h.grade
  source := h.source.charges _ ha
  target := h.target.charges _ ha
  reg := h.reg
  le_deg {u} hu := by
    rw [deg_charges, deg_charges]
    refine add_le_add (h.le_deg hu) (Finset.sum_le_sum fun i _ =>
      smul_le_smul_of_nonneg_right ?_ (ha i))
    simpa only [one_mul, h.grade.toPush.pushF_indic] using h.grade.le_pair_pushF (y i) (indic u)
  total := by
    simp only [deg_charges, h.total, indic_top, pair_anchor, h.grade.len_pushF, one_mul]

variable [IsOrderedModule ℝ V] [ClosedIciTopology V]

lemma le_fd_of_adm (hx : d.Adm x) (hy : e.Adm (pushF f x)) :
    d.fd x ≤ e.fd (pushF f x) := by
  refine integral_mono_ae hx.integrable hy.integrable ?_
  filter_upwards [hx.ae] with t ht
  rw [slab, slab, h.total, h.grade.toPush.cut_pushF]
  exact sub_le_sub_right (h.le_deg ht) _

lemma le_fd (hx : d.FinReg x) : d.fd x ≤ e.fd (pushF f x) :=
  h.le_fd_of_adm (h.source.adm hx) (h.target.adm (h.finReg hx))

lemma adm [CompleteSpace V] (g : e.FClosed) (hx : d.Adm x) :
    e.Adm (pushF f x) ∧ d.fd x ≤ e.fd (pushF f x) := by
  obtain ⟨y, hy, ht, hd⟩ := h.source.approx hx
  exact g.limit (h.grade.toPush.continuous_pushF.continuousAt.tendsto.comp ht)
    hd (.of_forall fun n => ⟨h.target.adm (h.finReg (hy n)), h.le_fd (hy n)⟩)

end

lemma test {B : Blocks} {v : Dims B} {d : Deg L (Form v)} {e : Deg M (Form v)}
    (h : d.Improve e f) {X : Form v} (hX : 0 ≤ X) :
    (d.test X).Improve (e.test X) f where
  grade := h.grade
  source := h.source.test hX
  target := h.target.test hX
  reg := h.reg
  le_deg {_} hx := Form.monotone_dot hX (h.le_deg hx)
  total := by rw [deg_test, deg_test, h.total]

variable {d : Deg L ℝ} {e : Deg M ℝ} (h : d.Improve e f)
include h

lemma le_obj (hx : d.FinReg x) : d.obj x ≤ e.obj (pushF f x) := by
  rw [obj, obj, h.grade.size_pushF_sq, one_mul]
  exact sub_le_sub_right (h.le_fd hx) _

lemma energy_le : d.energy ≤ e.energy :=
  energy_le_iff.mpr fun _ hx =>
    EReal.coe_le_coe_iff.mpr (h.le_obj hx)
      |>.trans (h.finReg hx).obj_le_energy

lemma eFin (g : e.Small) : d.EFin :=
  ⟨h.source, (h.energy_le.trans_lt (lt_top_iff_ne_top.mpr g)).ne⟩

lemma s_le (g : e.Small) : d.s ≤ e.s := by
  rw [← EReal.coe_le_coe_iff, (h.eFin g).coe_s, (show e.EFin from ⟨h.target, g⟩).coe_s]
  exact h.energy_le

lemma dist_opt (g : e.Small) :
    dist e.opt (pushF f d.opt)^2 / 2 ≤ e.s - d.s := by
  have ke : e.EFin := ⟨h.target, g⟩
  obtain ⟨y, hy, ho⟩ := (h.eFin g).exists_seq
  have ht := (h.eFin g).tendsto_opt (.of_forall fun n => h.source.adm (hy n)) ho
  refine le_of_tendsto_of_tendsto'
    (((tendsto_const_nhds.dist (h.grade.toPush.continuous_pushF.continuousAt.tendsto.comp ht)).pow
      2).div_const _) (tendsto_const_nhds.sub ho) fun n => ?_
  exact (ke.gap (ke.adm (h.finReg (hy n)))).trans
    (sub_le_sub_left (h.le_obj (hy n)) _)

lemma opt (g : e.Small) (he : d.energy = e.energy) :
    e.opt = pushF f d.opt := by
  have hs : d.s = e.s := congrArg EReal.toReal he
  have := h.dist_opt g
  rw [hs] at this
  exact dist_eq_zero.mp (by nlinarith)

end Improve

variable {b c : FChain L}

section Reg
variable {A : Type*} {d : Deg L A}

lemma ChainReg.edge (h : d.ChainReg c) (hb : d.Reg ⊥) {x} (hx : c.Edge x) : d.Reg x := by
  rcases hx with rfl | ⟨i, rfl⟩
  · exact hb
  · exact h.hi i

lemma chainReg_of_edge (h : ∀ ⦃x⦄, c.Edge x → d.Reg x) : d.ChainReg c :=
  ⟨fun i => h (c.edge_lo i), fun i => h (c.edge_hi i)⟩

lemma ChainReg.of_refine (h : d.ChainReg c) (hb : d.Reg ⊥) (r : b.Refine c) :
    d.ChainReg b :=
  chainReg_of_edge fun _ hx => h.edge hb (r.edge hx)

lemma ChainReg.finReg_flag (h : d.ChainReg c) (hb : d.Reg ⊥)
    {a} (ha : Antitone a) : d.FinReg (c.flag a) :=
  c.simpleOn_flag ha fun _ => h.edge hb

lemma FinReg.chainReg_flag {a} (hx : d.FinReg (c.flag a)) (ha : StrictAnti a) :
    d.ChainReg c := by
  refine chainReg_of_edge fun x he => ?_
  obtain ⟨t, rfl⟩ := (c.edge_iff_flag ha).mp he
  exact hx.reg t

lemma FinReg.exists_chain {x : F L} (hx : d.FinReg x) :
    ∃ (c : FChain L) (a : c.ι → ℝ), c.Strict ∧ StrictAnti a ∧ d.ChainReg c ∧ c.flag a = x := by
  obtain ⟨c,a,hc,ha,rfl⟩ := hx.1.exists_fchain
  exact ⟨c,a,hc,ha,hx.chainReg_flag ha,rfl⟩

lemma chainReg_congr {A' : Type*} {e : Deg L A'} (h : ∀ x, d.Reg x ↔ e.Reg x) :
    d.ChainReg c ↔ e.ChainReg c :=
  ⟨fun g => ⟨fun i => (h _).mp (g.lo i), fun i => (h _).mp (g.hi i)⟩,
    fun g => ⟨fun i => (h _).mpr (g.lo i), fun i => (h _).mpr (g.hi i)⟩⟩

variable [AddCommMonoid A] [SMul ℝ A]

@[simp] lemma chainReg_charge (x : F L) (a : A) : (d.charge x a).ChainReg c ↔ d.ChainReg c :=
  chainReg_congr fun _ => .rfl

@[simp] lemma chainReg_charges {ι : Type*} [Fintype ι] (x : ι → F L) (a : ι → A) :
    (d.charges x a).ChainReg c ↔ d.ChainReg c :=
  chainReg_congr fun _ => .rfl

end Reg

variable [NormedSpace ℝ V]

section Charges
variable (d : Deg L V) {ι : Type*} [Fintype ι] (x : ι → F L) (a : ι → V)

lemma charges_interval (l h : L) [Fact (l ≤ h)] :
    (d.charges x a).interval l h =
      (d.interval l h).charges (fun i => layerFlag l h (x i)) a := by
  ext
  · rfl
  · simp only [deg_interval, deg_charges, pair_layerFlag_indic, sub_smul,
      Finset.sum_sub_distrib]
    abel

lemma charge_interval (y : F L) (v : V) (l h : L) [Fact (l ≤ h)] :
    (d.charge y v).interval l h =
      (d.interval l h).charge (layerFlag l h y) v := by
  simp only [charge_eq_charges, charges_interval]

lemma charges_grade (c : FChain L) :
    (d.charges x a).grade c = (d.grade c).charges (fun i => c.gradeF (x i)) a := by
  simp only [grade, charges_interval, wprod_charges, FChain.get_gradeF]

lemma charge_grade (y : F L) (v : V) (c : FChain L) :
    (d.charge y v).grade c = (d.grade c).charge (c.gradeF y) v := by
  simp only [charge_eq_charges, charges_grade]

lemma grade_side {B : Blocks} {v : Dims B} (d : Deg L (Form v)) (a) (c : FChain L) :
    (d.grade c).side (fun i => c.gradeF (x i)) a = (d.side x a).grade c := by
  rw [side, side, grade_test, charges_grade]

end Charges

variable {d : Deg L V}

namespace EBase
variable [PartialOrder V] (h : d.EBase)
include h

omit [NormedSpace ℝ V] in
lemma finReg_flag (hc : d.ChainReg c) {a} (ha : Antitone a) :
    d.FinReg (c.flag a) :=
  hc.finReg_flag h.bot ha

lemma fd_flag [CompleteSpace V] {a} (ha : Antitone a) :
    d.fd (c.flag a) = ∑ i, a i • (d.deg (c.hi i) - d.deg (c.lo i)) :=
  c.integral_layer_flag ha h.deg_bot

lemma deg_grade_aligned {x} (hx : c.Aligned x) :
    (d.grade c).deg (c.grade x) = d.deg x :=
  grade_eq h.deg_bot fun i => hx (c.edge_lo i)

lemma deg_grade_top (c : FChain L) : (d.grade c).deg ⊤ = d.deg ⊤ := by
  rw [← c.grade_top, h.deg_grade_aligned c.aligned_top]

lemma deg_cat {x} (hx : c.CanCat x) :
    d.deg (c.cat x) = (d.grade c).deg x := by
  rw [← h.deg_grade_aligned (c.aligned_cat x), hx.grade_cat]

lemma reg_cat {x} (hx : (d.grade c).Reg x) : d.Reg (c.cat x) :=
  c.cat_mem (D := {a | d.Reg a}) h.bot hx

lemma finReg_cat {x} (hx : c.CanCatF x) (hf : (d.grade c).FinReg x) :
    d.FinReg (c.catF x) :=
  hx.simpleOn_catF hf h.bot

lemma slab_cat {x} (hx : c.CanCatF x) :
    d.slab (c.catF x) = (d.grade c).slab x := by
  funext t
  rw [slab, slab, hx.cut_catF, h.deg_cat (hx t), h.deg_grade_top]

lemma adm_cat {x} (hx : c.CanCatF x) (ha : (d.grade c).Adm x) :
    d.Adm (c.catF x) where
  ae := by
    filter_upwards [ha.ae] with t ht
    rw [hx.cut_catF]
    exact h.reg_cat ht
  integrable := h.slab_cat hx ▸ ha.integrable

lemma fd_cat {x} (hx : c.CanCatF x) :
    d.fd (c.catF x) = (d.grade c).fd x := by
  rw [fd, fd]
  simp_rw [h.slab_cat hx]

lemma fd_grade_aligned {x} (hx : c.AlignedF x) :
    (d.grade c).fd (c.gradeF x) = d.fd x := by
  rw [← h.fd_cat hx.canCatF, hx.catF_gradeF]

lemma fd_flag_center {a} (ha : Antitone a) :
    d.fd (c.flag a) = (d.grade c).fd (c.center a) := by
  rw [c.flag_eq_catF ha, h.fd_cat (c.canCatF_center ha)]

variable (hc : d.ChainReg c)
include hc

lemma adm_grade_aligned {x} (hx : c.AlignedF x) (ha : d.Adm x) :
    (d.grade c).Adm (c.gradeF x) where
  ae := by
    filter_upwards [ha.ae] with t ht
    rw [c.cut_gradeF]
    exact h.grade_reg hc ht
  integrable := by
    rw [← h.slab_cat hx.canCatF, hx.catF_gradeF]
    exact ha.integrable

variable [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]

lemma improve_grade : d.Improve (d.grade c) c.grade where
  grade := c.grade_grade
  source := h
  target := h.eBase_grade hc
  reg := fun _ => h.grade_reg hc
  le_deg := fun _ => h.le_grade hc
  total := (h.deg_grade_top c).symm

lemma improve_tr (r : b.Refine c) :
    (d.grade b).Improve (d.grade c) r.tr where
  grade := r.grade_tr
  source := h.eBase_grade (hc.of_refine h.bot r)
  target := h.eBase_grade hc
  reg := fun _ => h.tr_reg r hc
  le_deg := fun _ => h.le_tr r hc
  total := by rw [h.deg_grade_top, h.deg_grade_top]

lemma finReg_grade {x} (hx : d.FinReg x) :
    (d.grade c).FinReg (c.gradeF x) :=
  (h.improve_grade hc).finReg hx

lemma finReg_tr (r : b.Refine c) {x} (hx : (d.grade b).FinReg x) :
    (d.grade c).FinReg (r.trF x) := (h.improve_tr hc r).finReg hx

variable [ClosedIciTopology V]

lemma le_fd_grade {x} (hx : d.FinReg x) :
    d.fd x ≤ (d.grade c).fd (c.gradeF x) :=
  (h.improve_grade hc).le_fd hx

lemma le_fd_tr (r : b.Refine c) {x} (hx : (d.grade b).FinReg x) :
    (d.grade b).fd x ≤ (d.grade c).fd (r.trF x) :=
  (h.improve_tr hc r).le_fd hx

variable [CompleteSpace V]

lemma adm_grade (g : (d.grade c).FClosed) {x} (hx : d.Adm x) :
    (d.grade c).Adm (c.gradeF x) ∧ d.fd x ≤ (d.grade c).fd (c.gradeF x) :=
  (h.improve_grade hc).adm g hx

lemma adm_tr (r : b.Refine c) (g : (d.grade c).FClosed) {x} (hx : (d.grade b).Adm x) :
    (d.grade c).Adm (r.trF x) ∧
      (d.grade b).fd x ≤ (d.grade c).fd (r.trF x) :=
  (h.improve_tr hc r).adm g hx

end EBase

namespace EBase
variable {d : Deg L ℝ} (h : d.EBase) (hc : d.ChainReg c)
include h

lemma obj_cat {x} (hx : c.CanCatF x) :
    d.obj (c.catF x) = (d.grade c).obj x := by
  rw [obj, obj, h.fd_cat hx, hx.size_catF]

include hc

lemma energy_le_grade : d.energy ≤ (d.grade c).energy :=
  (h.improve_grade hc).energy_le

lemma energy_grade_le_grade (r : b.Refine c) :
    (d.grade b).energy ≤ (d.grade c).energy :=
  (h.improve_tr hc r).energy_le

lemma opt_grade_of_eq (g : (d.grade c).Small) (he : d.energy = (d.grade c).energy) :
    (d.grade c).opt = c.gradeF d.opt :=
  (h.improve_grade hc).opt g he

lemma opt_tr_of_eq (r : b.Refine c) (g : (d.grade c).Small)
    (he : (d.grade b).energy = (d.grade c).energy) :
    (d.grade c).opt = r.trF (d.grade b).opt :=
  (h.improve_tr hc r).opt g he

end EBase

end OAI.NumberTheory.BSD.RADCOM.Deg
