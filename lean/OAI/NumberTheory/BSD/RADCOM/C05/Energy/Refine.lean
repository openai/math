module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Window
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.RefineScore
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferScalar
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound

/-!
# Refinement and charged windows

A refinement splits row by row as iterated grading. Its score flags
are the corresponding concatenations, with degree read exactly on
the finer grading. Windowing within a grading works also with charges:
perform the window construction for each (charged) layer, then use
charge restriction on windows. One obtains an energy-preserving
refinement with optimizer nearly central in the refined grading.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open OAI.NumberTheory.ShaFiniteness.WProd

variable {L : Type*} [RankLat L] {b c : FChain L}

section Rows
variable {r : b.Refine c} {g : ∀ i, FChain (b.Layer i)} (w : r.Rows g)
include w

variable {V : Type*} [AddCommGroup V] (d : Deg L V)

lemma chainReg_rows_iff :
    d.ChainReg c ↔ ∀ i, (d.layerD b i).ChainReg (g i) := by
  constructor
  · exact fun h i => ⟨fun j => show d.Reg _ from w.lo i j ▸ h.lo (w.idx i j),
      fun j => show d.Reg _ from w.hi i j ▸ h.hi (w.idx i j)⟩
  · exact fun h => ⟨fun u => w.cases u (fun i j => by rw [w.lo]; exact (h i).lo j),
      fun u => w.cases u (fun i j => by rw [w.hi]; exact (h i).hi j)⟩

variable [Module ℝ V]

lemma means_rows (i j) :
    d.means c (w.idx i j) = (d.layerD b i).means (g i) j := by
  rw [means_def, means_def, w.mass, w.hi, w.lo, layerD, deg_interval, deg_interval,
    sub_sub_sub_cancel_right]

lemma grade_rows :
    d.grade c =
      (wprod _ (fun i => (d.layerD b i).grade (g i))).comap w.iso := by
  ext x
  · exact (w.iso_grOn_iff {U | d.Reg U} x)
  · rw [deg_grade, deg_comap, deg_wprod, w.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (⟨1, one_pos⟩ : {r : ℝ // 0 < r}).1 = 1 from rfl, one_smul, deg_grade]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [layerD, deg_interval, deg_interval, sub_sub_sub_cancel_right, w.iso_val, ← w.lo]

lemma transfer_rows :
    (d.grade c).Transfer
      (wprod _ (fun i => (d.layerD b i).grade (g i))) 1 w.iso := by
  rw [grade_rows w d]
  exact Transfer.comap_iso ..

end Rows

lemma transfer_rows_charges
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (d : Deg L V)
    {r : b.Refine c} {g : ∀ i, FChain (b.Layer i)} (w : r.Rows g)
    {J : Type*} [Fintype J] (x : J → F b.Gr) (a : J → V) :
    ((d.grade c).charges (fun j => r.trF (x j)) a).Transfer
      (wprod _ (fun i =>
        ((d.layerD b i).charges (fun j => get (x j) i) a).grade (g i))) 1 w.iso := by
  have h := (transfer_rows w d).charges (fun j => r.trF (x j)) a
  rw [wprod_charges] at h
  have gt z i : get (pushF w.iso (r.trF z)) i = (g i).gradeF (get z i) :=
    w.get_iter_trF z i
  simp_rw [gt, ← charges_grade] at h
  exact h

namespace EBase

section
variable {r : b.Refine c} {a : c.ι → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] {d : Deg L V}
    (h : d.EBase) (hc : d.ChainReg c)
include h hc

lemma finReg_scoreFlag (ha : r.Anti a) :
    (d.grade b).FinReg (r.scoreFlag a) :=
  ha.simpleOn fun _ hx => hc.edge h.bot hx

variable [IsOrderedAddMonoid V] [CompleteSpace V]

lemma fd_scoreFlag (ha : r.Anti a) :
    (d.grade b).fd (r.scoreFlag a) =
      ∑ i, a i • (d.deg (c.hi i) - d.deg (c.lo i)) := by
  have hbase := h.eBase_layerD (hc.of_refine h.bot r)
  refine (FinReg.fd_wprod hbase (h.finReg_scoreFlag hc ha)).trans ?_
  simp only [one_smul]
  exact ha.sum_integral_layer d.deg

lemma fd_scoreFlag_center (ha : r.Anti a) :
    (d.grade b).fd (r.scoreFlag a) = (d.grade c).fd (c.center a) := by
  rw [h.fd_scoreFlag hc ha, h.fd_center hc]

end

section
variable {r : b.Refine c} {a : c.ι → ℝ} {d : Deg L ℝ}
    (h : d.EBase) (hc : d.ChainReg c)
include h hc

lemma obj_scoreFlag_center (ha : r.Anti a) :
    (d.grade b).obj (r.scoreFlag a) = (d.grade c).obj (c.center a) := by
  rw [obj, obj, h.fd_scoreFlag_center hc ha,
    ha.size_scoreFlag_sq, c.size_center_sq]

lemma obj_scoreFlag (ha : r.Anti a) :
    (d.grade b).obj (r.scoreFlag a) =
      ∑ i, c.mass i * (a i * d.means c i - a i ^ 2 / 2) := by
  rw [h.obj_scoreFlag_center hc ha, h.obj_center hc]

end
end EBase

lemma dist_tr_center {r : b.Refine c} {a : c.ι → ℝ}
    (ha : r.Anti a) (x : F b.Gr) :
    dist (c.center a) (r.trF x) = dist (r.scoreFlag a) x := by
  rw [dist_comm, dist_comm _ x]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have hsz : size (r.trF x)^2 = size x ^ 2 :=
    (r.grade_tr.size_pushF_sq x).trans (one_mul _)
  rw [dist_sq_eq, dist_sq_eq, ha.pair_scoreFlag,
    hsz, c.size_center_sq, ha.size_scoreFlag_sq]

/-- Perform window construction independently on each layer of `b`. -/
lemma row_windows {k : ∀ i, Deg (b.Layer i) ℝ} (h : ∀ i, (k i).EGood) {ε : ℝ} (hε : 0 < ε) :
    let w : b.ι → {r : ℝ // 0 < r} := fun _ => ⟨1, one_pos⟩
    ∃ (g : ∀ i, FChain (b.Layer i)) (c : FChain L) (r : b.Refine c)
      (u : r.Rows g) (a : c.ι → ℝ),
      c.Strict ∧ (∀ i, (k i).ChainReg (g i)) ∧
      (∀ i j, a (u.idx i j) = (k i).means (g i) j) ∧ r.Anti a ∧
      (wprod w (fun i => (k i).grade (g i))).energy = (wprod w k).energy ∧
      dist (r.scoreFlag a) (wprod w k).opt < ε := by
  intro w
  let z i := (k i).opt
  obtain ⟨δ,hδ,ball⟩ := Metric.continuousAt_iff.mp
    ((WProd.continuous_join (w := w)).continuousAt (x := z)) ε hε
  choose g hs hr hm he _ hd using fun i => (h i).window_dist hδ
  let c := b.lex g
  let r := b.lexRefine g
  let u := b.rowsLex g
  let a : c.ι → ℝ := (fun ij : Σ i, (g i).ι => (k ij.1).means (g ij.1) ij.2) ∘ ofLex
  have huv i j : a (u.idx i j) = (k i).means (g i) j := rfl
  have huf i : a ∘ u.idx i = (k i).means (g i) := funext (huv i)
  have ha : r.Anti a := u.anti_iff.mpr fun i => by rw [huf]; exact hm i
  refine ⟨g,c,r,u,a,u.strict.mpr hs,hr,huv,ha,?_,?_⟩
  · rw [energy_wprod _ fun i => (h i).eBase_grade (hr i),
      energy_wprod _ fun i => (h i).toEBase]
    simp_rw [he]
  · rw [opt_wprod _ fun i => (h i).toEFin, ← join_get (r.scoreFlag a)]
    apply ball
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [u.get_scoreFlag ha, huf]
    exact hd i

namespace EBase
variable {d : Deg L ℝ} (h : d.EBase) (hb : d.ChainReg b)
    (k : (d.grade b).EGood)
include h hb k

/-- Window refinement. -/
lemma window_refine_dist {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : FChain L) (r : b.Refine c), c.Strict ∧ d.ChainReg c ∧ r.Anti (d.means c) ∧
      (d.grade c).energy = (d.grade b).energy ∧
      dist (c.center (d.means c)) (d.grade c).opt < ε ∧
      dist (r.scoreFlag (d.means c)) (d.grade b).opt < ε := by
  obtain ⟨g,c,r,u,a,hs,hg,hidx,ha,he,hd⟩ := row_windows (h.eGood_layerD hb k) hε
  have hamean : a = d.means c :=
    funext fun t => u.cases t fun i j => by rw [hidx, means_rows]
  subst a
  have hc := (chainReg_rows_iff u d).mpr hg
  have he' : (d.grade c).energy = (d.grade b).energy := by
    rw [(transfer_rows u d).energy, EReal.coe_one, one_mul] at he
    exact he
  have sm : (d.grade c).Small := by rw [Small, he']; exact k.small
  refine ⟨c,r,hs,hc,ha,he',?_,hd⟩
  rw [h.opt_tr_of_eq hc r sm he'.symm, dist_tr_center ha]
  exact hd

lemma window_refine {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : FChain L) (r : b.Refine c), c.Strict ∧ d.ChainReg c ∧ r.Anti (d.means c) ∧
      (d.grade c).energy = (d.grade b).energy ∧ d.withinV c < (ε : EReal) := by
  obtain ⟨c,r,hs,hc,ha,he,hd,-⟩ := h.window_refine_dist hb k (Real.sqrt_pos.mpr hε)
  have sm : (d.grade c).Small := by rw [Small, he]; exact k.small
  refine ⟨c,r,hs,hc,ha,he,?_⟩
  rw [h.withinV_eq_dist hc sm, EReal.coe_lt_coe_iff]
  exact (Real.lt_sqrt dist_nonneg).mp hd

/-- Charged window refinement with the charging flags transported
to the finer grading. -/
lemma window_refine_charges {J : Type*} [Fintype J]
    (x : J → F b.Gr) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : FChain L) (r : b.Refine c) (a : c.ι → ℝ),
      let src := (d.grade b).charges x p
      let tgt := (d.grade c).charges (fun j => r.trF (x j)) p
      c.Strict ∧ d.ChainReg c ∧ r.Anti a ∧ tgt.energy = src.energy ∧
        dist (c.center a) tgt.opt < ε ∧ dist (r.scoreFlag a) src.opt < ε := by
  let q i := (d.layerD b i).charges (fun j => get (x j) i) p
  have hq i : (q i).EGood := (h.eGood_layerD hb k i).charges _ hp
  obtain ⟨g,c,r,u,a,hs,hg,-,ha,he,hd⟩ := row_windows hq hε
  refine ⟨c,r,a,?_⟩
  intro src tgt
  have hc := (chainReg_rows_iff u d).mpr fun i => chainReg_charges _ _ |>.mp (hg i)
  have sourceEq : src = wprod (fun _ => ⟨1,one_pos⟩) q :=
    wprod_charges _ (d.layerD b) x p
  rw [← sourceEq] at hd
  have he' : tgt.energy = src.energy := by
    rw [sourceEq, ← he]
    simpa only [EReal.coe_one, one_mul] using (transfer_rows_charges d u x p).energy.symm
  have sm : tgt.Small := by rw [Small, he']; exact (k.charges x hp).small
  refine ⟨hs,hc,ha,he',?_,hd⟩
  have hi : src.Improve tgt r.tr := (h.improve_tr hc r).charges x hp
  rw [show tgt.opt = r.trF src.opt from hi.opt sm he'.symm, dist_tr_center ha]
  exact hd

end EBase

section EI
open Energy
universe u
variable {B : Blocks} {v : Dims B} {L : Type u} [RankLat L] [GradedEI.{u}]
    {d : Deg L (Form v)} {e : Euler v} {c : FChain L} {X : Form v}

lemma EI.ei_grade (h : d.EI e) (hc : d.ChainReg c) (hX : X.PD)
    (hs : ((d.grade c).test X).Small) :
    (d.grade c).EI e :=
  Ineq.ei (GradedEI.grade h.toEBase h.ineq hc) (h.eBase_grade hc) h.symm hX hs

lemma EIGood.good_grade (h : d.EIGood e) (hc : d.ChainReg c) (hX : X.PD)
    (hs : ((d.grade c).test X).Small) :
    (d.grade c).EIGood e where
  toEI := h.ei_grade hc hX hs
  closed := h.closed_grade hc

end EI

end OAI.NumberTheory.BSD.RADCOM.Deg
