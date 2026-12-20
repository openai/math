module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.GradeSig
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host

/-!
# Sandwiching horizontal within-variance

For simultaneous realizations one has a subdegree inclusion (vertical into
horizontal). Thus vertical within-variance is at most horizontal. On the
other hand, one has a comparison which (after grading and passing to
energies) yields

`β * horizontal ≤ vertical + (1 - β) * between - correction`.

We work on the full column lattice with any modes. No finiteness assumption
on the energies.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR
universe u

namespace Deg
variable {L : Type u} [RankLat L]
variable {d e : Deg L ℝ} {k : FChain L}

theorem Subdegree.betweenV (h : d.Subdegree e) (hk : d.ChainReg k) :
    d.betweenV k = e.betweenV k := by
  unfold Deg.betweenV
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [means_def, means_def, h.eq (hk.lo i), h.eq (hk.hi i)]

theorem Subdegree.withinV_le (h : d.Subdegree e) (hk : d.ChainReg k) :
    d.withinV k ≤ e.withinV k := by
  rw [withinV, withinV, h.betweenV hk]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.grade hk).energy_le (by norm_num)) le_rfl

theorem EBase.vanishV (h : d.EBase) (hk : d.ChainReg k)
    (hz : ∀ x, d.Reg x → d.deg x = 0) :
    d.withinV k = 0 ∧ d.betweenV k = 0 := by
  have s : d.Same ((0 : ℝ) • d) := ⟨fun _ => Iff.rfl, fun hx => by
    rw [hz _ hx, deg_smul, zero_smul]⟩
  rw [s.withinV hk, s.betweenV hk, h.withinV_smul hk le_rfl, betweenV_smul]
  norm_num

structure VarCmp (d e : Deg L ℝ) (β c : ℝ) : Prop extends d.Subdegree e where
  pos : 0 < β
  vert : d.EBase
  horiz : e.EBase
  upper {k : FChain L} (hk : d.ChainReg k) :
    (β : EReal) * e.withinV k ≤ d.withinV k + (((1 - β) * d.betweenV k - c : ℝ) : EReal)

variable {β c : ℝ}

theorem VarCmp.nonneg (h : d.VarCmp e β c) (hk : d.ChainReg k) :
    0 ≤ e.withinV k :=
  h.horiz.withinV_nonneg (h.chainReg hk)

theorem VarCmp.vanish (h : d.VarCmp e β c) (hk : d.ChainReg k)
    (hz : ∀ x, d.Reg x → d.deg x = 0) (hc : c = 0) : e.withinV k = 0 := by
  refine le_antisymm ?_ (h.nonneg hk)
  obtain ⟨w, b⟩ := h.vert.vanishV hk hz
  have s := h.upper hk
  rw [w, b, hc, mul_zero, sub_zero, EReal.coe_zero, add_zero] at s
  exact le_of_not_gt fun hn => (EReal.mul_pos (by exact_mod_cast h.pos) hn).not_ge s

theorem Compare.varCmp [CompareGrade.{u}] {vis : Set L}
    (q : d.Compare e vis β c)
    (hb : 0 < β) (hd : d.EBase) (he : e.EBase)
    (g : d.Subdegree e)
    (hv : ∀ x, d.Reg x → x ∈ vis) :
    d.VarCmp e β c where
  toSubdegree := g
  pos := hb
  vert := hd
  horiz := he
  upper {k} hk := by
    have bet := g.betweenV hk
    have id : (1 - β) * d.betweenV k - c + (β * e.betweenV k + c) = d.betweenV k := by
      rw [bet]
      ring
    apply (EReal.addLECancellable_coe (β * e.betweenV k + c)).add_le_add_iff_right.mp
    rw [add_assoc (d.withinV k), ← EReal.coe_add, id, d.withinV_add,
      EReal.coe_add, EReal.coe_mul, ← add_assoc,
      ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hb.le) (EReal.coe_ne_top _),
      e.withinV_add, ← mul_assoc, mul_comm _ 2, add_comm]
    exact q.grade_energy_le hb hd he hk (g.chainReg hk) hv (fun _ => g.eq)

end Deg

theorem Coh.Form.eBaseLat {D : Coh} [D.Metric] {A : D.C.Ob} {X : D.G.Ob} (h : D.Form A X) :
    ((D.D A).comap (Subtype.val : X.Lat → _)).EBase := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a.law.comap_Iic _, a.fullOn.top⟩

namespace Realize
open Sheet Diag C11

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
    {W T D : Coh} [W.Strict] [T.Strict] [D.Strict] [D.Metric]
    {F : W.Strong T} {L : Joint U T D} {G : QGroup}
    {P : Type} {X : D.G.Ob} {r : Realize G F L P}
    {I : Type} [Fintype I]

theorem Valid.eBaseHorizontal (hr : r.Valid X) (A : (X.word I).Col) (m) :
    (r.horizontalLat A m).EBase :=
  (hr.form_amp m A).eBaseLat

namespace Sim
variable [Deg.CompareGrade.{1}] [Zero P] {w : Words X P}
    [DecidableEq I] [Nonempty I] {t : P → Z G → P} {β : ℝ} {c : Corr P} {v : Vis X}
    (h : r.Sim w t β c v) (hb : 0 < β) (hw : w.Law)
include h hb hw

theorem varCmp (A : (X.word I).Col) (m) :
    ((w.chart (WaveCfg.probes U t m)).lat A).VarCmp
      (r.horizontalLat A m) β (c.on (WaveCfg.probes U t m) A) := by
  have e := hw.law (WaveCfg.probes U t m)
  exact Deg.Compare.varCmp (h.compared.cmp A m) hb
    ⟨(e.law trivial).comap_Iic _, e.full trivial⟩
    (h.valid.eBaseHorizontal A m)
    ⟨fun hx => h.agrees.reg A m hx, fun hx => h.agrees.eq A m hx⟩
    (fun _ hx => h.vis.reg hx)

theorem varCmp_single (m : I → WaveMode G ι P) :
    (w.chart (WaveCfg.probes U t m)).single.VarCmp
      ((D.D (r.wordObj m)).comap Subtype.val)
      β (c.val (WaveCfg.probes U t m)) := by
  have hc := h.varCmp hb hw (X.word I).oneCol m
  have n : (Nat.card (X.word I).oneCol.I : ℝ) = 1 := by
    change (Nat.card Unit : ℝ) = 1
    simp
  rw [horizontalLat, h.valid.horizontal_oneCol, Corr.on, n, one_mul] at hc
  exact hc

theorem varCmp_letter (m : WaveMode G ι P) :
    (w.letter (WaveCfg.effective U t m)).single.VarCmp
      ((D.D (r.obj m)).comap Subtype.val)
      β (c.val (fun _ : Unit => WaveCfg.effective U t m)) := by
  have hc := h.varCmp hb hw X.oneCol.asWord (fun _ => m)
  have n : (Nat.card X.oneCol.asWord.I : ℝ) = 1 := by
    change (Nat.card Unit : ℝ) = 1
    simp
  rw [horizontalLat, horizontal, r.ampObj_asWord, (h.valid.form m).amp_oneCol, Corr.on, n,
    one_mul] at hc
  exact hc

end Sim
end Realize
end OAI.NumberTheory.BSD.RADCOM
