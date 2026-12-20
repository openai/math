module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Success
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-! Cylinder flags and optimizers. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}


namespace Cell.Cylinder
variable {M N : Type*} [RankLat M] [RankLat N] {E I : Type}
  {c : Cell L D} {r : Cell M E} {w : Cell N I}
  {A : QMat D I} {B : QMat E I} {f : L → N}
  (h : c.Cylinder r w A B f)
include h


lemma total_eq : total N = total L := by
  simpa only [total,h.top] using h.len_eq ⊤

lemma mono : Monotone f := by
  intro U V huv
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr huv]

lemma embed : OAI.NumberTheory.ShaFiniteness.Embed 1 f :=
  ⟨⟨zero_le_one, h.top, h.mono, fun U => by rw [h.len_eq, one_mul]⟩, h.inf⟩

lemma degree_eq {U} (hu : c.d.Reg U) :
    w.d.deg (f U) = (c.d.deg U).pull A :=
  HMat.eq_of_quad (fun x => by rw [h.degree hu, HMat.pull_quad])

lemma test_eq {U} (hu : c.d.Reg U) (Z) :
    (w.test Z).deg (f U) = (c.test (Z.push A)).deg U := by
  simp only [test, Deg.deg_map, h.degree_eq hu, HMat.inner_pull]

variable {ι : Type} [Fintype ι] {p : Pens ι L}

omit [Fintype ι] in
lemma safe (hp : c.Safe p) : w.Safe (p.map f) :=
  ⟨hp.nonneg, fun i => h.reg (hp.reg i)⟩

open MeasureTheory
lemma slab (top : c.d.Reg ⊤) {T} (ht : c.d.Adm T) :
    w.d.slab (pushF f T) =ᵐ[volume] (c.d.map (HMat.pullL A)).slab T := by
  filter_upwards [ht.ae] with t hcut
  rw [Deg.slab, Deg.slab, h.embed.toPush.cut_pushF, h.degree_eq hcut, ← h.top,
    h.degree_eq top]
  rfl

lemma adm (top : c.d.Reg ⊤) {T} (ht : c.d.Adm T) : w.d.Adm (pushF f T) where
  ae := ht.ae.mono fun t hcut => by rw [h.embed.toPush.cut_pushF]; exact h.reg hcut
  integrable := (ht.map _).integrable.congr (h.slab top ht).symm

variable [Finite D] [Finite I]

lemma fd (top : c.d.Reg ⊤) {T} (ht : c.d.Adm T) :
    w.d.fd (pushF f T) = (c.d.fd T).pull A :=
  (integral_congr_ae (h.slab top ht)).trans (ht.fd_map (HMat.pullL A))

lemma obj (top : c.d.Reg ⊤) {T} (ht : c.d.Adm T) (p : Pens ι L) (Z) :
    (w.tilt (p.map f) Z).obj (pushF f T) = (c.tilt p (Z.push A)).obj T := by
  rw [obj_tilt (h.adm top ht), obj_tilt ht, h.fd top ht, HMat.inner_pull]
  simp only [Pens.map, Function.comp_apply, ← h.embed.toPush.pushF_indic,
    h.embed.pair_pushF, h.embed.toGrade.size_pushF_sq, one_mul]

variable {Y : HMat D} {β : Beta} {e : QEuler D} {g : QEuler I}
variable (hc : c.Strong β e) (hw : w.Strong β g)
include hc hw

lemma energy (hp : c.Safe p) (hy : 0 ≤ Y) :
    (w.tilt (p.map f) (Y.pull A)).s = (c.tilt p Y).s := by
  have cw := hc.fin hp hy
  have ww := hw.fin (h.safe hp) (HMat.pull_nonneg hy A)
  have eq : (w.tilt (p.map f) (Y.pull A)).slope = (c.tilt p Y).slope := by
    have eq : (w.tilt (p.map f) (Y.pull A)).H = (c.tilt p Y).H :=
      funext fun k => by rw [tilt_call, tilt_call, h.vertical hp.nonneg hp.reg hy]; rfl
    rw [Deg.slope, Deg.slope, eq]
  exact mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    (by rw [← ww.slope_ms, ← cw.slope_ms, eq])

lemma gap (hp : c.Safe p) (hy : 0 ≤ Y) {Z} (hz : 0 ≤ Z) (proj : Z.push A = Y) :
    dist (w.peak (p.map f) Z) (pushF f (c.peak p Y)) ^ 2 / 2 ≤
      (w.tilt (p.map f) Z).s - (c.tilt p Y).s := by
  have ht := hc.adm hp hy
  have hg := (hw.fin (h.safe hp) hz).gap (adm_tilt (h.adm hc.base.ebase.top ht) _ _)
  rw [h.obj hc.base.ebase.top ht, proj, (hc.opt hp hy).obj_eq] at hg
  exact hg

lemma peak_lift (proj : A * A.adj = 1) (hp : c.Safe p) (hy : 0 ≤ Y) :
    w.peak (p.map f) (Y.pull A) = pushF f (c.peak p Y) := by
  have b := h.gap hc hw hp hy (HMat.pull_nonneg hy A)
    (by rw [← HMat.push_adj, ← HMat.push_mul, proj, HMat.push_one])
  rw [h.energy hc hw hp hy] at b
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

lemma upper_lift (proj : A * A.adj = 1) (x : QCol I) (y : QCol D) :
    g x.cov (A.adj * y).cov ≤
      (c.h (A*x)).sigma * (c.h y).sigma := by
  have lift := h.peak_lift hc hw proj c.safe_empty y.cov_nonneg
  rw [← HMat.push_adj, ← QMat.cov_mul] at lift
  have eq : (Pens.empty.map f) = Pens.empty := by ext i <;> exact i.elim
  rw [eq] at lift
  refine (hw.euler _ _).trans ?_
  rw [lift, h.fd hc.base.ebase.top (hc.adm c.safe_empty _), HMat.pull_quad]
  · exact hc.upper _ _
  · exact y.cov_nonneg

end Cell.Cylinder
end OAI.NumberTheory.BSD.RADCOM.Variation
