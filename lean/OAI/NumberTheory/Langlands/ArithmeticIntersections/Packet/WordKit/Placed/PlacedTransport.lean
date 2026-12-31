module

import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed.PlacedSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.WordWindow
public import OAI.NumberTheory.Langlands.RankPP.Window
import OAI.NumberTheory.Langlands.ArrayMetric
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.MobileMetric
public import OAI.NumberTheory.Langlands.RawPP.Height.TensorBound
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Transport to stabilization

Rectangle identities via paired limits. In particular, if a height is given
on a densely placed space with the properties making it precisely a relaxed
word height, it defines a gauge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed

open Filter Topology
open scoped ENNReal

variable {K : WordKit} {a b : Mat} {X Y : Word}

structure Relaxed {T : RankPP Mat} (P : K.Placed T) (h : K.Height) (k : T.Height) : Prop where
  lsc : k.Lsc
  upper {X : Word} (e : X.Placement) {a : Mat} (p : (K.sys X).pred a) :
    k (P.put e p) ≤ h X p
  recover {a : Mat} (p : T.pred a) :
    ∀ ε > 0, ∀ c > k p,
      ∃ (X : Word) (e : X.Placement) (q : (K.sys X).pred a), dist p (P.put e q) < ε ∧ h X q < c

variable {S : Space} {P : K.Placed S}

namespace Relaxed

-- Here we work over a space-defining cone.
variable {h : K.Height} {k : S.Height} (R : P.Relaxed h k) (H : P.Good)

include R

private theorem tensorWord (e : X.Placement) (d : Y.Placement)
    (x : (K.sys X).pred a) (y : (K.sys Y).pred b) (hd : Disjoint e.range d.range) :
    k.TensorBound (P.put e x) (P.put d y) (h X x) (h Y y) := by
  constructor
  · obtain h1 := h.rect_le x y
    have h2 := (R.upper (e.pair d hd) _).trans h1
    rw [(P.put _).app_rect, P.put_cyl, P.put_cyl] at h2
    rw [(P.put _).len_app, (P.put _).len_app]
    exact h2
  · have h2 := (R.upper (e.pair d hd) _).trans (h.corect_le x y)
    rw [(P.put _).app_corect, P.put_cyl, P.put_cyl] at h2
    rw [← (P.put e).app_top (X := a), ← (P.put d).app_top (X := b)]
    simp only [RankPP.Emb.len_app]
    exact h2

include H

theorem recoverSeq (p : S.pred a) :
    ∃ (X : ℕ → Word) (e : ∀ n, (X n).Placement) (x : ∀ n, (K.sys (X n)).pred a)
      (c : ℕ → ℝ≥0∞),
      Tendsto (fun n => P.put (e n) (x n)) atTop (𝓝 p) ∧
      Tendsto c atTop (𝓝 (k p)) ∧ ∀ n, h (X n) (x n) ≤ c n := by
  obtain htop|hp := eq_top_or_lt_top (k p)
  · obtain ⟨X,e,x,hx⟩ := H.approx p
    exact ⟨X,e,x,fun _ => k p,hx,tendsto_const_nhds,by simp [htop]⟩
  obtain ⟨c,_,hc,tc⟩ := exists_seq_strictAnti_tendsto' hp
  obtain ⟨ε,_,hε,tε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X e x hx hlo using fun n => R.recover p _ (hε n) _ (hc n).1
  exact ⟨X,e,x,c,tendsto_const_nhds.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le) tε), tc,fun n => (hlo n).le⟩

theorem smul_le (g : Sym) (p : S.pred a) : k (g • p) ≤ k p := by
  obtain ⟨X,e,x,c,hx,hc,hlo⟩ := R.recoverSeq H p
  refine (R.lsc a).isClosed_epigraph.mem_of_tendsto
    ((((S.isometry g).continuous.tendsto _).comp hx).prodMk_nhds hc)
    (Eventually.of_forall fun n => ?_)
  change k (g • P.put (e n) (x n)) ≤ c n
  rw [H.smul]
  exact (R.upper ..).trans (hlo n)

theorem tensor {p : S.pred a} {q : S.pred b} (d : Apart p q) :
    k.TensorBound p q (k p) (k q) := by
  obtain ⟨X,_,x,u,tx,tu,hx⟩ := R.recoverSeq H p
  obtain ⟨Y,_,y,v,ty,tv,hy⟩ := R.recoverSeq H q
  obtain ⟨e,f,tx',ty',hd⟩ := H.relocate d tx ty
  refine .of_limit (T := fun _ => S) (k := fun _ => k)
    (P := fun n => P.put (e n) (x n)) (Q := fun n => P.put (f n) (y n))
    tu tv ((continuous_rk.tendsto _).comp tx') ((continuous_rk.tendsto _).comp ty')
    (fun _ => tendsto_const_nhds) (Eventually.of_forall fun n =>
      (R.tensorWord _ _ _ _ (hd n)).mono (hx n) (hy n)) ?_ ?_
  · intro _ _ t
    exact (R.lsc _).isClosed_epigraph.mem_of_tendsto
      ((((S.lipschitz_rect a b).continuous.tendsto _).comp
        (tx'.prodMk_nhds ty')).prodMk_nhds t)
  · intro _ _ t
    exact (R.lsc _).isClosed_epigraph.mem_of_tendsto
      ((((S.lipschitz_corect a b).continuous.tendsto _).comp
        (tx'.prodMk_nhds ty')).prodMk_nhds t)

def gauge : S.Gauge where
  toHeight := k
  lsc := R.lsc
  val_smul g _ p := le_antisymm (R.smul_le H g p) (by simpa using R.smul_le H g⁻¹ (g • p))
  rect_le _ _ d := (R.tensor H d).rect
  corect_le _ _ d := (R.tensor H d).corect

end Relaxed

theorem Good.rect (H : P.Good) {W : K.Window} (hr : W.Rect)
    (V : S.Window) (hv : ∀ {X : Word} (e : X.Placement), (W X).Compat V (P.put e)) :
    V.Rect := by
  intro a b p q d
  refine H.induction₂ {t : S.pred a × S.pred b | V.sp (S.rect t.1 t.2) =
    V.dst.rect (V.sp t.1) (V.sp t.2)} ?_ ?_ d
  · exact isClosed_eq (V.continuous.comp (S.lipschitz_rect a b).continuous)
      ((V.dst.lipschitz_rect a b).continuous.comp ((V.continuous.comp continuous_fst).prodMk
        (V.continuous.comp continuous_snd)))
  · intro X Y c x y
    obtain ⟨F,_,hf⟩ := hv c
    simp only [Set.mem_ofPred]
    rw [← (P.put c).app_rect, ← hf, ← hf, ← hf, ← F.app_rect, hr x y]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.Placed
