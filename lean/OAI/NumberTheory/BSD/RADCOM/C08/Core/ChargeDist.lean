module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Relaxed cost and cheapness
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
variable {ι : Type*} {l : Filter ι} {x y : ι → W.G.Cut}

namespace Neutral
variable (a : W.Neutral A)
include a

lemma le_chargeDist {t : ℝ} (h : ∀ Y, W.Reg A Y → t ≤ dist X Y - W.deg A Y) :
    t ≤ W.chargeDist A X := by
  rw [chargeDist_def]
  exact le_csInf ⟨_, ⊥, a.bundle.reg_bot, rfl⟩ (by rintro _ ⟨Y,hY,rfl⟩; exact h Y hY)

lemma chargeDist_nonneg (X : W.G.Cut) : 0 ≤ W.chargeDist A X :=
  a.le_chargeDist fun _ h => sub_nonneg.mpr ((a.le h).trans dist_nonneg)

lemma chargeDist_le (X : W.G.Cut) (hy : W.Reg A Y) :
    W.chargeDist A X ≤ dist X Y - W.deg A Y := by
  rw [chargeDist_def]
  refine csInf_le ?_ ⟨Y, hy, rfl⟩
  exact ⟨0, by rintro _ ⟨_,h,rfl⟩; exact sub_nonneg.mpr ((a.le h).trans dist_nonneg)⟩

lemma chargeDist_le_cost (hx : W.Reg A X) :
    W.chargeDist A X ≤ -W.deg A X := by simpa using a.chargeDist_le X hx

lemma exists_dist_sub_deg_lt {t : ℝ} (ht : W.chargeDist A X < t) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y < t := by
  by_contra! h
  exact ht.not_ge (a.le_chargeDist h)

lemma chargeDist_triangle (X Y : W.G.Cut) :
    W.chargeDist A X ≤ dist X Y + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add']
  exact a.le_chargeDist fun Z hz => by
    linarith only [dist_triangle X Y Z, a.chargeDist_le X hz]

lemma chargeDist_lipschitz : LipschitzWith 1 (W.chargeDist A) :=
  .of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h := a.chargeDist_triangle Y X
    rw [dist_comm] at h
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (a.chargeDist_triangle X Y),
      sub_le_iff_le_add.mpr h⟩

lemma chargeDist_inf_le (X Y : W.G.Cut) :
    W.chargeDist A (X ⊓ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine a.le_chargeDist fun X' hx => ?_
  rw [sub_le_comm]
  exact a.le_chargeDist fun Y' hy => by
    linarith only [a.chargeDist_le (X ⊓ Y) (hx.inf hy),
      a.le_deg_inf hx hy, dist_inf_le X Y X' Y']

lemma chargeDist_sup_le (X Y : W.G.Cut) :
    W.chargeDist A (X ⊔ Y) ≤ W.chargeDist A X + W.chargeDist A Y := by
  rw [← sub_le_iff_le_add]
  refine a.le_chargeDist fun X' hx => ?_
  rw [sub_le_comm]
  exact a.le_chargeDist fun Y' hy => by
    linarith only [a.chargeDist_le (X ⊔ Y) (hx.sup hy),
      a.le_deg_sup hx hy, dist_sup_le X Y X' Y']

lemma chargeDist_map_le (b : W.Neutral B) (h : W.Integral A B f) (X) :
    W.chargeDist B (f.map X) ≤ W.chargeDist A X :=
  a.le_chargeDist fun _ hx =>
    (b.chargeDist_le _ (h.reg_map hx)).trans
      (sub_le_sub (f.dist_map_le _ _) (a.le_deg_map hx h))

lemma chargeDist_comap_le (b : W.Neutral B) (h : W.Integral A B f) (Y) :
    W.chargeDist A (f.comap Y) ≤ W.chargeDist B Y :=
  b.le_chargeDist fun _ hy =>
    (a.chargeDist_le _ (h.reg_comap hy)).trans
      (sub_le_sub (f.dist_comap_le _ _) (a.le_deg_comap b hy h))

end Neutral

lemma Clear.chargeDist (h : W.Clear A X) : W.chargeDist A X = 0 :=
  le_antisymm ((h.neutral.chargeDist_le_cost h.reg).trans (by rw [h.eq, neg_zero]))
    (h.neutral.chargeDist_nonneg _)

namespace Neutral
variable (a : W.Neutral A)
include a

lemma chargeDist_eq_zero [W.Metric] :
    W.chargeDist A X = 0 ↔ W.Clear A X := by
  refine ⟨fun h => ?_, Clear.chargeDist⟩
  have hc : (X, (0:ℝ)) ∈ {p : W.G.Cut × ℝ | W.Reg A p.1 ∧ p.2 ≤ W.deg A p.1} := by
    refine (Metric.closed a.bundle).closure_subset (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨Y, hY, hεY⟩ := a.exists_dist_sub_deg_lt (h.trans_lt hε)
    refine ⟨(Y, W.deg A Y), ⟨hY, le_rfl⟩, ?_⟩
    have hn := a.le hY
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hn)]
    exact max_lt (by linarith only [hεY, hn]) (by linarith only [hεY, dist_nonneg (x:=X) (y:=Y)])
  exact hc.1.clear_of_nonneg a hc.2

lemma exists_dist_sub_deg_le [W.Metric] (X : W.G.Cut) :
    ∃ Y, W.Reg A Y ∧ dist X Y - W.deg A Y ≤ 2 * W.chargeDist A X := by
  rcases (a.chargeDist_nonneg X).eq_or_lt with h|h
  · have hc := a.chargeDist_eq_zero.mp h.symm
    exact ⟨X, hc.reg, by rw [hc.eq, dist_self, ← h, mul_zero, sub_zero]⟩
  · obtain ⟨Y, hr, he⟩ := a.exists_dist_sub_deg_lt (lt_two_mul_self h)
    exact ⟨Y, hr, he.le⟩

lemma cheap_of_deg (hr : ∀ᶠ i in l, W.Reg A (x i))
    (h : Tendsto (fun i => W.deg A (x i)) l (𝓝 0)) :
    W.Cheap A l x :=
  squeeze_zero' (Eventually.of_forall fun _ => a.chargeDist_nonneg _)
    (hr.mono fun _ hi => a.chargeDist_le_cost hi) (by simpa using h.neg)

end Neutral

lemma Clear.cheap (h : W.Clear A X) (l : Filter ι) :
    W.Cheap A l (fun _ => X) := by
  simp only [Cheap, h.chargeDist]
  exact tendsto_const_nhds

namespace Cheap

lemma tendsto (h : W.Cheap A l x) : Tendsto (fun i => W.chargeDist A (x i)) l (𝓝 0) := h

lemma comp {κ : Type*} {g : κ → ι} {m : Filter κ}
    (h : W.Cheap A l x) (hg : Tendsto g m l) :
    W.Cheap A m (fun i => x (g i)) := h.tendsto.comp hg

lemma of_dist (h : W.Cheap A l x) (a : W.Neutral A)
    (hd : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0)) :
    W.Cheap A l y := by
  refine squeeze_zero (fun _ => a.chargeDist_nonneg _)
    (fun i => a.chargeDist_triangle (y i) (x i)) ?_
  simpa only [dist_comm (y _) (x _), zero_add] using hd.add h.tendsto

lemma approx [W.Metric] (h : W.Cheap A l x) (a : W.Neutral A) :
    ∃ y : ι → W.G.Cut, (∀ i, W.Reg A (y i)) ∧
      Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) ∧
      Tendsto (fun i => W.deg A (y i)) l (𝓝 0) := by
  choose y hy he using fun i => a.exists_dist_sub_deg_le (x i)
  have hh := h.tendsto.const_mul 2
  rw [mul_zero] at hh
  refine ⟨y, hy, squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hh, ?_⟩
  · linarith only [a.le (hy i), he i]
  · suffices Tendsto (fun i => -W.deg A (y i)) l (𝓝 0) from by simpa using this.neg
    refine squeeze_zero (fun i => neg_nonneg.mpr (a.le (hy i))) (fun i => ?_) hh
    linarith only [dist_nonneg (x:=x i) (y:=y i), he i]

lemma clear [W.Metric] [l.NeBot] (h : W.Cheap A l x) (a : W.Neutral A)
    (hx : Tendsto x l (𝓝 X)) : W.Clear A X :=
  a.chargeDist_eq_zero.mp (tendsto_nhds_unique
    ((a.chargeDist_lipschitz.continuous.tendsto _).comp hx) h.tendsto)

lemma inf (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊓ y i) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_inf_le _ _)
    (by simpa using h.tendsto.add k.tendsto)

lemma sup (h : W.Cheap A l x) (k : W.Cheap A l y) (a : W.Neutral A) :
    W.Cheap A l (fun i => x i ⊔ y i) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_sup_le _ _)
    (by simpa using h.tendsto.add k.tendsto)

lemma map (h : W.Cheap A l x) (hf : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap B l (fun i => f.map (x i)) :=
  squeeze_zero (fun _ => b.chargeDist_nonneg _) (fun _ => a.chargeDist_map_le b hf _) h

lemma comap (h : W.Cheap B l y) (hf : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Cheap A l (fun i => f.comap (y i)) :=
  squeeze_zero (fun _ => a.chargeDist_nonneg _) (fun _ => a.chargeDist_comap_le b hf _) h

end Cheap

end OAI.NumberTheory.BSD.RADCOM.Coh
