module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Blend

/-!
# EI regularity under changes of test

Quantitative estimates for adding a positive side. Continuity of
energy and optimizer as sides vary on the PSD cone with charges at
admissible flags. Does not require closedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v}
  {ι : Type*} [Fintype ι] {a b : Side v ι} {t : ℝ}

namespace EGrowth

variable (h : d.EGrowth) (f : ι → F L)
include h

lemma sigma_add_side (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (d.side f (a+t•b)).sigma ≤ (d.side f a).sigma + t * (d.side f b).sigma := by
  rw [side_add, side_smul, ← (h.side f hb).sigma_smul ht]
  exact (h.side f ha).sigma_add_le ((h.side f hb).smul ht)

lemma s_add_side (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (d.side f (a+t•b)).s ≤ (d.side f a).s +
      t * ((d.side f a).sigma * (d.side f b).sigma + t * (d.side f b).s) := by
  have ha' := h.side f ha
  have hb' := h.side f hb
  have hc := h.side f (add_nonneg ha (smul_nonneg ht hb))
  have hsq := pow_le_pow_left₀ (sigma_nonneg _) (h.sigma_add_side f ha hb ht) 2
  rw [hc.sigma_sq, add_sq, ha'.sigma_sq, mul_pow, hb'.sigma_sq] at hsq
  linarith only [hsq]

end EGrowth

namespace EI

variable (h : d.EI e) {f : ι → F L}
include h

lemma s_add_side_lower (hf : ∀ i, d.Adm (f i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (d.side f a).s + t * d.cross e f a b ≤ (d.side f (a+t•b)).s := by
  simpa using h.ineq_ray hf (.pure ha hb) ht

lemma adjust_le_pair (hf : ∀ i, d.Adm (f i))
    {z : Side v ι} {k : ℝ} (hc : Compatible a b z k) :
    d.adjust e f a b z k ≤ pair (d.side f a).opt (d.side f b).opt := by
  obtain ⟨x,hx,hxt,-,r,hr,hxr⟩ := h.approx_direction hc.left hc.right
    (fun _ ht => h.ineq_ray hf hc ht.le)
  rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm]
  have hb := h.side f hc.right
  exact hr.trans (le_of_tendsto_of_tendsto' hxr (tendsto_const_nhds.pair hxt)
    (fun n => hb.support (hb.adm (hx n))))

lemma cross_le_pair (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    d.cross e f a b ≤ pair (d.side f a).opt (d.side f b).opt := by
  simpa using h.adjust_le_pair hf (.pure ha hb)

lemma gap_add_side (hf : ∀ i, d.Adm (f i))
    {z : Side v ι} {k : ℝ} (hc : Compatible a b z k) (ht : 0 ≤ t) :
    (d.side f a).s + t * d.adjust e f a b z k +
      dist (d.side f (a+t•b)).opt (d.side f a).opt ^ 2 / 2 ≤
      (d.side f (a+t•b)).s := by
  let A := d.side f a
  let S := d.side f (a+t•b)
  obtain ⟨x,hx,hxt,hxa,r,hr,hxr⟩ := h.approx_direction hc.left hc.right
    (fun _ hu => h.ineq_ray hf hc hu.le)
  have ho : Tendsto (fun n => S.obj (x n)) atTop (𝓝 (A.s + t*r)) := by
    have he := (hxa.add (hxr.const_mul t)).sub ((hxt.size.pow 2).div_const 2)
    rw [(h.side f hc.left).size_sq_opt,
      show 2 * (d.side f a).s + t*r - 2*(d.side f a).s/2 = A.s + t*r by dsimp [A]; ring] at he
    refine he.congr (fun n => ?_)
    dsimp [S]
    rw [obj, (h.adm (hx n)).fd_side_add, fd_side_smul]
  refine le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hr ht)) le_rfl) ?_
  have hs : S.EFin := h.side f (add_nonneg hc.left (smul_nonneg ht hc.right))
  exact le_of_tendsto' (ho.add (((tendsto_const_nhds.dist hxt).pow 2).div_const 2))
    (fun n => le_sub_iff_add_le'.mp (hs.gap (hs.adm (hx n))))

lemma dist_add_side_sq (hf : ∀ i, d.Adm (f i))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    dist (d.side f (a+t•b)).opt (d.side f a).opt ^ 2 ≤
      2*t * ((d.side f a).sigma * (d.side f b).sigma +
        t * (d.side f b).s - d.cross e f a b) := by
  have hg := h.gap_add_side hf (.pure ha hb) ht
  rw [adjust_pure] at hg
  linarith only [hg, h.s_add_side f ha hb ht]

variable {J : Type*} {l : Filter J}
variable {g : J → ι → F L} {b : J → Side v ι}

lemma tendsto_s_fixed_flags (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a)
    (hb : ∀ᶠ j in l, 0 ≤ b j) (ht : Tendsto b l (𝓝 a)) :
    Tendsto (fun j => (d.side f (b j)).s) l (𝓝 ((d.side f a).s)) := by
  let c (j : J) : Side v ι :=
    (‖a.1 - (b j).1‖ • (1 : Form v), fun i => |a.2 i - (b j).2 i|)
  have cn (j) : 0 ≤ c j :=
    ⟨smul_nonneg (norm_nonneg _) zero_le_one, fun _ => abs_nonneg _⟩
  have cle (j) : a ≤ b j + c j :=
    sub_le_iff_le_add'.mp ⟨Form.le_norm_one _, fun i => le_abs_self _⟩
  have ct : Tendsto c l (𝓝 0) := by
    change Tendsto (fun j => ((c j).1, (c j).2)) l (𝓝 ((0 : Form v),(0 : ι → ℝ)))
    refine Filter.Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr (fun i => ?_))
    · simpa [c] using
        (ht.fst_nhds.const_sub a.1).norm.smul (tendsto_const_nhds (x := (1 : Form v)))
    · simpa [c] using
        ((tendsto_pi_nhds.mp ht.snd_nhds i).const_sub (a.2 i)).abs
  have up := h.tendsto_s_side_above f ha (Eventually.of_forall cle)
    (by simpa using ht.add ct)
  have tx := d.tendsto_cross e (g := fun _ => f)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) ht ct
  rw [map_zero] at tx
  have tup := up.sub tx
  rw [sub_zero] at tup
  refine tendsto_order.mpr ⟨fun r hr =>
    h.eventually_lt_s_side ha hb tendsto_const_nhds ht hr, ?_⟩
  intro r hr
  filter_upwards [hb, tup.eventually (gt_mem_nhds hr)] with j hj hjr
  exact lt_of_le_of_lt (le_sub_iff_add_le.mpr (h.ineq_pure hf hj (cn j))) hjr

lemma tendsto_opt_side (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a)
    (hb : ∀ᶠ j in l, 0 ≤ b j)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto b l (𝓝 a)) :
    Tendsto (fun j => (d.side (g j) (b j)).opt) l (𝓝 ((d.side f a).opt)) := by
  refine ((h.tendsto_opt_side_iff ha hb tendsto_const_nhds ht).mpr
    (h.tendsto_s_fixed_flags hf ha hb ht)).congr_dist ?_
  have h0 : Tendsto (fun j => ∑ i, (b j).2 i * dist (f i) (g j i)) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ =>
      (tendsto_pi_nhds.mp ht.snd_nhds i).mul
        ((tendsto_const_nhds (x := f i)).dist (tendsto_pi_nhds.mp hg i)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hb] with j hj
  refine ((h.test hj.1).dist_opt_charges_le f (g j) hj.2 hj.2).trans ?_
  exact Finset.sum_le_sum (fun i _ => (dist_dil (hj.2 i) _ _).le)

lemma tendsto_s_side (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a)
    (hb : ∀ᶠ j in l, 0 ≤ b j)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto b l (𝓝 a)) :
    Tendsto (fun j => (d.side (g j) (b j)).s) l (𝓝 ((d.side f a).s)) :=
  (h.tendsto_opt_side_iff ha hb hg ht).mp (h.tendsto_opt_side hf ha hb hg ht)

lemma tendsto_opt_test {X : Form v} {Y : J → Form v}
    (hX : 0 ≤ X) (hY : ∀ᶠ j in l, 0 ≤ Y j) (ht : Tendsto Y l (𝓝 X)) :
    Tendsto (fun j => (d.test (Y j)).opt) l (𝓝 ((d.test X).opt)) := by
  let f : Empty → F L := Empty.elim
  simpa using h.tendsto_opt_side (f := f) (fun i => i.elim)
    (a := (X,0)) ⟨hX,le_rfl⟩
    (b := fun j => (Y j, 0)) (hY.mono fun _ hj => ⟨hj,le_rfl⟩)
    tendsto_const_nhds (ht.prodMk_nhds tendsto_const_nhds)

lemma tendsto_s_test {X : Form v} {Y : J → Form v}
    (hX : 0 ≤ X) (hY : ∀ᶠ j in l, 0 ≤ Y j) (ht : Tendsto Y l (𝓝 X)) :
    Tendsto (fun j => (d.test (Y j)).s) l (𝓝 ((d.test X).s)) :=
  (h.test hX).tendsto_s_of_opt (hY.mono fun _ => h.test) (h.tendsto_opt_test hX hY ht)

lemma continuousOn_opt_test :
    ContinuousOn (fun X => (d.test X).opt) (Ici 0) :=
  fun _ hX => h.tendsto_opt_test hX self_mem_nhdsWithin
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

lemma continuousOn_s_test :
    ContinuousOn (fun X => (d.test X).s) (Ici 0) :=
  fun _ hX => h.tendsto_s_test hX self_mem_nhdsWithin
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

lemma continuousOn_opt_side (hf : ∀ i, d.Adm (f i)) :
    ContinuousOn (fun a => (d.side f a).opt) (Ici 0) :=
  fun _ ha => h.tendsto_opt_side hf ha self_mem_nhdsWithin tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

lemma continuousOn_s_side (hf : ∀ i, d.Adm (f i)) :
    ContinuousOn (fun a => (d.side f a).s) (Ici 0) :=
  fun _ ha => h.tendsto_s_side hf ha self_mem_nhdsWithin tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

lemma continuous_opt_sq (k : B) :
    Continuous (fun z => (d.test (Form.sq v k z)).opt) :=
  h.continuousOn_opt_test.comp_continuous (Form.continuous_sq ..) (fun _ => Form.sq_nonneg _ _)

lemma continuous_s_sq (k : B) :
    Continuous (fun z => (d.test (Form.sq v k z)).s) :=
  h.continuousOn_s_test.comp_continuous (Form.continuous_sq ..) (fun _ => Form.sq_nonneg _ _)

end EI

end OAI.NumberTheory.BSD.RADCOM.Deg
