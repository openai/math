module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Energy along varying sides

Limit rules not requiring EI: lower semicontinuity; shadow optimizer
continuity given energy continuity; ray continuity; varying charges at
a fixed test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] {J : Type*} {l : Filter J}

section

variable {d e : Deg L ℝ}

lemma EFin.s_add_gap (h : d.EFin) (k : e.EFin) :
    (d+e).s + dist d.opt (d+e).opt ^ 2 / 2 ≤ d.s + e.sigma * (d+e).sigma := by
  have hc := (h.add k).compare_opt h (fun _ hx => (finReg_add.mp hx).1)
    (g := fun x => -(e.sigma * size x)) (by fun_prop)
    (fun x hx => by
      obtain ⟨hd,he⟩ := finReg_add.mp hx
      rw [fd_add (h.adm hd) (k.adm he), add_assoc]
      simpa [←sub_eq_add_neg] using k.fd_le (k.adm he))
  rw [(h.add k).size_opt] at hc
  linarith only [hc]

lemma EBase.tendsto_energy_charges (h : d.EBase)
    {f : ι → F L} {a : ι → ℝ} {g : J → ι → F L} {b : J → ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ᶠ j in l, ∀ i, 0 ≤ b j i)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto b l (𝓝 a)) :
    Tendsto (fun j => (d.charges (g j) (b j)).energy) l (𝓝 (d.charges f a).energy) := by
  by_cases hs : d.Small
  · have hf : d.EFin := ⟨h,hs⟩
    rw [← (hf.charges f ha).coe_s]
    refine (EReal.tendsto_coe.mpr (hf.tendsto_s_charges ha hb
      (tendsto_pi_nhds.mp hg) (tendsto_pi_nhds.mp ht))).congr' ?_
    exact hb.mono fun j hj => (hf.charges _ hj).coe_s
  · have he {f : ι → F L} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : (d.charges f a).energy = ⊤ :=
      not_ne_iff.mp ((h.small_charges_iff f ha).not.mpr hs)
    rw [he ha]
    exact tendsto_const_nhds.congr' (hb.mono fun j hj => (he hj).symm)

/-- Energy convergence implies convergence of shadow optimizers under
recovery of fixed allowed simple flags. -/
lemma EFin.tendsto_opt_of_rec {g : J → Deg L ℝ} (h : d.EFin)
    (hg : ∀ᶠ j in l, (g j).EFin) (hs : Tendsto (fun j => (g j).s) l (𝓝 d.s))
    (hr : ∀ x, d.FinReg x → ∃ y : J → F L,
      (∀ᶠ j in l, (g j).Adm (y j)) ∧ Tendsto y l (𝓝 x) ∧
      Tendsto (fun j => (g j).fd (y j)) l (𝓝 (d.fd x))) :
    Tendsto (fun j => (g j).opt) l (𝓝 d.opt) := by
  obtain ⟨x,hx,hxt⟩ := h.exists_seq
  have hxo := h.tendsto_opt (Eventually.of_forall fun n => h.adm (hx n)) hxt
  have hz : Tendsto (fun n => √(2 * (d.s - d.obj (x n))) + dist (x n) d.opt)
      atTop (𝓝 0) := by
    simpa using (((hxt.const_sub d.s).const_mul 2).sqrt.add
      (hxo.dist (tendsto_const_nhds (x := d.opt))))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,hyt,hfd⟩ := hr _ (hx n)
  have ho : Tendsto (fun j => (g j).obj (y j)) l (𝓝 (d.obj (x n))) :=
    hfd.sub ((hyt.size.pow 2).div_const 2)
  have he := ((((hs.sub ho).const_mul 2).sqrt).add (hyt.dist tendsto_const_nhds)).eventually
    (gt_mem_nhds hn)
  filter_upwards [hg,hy,he] with j hgj hyj hej
  exact lt_of_le_of_lt ((dist_triangle _ _ _).trans
    (add_le_add (hgj.dist_opt_le hyj) le_rfl)) hej

lemma EFin.tendsto_s_of_opt {g : J → Deg L ℝ} (h : d.EFin)
    (hg : ∀ᶠ j in l, (g j).EFin) (ho : Tendsto (fun j => (g j).opt) l (𝓝 d.opt)) :
    Tendsto (fun j => (g j).s) l (𝓝 d.s) := by
  rw [h.s_eq_size]
  exact ((ho.size.pow 2).div_const 2).congr' (hg.mono fun j hj => hj.s_eq_size.symm)

end

variable {B : Blocks} {v : Dims B} {d : Deg L (Form v)}
variable {f : ι → F L} {a : Side v ι}
variable {g : J → ι → F L} {a' : J → Side v ι}

lemma Adm.tendsto_fd_side {x : F L} (hx : d.Adm x)
    (hg : Tendsto g l (𝓝 f)) (ha : Tendsto a' l (𝓝 a)) :
    Tendsto (fun j => (d.side (g j) (a' j)).fd x) l (𝓝 ((d.side f a).fd x)) := by
  simp only [hx.fd_side]
  exact (Form.tendsto_dot ha.fst_nhds tendsto_const_nhds).add
    (tendsto_finsetSum _ fun i _ =>
      ((tendsto_pi_nhds.mp hg i).pair tendsto_const_nhds).mul
        (tendsto_pi_nhds.mp ha.snd_nhds i))

lemma Adm.tendsto_obj_side {x : F L} (hx : d.Adm x)
    (hg : Tendsto g l (𝓝 f)) (ha : Tendsto a' l (𝓝 a)) :
    Tendsto (fun j => (d.side (g j) (a' j)).obj x) l (𝓝 ((d.side f a).obj x)) :=
  (hx.tendsto_fd_side hg ha).sub_const _

lemma EBase.eventually_lt_energy_side (h : d.EBase)
    (hg : Tendsto g l (𝓝 f)) (ha : Tendsto a' l (𝓝 a))
    {r : EReal} (hr : r < (d.side f a).energy) :
    ∀ᶠ j in l, r < (d.side (g j) (a' j)).energy := by
  obtain ⟨x,hx,hxr⟩ := lt_energy_iff.mp hr
  exact ((EReal.tendsto_coe.mpr ((h.adm hx).tendsto_obj_side hg ha)).eventually
    (lt_mem_nhds hxr)).mono (fun j hj => lt_energy_iff.mpr ⟨x,hx,hj⟩)

lemma EBase.tendsto_energy_side (h : d.EBase) (ha : 0 ≤ a)
    (hg : Tendsto g l (𝓝 f)) :
    Tendsto (fun j => (d.side (g j) a).energy) l (𝓝 ((d.side f a).energy)) :=
  (h.test ha.1).tendsto_energy_charges ha.2 (Eventually.of_forall fun _ => ha.2)
    hg tendsto_const_nhds

namespace EGrowth
variable (h : d.EGrowth)
include h

lemma eventually_lt_s_side (ha : 0 ≤ a) (ha' : ∀ᶠ j in l, 0 ≤ a' j)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto a' l (𝓝 a))
    {r : ℝ} (hr : r < (d.side f a).s) :
    ∀ᶠ j in l, r < (d.side (g j) (a' j)).s := by
  obtain ⟨x,hx,hxr⟩ := (h.side f ha).exists_gt hr
  filter_upwards [ha', ((h.adm hx).tendsto_obj_side hg ht).eventually
    (lt_mem_nhds hxr)] with j hj hjr
  exact lt_of_lt_of_le hjr ((h.side _ hj).obj_le_fin hx)

lemma tendsto_opt_side_iff (ha : 0 ≤ a) (ha' : ∀ᶠ j in l, 0 ≤ a' j)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto a' l (𝓝 a)) :
    Tendsto (fun j => (d.side (g j) (a' j)).opt) l (𝓝 ((d.side f a).opt)) ↔
      Tendsto (fun j => (d.side (g j) (a' j)).s) l (𝓝 ((d.side f a).s)) := by
  have he : ∀ᶠ j in l, (d.side (g j) (a' j)).EFin := ha'.mono fun j hj => h.side _ hj
  exact ⟨(h.side f ha).tendsto_s_of_opt he, fun hs =>
    (h.side f ha).tendsto_opt_of_rec he hs (fun x hx =>
      ⟨fun _ => x, Eventually.of_forall (fun _ => (h.adm hx).side ..),
        tendsto_const_nhds, (h.adm hx).tendsto_fd_side hg ht⟩)⟩

lemma tendsto_sigma_side_zero (ha' : ∀ᶠ j in l, 0 ≤ a' j)
    (hg : Tendsto g l (𝓝 f)) (ht : Tendsto a' l (𝓝 0)) :
    Tendsto (fun j => (d.side (g j) (a' j)).sigma) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.bound
  have hb : Tendsto (fun j =>
      c * (a' j).1.dot 1 + ∑ i, (a' j).2 i * size (g j i)) l (𝓝 0) := by
    simpa using
      (((Form.tendsto_dot ht.fst_nhds (tendsto_const_nhds (x := (1 : Form v)))).const_mul c).add
        (tendsto_finsetSum Finset.univ fun i _ =>
          (tendsto_pi_nhds.mp ht.snd_nhds i).mul (tendsto_pi_nhds.mp hg i).size))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => sigma_nonneg _) (ha'.mono fun j hj => (hc.side _ hj).sigma_le)

lemma tendsto_s_side_above (f : ι → F L) (ha : 0 ≤ a)
    (ha' : ∀ᶠ j in l, a ≤ a' j) (ht : Tendsto a' l (𝓝 a)) :
    Tendsto (fun j => (d.side f (a' j)).s) l (𝓝 ((d.side f a).s)) := by
  refine tendsto_order.mpr ⟨fun r hr =>
    h.eventually_lt_s_side ha (ha'.mono fun _ hj => ha.trans hj)
      tendsto_const_nhds ht hr, ?_⟩
  let b j := a' j - a
  have hb : Tendsto (fun j => (d.side f (b j)).sigma) l (𝓝 0) :=
    h.tendsto_sigma_side_zero (ha'.mono fun _ hj => sub_nonneg.mpr hj)
      tendsto_const_nhds (by simpa [b] using ht.sub_const a)
  let c j := (d.side f a).sigma + (d.side f (b j)).sigma
  have hc : Tendsto (fun j => c j ^ 2 / 2) l (𝓝 ((d.side f a).s)) := by
    simpa [c, (h.side f ha).sigma_sq] using
      ((hb.const_add (d.side f a).sigma).pow 2).div_const 2
  intro r hr
  filter_upwards [ha', hc.eventually (gt_mem_nhds hr)] with j hj hjr
  have hle : (d.side f (a' j)).sigma ≤ c j := by
    simpa [←side_add] using
      (h.side f ha).sigma_add_le (h.side f (sub_nonneg.mpr hj))
  refine lt_of_le_of_lt ?_ hjr
  simpa [(h.side f (ha.trans hj)).sigma_sq] using
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (sigma_nonneg _) hle 2)
      (show (0:ℝ) ≤ 2 by norm_num)

lemma tendsto_opt_side_above (f : ι → F L) (ha : 0 ≤ a)
    (ha' : ∀ᶠ j in l, a ≤ a' j) (ht : Tendsto a' l (𝓝 a)) :
    Tendsto (fun j => (d.side f (a' j)).opt) l (𝓝 ((d.side f a).opt)) :=
  (h.tendsto_opt_side_iff ha (ha'.mono fun _ hj => ha.trans hj)
    tendsto_const_nhds ht).mpr (h.tendsto_s_side_above f ha ha' ht)

variable {b : Side v ι}

lemma tendsto_s_side_ray (f : ι → F L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => (d.side f (a+t•b)).s)
      (𝓝[>] 0) (𝓝 ((d.side f a).s)) := by
  apply h.tendsto_s_side_above f ha
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_add_of_nonneg_right (smul_nonneg (show 0<t from ht).le hb)
  · have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (ht.smul (tendsto_const_nhds (x := b))).const_add a

end EGrowth

end OAI.NumberTheory.BSD.RADCOM.Deg
