module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Avoid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Geometry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.P2.Edges.Opp.Stage
open SharedCat

variable {O : H.Arith} {S : Stage O}

variable [S.Laws]

open MeasureTheory

private lemma lit_move {U : Glass O} {x x' : Cut U} {z : TimeAxis}
    (hx : Ratl x) (h : S.Shift z x x') (d : ℝ) :
    size (lit x' (-(z.R*d))) = size (lit x (-d)) := by
  have e := lit_tail (h.rat hx) (-(z.R*d))
  rw [neg_neg, (S.shift_bot z).sigma_scale h hx.band_bot,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi] at e
  have m : (fun t => z.R*t) ⁻¹' Set.Ioi (z.R*d) = Set.Ioi (- -d) := by
    ext; simp [mul_lt_mul_iff_right₀ z.R_pos]
  rw [m,lit_tail hx,h.size] at e
  exact sub_right_inj.mp e.symm

variable [S.Local]
variable {p q f : Profile} {v d : ℝ}

private lemma aim (N : S.Needle 1) (hv : 0 < v) (hd : v < d) :
    Tendsto (fun n => size (lit (S.slot v (N.pulse n)) (-d)) / N.m n) atTop (𝓝 1) := by
  have lim := ((Local.focus N hv).div_const (d-v)).const_sub 1
  rw [zero_div,sub_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [N.small.eventually (ge_mem_nhds hv)] with n hn
    have e := (S.size_slot_of_le (N.phase n).nonneg hn).trans (N.mass n)
  · rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hd), le_div_iff₀' (N.m.pos n),
      ← mul_assoc,mul_sub _ 1,mul_one,mul_div_cancel₀ _ (N.m.pos n).ne']
    exact e ▸ lit_markov (S.rat_slot v (N.phase n)) v d
  · exact (div_le_one (N.m.pos n)).mpr ((size_mono (lit_le ..)).trans_eq e)

variable [H.TensorSlope O]

private lemma rectangle (hp : p.Phase S.F) (hq : q.Lsc) (hf : f.Phase S.F)
    (pair : q.TestPair f p) (z : TimeAxis) :
    Lit q v (S.above (p.right z) (z.R*d)) (f.right z)
      (size (lit (S.slot v f) (-d))) := by
  refine ⟨_,lit_le _ (-(z.R*d)),(lit_move (S.rat_slot v hf) (S.shift_slot z v hf) d).ge,
    fun b => ?_⟩
  have fr := S.free_tri v b hq.nonneg
  refine fr.extend_rect (S.rat_slot b (hp.right z)) ?_ _
  exact (((S.shift_slot z v hf).rect (S.shift_slot z b hp)).le_iff
    (S.shift_free _ fr)).mpr (S.rect_le_tri v b hq hf.basic hp.basic pair)

variable [Gigs O]

private lemma bound (hp : p.Phase S.F) (hq : q.Phase S.F)
    (lsc : q.Lsc) (inside : p.StrictlyInside q)
    (wide : q.nu < v) (hd : v < d) (dp : p.nu < d) :
    S.endSize (S.above p d) ≤ q.mu := by
  let X z := S.above (p.right z) (z.R*d)
  have stable z : S.Stable (X z) :=
    S.stable_above (hp.right z) (by rw [Profile.nu_right]; gcongr; exact z.R_pos)
  have hx z : S.endSize (S.above p d) = S.endSize (X z) := by
    have e : (fun b => size (X z b)) = (fun b => size (S.above p d b)) :=
      funext fun b => ((S.shift_slot z b hp).high d).size
    unfold endSize
    rw [e]
  let N := Grid.test.seq S
  obtain ⟨δ,hδ,η,w⟩ := inside.wiggle hp.basic hq.level
  have v0 := hq.nu_nonneg.trans_lt wide
  have lim := aim N v0 hd
  have h := lim.mul_const (S.endSize (S.above p d))
  have s := N.small.const_sub v
  rw [sub_zero] at s
  have t := lim.mul s
  rw [one_mul] at h t
  apply le_of_tendsto h
  filter_upwards [N.thin.within_pulse (z := 1) S.F hδ, s.eventually (lt_mem_nhds wide),
    t.eventually (lt_mem_nhds wide)] with i wi sd td
  have m := N.m.pos i
  let r := size (lit (S.slot v (N.pulse i)) (-d))
  have flare : Flare q v X (N.pulse i) r := by
    refine ⟨hq,N.phase i,m,sd,stable,rectangle hp lsc (N.phase i) (w.test wi),?_⟩
    let n := ⌊v/N.m i⌋₊
    have b := (div_lt_iff₀ m).mp (Nat.lt_floor_add_one (v/N.m i))
    have lower : v - N.m i ≤ n * N.m i := by unfold n; linarith only [b]
    have pos := pos_of_mul_pos_left ((hq.nu_nonneg.trans_lt sd).trans_le lower) m.le
    refine ⟨n, Nat.succ_le_of_lt (by exact_mod_cast pos),
      (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg v0.le m.le)), ?_⟩
    refine td.trans_le ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ m,mul_comm (n:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left lower (size_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀' m]
  exact flare.bound hx

theorem endSize_above (hp : p.Phase S.F) (hd : p.nu < d) :
    S.endSize (S.above p d) = p.mu := by
  refine le_antisymm ?_ (ge_of_tendsto (S.stable_above hp hd).tendsto ?_)
  · obtain ⟨v,hv,h⟩ := exists_between hd
    obtain ⟨q,hq,m,n⟩ := hp.majorize
    refine ge_of_tendsto m ?_
    filter_upwards [n.eventually (gt_mem_nhds hv)] with i hi
    obtain ⟨e,g,l⟩ := hq i
    exact bound hp g l e hi h hd
  · filter_upwards [eventually_ge_atTop p.mu] with b hb
    exact (S.size_slot_of_le hp.nonneg hb).symm.trans_le (size_mono (le_high ..))

private lemma supporting (hp : p.Phase S.F) (hd : p.nu < d) {a : ℝ} (ha : p.nu < a) :
    S.edgeNum a p ≤ S.edgeNum d p + (a-d)*p.mu := by
  have t := (S.stable_above hp hd).tendsto
  rw [endSize_above hp hd] at t
  apply le_of_tendsto_of_tendsto (S.edge_tendsto hp ha.le)
    ((S.edge_tendsto hp hd.le).add (t.const_mul (a-d)))
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [← S.num_size _ hb (hp.nu_nonneg.trans ha.le),← S.num_size _ hb (hp.nu_nonneg.trans hd.le)]
  linarith only [S.above_support hp d a hb]

private lemma linear (hp : p.Phase S.F) (hd : p.nu < d) :
    S.edgeNum d p - d*p.mu = S.E p - p.mu*p.nu := by
  apply tendsto_nhds_unique _ (S.edgeNum_tendsto hp)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop p.nu] with a ha
  linarith only [supporting hp hd ha,supporting hp ha hd]

variable (S)

theorem affine : S.Affine := by
  constructor
  intro p b hp hb
  have e := linear hp.transpose ((Profile.nu_transpose p).trans_lt hb)
  rw [edgeNum,fee,Profile.transpose_transpose,S.E_transpose hp,
    Profile.mu_transpose,Profile.nu_transpose] at e
  linarith only [e]

end BSD.P2.Edges.Opp.Stage

end OAI.NumberTheory.BirchSwinnertonDyer
