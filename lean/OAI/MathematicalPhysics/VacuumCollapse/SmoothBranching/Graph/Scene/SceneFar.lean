module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneFit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Transferring finite past bounds below a tangent station

This supplies input to the `Gauge` argument, for points not
arbitrarily close to the horizon. We have no need of a precise rate.
In shifted windows close to the station, paths ending strictly below
have a uniform bound on their duration, by causal compactness on a
fixed enlarged window. Allow the required gap to shrink as the windows
get better. We need uniformity as follows: as long as that minimal gap is
respected, on any fixed region separated from the graph we still want a
uniform duration bound across *all* windows. These quantifiers are achieved
by a simple diagonal argument (`exists_rate`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter World
open scoped NNReal Topology _root_.ContDiff Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "G" => X → Mat 4 4

private lemma cut {g : G} (hs : ∀ x, Sliced (g x)) {p q : X}
    (hc : (Lor.ofSlice g).Causal (chamber univ) q p)
    {a b : ℝ} (hq : q 0 ≤ a) (hp : p 0 ∈ Icc a b) :
    ∃ r : X, r 0 = a ∧ (Lor.ofSlice g).Causal (chamber (Icc a b)) r p := by
  obtain ⟨c, head, mem, rfl, rfl⟩ := hc
  let hmono : (Lor.ofSlice g).TemporalOn (fun x : X => x 0) (chamber univ) :=
    Lor.temporalOn_ofSlice (fun x _ => hs x)
  have hcont : ContinuousOn (fun t => (c t : X) 0) (Icc 0 1) :=
    (continuous_apply _).comp_continuousOn head.continuousOn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hcont ⟨hq, hp.1⟩
  have sub := Icc_subset_Icc ht.1 (le_refl 1)
  refine ⟨c t, he, (head.mono sub).causal ht.2 ?_⟩
  intro s h
  have h₁ := head.causal_of_le mem h.1 (Icc_subset_Icc ht.1 h.2)
  have h₂ := head.causal_of_le mem h.2 (Icc_subset_Icc (sub h).1 le_rfl)
  exact ⟨⟨he.symm.le.trans (h₁.temporal_le hmono), (h₂.temporal_le hmono).trans hp.2⟩,
    (mem (sub h)).2⟩

private lemma compact (a b : ℝ) : IsCompact (chamber (Icc a b)) :=
  (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_Icc (a := a) (b := b)).prod isCompact_annulus)

private lemma ult {ι : Type} {l : Ultrafilter ι} {a b : ℝ} {p : ι → X}
    (hp : ∀ᶠ i in l, p i ∈ chamber (Icc a b)) :
    ∃ x ∈ chamber (Icc a b), Tendsto p l (𝓝 x) :=
  (compact a b).ultrafilter_le_nhds' (l.map p) hp

private lemma all_ultra {ι : Type} {l : Filter ι} {P : ι → Prop}
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ᶠ i in u, P i) : ∀ᶠ i in l, P i :=
  mem_iff_ultrafilter.mpr h

private lemma pick {ι α : Type} {P : ι → α → Prop} [Nonempty α]
    {l : Filter ι} (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ x : ι → α, ∀ᶠ i in l, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

variable {s : Scene} {k : ℕ} {inner T : ℝ}

private def From (s : Scene) (T ε : ℝ) (f : G) (D : ℝ) :=
  (∀ x, Bichar.Regular f x) →
    ∀ p q : X, (Lor.ofSlice f).Causal (chamber univ) q p →
      p 0 ∈ Icc 0 T → s.Γ.gap p ≤ -ε → p 0 - q 0 ≤ D

private lemma bound [SmoothBranching.Geometry.TubeAPI] {ι : Type} {l : Filter ι} {f : ι → G} {ε : ℝ}
    (hv : s.Valid k inner)
    (hf : ∀ p, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 (s.g p)))
    (hε : 0 < ε) :
    ∃ D, ∀ᶠ i in l, From s T ε (f i) D := by
  suffices ∀ᶠ z in atTop ×ˢ l, From s T ε (f z.2) z.1 from this.curry.exists
  apply all_ultra
  intro u hu
  by_contra! bad
  simp only [From] at bad
  push Not at bad
  let f' (z : ℝ × ι) := f z.2
  have hs : ∀ᶠ z in u, ∀ x, Bichar.Regular (f' z) x := bad.mono fun _ h => h.1
  obtain ⟨p, hp⟩ := pick (bad.mono fun _ h => h.2)
  obtain ⟨q, h⟩ := pick hp
  obtain ⟨x, hx, hpx⟩ := ult (p := p) (h.mono fun _ h => ⟨h.2.1, h.1.right_mem.2⟩)
  have hxg : s.Γ.gap x ≤ -ε :=
    have hxsp : sp x ≠ 0 := rad_pos_iff.mp (rim_pos.trans_le hx.2.1)
    le_of_tendsto ((hv.reg.cd_gap trivial hxsp).continuousAt.tendsto.comp hpx)
      (h.mono fun _ h => h.2.2.1)
  obtain ⟨a, ha⟩ := hv.finitePast_rim x ⟨trivial, hx.2⟩ (hxg.trans_lt (neg_lt_zero.mpr hε))
  obtain ⟨b, hb⟩ := exists_lt (min a 0)
  have fst : Tendsto Prod.fst (u : Filter (ℝ × ι)) (atTop : Filter ℝ) := (tendsto_fst (g := l)).mono_left hu
  have hc : ∀ᶠ z in u, ∃ r : X, r 0 = b ∧
      (Lor.ofSlice (f' z)).Causal (chamber (Icc b T)) r (p z) := by
    filter_upwards [hs, h, fst.eventually (eventually_ge_atTop (T - b))] with z gs hz ht
    obtain ⟨hc, ⟨l, r⟩, _, hd⟩ := hz
    exact cut (fun x => (gs x).sliced) hc (by linarith only [ht, r, hd]) ⟨(lt_min_iff.mp hb).2.le.trans l, r⟩
  obtain ⟨r, hr⟩ := pick hc
  obtain ⟨y, _, hry⟩ := ult (p := r) (hr.mono fun _ h => h.2.left_mem)
  have hy : y 0 ≤ b :=
    le_of_tendsto (((continuous_apply 0).tendsto y).comp hry) (hr.mono fun _ h => h.1.le)
  have hc' : TendstoLocallyUniformlyOn f' s.g u (chamber (Icc b T)) := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z _ => ?_
    have t : Tendsto (fun a => f' a.1 a.2) ((u : Filter (ℝ × ι)) ×ˢ 𝓝 z) (𝓝 (s.g z)) :=
      (hf z).comp ((tendsto_snd.mono_left hu).prodMap tendsto_id)
    exact ((((hv.g_cd.continuous.tendsto z).comp tendsto_snd).prodMk_nhds t).mono_right
      (nhds_le_uniformity _)).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  have hr₀ (z) : Bichar.Regular s.g z := by
    refine ⟨(hv.g_cd.of_le ?_).contDiffAt, Eventually.of_forall hv.sliced⟩
    exact_mod_cast (show 2 ≤ k + 10 by omega)
  have hyc := SmoothBranching.Geometry.TubeAPI.causal_closed (compact _ _) (fun z _ => hr₀ z)
    (hs.mono fun _ h z _ => h z) hc' (hr.mono fun _ h => h.2) hry hpx
  exact (hy.trans_lt (lt_min_iff.mp hb).1).not_ge
    (ha y (hyc.mono (chamber_mono (subset_univ _))))

private lemma diagonal {P : ℕ × ℤ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ i in deep, P i n) (h₀ : ∀ i, P i 0) :
    ∃ N : ℕ × ℤ → ℕ, Tendsto N deep atTop ∧ ∀ i, ∀ n ≤ N i, P i n := by
  classical
  let Q i k := ∀ n ∈ Iic k, P i n
  let d (i : ℕ × ℤ) := max i.1 (-i.2).toNat
  refine ⟨fun i => Nat.findGreatest (Q i) (d i), tendsto_atTop.mpr fun k => ?_, fun i => ?_⟩
  · have hd : Tendsto d deep atTop := deep_eq ▸ tendsto_comap
    have hq : ∀ᶠ i in deep, Q i k :=
      (eventually_all_finite (finite_Iic k)).mpr (fun n _ => h n)
    exact (hq.and (tendsto_atTop.mp hd k)).mono (fun _ h => Nat.le_findGreatest h.2 h.1)
  · exact Nat.findGreatest_spec (Nat.zero_le _) (P := Q i)
      (fun _ h => (Nat.eq_zero_of_le_zero h).symm ▸ h₀ i)

private lemma rate [SmoothBranching.Geometry.TubeAPI] {f : ℕ × ℤ → G}
    (hv : s.Valid k inner)
    (hf : ∀ p, Tendsto (fun z => f z.1 z.2) (deep ×ˢ 𝓝 p) (𝓝 (s.g p))) :
    ∃ η : ℕ × ℤ → ℝ, Tendsto η deep (𝓝 0) ∧
      ∀ ε > 0, ∃ D, ∀ i, From s T (max ε (η i)) (f i) D := by
  let r (n : ℕ) := stop / ((n : ℝ) + 1)
  have hr n : 0 < r n := div_pos stop_pos (by positivity)
  have ht : Tendsto r atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop stop
  choose D hD using fun n => bound (T := T) hv hf (hr n)
  have h₀ (i) : From s T (r 0) (f i) (D 0) := by
    intro _ p q _ _ h
    have he : r 0 = stop := by simp [r]
    have hx : s.Γ.r (RadGraph.base p) < stop := (hv.bounds _ (rad_angle _)).2
    rw [RadGraph.gap, he] at h
    exfalso
    linarith only [rad_nonneg (sp p), hx, h]
  obtain ⟨N, hN, h⟩ := diagonal hD h₀
  refine ⟨_, ht.comp hN, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds he)).exists
  obtain ⟨d, hd⟩ := ((finite_Iic n).image D).bddAbove
  refine ⟨d, fun i hs p q hc hp hg => ?_⟩
  refine le_trans (h i _ (min_le_right n _) hs p q hc hp
    (hg.trans (neg_le_neg ?_))) (hd ⟨_, min_le_left n (N i), rfl⟩)
  rcases le_total n (N i) with h' | h'
  · rw [min_eq_left h']
    exact le_max_of_le_left hn
  · rw [min_eq_right h']
    exact le_max_right ..

private def back (t : ℝ) (p : X) := p - tx t (0 : V 3)

private lemma sp_back (t : ℝ) (p : X) : sp (back t p) = sp p := by
  change sp p - sp (tx t 0) = _
  rw [sp_tx, sub_zero]

private lemma carry [Lor.PathTheory] (t : ℝ) {g f : G} (hs : ∀ x, Sliced (f x))
    (he : ∀ x, ∃ c : ℝ, 0 < c ∧ g x = c • f x) {p q : X}
    (h : (Lor.ofSlice g).Causal (chamber univ) q p) :
    (Lor.ofSlice (fun x => f (tx t 0 + x))).Causal (chamber univ) (back t q) (back t p) := by
  refine h.map (N := flat 4) (F := back t) ?_ ?_ ?_
  · exact fun x hx => ⟨trivial, by rw [sp_back]; exact hx.2⟩
  · intro x _
    rw [cdAt_iff_contDiffAt]
    exact contDiffAt_id.sub contDiffAt_const
  · intro x _ v hc
    have d : Matrix.mulVec (jac (flat 4) (flat 4) (back t) x) v = v := by
      have df : HasFDerivAt (back t) (ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id ..).sub_const _
      rw [jac_mulVec, df.fderiv]
      rfl
    rw [d]
    change (Cone.ofSlice (g x)).causal v at hc
    change (Cone.ofSlice (f (tx t 0 + back t x))).causal v
    obtain ⟨c, hp, hge⟩ := he x
    rw [hge, ((hs x).smul hp).causal_iff, smul_bil,
      ← not_lt, mul_pos_iff_of_pos_left hp, not_lt] at hc
    rw [back, add_sub_cancel, (hs x).causal_iff]
    exact hc

private lemma gap_back (hv : s.Valid k inner) (j : ℤ) (p : X) :
    s.Γ.gap (back (j * s.P) p) = s.Γ.gap p := by
  have e : RadGraph.base p = RadGraph.base (back (j * s.P) p) + j • (s.P, (0 : V 3)) := by
    apply Prod.ext
    · change p 0 = (p 0 - j * s.P) + j • s.P
      rw [zsmul_eq_mul, sub_add_cancel]
    · change angle _ = angle _ + j • (0 : V 3)
      rw [sp_back, smul_zero, add_zero]
  rw [RadGraph.gap, RadGraph.gap, sp_back, e, hv.Γ_period.zsmul j]

variable {o lo : ℝ} {L : ℝ≥0} {gate cap : RadGraph} {gN g : ℕ → G}

public theorem Fit.exists_rate [SmoothBranching.Geometry.TubeAPI] [Lor.PathTheory]
    (h : s.Fit k o T lo L gate cap gN g) (hv : s.Valid k inner)
    (n : ℕ) (hT : T = n * s.P) :
    ∃ η : ℕ × ℤ → ℝ, Tendsto η deep (𝓝 0) ∧
      ∃ D : ℝ → ℝ, ∀ᶠ i in atTop, ∀ ε > 0, ∀ j : ℤ, ∀ p q : X,
        (Lor.ofSlice (g i)).Causal (chamber univ) q p →
        p 0 ∈ Icc (j * T) (j * T + T) →
        s.Γ.gap p ≤ -max ε (η (i, j)) →
        p 0 - q 0 ≤ D ε := by
  classical
  obtain ⟨η, hη, hd⟩ := rate (T := T)
    (f := fun i x => gN i.1 (tx (i.2 * s.P) 0 + x)) hv (fun p => (h.tends p).tendsto)
  choose! D hD using hd
  have hn : n ≠ 0 := by
    intro e
    apply (h.times.1.trans h.times.2).ne'
    rw [hT, e, Nat.cast_zero, zero_mul]
  have mul : Tendsto (fun j : ℤ => j * n) atBot atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_le_atBot b, eventually_le_atBot (0 : ℤ)] with j hj hj0
    exact (mul_le_mul_of_nonpos_left (show (1 : ℤ) ≤ n by omega) hj0).trans
      (by rwa [mul_one])
  refine ⟨_, hη.comp mul.deeper, D, ?_⟩
  filter_upwards [h.cdN, h.slicedN, h.conformal] with i cd hs hc
  intro ε he j p q hp ht hg
  let z := j * (n : ℤ)
  let t := z * s.P
  have e : j * T = t := by simp [hT, t, z, mul_assoc]
  rw [e] at ht
  have time : p 0 - q 0 = back t p 0 - back t q 0 := (sub_sub_sub_cancel_right ..).symm
  rw [time]
  have cd' := cd.of_le (show (2 : ℕ∞ω) ≤ (k + 5 : ℕ) by
    exact_mod_cast (show 2 ≤ k + 5 by omega))
  apply hD ε he (i, z) (fun _ =>
    ⟨(cd'.comp (contDiff_const.add contDiff_id)).contDiffAt,
      Eventually.of_forall fun _ => hs _⟩) _ _ (carry t hs hc hp)
  · exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  · rw [gap_back hv z]
    exact hg

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene
