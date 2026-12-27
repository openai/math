module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.NebStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Moving
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk

/-!
# Transferring kernels to stabilized W spaces

Bottom-limit argument.
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

variable {S : World} {A B : Slot} [Live A] [Live B]
variable {p : S.Space A} {q : S.Space B}
variable {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
variable {w v : S.Layout}

namespace Neb
namespace Limit
open Layout

variable {x : ι → S.Neb p} {a : ι → w.Shot A} (H : Config X ι)

/-! ### Cost -/

theorem fee_lim (ha : ∀ i, (x i).val.Rep w (a i)) :
    ∃ j, Tendsto (w.fee H a) deep (𝓝 j) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨D,hD⟩ := rep_bound ha (fun _ => ha i)
  obtain ⟨C,δ,r⟩ := (mezz.works H).regular
  have h : ∀ᶠ n in deep, w.fee H a n ∈ Icc 0 (C * D * D) :=
    hD.mono fun _ hd => ⟨Core.fee_nonneg .., Core.fee_le r _ _ hd⟩
  obtain ⟨j,_,hj⟩ := isCompact_Icc.ultrafilter_le_nhds (deep.map (w.fee H a))
    (le_principal_iff.mpr h)
  exact ⟨j,hj⟩

omit [Nonempty ι] in
theorem close_reps (ha : ∀ i, (x i).val.Rep w (a i))
    {b : ι → w.Shot A} (hb : ∀ i, (x i).val.Rep w (b i)) :
    ∃ d : ℕ → ℝ, Tendsto d deep (𝓝 0) ∧ ∀ n i, dist (a i n) (b i n) ≤ d n := by
  let := Fintype.ofFinite ι
  refine ⟨fun n => ∑ i, dist (a i n) (b i n), ?_,
    fun n i => Finset.single_le_sum (f:=fun i => dist (a i n) (b i n)) (fun _ _ => dist_nonneg) (Finset.mem_univ i)⟩
  simpa using tendsto_finsetSum Finset.univ (fun i _ => ((ha i).close_iff _).mpr (hb i))

theorem fee_congr (ha : ∀ i, (x i).val.Rep w (a i))
    {b : ι → w.Shot A} (hb : ∀ i, (x i).val.Rep w (b i)) :
    Tendsto (fun n => w.fee H b n - w.fee H a n) deep (𝓝 0) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨D,hD⟩ := rep_bound ha (fun _ => ha i)
  obtain ⟨E,hE⟩ := rep_bound hb (fun _ => ha i)
  obtain ⟨d,dt,hd⟩ := close_reps ha hb
  obtain ⟨C,δ,r⟩ := (mezz.works H).regular
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero' (g:=fun n => C * max D E * d n) (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ (by simpa using dt.const_mul (C * max D E))
  filter_upwards [hD, hE] with n hn hn'
  exact Core.fee_lip r _ _ _ _ _ (fun i => le_sup_of_le_left (hn i)) (fun i => le_sup_of_le_right (hn' i)) (hd n)

theorem exists_cost (x : ι → S.Neb p) :
    ∃ j, ∀ (w : S.Layout) (a : ι → w.Shot A),
      (∀ i, (x i).val.Rep w (a i)) →
      Tendsto (fun n => S.μ ^ 2 * w.fee H a n) deep (𝓝 j) := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  obtain ⟨j,hj⟩ := fee_lim H ha
  refine ⟨S.μ ^ 2 * j, fun v b hb => Tendsto.const_mul _ ?_⟩
  have h := fee_congr H (fun i => (ha i).pad v) (fun i => (hb i).pad' w)
  simp only [fee_pad, fee_pad'] at h
  simpa using h.add hj

/-! ### Solver -/

variable {H} {u : X → w.Shot A}

theorem pump_congr (ha : ∀ i, (x i).val.Rep w (a i)) (hu : w.Pump H a u)
    {b : ι → v.Shot A} {t}
    (hb : ∀ i, (x i).val.Rep v (b i)) (ht : v.Pump H b t)
    (z : X) :
    Tendsto (w.cross v (u z) (t z)) deep (𝓝 0) := by
  obtain ⟨d,dt,hd⟩ := close_reps (fun i => (ha i).pad v) (fun i => (hb i).pad' w)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hu.pad v n).bound (ht.pad' w n) (hd n) z)
    dt

theorem exists_solver_point (H : Config X ι) (x : ι → S.Neb p) (z : X) :
    ∃ y : S.Neb p, ∀ (w : S.Layout) (a : ι → w.Shot A) u,
      (∀ i, (x i).val.Rep w (a i)) → w.Pump H a u → y.val.Rep w (u z) := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  have calm : w.Calm (u z) := pump_congr ha hu ha hu z
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨D,hD⟩ := rep_bound (fun _ => ha i) ha
  obtain ⟨y,hy,_⟩ := (ha i).ofBound calm (S.μ * D) (hD.mono fun n hd =>
    mul_le_mul_of_nonneg_left ((Core.Flow.const ..).bound (hu n) hd z) S.μ_pos.le)
  exact ⟨y, fun _ _ _ hb ht => (hy.cross_iff _ _).mp (pump_congr ha hu hb ht z)⟩

theorem exists_transfer (H : Config X ι) : ∃ k : W.Solver (S.Neb p) H, Transfer k := by
  choose j hj using exists_cost (p:=p) H
  choose solve hs using exists_solver_point (p:=p) H
  have hd (x : ι → S.Neb p) (i : ι) (z : X) (hz : z ∈ (H.hole i).disk) :
      solve x z = x i := by
    obtain ⟨w,a,u,ha,hu⟩ := stage H x
    exact Neb.ext ((hs x z w a u ha hu).uniq (by rw [hu.disk i hz]; exact ha i))

  have hc (x : S.Neb p) : solve (fun _ => x) = fun _ => x := by
    obtain ⟨w,a,ha⟩ := x.val.represented
    exact funext fun z => Neb.ext ((hs _ z w _ _ (fun _ => ha) (.const H a)).uniq ha)
  have hc' (x : S.Neb p) : j (fun _ => x) = 0 := by
    obtain ⟨w,a,ha⟩ := x.val.represented
    apply tendsto_nhds_unique (hj _ w _ (fun _ => ha))
    simp only [Layout.fee, Core.fee_const, mul_zero]
    exact tendsto_const_nhds
  exact ⟨⟨solve,j,hd,hc,hc'⟩,hj _ _ _,fun ha hu z => hs _ z _ _ _ ha hu⟩

variable {k : W.Solver (S.Neb p) H}

theorem insertion (hk : Transfer k)
    {κ : Type} [Finite κ] [Nonempty κ] (i : κ ↪ ι)
    {b : W.Solver (S.Neb p) (H.reindex i)} (hb : Transfer b)
    (x : ι → S.Neb p) :
    b.j (x ∘ i) ≤ k.j x := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  apply le_of_tendsto_of_tendsto' (hb.j_lim (fun j => ha (i j))) (hk.j_lim ha)
  exact fun n => mul_le_mul_of_nonneg_left (Core.fee_insertion H i (fun j => a j n)) (sq_nonneg _)

/-! ### Quantitative regularity -/

theorem lip (hk : Transfer k) {C δ : ℝ} (hr : mezz.Regular H C δ)
    (x : ι → S.Neb p) (o : S.Neb p) (D : ℝ) (hx : ∀ i, dist (x i) o ≤ D)
    (s t : X) :
    dist (k.solve x s) (k.solve x t) ≤ C * D * dist s t := by
  obtain ⟨w,a,b,u,ha,hb,hu⟩ := stage_more H x (fun _ : Unit => o)
  have h : Tendsto (fun d => C * d * dist s t) (𝓝[>] D) (𝓝 (C * D * dist s t)) :=
    (by fun_prop : ContinuousWithinAt _ _ _)
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have he := rep_bound_of ha (fun _ => hb ()) (fun i => (hx i).trans_lt hd)
  apply le_of_tendsto ((hk.solve_rep ha hu s).dist_lim (hk.solve_rep ha hu t))
  filter_upwards [he] with n hn
  refine (mul_le_mul_of_nonneg_left ((hu n).lip hr _ hn s t) S.μ_pos.le).trans ?_
  have := S.μ_pos.ne'
  apply le_of_eq
  field_simp

private theorem continuous_flow (hu : w.Pump H a u) (n) :
    Continuous (fun z => u z n) := by
  obtain ⟨C,δ,r⟩ := (mezz.works H).regular
  obtain ⟨D,hd⟩ := (finite_range (fun i => dist (a i n) 0)).bddAbove
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_id (x:=𝓝 z)).dist (tendsto_const_nhds (x:=z))
  have g : Tendsto (fun y => C * D * dist y z) (𝓝 z) (𝓝 0) := by
    simpa using h.const_mul (C * D)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => (hu n).lip r 0 (fun i => hd (mem_range_self i)) y z) g

open Metric

theorem frozen_lim (hk : Transfer k)
    {y : ι → S.Neb p} {b : ι → w.Shot A}
    (ha : ∀ i, (x i).val.Rep w (a i)) (hb : ∀ i, (y i).val.Rep w (b i))
    (hu : w.Pump H a u) {t} (ht : H.Room (Real.exp t))
    (i : ι) :
    Tendsto (fun n => S.μ ^ 2 *
        W.frozen H (fun j => a j n) (fun j => b j n) (fun z => u z n) t i)
      deep (𝓝 (W.frozen H x y (k.solve x) t i)) := by
  let s := sphere (0 : ℂ) (Real.exp t)
  let f (z : ℂ) := (H.hole i).map z
  have cf : ContinuousOn f s :=
    (H.hole i).map.continuousOn.mono (sphere_subset_closedBall.trans (ht.domain i))

  let F (n : ℕ) (z : ℂ) := dist (b i n) (u (f z) n) ^ 2 - dist (a i n) (u (f z) n) ^ 2
  have P : Passes (fun n => (S.μ ^ 2) • F n)
      (fun z => dist (y i) (k.solve x (f z)) ^ 2 - dist (x i) (k.solve x (f z)) ^ 2)
      deep s := by
    intro z hz g hg
    have rep := hk.solve_move ha hu ((cf z hz).tendsto.comp hg)
    simp only [Pi.smul_apply, smul_eq_mul, F, mul_sub, ← mul_pow]
    exact (((hb i).dist_lim rep).pow 2).sub (((ha i).dist_lim rep).pow 2)
  have c (n) : ContinuousOn ((S.μ ^ 2) • F n) s :=
    continuousOn_const.smul ((((continuous_const.dist (continuous_flow hu n)).pow _).sub
      ((continuous_const.dist (continuous_flow hu n)).pow _)).comp_continuousOn cf)
  have m := P.disk_mean ⟨id,deep_le⟩ (Real.exp_pos t).le (Eventually.of_forall c)
  simpa only [Real.circleAverage_smul, smul_eq_mul, W.frozen,
    mul_left_comm (S.μ ^ 2) (π / t)] using m.const_mul (π / t)

theorem regular (hk : Transfer k) {C δ} (hr : mezz.Regular H C δ) :
    k.Regular C δ := by
  refine ⟨hr.c_pos,hr.pos,hr.room,lip hk hr,?_⟩
  intro x y o D d hx hy hd t ht
  have rt := hr.room.mono (Real.exp_le_exp.mpr ht.2.le)
  let err (d D : ℝ) := C * (d * D * t + d^2 / t)
  have ht0 : t ≠ 0 := ht.1.ne'
  have e : Tendsto (fun r => err (d+r) (D+r)) (𝓝[>] 0) (𝓝 (err d D)) := by
    have h : Continuous (fun r => err (d+r) (D+r)) := by unfold err; fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  refine ge_of_tendsto (e.const_add _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  obtain ⟨w,a,c,u,ha,hc,hu⟩ := stage_more H x (Option.elim · o y)
  let b i := c (some i)
  have hb (i) : (y i).val.Rep w (b i) := hc (some i)
  have ho : o.val.Rep w (c none) := hc none
  have ah := rep_bound_of ha (fun _ => ho) (fun i => (hx i).trans_lt (lt_add_of_pos_right _ hr'))
  have bh := rep_bound_of hb (fun _ => ho) (fun i => (hy i).trans_lt (lt_add_of_pos_right _ hr'))
  have dh := rep_bound_of ha hb (fun i => (hd i).trans_lt (lt_add_of_pos_right _ hr'))
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  refine le_of_tendsto_of_tendsto ((hk.j_lim hb).sub (hk.j_lim ha))
    ((tendsto_finsetSum _ (fun i _ => frozen_lim hk ha hb hu rt i)).add_const _) ?_
  filter_upwards [ah,bh,dh] with n ah' bh' dh'
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((hu n).cost hr _ _ _ _ ah' bh' dh' t ht)
    (sq_nonneg S.μ)).trans ?_
  rw [mul_add, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine add_le_add le_rfl (le_of_eq ?_)
  have := S.μ_pos.ne'
  unfold err
  field_simp

/-! ### Subharmonicity -/

private theorem sub_lim
    {Z : Type} [MetricSpace Z] [Surface Z]
    {F : ℕ → Z → ℝ} {f : Z → ℝ} {s : Set Z} (hs : IsOpen s)
    (h : ∀ n, SubOn (F n) s) {c : ℝ} (hc : 0 ≤ c)
    (P : Passes (fun n z => c * F n z) f deep s) :
    SubOn f s := by
  exact subOn_of_limit hs (Eventually.of_forall fun i => (h i).mul hc) (P.locally_uniform ⟨id,deep_le⟩)

variable {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y] [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ]
variable {G : Config Y κ} {b : W.Solver (S.Neb p) G}

theorem jensen (hk : Transfer k) (hb : Transfer b)
    (x : ι → κ → S.Neb p) :
    SubOn (fun z => k.j (fun i => b.solve (x i) z)) G.free := by
  obtain ⟨w,a,u,ha,hu⟩ := stage_many G x
  refine sub_lim G.open_free
    (fun n => Core.fee_sub H (fun i => hu i n)) (sq_nonneg S.μ) ?_
  intro z _ t ht
  exact hk.j_lim (fun i => hb.solve_move (ha i) (hu i) (ht.mono_right nhdsWithin_le_nhds))

theorem comparison (hk : Transfer k) (hb : Transfer b)
    (x : ι → S.Neb p) (y : κ → S.Neb p)
    (f : ℂ → X) (g : ℂ → Y) (z : ℂ)
    (hf : HolAt f z) (hf' : f z ∈ H.free) (hg : HolAt g z) (hg' : g z ∈ G.free) :
    SubAt (fun t => dist (k.solve x (f t)) (b.solve y (g t))) z := by
  obtain ⟨w,a,c,u,t,ha,hc,hu,ht⟩ := stage₂ H G x y
  have m : ∀ᶠ ζ in 𝓝 z, HolAt f ζ ∧ f ζ ∈ H.free ∧ HolAt g ζ ∧ g ζ ∈ G.free :=
    hf.eventually.and ((hf.continuousAt.eventually (H.open_free.mem_nhds hf')).and
      (hg.eventually.and (hg.continuousAt.eventually (G.open_free.mem_nhds hg'))))
  obtain ⟨s,m,hs,hz⟩ := _root_.eventually_nhds_iff.mp m
  refine sub_lim hs (F:=fun n ζ => dist (u (f ζ) n) (t (g ζ) n))
    (fun n ζ hζ => ?_) S.μ_pos.le ?_ z hz
  · obtain ⟨hf,hf',hg,hg'⟩ := m ζ hζ
    exact (hu n).comparison (ht n) f g ζ hf hf' hg hg'
  intro ζ hζ j hj
  obtain ⟨hf,_,hg,_⟩ := m ζ hζ
  have lj := hj.mono_right nhdsWithin_le_nhds
  exact (hk.solve_move ha hu (hf.continuousAt.tendsto.comp lj)).dist_lim
    (hb.solve_move hc ht (hg.continuousAt.tendsto.comp lj))

def solver (H : Config X ι) : W.Solver (S.Neb p) H :=
  (exists_transfer H).choose

theorem ok (H : Config X ι) : Transfer (solver (p:=p) H) :=
  (exists_transfer H).choose_spec

abbrev instanceW : WSpace (S.Neb p) where
  solver := solver
  regular H := by
    obtain ⟨C,δ,r⟩ := (mezz.works H).regular
    exact ⟨_,_,regular (ok H) r⟩
  insertion H _ _ _ i := insertion (ok H) i (ok _)
  comparison H _ _ _ _ _ _ _ _ _ G := comparison (ok H) (ok G)
  jensen H _ _ _ _ _ _ _ _ _ G := jensen (ok H) (ok G)

end Limit

public theorem readyW_limit (p : S.Space A) : ReadyW p := by
  let : WSpace (S.Neb p) := Limit.instanceW
  exact ⟨inferInstance, fun H => ⟨Limit.ok H, fun _ _ => Limit.regular (Limit.ok H)⟩⟩

end Neb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
