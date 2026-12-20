module
public import OAI.NumberTheory.BSD.C10.Query.Waves
public import OAI.NumberTheory.BSD.C10.Query.Orthogonal
public import OAI.NumberTheory.BSD.C10.Query.MomentCriterion
public import OAI.NumberTheory.BSD.C10.Sec.Volumes
public import OAI.NumberTheory.BSD.C09.Derivative.API
import OAI.NumberTheory.BSD.C09.Center.Properties

set_option autoImplicit false
open scoped Quaternion Matrix Matrix.Norms.Frobenius
open Filter Topology

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Query

open C09 Sum QHerm

variable (N : Numerics)

namespace Orthogonal

variable {c : Cfg} {q y : QCol c.A} {m : ℝ} (h : Orthogonal c q y m)

include h

theorem mixedV_update {s : ℝ} (hs : 0 ≤ s) :
    N.mixedV c.bg (c.mat + s • rankOne (c.extendAxis q)) =
      (1 + s*m)^N.a * N.mixedV c.bg c.mat := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  by_cases hp : c.spread.PD
  · obtain ⟨h₁,h₂⟩ := h.upd_data hp hs
    rw [N.mixedV_of_PD _ (by rw [upd_spread, h.upd_pd_iff hs]; exact hp), h₁,
      N.mixedV_of_PD _ (by exact hp), upd_spread, h₂, mul_pow, mul_comm (_ ^ _), mul_assoc]
    rfl
  · rw [N.mixedV_of_not_PD _ (by rw [upd_spread, h.upd_pd_iff hs]; exact hp),
      N.mixedV_of_not_PD _ (by exact hp), mul_zero]

omit h in
theorem mixedV_shot [N.CenterBasic]
    {q : Shot.At c.A} (h : Orthogonal c q.col y m) {d : ℝ} (hd : 0 < d) :
    N.mixedV (q.add c d).bg (q.add c d).mat =
      max 0 (N.a * (d - m)) * N.mixedV c.bg c.mat := by
  by_cases hp : c.spread.PD
  · rw [N.mixedV_of_PD _ (by exact hp), N.mixedV_of_PD _ (by exact hp),
      ← N.V_reindex _ _ (q.vertEquiv c d), q.bg_vertEquiv, h.shot_schur hp hd,
      Edges.aug_zero, aug, scalar_eq_diagonal, N.V_join, N.V_zero_diagonal, Fintype.prod_unique]
    rw [← mul_assoc, mul_comm (_ * _)]
    rfl
  · rw [N.mixedV_of_not_PD _ (by exact hp), N.mixedV_of_not_PD _ (by exact hp), mul_zero]

theorem exists_secant [N.CenterBasic] [N.SpreadBase] {α : Type} {D : α → QHerm c.Axis}
    {x : α → QCol c.Axis} {n : α → ℕ} {L : ℝ} {l : Filter α}
    (hD : Tendsto D l (𝓝 c.mat)) (hx : Tendsto x l (𝓝 (c.extendAxis q)))
    (hn : Tendsto n l atTop)
    (hL : N.a * m * N.mixedV c.bg c.mat < L) :
    ∃ s > (0 : ℝ), ∀ᶠ i in l,
      let E := c.expanded N.a (n i) (D i)
      (N.V (c.bg.join 0) (E + s • rankOne (c.expandCol N.a (n i) (x i))) -
        N.V (c.bg.join 0) E) / s < L := by
  let v (i : α) (s : ℝ) :=
    N.V (c.bg.join 0) (c.expanded N.a (n i) (D i + s • rankOne (x i)))
  have hv s (hs : 0 ≤ s) :
      Tendsto (fun i => v i s) l (𝓝 ((1+s*m)^N.a * N.mixedV c.bg c.mat)) := by
    rw [← h.mixedV_update N hs]
    exact c.V_expanded_tendsto N c.bg
      (hD.add (tendsto_const_nhds.smul ((continuous_rankOne.tendsto _).comp hx))) hn
  simpa only [v, zero_smul, add_zero, Config.expanded_add_rankOne] using exists_secant_lt hv hL

end Orthogonal

/-- Forward secants control loss, even at arbitrarily large width. -/
theorem loss_eventually
    [N.Basic] [N.CenterBasic] [N.CenterLarge] [N.Varies]
    {ι α : Type} [Fintype ι] {l : Filter α}
    {ord : ι ⊕ Unit → ℕ} {A : α → WGraph ι} {k : α → ι → ℝ}
    {D : QHerm ι} {x : QCol ι} {p : α → ι → WaveSum} {B : WGraph ι}
    (h : N.Centering l ord (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) 0) (N.aug D x 0))
    {s L : ℝ} (hs : 0 < s)
    (hv : (N.V B (D + s • rankOne x) - N.V B D) / s < L) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → N.loss (B + A n) (k n) (p n) t ∈ Set.Icc 0 L := by
  classical
  let sec (E : QHerm ι) := (N.V B (E + s • rankOne x) - N.V B E) / s
  let M (ε : ℝ) := D + diagonal (fun _ => ε)
  have hM : Continuous M :=
    continuous_const.add (continuous_diagonal.comp (continuous_pi fun _ => continuous_id))
  have hc : Continuous (sec ∘ M) :=
    ((((N.V_continuous B).comp (hM.add continuous_const)).sub
      ((N.V_continuous B).comp hM)).div_const _)
  have h0 : M 0 = D := by change D + diagonal 0 = D; simp
  have ht : Tendsto (sec ∘ M) (𝓝[>] 0) (𝓝 (sec D)) := by
    rw [← h0]
    exact hc.continuousWithinAt
  obtain ⟨ε,hε,hb⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (show sec D < L from hv)))).exists
  have hR : N.R B (M ε) x < L := by
    refine lt_of_le_of_lt ?_ (show sec (M ε) < L from hb)
    unfold sec
    rw [le_div_iff₀ hs, mul_comm _ s]
    exact (N.R_secant B (M ε) x hs.le).1
  filter_upwards [N.loss_eventually_lt B h hε hR] with n hn
  exact fun t ht => ⟨N.loss_nonneg _ _ _ ht, (hn t).le⟩

end OAI.NumberTheory.BSD.C10.Query

namespace OAI.NumberTheory.BSD.C10.Shot.At

open C09 Query

variable (N : Numerics) (c : Cfg) (q : At c.A)

/-- Shot column at fixed clone count. -/
def fixed (n : ℕ) : QCol c.Axis :=
  c.extendAxis (.ofFun fun j => (q.atom j).fixQ n)

theorem tendsto_fixed : Tendsto (q.fixed c) free (𝓝 (c.extendAxis q.col)) := by
  refine tendsto_pi_nhds.mpr ?_
  rintro (_ | j | _) <;> apply tendsto_pi_nhds.mpr <;> intro u
  · exact tendsto_const_nhds
  · change Tendsto (q.atom j).fixQ free (𝓝 (q.col j u))
    rw [q.col_apply]
    exact (q.atom j).tendsto_fixQ
  · exact tendsto_const_nhds

theorem tendsto_incoming (a n : ℕ) (z : c.NodeAll (n+1)) :
    Tendsto (fun w => (q.incoming c (n,w) z).q) free
      (𝓝 (c.expandCol a (n+1) (q.fixed c n) z ())) ∧
    Tendsto (fun w => (q.incoming c (n,w) z).err) free (𝓝 0) ∧
    Tendsto (fun w => (q.incoming c (n,w) z).mass) free (𝓝 0) := by
  rw [Config.expandCol_apply]
  cases z using Config.viaRec with
  | viaNode x =>
    have h : q.fixed c n (c.axisOfNode (c.viaNode x)) () = 0 := by cases x <;> rfl
    simp [incoming, h]
  | viaAnc y =>
    rw [Config.viaAnc_apply, Config.expandFactor_anc]
    exact (q.atom y.1).tendsto_wave n

theorem reduced_centering (n : ℕ) :
    N.Centering free (c.level (n := n+1))
      (fun w => c.rays N.a (n,w)) (fun w => q.reduced c N.a (n,w)) (c.centered N.a n) :=
  { c.centering N n with
    width z := by
      simpa only [reduced, sub_zero] using
        ((c.centering N n).width z).sub (q.tendsto_incoming c N.a n z).2.2 }

/-- Comparison volume after removing the shot. -/
def reducedVol (i : Ind) := N.vol (c.graph N.a i) (q.reduced c N.a i)

theorem reducedVol_tendsto [N.CenterBasic] [N.CenterLimit] [N.SpreadBase] :
    Tendsto (q.reducedVol N c) indFilter (𝓝 (N.mixedV c.bg c.mat)) :=
  tendsto_indFilter (fun n => N.V_tendsto (c.bg.join 0) (q.reduced_centering N c n))
    (c.secVol_outer N)

theorem probe_centering (n : ℕ) :
    N.Centering free (Sum.elim (c.level (n := n+1)) (fun _ => 2))
      (fun w => (c.rays N.a (n,w)).aug (star (q.incoming c (n,w))))
      (fun w => Sum.elim (q.reduced c N.a (n,w)) 0)
      (N.aug (c.centered N.a n) (c.expandCol N.a (n+1) (q.fixed c n)) 0) := by
  have h := q.tendsto_incoming c N.a n
  apply (q.reduced_centering N c n).withProbe 0
  · intro z
    simp only [Pi.star_apply, WaveSum.q_star]
    exact (h z).1.star
  · intro z
    simp only [Pi.star_apply, WaveSum.err_star]
    exact (h z).2.1
  · intro z _
    simp only [Pi.star_apply, WaveSum.comass_star]
    exact (h z).2.2
  · intro z hz
    cases z using Config.viaRec <;> simp at hz

theorem reduced_loss [N.Basic] (i : Ind) {d : ℝ} (hd : 0 < d) :
    N.a * d * q.reducedVol N c i - (q.add c d).secVol N i =
      N.loss (c.graph N.a i) (q.reduced c N.a i) (star (q.incoming c i)) (N.a*d) := by
  rw [Config.secVol, ← N.vol_reindex _ _ (q.nodeEquiv c d _), graph_nodeEquiv,
    q.eff_nodeEquiv c hd]
  rfl

variable [N.Basic] [N.CenterBasic] [N.CenterLarge] [N.SpreadBase] [N.Varies]
variable {c q} {y : QCol c.A} {m : ℝ} (h : Orthogonal c q.col y m)

include h

theorem loss_eventually {L : ℝ} (hL : N.a * m * N.mixedV c.bg c.mat < L) :
    ∀ᶠ i in indFilter, ∀ d, 0 < d →
      N.a * d * q.reducedVol N c i - (q.add c d).secVol N i ∈ Set.Icc 0 L := by
  obtain ⟨s,hs,hv⟩ := h.exists_secant N c.tendsto_matFix (q.tendsto_fixed c)
    tendsto_spanN hL
  rw [eventually_indFilter]
  filter_upwards [hv] with n hn
  filter_upwards [Query.loss_eventually N (q.probe_centering N c n) hs hn] with w hw d hd
  rw [q.reduced_loss N c _ hd]
  exact hw _ (mul_nonneg N.a_pos.le hd.le)

/-- Apply `Query.moment_criterion` to shot mask volumes.
Here `hw` assumes the exact mask equality on empty penalties. -/
theorem moment_criterion [N.CenterLimit]
    {W : Ind → ℝ → ℝ} {l d : Ind → ℝ}
    (h0 : ∀ i, 0 ≤ 2 * W i 0 - d i)
    (hmono : ∀ i, Monotone (W i))
    (hd : ∀ i, Tendsto (fun t => W i t - t*l i) atTop (𝓝 (d i)))
    (hw : ∀ i r, 0 < r → W i (N.a*r - N.a*m) = (q.add c r).secVol N i) :
    Tendsto l indFilter (𝓝 (N.mixedV c.bg c.mat)) ∧
      Tendsto (fun i => 2 * W i 0 - d i) indFilter (𝓝 0) := by
  let r (t : ℝ) := (t + N.a*m)/N.a
  have pos {t} (ht : 0 < t) : 0 < r t :=
    div_pos (add_pos_of_pos_of_nonneg ht (mul_nonneg N.a_pos.le h.nonneg)) N.a_pos
  have hr t : N.a * r t = t + N.a*m := mul_div_cancel₀ _ N.a_pos.ne'
  refine Query.moment_criterion (M := N.a*m) h0 hmono hd ?_ (q.reducedVol_tendsto N c) ?_
  · intro t ht
    have hv := (q.add c (r t)).secVol_tendsto N
    rw [h.mixedV_shot N (pos ht), mul_sub, hr, add_sub_cancel_right, max_eq_right ht.le] at hv
    refine hv.congr fun i => ?_
    rw [← hw i _ (pos ht), hr, add_sub_cancel_right]
  · intro L hL
    filter_upwards [q.loss_eventually N h hL] with i hi
    filter_upwards [eventually_gt_atTop 0] with t ht
    specialize hi _ (pos ht)
    rw [← hw i _ (pos ht), hr, add_sub_cancel_right] at hi
    exact hi

end OAI.NumberTheory.BSD.C10.Shot.At
