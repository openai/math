module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.Neb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk

/-!
# Maximum principle with internal holomorphic gates

A harmonic barrier bounds the distance between two W disks after applying a
gate; gate values can vary on double sequences in the disk. The barrier and
the disks themselves are evaluated at standard parts.

* `diskLim` standard part
* `Neb.maximum`

Proof in two steps:
1. transfer `Core.maximum` at common representatives for pairs of
   disks sampled in a single surface solver.
2. stencil approximation of arbitrary disks. No hypothesis on the
   component of gate-transformed points is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

variable {S : World} {A B : Slot} [Live A] [Live B]
variable {p : S.Space A} {q : S.Space B}
variable {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
variable {w v : S.Layout}


section
variable (S)

/-- Inner-ultralimit coordinate. -/
def innerLim (z : ℕ → W.disk) :=
  limUnder (S.e.u : Filter ℕ) (fun i => (z i : ℂ))

/-- Standard part of a double sequence of points of the closed disk. -/
def diskLim (z : ℕ → ℕ → W.disk) :=
  limUnder (deep : Filter ℕ) (fun n => S.innerLim (z n))

private theorem disk_tendsto {U : Ultrafilter ℕ} {f : ℕ → ℂ} (h : ∀ i, f i ∈ W.disk) :
    Tendsto f U (𝓝[W.disk] (limUnder U.toFilter f)) := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (show ∀ᶠ n in U, f n ∈ W.disk from Eventually.of_forall h))
  change Tendsto f U (𝓝 z) at hz
  rw [hz.limUnder_eq]
  exact tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall h⟩

theorem innerLim_tendsto (z : ℕ → W.disk) :
    Tendsto (fun i => (z i : ℂ)) S.e.u (𝓝 (S.innerLim z)) :=
  (disk_tendsto fun i => (z i).property).mono_right nhdsWithin_le_nhds

theorem innerLim_disk (z : ℕ → W.disk) : S.innerLim z ∈ W.disk :=
  Metric.isClosed_closedBall.mem_of_tendsto (S.innerLim_tendsto z)
    (Eventually.of_forall fun i => (z i).property)

theorem diskLim_within (z : ℕ → ℕ → W.disk) :
    Tendsto (fun n => S.innerLim (z n)) deep (𝓝[W.disk] (S.diskLim z)) :=
  disk_tendsto fun _ => S.innerLim_disk _

theorem diskLim_tendsto (z : ℕ → ℕ → W.disk) :
    Tendsto (fun n => S.innerLim (z n)) deep (𝓝 (S.diskLim z)) :=
  (S.diskLim_within z).mono_right nhdsWithin_le_nhds

theorem diskLim_disk (z : ℕ → ℕ → W.disk) : S.diskLim z ∈ W.disk :=
  Metric.isClosed_closedBall.mem_of_tendsto (S.diskLim_tendsto z)
    (Eventually.of_forall fun _ => S.innerLim_disk _)

theorem diskLim_edge {z : ℕ → ℕ → W.disk} (h : ∀ n i, (z n i : ℂ) ∈ W.edge) :
    S.diskLim z ∈ W.edge :=
  Metric.isClosed_sphere.mem_of_tendsto (S.diskLim_tendsto z)
    (Eventually.of_forall fun n => Metric.isClosed_sphere.mem_of_tendsto
      (S.innerLim_tendsto _) (Eventually.of_forall (h n)))

@[simp] theorem innerLim_const (z : W.disk) : S.innerLim (fun _ => z) = z :=
  tendsto_nhds_unique (S.innerLim_tendsto _) tendsto_const_nhds

@[simp] theorem diskLim_const (z : W.disk) : S.diskLim (fun _ _ => z) = z := by
  apply tendsto_nhds_unique (S.diskLim_tendsto _)
  simp only [innerLim_const]
  exact tendsto_const_nhds

end

namespace Neb
open Metric

private theorem sub_lin {f : ℂ → ℝ} {z : ℂ} (hf : SubAt f z) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    SubAt (fun w => a * (f w + b)) z := by
  refine hf.eventually.mono (fun w hw => ⟨continuousAt_const.mul
    (hw.continuousAt.add continuousAt_const), ?_⟩)
  rintro p x hp rfl
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (f ∘ p) y :=
    (hw.comp hp).eventually.mono fun _ hy => hy.continuousAt
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hc
  filter_upwards [hw.testAt.test hp rfl, Ioo_mem_nhdsGT hr] with s hs hs'
  have ct : ContinuousOn (f ∘ p) (sphere x s) :=
    fun _ hy => (h (by rw [mem_sphere.mp hy]; exact hs'.2)).continuousWithinAt
  change _ ≤ Real.circleAverage (a • ((f ∘ p) + fun _ => b)) _ _
  rw [Real.circleAverage_smul, smul_eq_mul, Real.circleAverage_add
    (ct.circleIntegrable hs'.1.le) (continuousOn_const.circleIntegrable hs'.1.le),
    Real.circleAverage_const]
  exact mul_le_mul_of_nonneg_left (by gcongr) ha

private theorem harm_lin {f : ℂ → ℝ} (hf : HarmOn f W.inner)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    HarmOn (fun w => a * (f w + b)) W.inner := by
  refine fun _ hz => ⟨sub_lin (hf _ hz).1 ha b, (sub_lin (hf _ hz).2 ha (-b)).congr ?_⟩
  exact Eventually.of_forall fun _ => by dsimp; ring

variable (g : ℕ → (ℕ → W.disk) → Gate S.e A B)

/-- Distance at double sequences, with gate on the left. -/
def spun (x : ℂ → S.Neb p) (y : ℂ → S.Neb q) (z : ℕ → ℕ → W.disk) :=
  edist ((x (S.diskLim z)).val.act (fun n => g n (z n))) (y (S.diskLim z)).val

private theorem eventually_every {α : Type*} {s : α → Prop} (hex : ∃ a, s a)
    {P : ℕ → α → Prop} (h : ∀ f : ℕ → α, (∀ n, s (f n)) → ∀ᶠ n in deep, P n (f n)) :
    ∀ᶠ n in deep, ∀ a, s a → P n a := by
  have aux (n) : ∃ a, s a ∧ (P n a → ∀ a, s a → P n a) := by
    by_cases ha : ∀ a, s a → P n a
    · exact ⟨_,hex.choose_spec,fun _ => ha⟩
    · push Not at ha
      obtain ⟨a,sa,hna⟩ := ha
      exact ⟨a,sa, fun h => (hna h).elim⟩
  choose f hf sf using aux
  exact (h f hf).mono sf

private theorem le_barrier {x : ENNReal} {b : ℝ}
    (h : ∀ ε > 0, x ≤ ENNReal.ofReal (b + ε)) : x ≤ ENNReal.ofReal b := by
  have t : Tendsto (fun ε => b + ε) (𝓝[>] 0) (𝓝 b) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id (x:=𝓝 (0:ℝ))).const_add b)
      (s := Ioi 0)
  apply ge_of_tendsto (ENNReal.tendsto_ofReal t)
  filter_upwards [self_mem_nhdsWithin] using h

theorem maximum_solve (hg : ∀ n, SpinDisk (g n))
    (H : Config X ι) (x : ι → S.Neb p) (y : ι → S.Neb q)
    {k : ℂ → X} (hk : HolOn k W.disk) (hm : MapsTo k W.disk H.free)
    {h : ℂ → ℝ} (hc : ContinuousOn h W.disk) (hh : HarmOn h W.inner)
    (h0 : ∀ z ∈ W.disk, 0 ≤ h z) :
    let bound z := spun g (W.solve H x ∘ k) (W.solve H y ∘ k) z ≤ ENNReal.ofReal (h (S.diskLim z))
    (∀ z, (∀ n i, (z n i : ℂ) ∈ W.edge) → bound z) → ∀ z, bound z := by
  dsimp only
  intro hb
  obtain ⟨w,a,b,u,t,ha,hb',hu,ht⟩ := stage₂ H H x y
  let g' (n : ℕ) (z : ℕ → W.disk) := (g n z).kron (.refl (w.slot n))
  have hg' (n) : SpinDisk (g' n) := (hg n).kron (.const _)
  let d (n : ℕ) (z : ℕ → W.disk) := S.μ *
    dist ((u (k (S.innerLim z)) n).act (g' n z)) (t (k (S.innerLim z)) n)
  have dt (z) :
      Tendsto (fun n => ENNReal.ofReal (d n (z n))) deep
        (𝓝 (spun g (W.solve H x ∘ k) (W.solve H y ∘ k) z)) := by
    have m : Tendsto (fun n => k (S.innerLim (z n))) deep (𝓝 (k (S.diskLim z))) :=
      (hk _ (S.diskLim_disk z)).continuousAt.tendsto.comp (S.diskLim_tendsto z)
    exact (((liftW H).1.solve_move ha hu m).act (fun n => g n (z n))).edist_lim
      ((liftW H).1.solve_move hb' ht m)
  have rt (z : ℕ → ℕ → W.disk) (ε : ℝ) :
      Tendsto (fun n => ENNReal.ofReal (h (S.innerLim (z n)) + ε)) deep
        (𝓝 (ENNReal.ofReal (h (S.diskLim z) + ε))) :=
    ENNReal.tendsto_ofReal (((hc _ (S.diskLim_disk z)).tendsto.comp (S.diskLim_within z)).add_const ε)
  intro z
  refine le_barrier (fun ε hε => ?_)
  refine le_of_tendsto_of_tendsto (dt z) (rt z ε) ?_
  have ed : ∀ᶠ n in deep, ∀ z : ℕ → W.disk, (∀ i, (z i : ℂ) ∈ W.edge) →
      d n z ≤ h (S.innerLim z) + ε := by
    refine eventually_every ⟨fun _ => ⟨1, by simp [W.disk]⟩, fun _ => by simp [W.edge]⟩ ?_
    intro z hz
    have l := (dt z).eventually_lt (rt z ε) ((hb z hz).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (h0 _ (S.diskLim_disk _)) hε)).mpr
        (lt_add_of_pos_right _ hε)))
    exact l.mono fun _ hn => (lt_of_not_ge fun hn' => hn.not_ge
      (ENNReal.ofReal_le_ofReal hn')).le
  filter_upwards [ed] with n hn
  refine ENNReal.ofReal_le_ofReal ?_

  have m : 0 < √2 / S.μ := div_pos (by positivity) S.μ_pos
  have scale (d r : ℝ) : √2 * d ≤ √2 / S.μ * r ↔ S.μ * d ≤ r := by
    rw [← mul_le_mul_iff_right₀ m (b:=S.μ * d), ← mul_assoc, div_mul_cancel₀ _ S.μ_pos.ne']
  exact (scale ..).mp (Core.maximum (hu n) (ht n) (g' n) (hg' n) hk hm
    (continuousOn_const.mul (hc.add continuousOn_const))
    (harm_lin hh m.le ε) (fun z hz => (scale ..).mpr (hn z hz)) (z n))
/-- Maximum principle for a gate family holomorphic in internal disk points.

Assume distance after the action is bounded by a nonnegative harmonic
barrier at all double sequences of boundary points. Then the bound holds at
all double sequences (in particular stays finite).
-/
theorem maximum (hg : ∀ n, SpinDisk (g n))
    {x : ℂ → S.Neb p} {y : ℂ → S.Neb q}
    (hx : W.IsDisk x) (hy : W.IsDisk y)
    {h : ℂ → ℝ} (hc : ContinuousOn h W.disk) (hh : HarmOn h W.inner)
    (h0 : ∀ z ∈ W.disk, 0 ≤ h z) :
    let bound (z : ℕ → ℕ → W.disk) :=
      edist ((x (S.diskLim z)).val.act (fun n => g n (z n))) (y (S.diskLim z)).val ≤
        ENNReal.ofReal (h (S.diskLim z))
    (∀ z, (∀ n i, (z n i : ℂ) ∈ W.edge) → bound z) → ∀ z, bound z := by
  dsimp only
  intro hb z
  have tx := (W.stencil_tendsto hx.boundary).congr_right hx.extend
  have ty := (W.stencil_tendsto hy.boundary).congr_right hy.extend
  refine le_barrier (fun ε hε => ?_)
  have hh' : HarmOn (fun w => h w + ε) W.inner := by
    simpa using harm_lin hh zero_le_one ε
  have xz := (isometry_val.continuous.tendsto _).comp (tx.tendsto_at (S.diskLim_disk z))
  have yz := (isometry_val.continuous.tendsto _).comp (ty.tendsto_at (S.diskLim_disk z))
  have gz := ((Space.isometry_act (fun n => g n (z n))).continuous.tendsto _).comp xz
  apply le_of_tendsto (gz.edist yz)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp tx _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp ty _ (half_pos hε)] with n hnx hny
  refine maximum_solve g hg (W.stencil n).H (x ∘ (W.stencil n).pick) (y ∘ (W.stencil n).pick)
    (W.stencil n).hol (W.stencil n).clean (hc.add continuousOn_const) hh'
    (fun _ hw => add_nonneg (h0 _ hw) hε.le) ?_ z
  intro w hw
  unfold spun
  have wm := S.diskLim_disk w
  rw [Pi.add_apply, show h (S.diskLim w) + ε = ε/2 + h (S.diskLim w) + ε/2 by ring,
    ENNReal.ofReal_add (add_nonneg (half_pos hε).le (h0 _ wm)) (half_pos hε).le,
    ENNReal.ofReal_add (half_pos hε).le (h0 _ wm)]
  refine (edist_triangle4 ..).trans (add_le_add (add_le_add ?_ (hb w hw)) ?_)
  · rw [Space.edist_act, edist_comm, edist_val, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hnx _ wm).le
  · rw [edist_val, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hny _ wm).le

end Neb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
