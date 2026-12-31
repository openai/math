module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.RollBurner
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalBaseE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Finishing the expansion chamber repair

To get from `Spins` to `Turns`: once we have the repair to time
zero with decay in the long stretch, we can coast to any fixed end
time by ordinary continuous dependence. This also respects the pitch
identity, so we have continuity in families (without obstacle).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter EAlg Ha PDE
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {z : V 4} {g h : Glass} {s : Side} {k : ℕ} {a t r : ℝ}

variable {n : ℕ∞ω}
namespace Burner

variable {v : Ground (Ten ℝ)}
variable {b : Burner}

/-! ## Coasting from a start -/

private structure Coast (b : Burner) (m : ℕ) (σ δ B : ℝ)
    (g : Glass) (v : Ground (Ten ℝ)) (h : Glass) : Prop where
  seam (z : V 4) : z ∈ b.side.work B → z 0 = 0 → h =ᶠ[𝓝 z] update g v
  cd (z : V 4) : z ∈ b.side.work B → 0 ≤ z 0 → ContDiffAt ℝ m h z
  sliced (z : V 4) : z ∈ b.side.work B → 0 ≤ z 0 → ∀ᶠ x in 𝓝 z, Sliced (h x)
  gain (z : V 4) : z ∈ b.side.work B → 0 ≤ z 0 → jnorm m (h - g) z ≤ δ * δ
  rim (z : V 4) : z ∈ b.side.work B → 0 ≤ z 0 → b.side.dist z ≤ σ / 8 → h =ᶠ[𝓝 z] g
  stop (z : V 4) : z ∈ b.side.work B → 0 < z 0 → R z = 0.19 → Rises (h z) (fderiv ℝ R z)
  solves (z : V 4) : z ∈ b.side.work B → 0 ≤ z 0 → Ein.FΛ 0 (b.retune g) (phys h) =ᶠ[𝓝 z] 0

private def stitch (g : Glass) (v : Ground (Ten ℝ)) (h : Glass) : Glass :=
  fun x => if x 0 ≤ 0 then update g v x else h x

variable {m : ℕ} {σ δ B : ℝ}

private theorem Coast.left (e : Coast b m σ δ B g v h)
    (hz : z ∈ b.side.work B) (ht : z 0 ≤ 0) :
    stitch g v h =ᶠ[𝓝 z] update g v := by
  rcases ht.lt_or_eq with ht|ht
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)] with x hx
    exact ite_eq_left (le_of_lt hx)
  · filter_upwards [e.seam z hz ht] with x hx
    simp only [stitch, hx, ite_self]

private theorem Coast.right (e : Coast b m σ δ B g v h)
    (hz : z ∈ b.side.work B) (ht : 0 ≤ z 0) :
    stitch g v h =ᶠ[𝓝 z] h := by
  rcases ht.lt_or_eq with ht|ht
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)] with x hx
    exact ite_eq_right (not_le_of_gt hx)
  · exact (e.left hz ht.ge).trans (e.seam z hz ht.symm).symm

variable {P lag : ℝ} {g₀ : Glass} {obstacle : Set (V 4)} {ρ : ℝ → ℝ}

private theorem Coast.vacuum [Ein.Evolution]
    (q : b.Ready m g₀ obstacle P) (hm : 3 ≤ m)
    (hg : Geometry b.side (input m) g) (hσ : 0 < σ) (hB : 0 ≤ B)
    (s : b.Starts m obstacle ρ σ δ lag a g v) (e : Coast b m σ δ B g v h)
    {K : Set (V 4)} (hK : IsClosed K)
    (hp : ∀ z ∈ K ∩ b.side.work B, z ∉ obstacle ∧ PastStep (stitch g v h) K z)
    (hz : z ∈ K ∩ b.side.work B) :
    Vac (stitch g v h) z ∧ b.pitch (stitch g v h) z = b.pitch g z := by
  obtain ⟨pad,d⟩ := q.conducts
  let S := b.retune g
  have sub : K ∩ b.side.work 0 ⊆ K ∩ b.side.work B := fun _ h =>
    ⟨h.1, h.2.1.trans hB, h.2.2⟩
  have left := s.secure K hK (fun x hx =>
    (hp x (sub hx)).imp_right fun h => h.congr (e.left (sub hx).2 hx.2.1).eq_of_nhds)
  rcases le_total (z 0) 0 with ht|ht
  · obtain ⟨vac,pitch⟩ := left z ⟨hz.1, ht, hz.2.2⟩
    exact ⟨vac.congr (e.left hz.2 ht),
      ((d.pitch_congr (e.left hz.2 ht) (fun _ _ ht => ite_eq_left ht.le)).trans pitch).eq_of_nhds⟩
  · refine (propagate (g := h) (S := S) hK ?_ (fun _ hx ht =>
      (hp _ hx).2.congr (e.right hx.2 ht.le).eq_of_nhds)
      (fun _ hx => e.stop _ hx.2) (fun _ hx => e.solves _ hx.2)
      ?_ hz ht).imp (fun h => h.congr (e.right hz.2 ht)) ?_
    · intro z hz ht
      refine ⟨retune_cd (q.regular.localS.cd.contDiffAt.of_le ?_)
          (hg.cd.contDiffAt.of_le ?_) (hg.sliced z (Side.work_buffer hz.2)),
        (phys_cd (e.cd z hz.2 ht)).of_le ?_,
        (e.sliced z hz.2 ht).mono fun _ hs => phys_slice.mpr hs⟩
      · rw [WithTop.coe_natCast]; norm_cast; omega
      · unfold input; norm_cast; omega
      · exact_mod_cast hm
    · rintro x hx ht (h|h)
      · filter_upwards [((d.pitch_late _ ht).symm.trans
          (left x ⟨hx.1, h.le, hx.2.2⟩).2).trans (d.pitch_late _ ht),
          (phys_congr (e.seam x hx.2 h)).eventually_nhds] with y hy he
        exact (Ein.C_congr .rfl he).trans (C_of_retune_eq hy)
      · filter_upwards [(phys_congr (e.rim x hx.2 ht (h.trans_le (by positivity)))).eventually_nhds]
          with y he
        exact (Ein.C_congr .rfl he).trans (congrFun (retune_C b g) y)
    · intro hc
      rw [(d.pitch_late _ ht).eq_of_nhds, (d.pitch_late _ ht).eq_of_nhds,
        (retune_congr (e.right hz.2 ht)).eq_of_nhds]
      exact retune_eq_of_C hc.eq_of_nhds retune_snd

private theorem finish [Ein.Evolution] {C : ℝ}
    (q : b.Ready m g₀ obstacle P) (hm : 3 ≤ m)
    (hg : Geometry b.side (input m) g) (hσ : 0 < σ)
    (ha : a - lag ≤ 0) (hB : 0 ≤ B) (hδ : 0 < δ) (hd : δ ≤ C)
    (hρ : ∀ t, ρ t ∈ Icc 0 C)
    (s : b.Starts m obstacle ρ σ δ lag a g v) (e : Coast b m σ δ B g v h) :
    ∃ h, Corrected b.side m obstacle C lag ρ σ δ B a g h ∧
      (obstacle = ∅ → b.Controlled B g h) := by
  have sub : ∀ z ∈ b.side.work B, z 0 ≤ 0 → z ∈ b.side.work 0 :=
    fun _ hz ht => ⟨ht, hz.2⟩
  have neg (z) (hz : z ∈ b.side.work B) (ht : z 0 ≤ 0) :
      jnorm m (stitch g v h - g) z ≤ ρ (z 0 - a) * δ := by
    rw [jnorm_congr ((e.left hz ht).sub (.refl _ g))]
    exact s.gain z (sub z hz ht)
  have pos (z) (hz : z ∈ b.side.work B) (ht : 0 ≤ z 0) :
      jnorm m (stitch g v h - g) z ≤ δ * δ := by
    rw [jnorm_congr ((e.right hz ht).sub (.refl _ g))]
    exact e.gain z hz ht
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, fun _ hK hp _ hz =>
    (e.vacuum q hm hg hσ hB s hK hp hz).1⟩, ?_⟩
  · intro z hz
    rcases le_total (z 0) 0 with ht|ht
    · filter_upwards [s.sliced z (sub z hz ht), e.left hz ht] with _ h he; rwa [he]
    · filter_upwards [e.sliced z hz ht, e.right hz ht] with _ h he; rwa [he]
  · refine ⟨mul_nonneg (hδ.le.trans hd) hδ.le, ?_, ?_⟩
    · intro z hz
      have hx : ContDiffAt ℝ m g z := hg.cd.contDiffAt.of_le (by unfold input; norm_cast; omega)
      refine ContDiffAt.sub ?_ hx
      rcases le_total (z 0) 0 with ht|ht
      · exact (update_cd hx (hg.sliced z (Side.work_buffer hz))
          (s.field.cd.contDiffAt.of_le (by
            rw [WithTop.coe_natCast]; unfold firm; norm_cast; omega))).congr_of_eventuallyEq (e.left hz ht)
      · exact (e.cd z hz ht).congr_of_eventuallyEq (e.right hz ht)
    · intro z hz
      rcases le_total (z 0) 0 with ht|ht
      · exact (neg z hz ht).trans (mul_le_mul_of_nonneg_right (hρ _).2 hδ.le)
      · exact (pos z hz ht).trans (mul_le_mul_of_nonneg_right hd hδ.le)
  · intro z hz
    rcases le_total (z 0) 0 with ht|ht
    · exact (neg z hz ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) hδ.le)
    · exact (pos z hz ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hρ _).1) hδ.le)
  · intro z hz hzd
    rcases le_total (z 0) 0 with ht|ht
    · refine (e.left hz ht).trans ?_
      have hl : b.side.dist z < σ / 2 := hzd.trans_lt (by linarith only [hσ])
      filter_upwards [work_buffer_nhds hz, b.side.continuous_dist.continuousAt.eventually
        (gt_mem_nhds hl)] with _ hz' hl'
      exact update_zero (s.safe _ (buffer_cube hz') hl') (hg.sliced _ hz')
    · exact (e.right hz ht).trans (e.rim z hz ht hzd)
  · intro z hz ht
    rw [(e.left hz (ht.le.trans ha)).eq_of_nhds]
    exact update_zero (congrFun (s.early _ ht) _) (hg.sliced z (Side.work_buffer hz))
  · rintro rfl
    refine ⟨fun z hz => (e.vacuum q hm hg hσ hB s isClosed_univ
      (fun _ _ => ⟨notMem_empty _, PastStep.of_mem_nhds univ_mem⟩) ⟨trivial,hz⟩).2, fun z hz => ?_⟩
    rcases le_or_gt (z 0) 0 with ht | ht
    · rw [(e.left hz ht).eq_of_nhds]
      exact s.stop z (sub z hz ht)
    · rw [(e.right hz ht.le).eq_of_nhds]
      exact e.stop z hz ht

end Burner

/-! ## Extending the metric

We want a globally sliced, torus periodic reference on which to evolve the
last part. In E we'll use domain-of-dependence uniqueness on a ball to
enforce exact comparison at the rim for this part. In the reverse chamber it
will be on an annulus instead; there we freely arrange the opposite radial
temporality at its outer circle. -/

private structure Extension (s : Side) (k : ℕ) (g e : Glass) : Prop where
  cd : ContDiff ℝ k e
  per : PerOn univ e
  sliced (z : V 4) : Sliced (e z)
  germ (z : V 4) : 0 ≤ s.dist z → R z ≤ 0.19 → e =ᶠ[𝓝 z] g
  rim (z : V 4) : s.dist z ∈ Icc 0 0.001 →
    Rises (e z) (fderiv ℝ s.dist z)
  stop (z : V 4) : 0 ≤ s.dist z → R z = 0.19 → Rises (e z) (fderiv ℝ R z)
  west : s = .west → ∀ z, R z = 0.132 → Rises (e z) (fderiv ℝ R z)

private theorem stops
    (hg : Geometry s k g) (zd : 0 ≤ s.dist z) (hz : R z = 0.19) :
    Rises (g z) (fderiv ℝ R z) := by
  cases s
  · unfold Side.dist rim at zd
    linarith
  · have h : z ∈ Side.east.buffer := by
      change R z ∈ Icc _ _
      rw [hz]; constructor <;> norm_num
    have hh := hg.out z h (.inr (by rw [hz]; norm_num))
    rw [Side.dist, fderiv_sub_const] at hh
    exact hh

private theorem negR (z : V 4) : R (-z) = R z := by
  simp [R, sp_neg]

private theorem reverse_rim
    (hg : Geometry .west k g) (hz : R z = 0.132) :
    Rises (g (-z)) (fderiv ℝ R z) := by
  have hr := (negR z).trans hz
  have hn : 0 < R (-z) := by rw [hr]; norm_num
  rw [show R = R ∘ (fun z => -z) from (funext negR).symm,
    fderiv_comp z (diff_R hn) (show DifferentiableAt ℝ (fun z => -z) z from differentiableAt_id.neg)]
  have h : -z ∈ Side.west.buffer := hr.trans_le (by norm_num)
  have hh := hg.out _ h (.inl (by rw [hr]; constructor <;> norm_num))
  rw [Side.dist, fderiv_const_sub] at hh
  have he : fderiv ℝ Neg.neg z = -(ContinuousLinearMap.id ℝ (V 4)) :=
    (hasFDerivAt_id z).neg.fderiv
  rw [he]
  simpa [Rises] using hh

private theorem half
    (zd : s.dist z ∈ Icc 0 0.001) :
    R z ∈ Icc 0.122 0.134 := by
  rcases zd with ⟨lo,hi⟩
  cases s <;> unfold Side.dist rim at * <;> constructor <;> linarith

private theorem root_rim
    (hg : Geometry s k g) (zd : s.dist z ∈ Icc 0 0.001) :
    Rises (g z) (fderiv ℝ s.dist z) :=
  hg.out z (by
    have h := half zd
    cases s
    · exact h.2
    · exact ⟨h.1,h.2.trans (by norm_num)⟩) (.inl (half zd))

open Cyl (picker picker_eq contDiff_picker picker_per) in
private theorem extend (s : Side) (k : ℕ) :
    ∃ E : Glass → Glass,
      (∀ g, Geometry s k g → Extension s k g (E g)) ∧
      (∀ {ι : Type} {l : Filter ι} {f : ι → Glass} {g : Glass},
        TendsCOn k l f g univ → TendsCOn k l (fun i => E (f i)) (E g) univ) := by
  let A := {z | 0 ≤ s.dist z ∧ R z ≤ 0.19}
  let B := {z | s = .west ∧ R z = 0.132}
  have hA : IsClosed A := (isClosed_le continuous_const s.continuous_dist).inter
    (isClosed_le continuous_R continuous_const)
  have hB : IsClosed B := by
    by_cases h : s = .west
    · simpa only [B, h, true_and] using isClosed_eq continuous_R
        (continuous_const (y := (0.132:ℝ)))
    · simp [B, h]
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_cutoff_of_isClosed hB hA (by
    rw [disjoint_left]
    rintro z ⟨rfl, he⟩ ⟨ha, -⟩
    simp only [Side.dist, rim, he] at ha
    norm_num at ha)
  let F := fun z => (1 - 2 * χ z) • z
  have hF : ContDiff ℝ ∞ F := (contDiff_const.sub (contDiff_const.mul hχ)).smul contDiff_id
  have idA : ∀ z ∈ A, F =ᶠ[𝓝 z] id := by
    intro z hz
    filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hz)] with x hx using by simp [F, hx]
  have negB : ∀ z ∈ B, F z = -z := by
    intro z hz
    unfold F
    rw [(hχ1.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds,
      show 1-2*(1:ℝ) = -1 by norm_num, neg_one_smul]
  obtain ⟨φ, hφ, -, hφ1, hφ0⟩ := exists_contDiff_cutoff_of_isClosed
    ((isOpen_interior (s := s.buffer)).preimage hF.continuous).isClosed_compl
    (hA.union hB) (disjoint_compl_left_iff_subset.mpr (by
      rintro z (ha|hb) <;> rw [mem_preimage, mem_interior_iff_mem_nhds]
      · rw [(idA z ha).eq_of_nhds, id]
        exact work_buffer_nhds (t := z 0) ⟨le_rfl, ha⟩
      · rw [negB z hb]
        rcases hb with ⟨rfl, hr⟩
        exact continuous_R.continuousAt (Iic_mem_nhds
          (((negR z).trans hr).trans_lt (by norm_num : (0.132:ℝ)<0.134)))))
  have h : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨fun g => (fun z => flatten (φ z) (g (F z))) ∘ picker, ?_, ?_⟩
  case refine_2 =>
    intro ι l f g t z hz
    exact ((contDiff_picker.of_le h).contDiffAt.tendsCAt.andThen
      (((hφ.of_le h).contDiffAt.tendsCAt.prodMk
        ((hF.of_le h).contDiffAt.tendsCAt.andThen (t _ trivial))).post
          (flatten_smooth.of_le h).contDiffAt))
  intro g hg
  let G := fun z => flatten (φ z) (g (F z))
  let e := G ∘ picker
  have he : ∀ z ∈ A ∪ B, e =ᶠ[𝓝 z] g ∘ F := by
    intro z hz
    have hz' : R z < 1/4 := by
      rcases hz with ha|hb
      · exact ha.2.trans_lt (by norm_num)
      · exact hb.2.trans_lt (by norm_num)
    filter_upwards [hφ0.filter_mono (nhds_le_nhdsSet hz),
      continuous_R.continuousAt.eventually (gt_mem_nhds hz')] with x hφ hx
    simp only [e, G, Function.comp_apply, picker_eq hx, hφ, flatten_zero]
  have germ : ∀ z, 0 ≤ s.dist z → R z ≤ 0.19 → e =ᶠ[𝓝 z] g := by
    intro z hd hr
    filter_upwards [he z (.inl ⟨hd, hr⟩), idA z ⟨hd, hr⟩] with x hx hx'
    exact hx.trans (congrArg g hx')
  change Extension _ _ _ e
  refine ⟨?_, picker_per.comp G, ?_, germ, ?_, ?_, ?_⟩
  · exact ((flatten_smooth.of_le h).comp ((hφ.of_le h).prodMk
      (hg.cd.comp (hF.of_le h)))).comp (contDiff_picker.of_le h)
  · suffices ∀ z, Sliced (G z) from fun z => this _
    intro z
    by_cases hz : F z ∈ interior s.buffer
    · exact (hg.sliced _ (interior_subset hz)).flatten _
    · have hout : z ∈ (F ⁻¹' interior s.buffer)ᶜ := hz
      unfold G
      rw [(hφ1.filter_mono (nhds_le_nhdsSet hout)).self_of_nhds, flatten_one]
      exact sliced_eta _
  · intro z zd
    rw [(germ _ zd.1 ((half zd).2.trans (by norm_num))).eq_of_nhds]
    exact root_rim hg zd
  · intro z zd zr
    rw [(germ z zd zr.le).eq_of_nhds]
    exact stops hg zd zr
  · rintro rfl z hz
    rw [(he z (.inr ⟨rfl, hz⟩)).eq_of_nhds, Function.comp_apply, negB z ⟨rfl, hz⟩]
    exact reverse_rim hg hz

private theorem tube_unique [Ein.Evolution] {e : Glass} (he : Extension s k g e)
    {B σ : ℝ} {S : V 4 → Ein.Settings} (hσ : σ ∈ Ioc 0 0.001) (hk : 2 ≤ k)
    (hS : ContDiff ℝ 2 S)
    (cd : ∀ x ∈ slab (Icc 0 (B+1)), ContDiffAt ℝ 2 h x)
    (slice : ∀ x ∈ slab (Icc 0 (B+1)), Sliced (h x))
    (eqn : EqOn (Ein.FΛ 0 S (phys e)) (Ein.FΛ 0 S (phys h)) (slab (Icc 0 (B+1))))
    (ic : ∀ x, x 0 = 0 → R x ≤ 0.132 → s.dist x ≤ σ/4 → h =ᶠ[𝓝 x] e)
    (ht : z 0 ∈ Icc 0 B) (hd : s.dist z ∈ Icc 0 (σ/8)) : h =ᶠ[𝓝 z] e := by
  have hd' : s.dist z < σ/4 := hd.2.trans_lt (by linarith only [hσ.1])
  have hr : R z < 0.132 := by
    rcases hd with ⟨lo, hi⟩
    cases s <;> simp only [Side.dist, rim] at lo hi <;> linarith only [lo, hi, hσ.2]
  rcases ht.1.eq_or_lt with ht' | ht'
  · exact ic _ ht'.symm hr.le hd'.le
  let K := {x | (x 0 ∈ Icc 0 (B+1) ∧ R x ≤ 0.132) ∧ s.dist x ≤ σ/4}
  have hK : IsCompact K :=
    (compact_box ..).inter_right (isClosed_le s.continuous_dist continuous_const)
  have hdep : Depends (phys e) K {x | x 0 = 0} := by
    refine .forward hK ?_
    rintro x ⟨⟨⟨ha,hb⟩,xr⟩,xd⟩
    rcases ha.eq_or_lt with ha|ha; exact .inr ha.symm
    refine .inl (past_phys (.inter (.inter (.inter
      (.of_mem_nhds ((continuous_apply 0).continuousAt (Ici_mem_nhds ha)))
      (past_time hb)) (past_surface continuous_R xr ?_)) (past_surface s.continuous_dist xd ?_)))
    · intro hr
      refine ⟨diff_R (by rw [hr]; norm_num), he.west ?_ _ hr⟩
      cases s
      · rfl
      · simp only [Side.dist, rim, hr] at xd
        linarith only [xd, hσ.2]
    · intro hd
      have xd' : s.dist x ∈ Icc 0 0.001 :=
        ⟨by rw [hd]; exact div_nonneg hσ.1.le (by norm_num), by linarith only [hd,hσ.2]⟩
      have hx := diff_R (lt_of_lt_of_le (by norm_num) (half xd').1)
      refine ⟨?_, he.rim x xd'⟩
      cases s
      · exact hx.const_sub _
      · exact hx.sub_const _
  have hu := Ein.Evolution.unique 0
    (fun _ _ => hS.contDiffAt)
    (fun _ _ => phys_cd (he.cd.contDiffAt.of_le (by exact_mod_cast hk)))
    (fun _ hx => phys_cd (cd _ hx.1.1))
    (fun _ _ => phys_slice.mpr (he.sliced _))
    (fun _ hx => phys_slice.mpr (slice _ hx.1.1))
    (fun _ hx => eqn hx.1.1)
    hdep (by
      intro x hx
      have h := (phys_congr (ic _ hx.2 hx.1.1.2 hx.1.2)).symm
      exact ⟨h.eq_of_nhds, grad_congr h⟩)
  have hz : K ∈ 𝓝 z :=
    inter_mem (inter_mem
      ((continuous_apply 0).continuousAt (Icc_mem_nhds ht' (ht.2.trans_lt (lt_add_one B))))
      (continuous_R.continuousAt (Iic_mem_nhds hr)))
      (s.continuous_dist.continuousAt (Iic_mem_nhds hd'))
  filter_upwards [hz] with x hx
  exact smul_right_injective _ (Real.exp_pos _).ne' (hu x hx).1.symm

namespace Burner

variable {b : Burner} {m : ℕ} {v : Ground (Ten ℝ)} {B P : ℝ}
variable {obstacle : Set (V 4)} {g₀ : Glass}

private def cruise (B : ℝ) : Set (V 4) := slab (Ioo (-1) (B+2))

private structure Run (b : Burner) (m : ℕ) (B : ℝ) (e : Glass)
    (v : Ground (Ten ℝ)) (h : Glass) : Prop where
  cd : ContDiffOn ℝ m h (cruise B)
  sliced : ∀ x ∈ cruise B, Sliced (h x)
  eqn : EqOn (Ein.FΛ 0 (b.retune e) (phys h))
    (Ein.FΛ 0 (b.retune e) (phys e)) (cruise B)
  d : slice (phys h) 0 = slice (phys (update e v)) 0
  velocity : slice (pd 0 (phys h)) 0 = slice (pd 0 (phys (update e v))) 0

private theorem open_cruise : IsOpen (cruise B) :=
  isOpen_Ioo.preimage (continuous_apply 0)

private theorem cruise_mem (ht : z 0 ∈ Icc 0 (B+1)) : z ∈ cruise B :=
  ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by linarith)⟩

private theorem Run.match_at [Ein.Evolution] {e : Glass}
    (run : Run b m B e v h) (hm : 2 ≤ m) (hB : 0 ≤ B)
    (hS : ContDiff ℝ 2 (b.retune e))
    (hu : ContDiff ℝ 2 (update e v))
    (hz : z 0 = 0)
    (hs : ∀ᶠ x in 𝓝 z, Sliced (update e v x))
    (hf : Ein.FΛ 0 (b.retune e) (phys e) =ᶠ[𝓝 z]
      Ein.FΛ 0 (b.retune e) (phys (update e v))) :
    h =ᶠ[𝓝 z] update e v := by
  suffices phys h =ᶠ[𝓝 z] phys (update e v) from
    this.mono fun _ hx => smul_right_injective _ (Real.exp_pos _).ne' hx
  obtain ⟨x,rfl⟩ : ∃ x, z = tx 0 x := ⟨sp z, by rw [←hz,tx_sp]⟩
  have hm : tx 0 x ∈ cruise B := cruise_mem ⟨hz.ge,hz.trans_le (by linarith)⟩
  have hnh := open_cruise.mem_nhds hm
  exact Ein.Evolution.unique_germ 0 hS.contDiffAt
    (phys_cd ((run.cd.contDiffAt hnh).of_le (by norm_cast)))
    (phys_cd hu.contDiffAt) (eventually_mem_set.mpr hnh |>.mono fun _ hx => phys_slice.mpr (run.sliced _ hx))
    (hs.mono fun _ hx => phys_slice.mpr hx)
    ((run.eqn.eventuallyEq_of_mem hnh).trans hf)
    (Eventually.of_forall (congrFun run.d))
    (Eventually.of_forall (congrFun run.velocity))

private theorem Ready.wire (q : b.Ready m g₀ obstacle P)
    (i : ℕ) (hi : i ≤ 20 * m) : ContDiff ℝ i b.setup.localS.uncurry :=
  q.regular.localS.cd.of_le (by rw [WithTop.coe_natCast]; exact_mod_cast hi)

private theorem Ready.adjust (q : b.Ready m g₀ obstacle P)
    {j e : Glass} (he : Extension b.side (input m) j e)
    (i : ℕ) (hi : i+1 ≤ 20 * m) :
    ContDiff ℝ i (b.retune e) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    retune_cd (q.wire i (by omega)).contDiffAt
      (he.cd.contDiffAt.of_le (by unfold input; exact_mod_cast show i+1 ≤ 100*m by omega))
      (he.sliced _)

private theorem update_regular {j e : Glass} (he : Extension s (input m) j e)
    (hv : Ha.Profile (firm m) v) (i : ℕ) (hi : i ≤ firm m) :
    ContDiff ℝ i (phys (update e v)) ∧ ContDiff ℝ i (update e v) := by
  have hx : ∀ z, ContDiffAt ℝ i (update e v) z := fun _ => update_cd
    (he.cd.contDiffAt.of_le (by unfold input; norm_cast; unfold firm at hi; omega))
    (he.sliced _) (hv.cd.contDiffAt.of_le (by rw [WithTop.coe_natCast]; exact_mod_cast hi))
  exact ⟨contDiff_iff_contDiffAt.mpr fun z => phys_cd (hx z), contDiff_iff_contDiffAt.mpr hx⟩

private theorem make_coast [Ein.Evolution] [Ein.Reduction]
    {j e fixed : Glass} {D σ δ lag : ℝ} {ρ : ℝ → ℝ}
    (q : b.Ready m g₀ obstacle P) (he : Extension b.side (input m) j e)
    (hm : 2 ≤ m) (hσ : σ ∈ Ioc 0 0.001) (ha : a+D < 0) (hB : 0 ≤ B)
    (hg : Comparison b.side (input m) D σ g₀ δ fixed a g)
    (agree : ∀ z ∈ b.side.work B, 0 ≤ z 0 → e =ᶠ[𝓝 z] g)
    (start : b.Starts m obstacle ρ σ δ lag a g v)
    (run : Run b m B e v h)
    (close : ∀ z ∈ b.side.work B, 0 ≤ z 0 →
       jnorm m (h - e) z ≤ δ * δ ∧
       (R z = 0.19 → Rises (h z) (fderiv ℝ R z))) :
    Coast b m σ δ B g v h := by
  have hS : ContDiff ℝ 2 (b.retune e) := by
    simpa using q.adjust he 2 (by omega)
  have hu : ContDiff ℝ 2 (update e v) := by
    simpa using (update_regular he start.field 2 (by unfold firm; omega)).2
  have vac : ∀ z ∈ b.side.work B, 0 ≤ z 0 →
      Ein.FΛ 0 (b.retune e) (phys e) =ᶠ[𝓝 z] 0 := by
    intro z hz ht
    refine retune_vac ?_ (he.cd.contDiffAt.of_le (by unfold input; norm_cast; omega))
      (Eventually.of_forall he.sliced) ?_
    · simpa using (q.wire 1 (by omega)).contDiffAt (x := z)
    · exact (hg.intact z hz.2.1 (hz.2.2.trans_lt (by norm_num))
        (fun h => (ha.trans_le ht).not_ge h.2)).congr (agree z hz ht)
  have inside : ∀ z ∈ b.side.work B, 0 ≤ z 0 → z ∈ cruise B :=
    fun _ hz ht => cruise_mem ⟨ht, hz.1.trans (by linarith)⟩
  constructor
  · intro z hz ht
    have ha := agree z hz ht.ge
    have h0 : z ∈ b.side.work 0 := ⟨ht.le,hz.2⟩
    have hm' : update e v =ᶠ[𝓝 z] update g v := update_congr ha
    refine (run.match_at hm hB hS hu ht ?_ ?_).trans hm'
    · filter_upwards [start.sliced z h0, hm'] with _ hs he; rwa [he]
    · filter_upwards [vac z hz ht.ge, start.off z h0 ht,
        (retune_congr (b:=b) ha).eventually_nhds, (phys_congr hm').eventually_nhds]
        with y h1 h2 h3 h4
      exact h1.trans ((Ein.FΛ_congr _ h3 h4).trans h2).symm
  · exact fun z hz ht => run.cd.contDiffAt (open_cruise.mem_nhds (inside z hz ht))
  · exact fun z hz ht => (eventually_mem_set.mpr (open_cruise.mem_nhds (inside z hz ht))).mono
      fun _ hx => run.sliced _ hx
  · intro z hz ht
    rw [jnorm_congr ((EventuallyEq.refl _ h).sub (agree z hz ht).symm)]
    exact (close z hz ht).1
  · intro z hz ht hd
    refine (tube_unique he hσ (by unfold input; omega) hS
      (fun _ hx => (run.cd.contDiffAt (open_cruise.mem_nhds (cruise_mem hx))).of_le
        (by exact_mod_cast hm))
      (fun _ hx => run.sliced _ (cruise_mem hx)) (fun _ hx => (run.eqn (cruise_mem hx)).symm)
      ?_ ⟨ht,hz.1⟩ ⟨hz.2.1,hd⟩).trans (agree z hz ht)
    intro x xt xr xd
    have heq : update e v =ᶠ[𝓝 x] e := by
      have xr' := xr.trans_lt (by norm_num : (0.132:ℝ) < 1/2)
      have xd' := xd.trans_lt (by linarith only [hσ.1] : σ/4 < σ/2)
      filter_upwards [continuous_R.continuousAt.eventually (gt_mem_nhds xr'),
        b.side.continuous_dist.continuousAt.eventually (gt_mem_nhds xd')] with y yr yd
      have hy : sp y ∈ Ha.cube := by
        rw [Ha.cube, Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_rad _).trans (le_of_lt yr)
      exact update_zero (start.safe y hy yd) (he.sliced y)
    refine (run.match_at hm hB hS hu xt ?_ ?_).trans heq
    · filter_upwards [heq] with y hy
      rw [hy]; exact he.sliced y
    · filter_upwards [(phys_congr heq.symm).eventually_nhds] with y hy
      exact Ein.FΛ_congr _ .rfl hy
  · exact fun z hz ht => (close z hz ht.le).2
  · intro z hz ht
    filter_upwards [open_cruise.mem_nhds (inside z hz ht), vac z hz ht,
      (retune_congr (b:=b) (agree z hz ht).symm).eventually_nhds] with y hy h1 h2
    exact (Ein.FΛ_congr _ h2 .rfl).trans ((run.eqn hy).trans h1)

/-! ## The suffix Cauchy problem -/

private theorem per_phys (h : PerOn univ g) : PerOn univ (phys g) := by
  apply PerOn.smul _ h
  intro t _ x n
  simp [slice]

private theorem shift_per {E : Type*} {f : V 4 → E}
    (h : PerOn univ f) (n : Freq) : (fun x => f (x + latt4 n)) = f :=
  funext fun _ => h.add_latt4 trivial _

private theorem per_retune (h : PerOn univ g)
    (hs : PerOn univ b.setup.localS.uncurry) : PerOn univ (b.retune g) := by
  apply PerOn.mk
  intro x hx n
  rw [retune, retune, hs.add_latt4 hx, ← Ein.C_translate, shift_per hs, shift_per (per_phys h)]

private theorem per_resid (h : PerOn univ g)
    {S : V 4 → Ein.Settings} (hs : PerOn univ S) :
    PerOn univ (Ein.FΛ 0 S g) := by
  apply PerOn.mk
  intro x _ n
  rw [← Ein.FΛ_translate, shift_per hs, shift_per h]

private theorem per_ground {E : Type*} {f : Ground E} :
    PerOn univ f.uncurry ↔ ∀ t, Micro.TPer (f t) := by
  unfold PerOn IsPeriodic
  simp only [slice, Ground.uncurry_tx, mem_univ, forall_true_left]
  rfl

variable {ι : Type} {l : Filter ι}

private theorem initial_decay {g g' : ι → Glass} {j : Glass} {x : V 3}
    (h : TendsCAt n l g j (tx t x)) (h' : TendsCAt n l g' j (tx t x)) :
    TendsCAt n l (fun i => slice (g i) t - slice (g' i) t) 0 x := by
  have d : TendsCAt n l (fun i => g i - g' i) 0 (tx t x) := by
    rw [← sub_self j]
    exact h.sub h'
  exact (contDiffAt_const.tx contDiffAt_id).tendsCAt.andThen d

private theorem evolve [Ein.Evolution] {S : ι → V 4 → Ein.Settings}
    {S₀ : V 4 → Ein.Settings} {u j : ι → Glass}
    (hB : 0 ≤ B) (hn : 10 ≤ n) (hn' : n ≤ ∞)
    (hS : ∀ i, ContDiff ℝ (n + 10 + 1) (S i)) (hg : ∀ i, ContDiff ℝ (n + 10 + 1) (j i))
    (slice_g : ∀ z, Sliced (g z)) (slice_j : ∀ i z, Sliced (j i z))
    (per_S : ∀ i, PerOn univ (S i)) (per_j : ∀ i, PerOn univ (j i))
    (hu : ∀ i, ContDiff ℝ (n + 10 + 1) (u i))
    (per_u : ∀ i, PerOn univ (u i)) (sym : ∀ i z, (u i z).IsSymm)
    (limS : TendsCOn (n + 10 + 1) l S S₀ univ)
    (limJ : TendsCOn (n + 10 + 1) l j g univ)
    (lim : TendsCOn (n + 10 + 1) l u g univ) :
    ∃ h, TendsCOn n l h g (cruise B) ∧
      ∀ᶠ i in l, ContDiffOn ℝ n (h i) (cruise B) ∧ (∀ x ∈ cruise B, Sliced (h i x)) ∧
        EqOn (Ein.FΛ 0 (S i) (h i)) (Ein.FΛ 0 (S i) (j i)) (cruise B) ∧
        slice (h i) 0 = slice (u i) 0 ∧ slice (pd 0 (h i)) 0 = slice (pd 0 (u i)) 0 := by
  have pn : n + 1 ≤ n + 10 + 1 := add_le_add_left le_self_add _
  have nn : n ≤ n + 10 + 1 := le_self_add.trans le_self_add
  have pp : n + 2 ≤ n + 10 + 1 := by
    rw [add_assoc]
    exact add_le_add_right (by norm_num) _
  have hτ : (0:ℝ) ∈ Ioo (-1) (B+2) := ⟨by norm_num, by linarith⟩
  refine (fun res => ?_) (Ein.Evolution.solve_smooth 0 hn hn' (.inr rfl)
    (l := l) (d := fun i => slice (u i) 0) (e := fun i => slice (pd 0 (u i)) 0)
    (r := fun i => Ein.FΛ 0 (S i) (j i))
    isOpen_univ (subset_univ _) hτ limS
    (limJ.of_le le_self_add) (fun x _ => slice_g x)
    (t := fun _ => 1) (bt := 1) (Eventually.of_forall fun _ => by simp)
    ?_ ?_ ?_
    (Eventually.of_forall fun i => ⟨per_S i, ((hS i).of_le pn).contDiffOn⟩)
    (Eventually.of_forall fun i => ⟨per_j i, fun x _ => (slice_j i x).isSymm⟩)
    ?_ ?_ ?_)
  · obtain ⟨h, lim', he⟩ := res
    refine ⟨h, ?_, he.mono fun _ hh => hh.2⟩
    simp only [inv_one, one_smul] at lim'
    have h' := lim'.add (fun _ _ => limJ.of_le nn _ trivial)
    simpa [cruise] using h'
  · simp only [inv_one, one_smul]
    exact fun _ _ => initial_decay ((lim _ trivial).of_le le_self_add)
      ((limJ _ trivial).of_le le_self_add)
  · simp only [inv_one, one_smul]
    exact fun _ _ => initial_decay (((lim _ trivial).fderiv_right le_rfl).clm_apply tendsCAt_fixed)
      (((limJ _ trivial).fderiv_right le_rfl).clm_apply tendsCAt_fixed)
  · simp only [sub_self, smul_zero]
    exact fun _ _ => tendsCAt_fixed
  · exact Eventually.of_forall fun i => ⟨per_u i _ trivial,
      ((hu i).of_le nn).comp (contDiff_const.tx contDiff_id), fun x => sym i _⟩
  · exact Eventually.of_forall fun i => ⟨(per_u i).pd isOpen_univ 0 _ trivial,
      ((hu i).pd 0 pn).comp (contDiff_const.tx contDiff_id),
      fun x => pd_symm (Eventually.of_forall (sym i)) _⟩
  · exact Eventually.of_forall fun i => ⟨per_resid (per_j i) (per_S i),
      fun x _ => (Ein.FΛ_regular _ ((hS i).of_le pn).contDiffAt ((hg i).of_le pp).contDiffAt
        (slice_j i x).toLorentz.det_ne).contDiffWithinAt,
      fun _ _ => Ein.FΛ_symm _ _ (Eventually.of_forall fun x => (slice_j i x).isSymm)⟩

private theorem lim_update {v : ι → Ground (Ten ℝ)} {e : ι → Glass}
    (he : TendsCAt n l e g z) (hs : ∀ z, Sliced (g z))
    (h : TendsCAt n l (fun i => (v i).uncurry) 0 z) :
    TendsCAt n l (fun i => phys (update (e i) (v i))) (phys g) z := by
  have hc : ∀ z, ContDiffAt ℝ n Reduced.decode z := fun _ =>
    Reduced.decode_cd contDiffAt_id
  have ha : ContDiffAt ℝ n Reduced.encode (g z) :=
    Reduced.encode_cd contDiffAt_id (Reduced.sliced_entry (hs z)).ne'
  have h := ((he.post ha).add h).post (hc _)
  simp only [Pi.zero_apply, add_zero, Reduced.decode_encode_sliced (hs _)] at h
  exact tends_phys h

private theorem run_family [Ein.Evolution] {v : ι → Ground (Ten ℝ)}
    (q : b.Ready m g₀ obstacle P) (hm : 10 ≤ m) (hB : 0 ≤ B)
    {j e : Glass} (he : Extension b.side (input m) j e)
    {j' f : ι → Glass} (hf : ∀ i, Extension b.side (input m) (j' i) (f i))
    (lf : TendsCOn (input m) l f e univ)
    (hv : ∀ i, Ha.Profile (firm m) (v i))
    (lim : TendsCOn (firm m) l (fun i => (v i).uncurry) 0 univ) :
    ∃ h, TendsCOn m l h e (cruise B) ∧ ∀ᶠ i in l, Run b m B (f i) (v i) (h i) := by
  have hn : m+10+1 ≤ firm m := by unfold firm; omega
  have k : (m : ℕ∞ω) + 10 + 1 + 1 ≤ ↑(input m) := by unfold input; norm_cast; omega
  have k' := le_self_add.trans k
  have S : ContDiff ℝ (↑m+10+1) b.setup.localS.uncurry := by
    exact_mod_cast q.wire (m+10+1) (by omega)
  have hu : ∀ i, ContDiff ℝ (↑m+10+1) (phys (update (f i) (v i))) := by
    intro i; exact_mod_cast (update_regular (hf i) (hv i) _ hn).1
  obtain ⟨w, lw, hw⟩ := evolve hB (n := (m : ℕ∞ω))
    (by exact_mod_cast hm)
    (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))
    (fun i => contDiff_iff_contDiffAt.mpr fun _ =>
      retune_cd S.contDiffAt ((hf i).cd.of_le k).contDiffAt ((hf i).sliced _))
    (fun i => contDiff_iff_contDiffAt.mpr fun _ => phys_cd ((hf i).cd.of_le k').contDiffAt)
    (fun z => phys_slice.mpr (he.sliced z))
    (fun i z => phys_slice.mpr ((hf i).sliced z))
    (fun i => per_retune (hf i).per (per_ground.mpr q.regular.localS.per))
    (fun i => per_phys (hf i).per)
    hu
    (fun i => per_phys ((((hf i).per.comp Reduced.encode).add
      (per_ground.mpr (hv i).per)).comp Reduced.decode))
    (fun _ _ => (Reduced.decode_sym _).smul _)
    (fun z hz => tends_retune ((lf z hz).of_le k) (he.sliced z) S.contDiffAt)
    (fun z hz => tends_phys ((lf z hz).of_le k'))
    (fun _ hz => lim_update ((lf _ hz).of_le k') he.sliced
      ((lim _ hz).of_le (by exact_mod_cast hn)))
  let c := fun z : V 4 => (Real.exp (2 * z 0))⁻¹
  have hc : ContDiff ℝ m c :=
    (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).exp.inv (fun _ => Real.exp_ne_zero _)
  let h := fun i z => c z • w i z
  have inver (i) : phys (h i) = w i := by
    funext z; exact smul_inv_smul₀ (Real.exp_ne_zero _) _
  refine ⟨h, ?_, ?_⟩
  · have ih : (fun z => c z • phys e z) = e :=
      funext fun _ => inv_smul_smul₀ (Real.exp_ne_zero _) _
    intro z hz
    rw [← ih]
    exact hc.contDiffAt.tendsCAt.smul (lw _ hz)
  · filter_upwards [hw] with i ⟨hi, hs, hw, hd, he⟩
    constructor
    · exact hc.contDiffOn.smul hi
    · intro z hz
      rw [← phys_slice, inver]
      exact hs z hz
    · rwa [inver]
    · rwa [inver]
    · rwa [inver]

private theorem close {j e : Glass} {δ : ℝ} (he : Extension s (input m) j e)
    {f : ι → Glass} (lf : TendsCOn m l f e univ)
    {h : ι → Glass} (lim : TendsCOn m l h e (cruise B)) (hd : 0 < δ) :
    ∀ᶠ i in l, ∀ z ∈ s.work B ∩ {z | 0 ≤ z 0},
      jnorm m (h i - f i) z ≤ δ * δ ∧ (R z = 0.19 → Rises (h i z) (fderiv ℝ R z)) := by
  apply (compact_cap s 0 B).eventually_all
  rintro z ⟨hz, hz'⟩
  have hl := lim z (cruise_mem ⟨hz', hz.1.trans (lt_add_one B).le⟩)
  have hdif : TendsCAt m l (fun i => h i - f i) 0 z := by
    rw [← sub_self e]
    exact hl.sub (lf z trivial)
  have t := hdif.tendsto_jnorm_sub (k := m) le_rfl
  simp only [sub_zero] at t
  refine (t.eventually_le_const (mul_pos hd hd)).and ?_
  by_cases hr : R z = 0.19
  · have hc := (cd_R (show 0 < R z by rw [hr]; norm_num)).continuousAt_fderiv (by simp)
    have hx := (hl.tendsto.prodMk_nhds (hc.tendsto.comp tendsto_snd)).eventually
      (open_rises (he.stop z hz.2.1 hr))
    exact hx.mono fun _ hh _ => hh
  · exact (tendsto_snd.eventually (continuous_R.continuousAt.eventually (eventually_ne_nhds hr))).mono
      fun _ hh h => (hh h).elim

private theorem decay {ρ : ℝ → ℝ} (hr : Tendsto ρ atTop (𝓝 0))
    {a : ι → ℝ} (ha : Tendsto a l atBot)
    {σ δ lag : ℝ} {g : ι → Glass} {v : ι → Ground (Ten ℝ)}
    (s : ∀ i, b.Starts m obstacle ρ σ δ lag (a i) (g i) (v i)) :
    TendsCOn (firm m) l (fun i => (v i).uncurry) 0 univ := by
  intro z _
  refine TendsCAt.of_tendsto_jnorm (Eventually.of_forall fun p =>
    (s p.1).field.cd.contDiffAt.of_le (by rw [WithTop.coe_natCast])) ?_
  have hz : Tendsto (fun p : ι × V 4 => p.2 0 - a p.1) (l ×ˢ 𝓝 z) atTop := by
    simp only [sub_eq_add_neg]
    exact ((continuous_apply 0).continuousAt.tendsto.comp tendsto_snd).add_atTop
      ((tendsto_neg_atBot_atTop.comp ha).comp tendsto_fst)
  have hu := (hr.comp hz).mul_const δ
  rw [zero_mul] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => jnorm_nonneg ..) (fun p => (s p.1).bound p.2)

/-- Restart at fixed time zero near the eventual suffix,
and solve to any requested end time. We use uniformity in a compact
parameter family of suffixes; none is needed on an infinite interval. -/
public theorem toTurns [Ein.Evolution] [Ein.Reduction]
    (q : b.Ready m g₀ obstacle P) (hm : 10 ≤ m)
    (spin : b.Spins m g₀ obstacle) :
    Turns b.side m g₀ obstacle := by
  intro D hD σ hσ
  obtain ⟨ε,hε,C,hC,lag,hlag,ρ,hρ,hr,S⟩ := spin D hD σ hσ
  refine ⟨min ε C, lt_min hε hC, C, hC, lag, hlag, ρ, hr, ?_⟩
  rintro δ ⟨hd,h⟩ B hB fixed geom cont
  obtain ⟨dε,dC⟩ := le_min_iff.mp h
  have hB : 0 ≤ B := by linarith only [hB]
  suffices ∀ᶠ a in atBot, ∀ p g,
      Comparison b.side (input m) D σ g₀ δ (fixed p) a g →
      ∃ h, Corrected b.side m obstacle C lag ρ σ δ B a g h ∧
        (obstacle = ∅ → b.Controlled B g h) by
    filter_upwards [this] with a ha g hg t
    choose h hh ctrl using fun p => ha p (g p) (hg p)
    refine ⟨h,hh,?_⟩
    rintro rfl p
    exact continuous (by omega) q hσ (fun i => (hg i).geometry) hh
      (fun i => ctrl i rfl) p (t p)
  rw [eventually_atBot]
  by_contra! hn
  choose a ha p g hg neg using fun i : ℝ => hn (min i (-D-2))
  have small (i) : a i < -D-1 := (le_min_iff.mp (ha i)).2.trans_lt (by linarith)
  let l : Ultrafilter ℝ := Ultrafilter.of atBot
  have tends : Tendsto a l atBot :=
    tendsto_atBot_mono (fun i => (le_min_iff.mp (ha i)).1)
      (tendsto_id.mono_left (Ultrafilter.of_le _))
  let r := (l.map p).lim
  have tp : Tendsto p l (𝓝 r) := (l.map p).le_nhds_lim
  choose v vs using fun i => S δ ⟨hd,dε⟩ _ (small i) _ _ (hg i)
  obtain ⟨E, ext, ct⟩ := extend b.side (input m)
  have he j := ext _ (geom j)
  have t := ct ((cont r).reindex tp)
  obtain ⟨f, lim, run⟩ := run_family q hm hB (he r) (fun i => he (p i)) t
    (fun i => (vs i).field) (decay hr tends vs)
  have cl := close (he r) (t.of_le (by unfold input; norm_cast; omega)) lim hd
  obtain ⟨i,hi,cl⟩ := (run.and cl).exists
  have agree : ∀ z ∈ b.side.work B, 0 ≤ z 0 → E (fixed (p i)) =ᶠ[𝓝 z] g i := by
    intro z hz ht
    refine ((he _).germ z hz.2.1 hz.2.2).trans ?_
    filter_upwards [work_buffer_nhds hz, (continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) ht))] with x hx xt
    exact ((hg i).suffix x (le_of_lt xt) hx).symm
  have coast := make_coast q (he (p i)) (by omega) hσ (by linarith only [small i])
    hB (hg i) agree (vs i) hi (fun z hz ht => cl z ⟨hz,ht⟩)
  obtain ⟨h, hh, ctrl⟩ := finish q (by omega) (hg i).geometry hσ.1
    (by linarith only [small i,hD,hlag]) hB hd dC hρ (vs i) coast
  obtain ⟨ho,bad⟩ := neg i h hh
  exact bad (ctrl ho)

end Burner

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll
