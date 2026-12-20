module
public import OAI.NumberTheory.BSD.C10.Pair.Pressure
public import OAI.NumberTheory.BSD.C10.Loss.Weigh
public import OAI.NumberTheory.BSD.C10.Pair.Regularity
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C11.B.NoiseSmooth

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm Filter Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable {I : Idx} {e : Engine} {E : e.External}

private theorem open_tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (s : Set (X × Y)) (hs : IsOpen s) :
    IsOpen {x | ∀ y, (x,y) ∈ s} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  suffices s ∈ 𝓝 x ×ˢ 𝓝ˢ Set.univ by
    rw [nhdsSet_univ] at this; exact mem_prod_top.mp this
  rw [isCompact_univ.prod_nhdsSet_eq_biSup]
  refine mem_iSup.mpr fun y => mem_iSup.mpr fun _ => ?_
  rw [← nhds_prod_eq]
  exact hs.mem_nhds (hx y)

def Zone (Z : QHerm I) : Prop := ∀ θ, Room (home θ + Z)

theorem zone_zero : Zone (0 : QHerm I) := fun θ => by simpa using room_home θ

theorem zone_open : IsOpen {Z : QHerm I | Zone Z} := by
  let f (p : QHerm I × (I → Θ)) := home p.2 + p.1
  have hf : Continuous f := (home_continuous.comp continuous_snd).add continuous_fst
  exact open_tube _ (isOpen_room.preimage hf)

variable (N : Noise) (t : Static e I E) (η : ℝ)

abbrev stage (I : Idx) := (root N).pow I

theorem Zone.legal {Z : QHerm I} (h : Zone Z) : (stage N I).Legal Z := by
  intro θ
  rw [varX]
  exact (h θ).ok

abbrev F (u : Shape e I E) (Z : QHerm I) (x : QCol I) := (stage N I).F Z x u

def M (Z : QHerm I) : ℝ :=
  (stage N I).rho Z (top t) - (stage N I).rho Z (bot t η)

theorem F_mean (u : Shape e I E) (Z : QHerm I) (x : QCol I) (r s : ℝ) :
    F N u Z x r s = (N.sample.pow I).mean (fun θ => f u (home θ + Z) x r s) := by
  simp_rw [F, XStage.F_eq, varX, pow_B]
  rfl

theorem M_mean (Z : QHerm I) :
    M N t η Z = (N.sample.pow I).mean (fun θ => m t η (home θ + Z)) := by
  unfold M XStage.rho
  rw [← Sample.mean_sub]
  simp_rw [varX]
  rfl

structure Steady (Z q : QHerm I) : Prop where
  right (x : QCol I) :
    HasDerivWithinAt (fun z : ℝ => M N t η (Z + z • rankOne x)) (q.eval x) (Set.Ici 0) 0
  tends (x : QCol I) :
    Tendsto (fun r => F N (bot t η) Z x r r) atTop (𝓝 (q.eval x))

structure Slope (Q : QHerm I → QHerm I) : Prop where
  steady (Z : QHerm I) (h : Zone Z) : Steady N t η Z (Q Z)
  sampled : Sampled {Z : QHerm I | Zone Z} N (fun Z θ => m t η (home θ + Z)) (M N t η) Q e.a

variable {Z : QHerm I} (h : Zone Z)
include h
variable [e.Good] [e.N.Master] [DSL]

theorem cont_sample : Continuous (fun θ => m t η (home θ + Z)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (cont_m t η (h θ)).comp (f := fun θ => home θ + Z)
      (home_continuous.add continuous_const).continuousAt

theorem M_eq : M N t η Z = N.E (fun θ => m t η (home θ + Z)) :=
  (M_mean N t η Z).trans (N.mean_pow_eq_E (cont_sample t η h))

theorem rho_static : (stage N I).rho Z (top t) = (base.pow I).rank (static I) t := by
  simp_rw [XStage.rho, varX]
  refine Eq.trans ?_ ((N.sample.pow I).mean_const _)
  exact Sample.mean_congr _ (fun θ => rank_static t (h θ))

include N in
theorem lip_sample : ∃ K, ∃ s ∈ 𝓝 Z, ∀ θ,
    LipschitzOnWith K (fun Z' => m t η (home θ + Z')) s := by
  obtain ⟨s,hs,hi,hs'⟩ := exists_compact_subset (stage N I).isOpen_legal (h.legal N)
  obtain ⟨K,hK⟩ := (stage N I).lipschitz_varX
    (((stage N I).p.rank_locallyLipschitzOn (top t)).sub
      ((stage N I).p.rank_locallyLipschitzOn (bot t η))) hs (fun _ hz => hs' hz)
  simp_rw [varX] at hK
  exact ⟨K,s,mem_interior_iff_mem_nhds.mp hi,hK⟩

variable {r s s' : ℝ}
variable [e.Queryable] [QueryAPI]

include N in
theorem f_cont (u : Shape e I E) (x : QCol I) (r s : ℝ) :
    Continuous (fun θ => f u (home θ + Z) x r s) := by
  have hc := (stage N I).F_continuous_sample (h.legal N) x u r s
  simp_rw [varX, pow_B] at hc
  exact hc

theorem F_compare (x : QCol I) {Z' : QHerm I} (h' : Zone Z') (hle : Z ≤ Z')
    (hrs : 0 ≤ r+s) :
    F N (bot t η) Z' x r s - F N (bot t η) Z x r s ≤ s * (M N t η Z' - M N t η Z) := by
  rw [F_mean, F_mean, M_mean, M_mean, ← Sample.mean_sub, ← Sample.mean_sub,
    ← Sample.mean_const_mul]
  refine Sample.mean_mono _ ?_ ?_ (fun θ =>
    f_compare t η x (h θ) (h' θ) (by gcongr) hrs)
  · exact (f_cont N h' _ _ _ _).sub (f_cont N h _ _ _ _)
  · exact continuous_const.mul ((cont_sample _ _ h').sub (cont_sample _ _ h))

variable [Balance e]

theorem F_sat {x : QCol I} (hr : 0 < r) (hs : e.a * ‖x‖^2 ≤ s) (hs' : s ≤ s') :
    F N (bot t η) Z x r s = F N (bot t η) Z x r s' := by
  rw [F_mean, F_mean]
  exact Sample.mean_congr _ (fun θ => coarse t η (h θ) hr hs hs')

omit [e.Good] [e.N.Master] [DSL] [e.Queryable] [QueryAPI] in
theorem F_zero (x : QCol I) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F N (top t) Z x r s = 0 := by
  rw [F_mean, ← (N.sample.pow I).mean_const 0]
  exact Sample.mean_congr _ (fun θ => Balance.zero t (h θ) x hr hs)

theorem F_le (x : QCol I) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F N (bot t η) Z x r s ≤ s * M N t η Z := by
  rw [F_mean, M_mean, ← Sample.mean_const_mul]
  exact Sample.mean_mono _ (f_cont N h _ _ _ _) (continuous_const.mul (cont_sample _ _ h))
    (fun θ => f_le t η (h θ) x hr hs)

variable {N t η}

namespace Steady
variable {q : QHerm I} (hq : Steady N t η Z q)
include hq

theorem limit {x : QCol I} (hs : e.a * ‖x‖^2 ≤ s) :
    Tendsto (fun r => F N (bot t η) Z x r s) atTop (𝓝 (q.eval x)) :=
  (hq.tends x).congr' (by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop s] with r hr hr'
    exact (F_sat N t η h hr hs hr').symm)

omit [Balance e] in
theorem pos : 0 ≤ q := by
  intro x
  rw [eval_zero]
  apply ge_of_tendsto (hq.tends x)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact ((stage N I).W_ok (h.legal N) x).capCost_nonneg _ hr hr

theorem eval_le (x : QCol I) : q.eval x ≤ e.a * ‖x‖^2 * M N t η Z := by
  apply le_of_tendsto (hq.limit h le_rfl)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact F_le N t η h x hr (by positivity)

theorem compare {Z' q' : QHerm I} (h' : Zone Z') (hq' : Steady N t η Z' q')
    (hle : Z ≤ Z') (x : QCol I) :
    q'.eval x - q.eval x ≤ e.a * ‖x‖^2 * (M N t η Z' - M N t η Z) := by
  apply le_of_tendsto ((hq'.limit h' le_rfl).sub (hq.limit h le_rfl))
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact F_compare N t η h x h' hle (by positivity)

end Steady

omit h in
theorem slope {Q : QHerm I → QHerm I}
    (hQ : ∀ Z, Zone Z → Steady N t η Z (Q Z)) :
    Slope N t η Q :=
  ⟨hQ, {
    isOpen := zone_open
    cont := fun _ hZ => cont_sample t η hZ
    lip := fun _ hZ => lip_sample N t η hZ
    shift := by
      intro Z _ i
      filter_upwards with r x y hxy
      rw [← point_home, ← point_home, ← add_assoc, Noise.point_shifted hxy]
    eq := fun _ hZ => M_eq N t η hZ
    right := fun Z hZ => (hQ Z hZ).right
    bound := fun Z hZ Z' hZ' => (hQ Z hZ).compare hZ hZ' (hQ Z' hZ')
  }⟩

end OAI.NumberTheory.BSD.C10.Pair
