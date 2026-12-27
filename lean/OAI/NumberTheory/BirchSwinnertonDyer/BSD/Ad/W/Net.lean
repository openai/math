module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! # Net and round hole geometry

In particular build disk `Stencil`s via nets on the edge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

theorem exists_net {A : Type*} [MetricSpace A] {s : Set A} (hs : TotallyBounded s)
    {d : ℝ} (hd : 0 < d) :
    ∃ n : Set A, n.Finite ∧ n ⊆ s ∧
      n.Pairwise (fun a b => d < dist a b) ∧
      ∀ x ∈ s, ∃ a ∈ n, dist x a ≤ d := by
  let ε : ℝ≥0 := ⟨d, hd.le⟩
  have hε : 0 < ε := hd
  have hp : packingNumber ε s ≠ ⊤ := by
    obtain ⟨c, _, hc, hcov⟩ := exists_finite_isCover_of_totallyBounded (half_pos hε).ne' hs
    rw [← mul_div_cancel₀ ε (show (2 : ℝ≥0) ≠ 0 by norm_num)]
    exact ((packingNumber_two_mul_le_externalCoveringNumber ..).trans_lt
      (hcov.externalCoveringNumber_le_encard.trans_lt hc.encard_lt_top)).ne
  refine ⟨_, ?_, maximalSeparatedSet_subset (ε:=ε), ?_, ?_⟩
  · exact encard_lt_top_iff.mp ((encard_maximalSeparatedSet hp).trans_lt (lt_top_iff_ne_top.2 hp))
  · intro a ha b hb hab
    have h := isSeparated_maximalSeparatedSet ha hb hab
    beta_reduce at h
    rw [edist_nndist, ENNReal.coe_lt_coe] at h; exact h
  · intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp (isCover_maximalSeparatedSet hp) hx)
    exact ⟨i,hi,h⟩


section Round
variable {R : Type} [TopologicalSpace R] [Surface R]
variable {η : ℝ} {c : ℂ} {p : Chart R}

def zoomChart (p : Chart R) (c : ℂ) (hη : 0 < η) : Chart R :=
  (Patch.affine c (η:ℂ) (by exact_mod_cast hη.ne')).trans p

lemma zoomChart_source {hη : 0 < η} {z} :
    z ∈ (zoomChart p c hη).source ↔ c + η * z ∈ p.source :=
  and_iff_right (mem_univ _)

lemma dist_zoom (c : ℂ) (hη : 0 < η) (z : ℂ) :
    dist (c + η * z) c = η * ‖z‖ := by
  simp [dist_eq_norm_sub, abs_of_pos hη]

lemma zoomBall (hη : 0 < η) (r : ℝ) :
    (fun z : ℂ => c + η * z) '' closedBall 0 r = closedBall c (η*r) := by
  refine subset_antisymm (image_subset_iff.mpr ?_) ?_
  · intro z hz
    rw [mem_preimage, mem_closedBall, dist_zoom _ hη]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hη.le
  · intro w hw
    have : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    refine ⟨(w-c)/η, ?_, by field_simp; ring⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le,
      div_le_iff₀ hη, ← dist_eq_norm_sub, mul_comm]
    exact hw

lemma zoomChart_domain (hη : 0 < η) {r} (hc : closedBall c (η*r) ⊆ p.source) :
    closedBall 0 r ⊆ (zoomChart p c hη).source := by
  rw [← zoomBall hη] at hc
  exact fun _ hz => zoomChart_source.mpr (hc (mem_image_of_mem _ hz))

lemma zoomChart_image (p : Chart R) (c : ℂ) (hη : 0 < η) (r : ℝ) :
    zoomChart p c hη '' closedBall 0 r = p '' closedBall c (η*r) := by
  rw [← zoomBall hη, image_image]; rfl

def zoomHole (hη : 0 < η) (hc : closedBall c η ⊆ p.source) : Hole R :=
  ⟨zoomChart p c hη, zoomChart_domain hη (by simpa using hc)⟩

lemma zoomHole_disk (hη : 0 < η) (hc : closedBall c η ⊆ p.source) :
    (zoomHole hη hc).disk = p '' closedBall c η :=
  (zoomChart_image p c hη 1).trans (by rw [mul_one])

lemma mem_zoomHole_disk {hη : 0 < η} {hc : closedBall c η ⊆ p.source} {z} (hz : z ∈ p.source) :
    p z ∈ (zoomHole hη hc).disk ↔ dist z c ≤ η := by
  rw [zoomHole_disk, p.injOn.mem_image_iff hc hz]; rfl

end Round

namespace Impl

/-- Stencil geometry at edge spacing `O(η)`. -/
structure Collar (η : ℝ) (s : Stencil) : Prop where
  hol : HolOn s.map (closedBall 0 4)
  near (i : s.ι) {z} : ‖z‖ ≤ 4 → s.map z ∈ (s.H.hole i).disk → dist z (s.pick i) ≤ 3*η
  cover (x) : x ∈ edge → ∃ c, dist x c ≤ 6*η ∧ MapsTo s.map (closedBall c η) s.H.freeᶜ

private theorem exists_collar_on
    {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
    {p : Chart S} (hp : closedBall 0 4 ⊆ p.source)
    {η : ℝ} (hη : 0 < η) (hs : η ≤ 1)
    (a : ι → ℂ) (ha : ∀ i, a i ∈ edge)
    (hsep : Pairwise (fun i j => 4*η < dist (a i) (a j)))
    (hnet : ∀ x ∈ edge, ∃ i, dist x (a i) ≤ 4*η) :
    ∃ s, Collar η s := by
  let q := 1 + 2*η
  have hq : 1 ≤ q := by unfold q; linarith
  have hq' : 0 < q := zero_lt_one.trans_le hq
  let c (i) := (q:ℂ) * a i
  have hn (i) : ‖a i‖ = 1 := mem_sphere_zero_iff_norm.mp (ha i)
  have hc (i) : ‖c i‖ = 1 + 2*η := by
    unfold c
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hq'.le]
  have hd (i) : dist (c i) (a i) = 2*η := by
    have : c i - a i = ((2*η : ℝ):ℂ) * a i := by unfold c q; push_cast; ring
    rw [dist_eq_norm_sub, this, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hball (i) : closedBall (c i) η ⊆ p.source := by
    refine (closedBall_subset_closedBall' ?_).trans hp
    rw [dist_zero_right, hc]; linarith
  let hole (i) := zoomHole hη (hball i)
  have hdisj : Pairwise (fun i j => Disjoint (hole i).disk (hole j).disk) := by
    intro i j hij
    unfold hole
    rw [zoomHole_disk, zoomHole_disk]
    refine Disjoint.image ?_ p.injOn (hball i) (hball j)
    apply closedBall_disjoint_closedBall
    calc
      η + η < dist (a i) (a j) := lt_trans (by linarith) (hsep hij)
      _ ≤ dist (c i) (c j) := by
        unfold c
        rw [dist_eq_norm_sub, dist_eq_norm_sub, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hq'.le]
        exact le_mul_of_one_le_left (norm_nonneg _) hq
  let H : Config S ι := ⟨hole, hdisj⟩
  have hdom : disk ⊆ p.source := (closedBall_subset_closedBall (by norm_num)).trans hp
  have hclean : MapsTo p disk H.free := by
    intro z hz
    refine H.mem_free.mpr (fun i hi => ?_)
    have h := (mem_zoomHole_disk (hc:=hball i) (hη:=hη) (hdom hz)).mp hi
    have wz := mem_closedBall_zero_iff.mp hz
    linarith [hc i, norm_sub_norm_le (c i) z, dist_comm z (c i), dist_eq_norm_sub (c i) z]
  let s : Stencil := ⟨S, ι, H, a, ha, p, p.hol.mono hdom, hclean⟩
  refine ⟨s, p.hol.mono hp, ?_, ?_⟩
  · intro i z hz hi
    change dist z (a i) ≤ _
    have hz' := hp (mem_closedBall_zero_iff.mpr hz)
    exact (dist_triangle z (c i) (a i)).trans (by linarith [(mem_zoomHole_disk (hc:=hball i) (hη:=hη) hz').mp hi, hd i])
  · intro x hx
    obtain ⟨i, hi⟩ := hnet x hx
    refine ⟨c i, (dist_triangle x (a i) _).trans (by rw [dist_comm (a i), hd]; linarith), ?_⟩
    intro z hz h
    exact H.mem_free.mp h i ((mem_zoomHole_disk (hc:=hball i) (hη:=hη) (hball i hz)).mpr hz)

theorem exists_collar {η : ℝ} (hη : 0 < η) (hs : η ≤ 1) :
    ∃ s, Collar η s := by
  obtain ⟨p,hp,-⟩ := exists_chart_ball (0 : Torus) 4 univ_mem
  obtain ⟨n,hf,hn,hsep,hnet⟩ := exists_net (isCompact_sphere (0:ℂ) 1).totallyBounded
    (show 0 < 4*η by positivity)
  have := hf.to_subtype
  have : Nonempty n := by
    obtain ⟨x,hx,-⟩ := hnet 1 (by simp)
    exact ⟨⟨x,hx⟩⟩
  refine exists_collar_on hp hη hs (Subtype.val : n → ℂ) (fun i => hn i.2)
    (fun i j hij => hsep i.2 j.2 (Subtype.val_injective.ne hij)) (fun x hx => ?_)
  obtain ⟨a,ha,h⟩ := hnet x hx
  exact ⟨⟨a,ha⟩, h⟩

def spacing (n : ℕ) : ℝ := 1 / (n+1)

lemma spacing_pos (n : ℕ) : 0 < spacing n := by unfold spacing; positivity

lemma spacing_le (n : ℕ) : spacing n ≤ 1 := div_le_self zero_le_one (by simp)

lemma spacing_tendsto : Tendsto spacing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def stencil (n : ℕ) : Stencil := (exists_collar (spacing_pos n) (spacing_le n)).choose

lemma stencil_collar (n : ℕ) : Collar (spacing n) (stencil n) :=
  (exists_collar (spacing_pos n) (spacing_le n)).choose_spec

end Impl

/-! Disk automorphisms -/

open scoped ComplexConjugate
variable {a z : ℂ}

def move (a z : ℂ) : ℂ := (z+a) / (1 + conj a * z)

@[simp] lemma move_zero (a) : move a 0 = a := by simp [move]

lemma move_den (ha : a ∈ inner) (hz : z ∈ disk) : 1 + conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt
      (mem_ball_zero_iff.mp ha)
  intro he
  rw [show conj a * z = -1 by linear_combination he] at h
  simp at h

lemma move_norm (a z : ℂ) :
    ‖1 + conj a * z‖^2 - ‖z+a‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, map_add, map_one, map_mul, starRingEnd_self_apply]
  ring

lemma move_inner (ha : a ∈ inner) : MapsTo (move a) inner inner := by
  intro z hz
  have hd := norm_pos_iff.mpr (move_den ha (ball_subset_closedBall hz))
  rw [mem_ball_zero_iff, move, norm_div, div_lt_one hd, ← sq_lt_sq₀ (norm_nonneg _) hd.le,
    ← sub_pos, move_norm]
  rw [mem_ball_zero_iff] at ha hz
  exact mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])

lemma move_edge (ha : a ∈ inner) : MapsTo (move a) edge edge := by
  intro z hz
  have hd := norm_pos_iff.mpr (move_den ha (sphere_subset_closedBall hz))
  rw [mem_sphere_zero_iff_norm, move, norm_div, div_eq_one_iff_eq hd.ne']
  have h := move_norm a z
  rw [mem_sphere_zero_iff_norm.mp hz] at h
  nlinarith [norm_nonneg (z+a)]

lemma move_disk (ha : a ∈ inner) : MapsTo (move a) disk disk := by
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hz | hz
  · exact ball_subset_closedBall (move_inner ha hz)
  · exact sphere_subset_closedBall (move_edge ha hz)

lemma move_hol (ha : a ∈ inner) : HolOn (move a) disk := by
  intro z hz
  rw [holAt_complex]
  exact (analyticAt_id.add analyticAt_const).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (move_den ha hz)

lemma move_lip {s : Set ℂ} (hs : IsCompact s) (hm : s ⊆ inner) :
    ∃ L, LipschitzOnWith L (Function.uncurry move) (s ×ˢ disk) := by
  refine lipschitz_compact (hs.prod (isCompact_closedBall ..)) (fun x hx => ?_)
  apply ContDiffAt.lipAt (𝕂:=ℝ)
  unfold Function.uncurry move
  have hc : ContDiffAt ℝ 1 (fun y => conj y.1) x := Complex.conjCLE.contDiff.contDiffAt.comp _ contDiffAt_fst
  simp only [div_eq_mul_inv]
  fun_prop (disch := exact move_den (hm hx.1) hx.2)

lemma IsDisk.move {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X] {f : ℂ → X}
    (hf : IsDisk f) (ha : a ∈ inner) : IsDisk (f ∘ move a) :=
  hf.comp (move_hol ha).continuousOn ((move_hol ha).mono ball_subset_closedBall)
    (move_inner ha) (move_disk ha)

/-- Move comparison on the disk implies interior regularity. -/
lemma move_nice {X : Type*} [MetricSpace X] {f : ℂ → X} {L}
    (hf : LipschitzOnWith L f edge)
    (h : ∀ a ∈ inner, ∀ b ∈ inner, ∀ d,
      (∀ w ∈ edge, dist (f (move a w)) (f (move b w)) ≤ d) → dist (f a) (f b) ≤ d)
    (hz : z ∈ inner) :
    NiceAt f z := by
  obtain ⟨s,⟨hz',hs⟩,hm⟩ := (compact_basis_nhds z).mem_iff.mp (isOpen_ball.mem_nhds hz)
  obtain ⟨C,hC⟩ := move_lip hs hm
  refine LipAt.niceAt ⟨L*C, s, hz', LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)⟩
  refine h a (hm ha) b (hm hb) _ (fun w hw => ?_)
  refine (hf.dist_le_mul _ (move_edge (hm ha) hw) _ (move_edge (hm hb) hw)).trans ?_
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    simpa [Prod.dist_eq] using
      hC.dist_le_mul (a,w) ⟨ha, sphere_subset_closedBall hw⟩
        (b,w) ⟨hb, sphere_subset_closedBall hw⟩) L.2

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
