module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.PairBasic

import OAI.NumberTheory.Langlands.BlochKato.HS.BoxEnergy.BoxComplete
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-!
# Elementary operations on trace bounds
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Filter
open scoped Topology

variable {X H : Type} [MetricSpace X]
variable {D D' : DegreePair X} {c c' a b : ℝ}

/-- Stability error. -/
def rad (D : DegreePair X) (c a b : ℝ) (x y : X) : ℝ :=
  Real.sqrt (4 * miss D a b x y * (above D c a b x + miss D a b x y / (a*b)))

lemma above_nonneg (h : D.HasReserve c) (ha : 0 < a) (hb : 0 < b) (x) :
    0 ≤ above D c a b x :=
  sub_nonneg.mpr ((le_div_iff₀' (mul_pos ha hb)).mpr (h ha hb x))

variable [CAT0 X] [CompleteSpace X]

lemma joint_mem (D : DegreePair X) (a b x) : joint D a b x ∈ D.dom :=
  (D.mix a b).prox_mem zero_lt_one x

omit [CompleteSpace X] in
lemma miss_nonneg (a b x) {y : X} (hy : y ∈ D.dom) :
    0 ≤ miss D a b x y := by
  have h := (D.mix a b).le_M zero_lt_one x hy
  unfold miss
  linarith

@[simp] lemma miss_joint (D : DegreePair X) (a b x) :
    miss D a b x (joint D a b x) = 0 := by
  rw [miss, joint, (D.mix a b).M_eq zero_lt_one]
  ring

@[simp] lemma rad_joint (D : DegreePair X) (c a b x) :
    rad D c a b x (joint D a b x) = 0 := by simp [rad]


omit [CompleteSpace X] in
lemma sq_rad (h : D.HasReserve c) (ha : 0 < a) (hb : 0 < b) (x) {y} (hy : y ∈ D.dom) :
    rad D c a b x y ^ 2 =
      4 * miss D a b x y * (above D c a b x + miss D a b x y / (a*b)) := by
  have := miss_nonneg a b x hy
  have := above_nonneg h ha hb x
  exact Real.sq_sqrt (by positivity)

lemma continuous_above (D : DegreePair X) (c) (ha : 0 < a) (hb : 0 < b) :
    Continuous (above D c a b) :=
  (((((D.mix a b).continuous_M zero_lt_one).sub
    (continuous_const.mul (D.h.continuous_M ha))).sub
    (continuous_const.mul (D.v.continuous_M hb))).div_const _).sub continuous_const

lemma continuous_miss_left (D : DegreePair X) (a b y) :
    Continuous (fun x => miss D a b x y) :=
  (((D.mix a b).continuous_M zero_lt_one).sub continuous_const).add
    (((continuous_id.dist continuous_const).pow 2).div_const _)

lemma continuous_rad_left (D : DegreePair X) (c) (ha : 0 < a) (hb : 0 < b) (y) :
    Continuous (fun x => rad D c a b x y) :=
  let h := continuous_miss_left D a b y
  ((continuous_const.mul h).mul ((continuous_above D c ha hb).add (h.div_const _))).sqrt

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {w : X → H}

omit [CAT0 X] [CompleteSpace X] [InnerProductSpace ℝ H] in
lemma Stable.dist_le (h : Stable D w c) (ha : 0 < a) (hb : 0 < b) (x)
    {y} (hy : y ∈ D.dom) :
    dist (w y) (w (joint D a b x)) ≤ rad D c a b x y :=
  Real.le_sqrt_of_sq_le (h ha hb x hy)

omit [InnerProductSpace ℝ H] in
lemma Stable.continuous_joint (h : Stable D w c) (ha : 0 < a) (hb : 0 < b) :
    Continuous (w ∘ joint D a b) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    tendsto_iff_dist_tendsto_zero.mpr ?_
  have hl := (continuous_rad_left D c ha hb (joint D a b x)).tendsto x
  rw [rad_joint] at hl
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun z => (dist_comm ..).trans_le (h.dist_le ha hb z (joint_mem ..))) hl

namespace Trace

lemma of_dense {s : Set X} (hs : Dense s) (hr : D.HasReserve c)
    (hst : Stable D w c) (hp : Pays D w c s) : Trace D w c :=
  ⟨hr, hst, fun _ _ ha hb =>
    BoxEnergy.complete (hp ha hb) hs (hst.continuous_joint ha hb) (continuous_above D c ha hb)⟩

omit [CompleteSpace X] in
lemma mono (h : Trace D w c) (hc : c' ≤ c) : Trace D w c' := by
  have mono (a b x) : above D c a b x ≤ above D c' a b x := sub_le_sub_left hc _
  refine ⟨h.reserve.mono hc, ?_, ?_⟩
  · intro a b ha hb z y hy
    exact (h.stable ha hb z hy).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mono a b z) _) (mul_nonneg (by norm_num) (miss_nonneg a b z hy)))
  · rintro a b ha hb' n v L s e d hv hL hs he ⟨r,hr,hbnd⟩
    exact h.pays ha hb' v L s e d hv hL hs he ⟨r,hr,fun p hp x hx =>
      (mono a b x).trans (hbnd p hp x hx)⟩

lemma post {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {w' : X → H'}
    (h : Trace D w c) (L : H →ₗ[ℝ] H') (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (hw : ∀ x ∈ D.dom, ∀ y ∈ D.dom, w' x - w' y = L (w x - w y)) :
    Trace D w' c := by
  refine ⟨h.reserve, ?_, ?_⟩
  · intro a b ha hb x y hy
    refine le_trans ?_ (h.stable ha hb x hy)
    rw [dist_eq_norm, hw y hy _ (joint_mem ..), dist_eq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL _) _
  · intro a b ha hb n v M s e d hv hM hs he hbnd hd hface
    refine h.pays ha hb v (M.comp L) s e d hv
      (fun z => (hM (L z)).trans (pow_le_pow_left₀ (norm_nonneg _) (hL _) _)) hs he hbnd hd ?_
    simpa only [LinearMap.comp_apply, Function.comp_apply, hw _ (joint_mem ..) _ (joint_mem ..)] using hface

lemma congr {w' : X → H} (h : Trace D w c) (hw : Set.EqOn w w' D.dom) :
    Trace D w' c :=
  h.post LinearMap.id (fun _ => le_rfl) fun _ hx _ hy => congrArg₂ (· - ·) (hw hx).symm (hw hy).symm

omit [CAT0 X] [CompleteSpace X]

private lemma of_joint (h : Trace D w c)
    (e : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → ∃ a' b', 0 < a' ∧ 0 < b' ∧ a*b = a'*b' ∧
       (D'.mix a b).Same (D.mix a' b') ∧ D'.surplus a b = D.surplus a' b') :
    Trace D' w c := by
  constructor
  · intro a b ha hb x
    obtain ⟨_,_,ha',hb',mul,-,eq⟩ := e ha hb
    rw [eq, mul]
    exact h.reserve ha' hb' x
  · intro a b ha hb x y hy
    obtain ⟨_,_,ha',hb',mul,m,eq⟩ := e ha hb
    rw [joint, m.prox, miss, m.M, m.2 hy, above, eq, mul]
    exact h.stable ha' hb' x (m.mem_iff.mp hy)
  · intro a b ha hb
    obtain ⟨_,_,ha',hb',mul,m,eq⟩ := e ha hb
    simp only [joint, funext (m.prox 1), above, eq, mul]
    exact h.pays ha' hb'

lemma same (h : Trace D w c) (e : D.Same D') : Trace D' w c :=
  of_joint h fun _ _ ha hb => ⟨_,_,ha,hb,rfl,e.symm.mix _ _, funext (e.symm.surplus _ _)⟩

lemma swap (h : Trace D w c) : Trace D.swap w c :=
  of_joint h fun _ _ ha hb => ⟨_,_,hb,ha,mul_comm .., D.mix_swap .., funext (D.surplus_swap _ _)⟩

lemma of_forall (h : ∀ c' < c, Trace D w c') : Trace D w c := by
  have ht : Tendsto (fun r => r) (𝓝[<] c) (𝓝 c) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ r in 𝓝[<] c, Trace D w r :=
    mem_of_superset self_mem_nhdsWithin fun r hr => h _ hr
  constructor
  · intro a b ha hb x
    exact le_of_tendsto (ht.const_mul _) (ev.mono fun _ h' => h'.reserve ha hb x)
  · intro a b ha hb x y hy
    exact ge_of_tendsto (((ht.const_sub _).add_const _).const_mul _)
      (ev.mono fun _ h' => h'.stable ha hb x hy)
  · rintro a b ha hb n v L s e d hv hL hs he ⟨r,hr,hbnd⟩ hd hf
    have he' : Tendsto (fun t => e+c-t) (𝓝[<] c) (𝓝 e) :=
      (ht.const_sub _).trans_eq (by simp)
    refine ge_of_tendsto ((he'.const_mul _).const_mul _) ?_
    exact ev.mono fun t h' => h'.pays ha hb v L s (e+c-t) d hv hL hs he
      ⟨r,hr,fun p hp x hx => sub_le_sub_right (sub_le_iff_le_add.mp (hbnd p hp x hx)) _⟩ hd hf

end Trace
end OAI.NumberTheory.Langlands.BlochKato.HS
