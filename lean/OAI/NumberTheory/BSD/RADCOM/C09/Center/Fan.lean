module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Tangent
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Mixed
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Shrink
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Centering

/-!
# Fan increments for a layer

Study the bound in `Tangent.layer` as a function of location `z`
when the increment on the base packet edges is the fan of reversed
probe packets translated by `z`. We make its linear dependence on
location moments explicit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent

open Filter MeasureTheory
open scoped Quaternion Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type}

section
variable {M : Type} [AddCommMonoid M] [StarAddMonoid M]

def fan (i : ι) (q : ι → M) : Edges ι M where
  toFun j k :=
    if j = i then if k = i then 0 else q k
    else if k = i then star (q j)
    else 0
  diag j := by by_cases h : j = i <;> simp [h]
  flip j k := by
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj,hk]

@[simp] lemma fan_left {i : ι} (q : ι → M) {j : ι} (hj : j ≠ i) :
    fan i q i j = q j := by simp [fan,hj]

@[simp] lemma fan_right {i : ι} (q : ι → M) {j : ι} (hj : j ≠ i) :
    fan i q j i = star (q j) := by simp [fan,hj]

@[simp] lemma fan_away {i : ι} (q : ι → M) {j k : ι} (hj : j ≠ i) (hk : k ≠ i) :
    fan i q j k = 0 := by simp [fan,hj,hk]

lemma erase_fan (i : ι) (q : ι → M) :
    (fan i q).erase i = 0 :=
  Edges.ext fun j k => fan_away q j.2 k.2

end

/-- Moment tuple `(μ,ν,q,b)`. -/
abbrev Four := ℝ × ℝ × ℍ × ℝ

def pointM (z : Z G) : Four := (1,z.R,z.s,‖z.s‖)
def profileM (P : Profile G) : Four := (P.mass,P.comass,P.q,P.amp)
def packetM (p : Packet) : Four := (p.mass,p.comass,p.q,p.b)

lemma profileM_add (P Q : Profile G) : profileM (P+Q) = profileM P + profileM Q := by
  ext <;> simp [profileM]

lemma profileM_profile (p : Packet) (h : G.Full) :
    profileM (p.profile G) = packetM p := by
  rw [profileM, Packet.mass_profile, Packet.comass_profile, Packet.q_profile,
    Packet.amp_profile]
  · rfl
  all_goals exact h

lemma pointM_integral (P : Profile G) :
    Integrable (fun z => P z • pointM z) (kappa G) ∧
    (∫ z, P z • pointM z ∂kappa G) = profileM P := by
  simp only [pointM, Prod.smul_mk, smul_eq_mul, mul_one]
  simp_rw [mul_comm _ (Z.R _)]
  have hq := P.integrable_q.prodMk P.integrable_amp
  have hc := P.integrable_R.prodMk hq
  refine ⟨P.integrable.prodMk hc, ?_⟩
  rw [integral_pair P.integrable hc, integral_pair P.integrable_R hq,
    integral_pair P.integrable_q P.integrable_amp]
  rfl

lemma transfer (P : Profile G) (L : Four →L[ℝ] ℝ) (U : Set (Z G)) (hne : U.Nonempty)
    (hs : P.support ⊆ U) {α : Type} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ z ∈ U, f ≤ᵃ[l] (fun _ => P.mass * L (pointM z) + c)) :
    f ≤ᵃ[l] (fun _ => L (profileM P) + c) := by
  obtain ⟨hi,hM⟩ := pointM_integral P
  rcases P.mass_nonneg.eq_or_lt with he|hp
  · have hm : profileM P = 0 := by
      rw [← hM]
      refine (integral_congr_ae ?_).trans (integral_zero ..)
      filter_upwards [P.mass_eq_zero_iff.mp he.symm] with z hz
      rw [show P z = 0 from hz, zero_smul]
    obtain ⟨z,hz⟩ := hne
    rw [hm,map_zero]
    simpa [← he] using h z hz
  apply ALE.of_eps
  intro ε hε
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ U, P.mass * L (pointM z) ≤ L (profileM P) + ε := by
    by_contra! hl
    let b := (L (profileM P) + ε) / P.mass
    have hb : P.mass * b ≤ L (profileM P) := by
      rw [← hM, ← L.integral_comp_comm hi, Profile.mass, ← integral_mul_const]
      refine integral_mono (P.integrable.mul_const b) (L.integrable_comp hi)
        (fun z => ?_)
      dsimp
      rw [map_smul, smul_eq_mul]
      by_cases hz : z ∈ P.support
      · exact mul_le_mul_of_nonneg_left
          ((div_le_iff₀' hp).mpr (hl z (hs hz)).le) (P.nonneg z)
      · simp [P.eq_zero_of_notMem_support hz]
    unfold b at hb
    rw [mul_div_cancel₀ _ hp.ne'] at hb
    linarith
  exact (h z hz).trans (ALE.const (by linarith))

variable (i : ι) (p : ι → Packet) (b : ι → ℝ)

def spokes (z : Z G) := fan i (fun j => (star (p j)).rt z)

variable [Fintype ι]

/-- Integrated mixed terms on fan. -/
def fanQ (m : Four) : HMat ι where
  mat := .ofMatrix (.of (fun j k => fan i (fun h => star (p h).q * m.2.2.1) k j))
  adj_mat := by apply QMat.ext; intro j k; simp [Edges.flip]

lemma fanQ_apply (m : Four) (j k : ι) :
    fanQ i p m j k = fan i (fun h => star (p h).q * m.2.2.1) k j := rfl

lemma fanQ_add (m n : Four) :
    fanQ i p (m+n) = fanQ i p m + fanQ i p n := by
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [fanQ_apply,hj,hk,mul_add]

lemma fanQ_smul (m : Four) (c : ℝ) :
    fanQ i p (c • m) = c • fanQ i p m := by
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [fanQ_apply,hj,hk]

open Finset

def fanWidth (m : Four) (j : ι) : ℝ :=
  b j * m.1 -
    if j = i then m.2.1 * ∑ k ∈ univ.erase i, (p k).mass
    else m.1 * (p j).comass

lemma fanWidth_add (m n : Four) :
    fanWidth i p b (m+n) = fanWidth i p b m + fanWidth i p b n := by
  funext j; by_cases h : j = i <;> simp [fanWidth,h] <;> ring

lemma fanWidth_smul (m : Four) (c : ℝ) :
    fanWidth i p b (c • m) = c • fanWidth i p b m := by
  funext j; by_cases h : j = i <;> simp [fanWidth,h] <;> ring

variable (a) in
def fanMat (m : Four) := fanQ i p m + wdiag a (fanWidth i p b m)

lemma fanWidth_point (z : Z G) :
    fanWidth i p b (pointM z) = b - (spokes i p z).fee := by
  funext j
  simp only [fanWidth,pointM,mul_one,one_mul,Pi.sub_apply,Edges.fee_eq_comass]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, ← add_sum_erase _ _ (mem_univ i), Edges.diag,
      Packet.comass_zero, zero_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k hk => by simp [spokes,(mem_erase.mp hk).1]
  · rw [ite_eq_right hj, sum_eq_single i]
    · simp [spokes,hj]
    · intro k _ hk; simp [spokes,hj,hk]
    · simp

lemma fanMat_point (z : Z G) :
    fanMat a i p b (pointM z) = (spokes i p z).coeff a (b - (spokes i p z).fee) := by
  rw [fanMat, fanWidth_point, add_comm]
  apply HMat.ext_apply; intro j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [Edges.coeff_apply,fanQ_apply,spokes,pointM,hj,hk,sub_div]

def fanErr (r : ι → ℕ) (m : Four) : ℝ :=
  ∑ j ∈ univ.erase i,
    (m.2.2.2 * (p j).δ +
      if r i < r j then m.2.1 * (p j).mass else m.1 * (p j).comass)

lemma fanErr_add (r : ι → ℕ) (m n : Four) :
    fanErr i p r (m+n) = fanErr i p r m + fanErr i p r n := by
  unfold fanErr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r i < r j <;> simp [h] <;> ring

lemma fanErr_smul (r : ι → ℕ) (m : Four) (c : ℝ) :
    fanErr i p r (c • m) = c * fanErr i p r m := by
  unfold fanErr
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r i < r j <;> simp [h] <;> ring

lemma sum_incident (f : ι → ι → ℝ) (hi : f i i = 0)
    (hoff : ∀ j k, j ≠ i → k ≠ i → f j k = 0) :
    ∑ j, ∑ k, f j k = ∑ j ∈ univ.erase i, (f i j + f j i) := by
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (f i) (mem_univ i), hi, zero_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j hj =>
    sum_eq_single_of_mem i (mem_univ _) fun k _ hk => hoff _ _ (mem_erase.mp hj).1 hk

lemma fanErr_point {r : ι → ℕ} (hr : r.Injective) (z : Z G) :
    fanErr i p r (pointM z) = (spokes i p z).err r := by
  rw [Edges.err_eq, sum_incident i]
  · unfold fanErr
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne (hr.ne (Ne.symm hj')) with h|h
    · simp [h,h.le,h.not_ge,spokes,hj',pointM,Z.norm_s]
    · simp [h.not_gt,h.le,h.not_ge,spokes,hj',pointM,Z.norm_s]
  · simp
  · intro j k hj hk; simp [spokes,hj,hk]

lemma lim_fanQ (m : Four) :
    Tendsto (fun n => fanQ i (fun j => (p j).shrink n) m) atTop (𝓝 (fanQ i p m)) := by
  refine HMat.tendsto_iff_apply.mpr fun j k => ?_
  simp only [fanQ_apply]
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k; simp
  · subst j; simp only [fan_right _ hk]
    exact ((p k).tendsto_q_shrink.star.mul_const _).star
  · subst k; simp only [fan_left _ hj]
    exact (p j).tendsto_q_shrink.star.mul_const _
  · simp only [fan_away _ hk hj]; exact tendsto_const_nhds

lemma lim_fanMat (m : Four) :
    Tendsto (fun n => fanMat a i (fun j => (p j).shrink n) b m)
      atTop (𝓝 (fanMat a i p b m)) := by
  unfold fanMat
  refine (lim_fanQ ..).add (((continuous_wdiag a).tendsto _).comp
    (tendsto_pi_nhds.mpr fun j => ?_))
  unfold fanWidth
  refine tendsto_const_nhds.sub ?_
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact (tendsto_finsetSum _ (fun k _ => (p k).tendsto_mass_shrink)).const_mul _
  · simp only [ite_eq_right hj]
    exact (p j).tendsto_comass_shrink.const_mul _

lemma lim_fanErr (r : ι → ℕ) (m : Four) :
    Tendsto (fun n => fanErr i (fun j => (p j).shrink n) r m)
      atTop (𝓝 (fanErr i p r m)) := by
  unfold fanErr
  refine tendsto_finsetSum _ fun j _ => ((p j).tendsto_δ_shrink.const_mul _).add ?_
  by_cases h : r i < r j
  · simp only [ite_eq_left h]; exact (p j).tendsto_mass_shrink.const_mul _
  · simp only [ite_eq_right h]; exact (p j).tendsto_comass_shrink.const_mul _

variable {S : Sky G a} {B : Edges ι Packet} {r : ι → ℕ} (T : Tangent S B r)

def fanRate : Four →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun m => T.lin (fanMat a i p b m) + T.N * fanErr i p r m
    map_add' := by
      intro m n
      simp [fanMat,fanQ_add,fanWidth_add,fanErr_add]; ring
    map_smul' := by
      intro c m
      simp [fanMat,fanQ_smul,fanWidth_smul,fanErr_smul]; ring }

lemma fanRate_eq (m : Four) :
    T.fanRate i p b m = T.lin (fanMat a i p b m) + T.N * fanErr i p r m := rfl

lemma fanRate_point (hr : r.Injective) (z : Z G) :
    T.fanRate i p b (pointM z) = T.bound (spokes i p z) (b-(spokes i p z).fee) := by
  rw [fanRate_eq,fanMat_point,fanErr_point _ _ hr]
  rfl

lemma lim_fanRate (m : Four) :
    Tendsto (fun n => T.fanRate i (fun j => (p j).shrink n) b m)
      atTop (𝓝 (T.fanRate i p b m)) :=
  ((T.lin.continuous.tendsto _).comp (lim_fanMat i p b m)).add
    ((lim_fanErr i p r m).const_mul _)

end OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent
