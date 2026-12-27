module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Clip

@[expose] public section
noncomputable section

/-!
Fine slope grid. A rotation for each fine slab, ensuring the nominal
incidence: all target frequencies land inside that source slab and
obey the required ratio.

In coordinates: if target slope is σ, the two source coordinates
relative to target horizontal size are
  q * (1 - t * σ), q * (t + σ),

where t is center source slope and q is cosine of the rotation angle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
open scoped RealInnerProductSpace
open Real Set

private lemma spin {a b : Base} (eq : ‖a‖ = ‖b‖) :
    ∃ g : Frame, g a = b ∧ ∀ x, ⟪x,a⟫ = ⟪x,b⟫ → g x = x := by
  refine ⟨_,Submodule.reflection_sub eq,?_⟩
  intro x h
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,h,sub_self]

private lemma match_frame {a b : Base} {e n : Axis}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (orth : ⟪a,b⟫ = 0)
    (perp : ⟪e.val,n.val⟫ = 0) :
    ∃ v : Frame, v a = e.val ∧ v b = n.val := by
  obtain ⟨g,ga,-⟩ := spin (ha.trans e.prop.symm)
  obtain ⟨k,kb,fix⟩ := spin ((g.norm_map b).trans (hb.trans n.prop.symm))
  refine ⟨g.trans k,?_,?_⟩
  · rw [LinearIsometryEquiv.trans_apply,ga]
    refine fix _ ?_
    rw [perp, ← ga,g.inner_map_map,orth]
  · rw [LinearIsometryEquiv.trans_apply]
    exact kb

/-- Cosine at given slope. -/
def cosine (t) := (SlopeLaw.root t)⁻¹

lemma cosine_pos (t) : 0 < cosine t := inv_pos.mpr (SlopeLaw.root_pos t)

lemma cosine_eq (t) : cosine t^2 * (1+t^2) = 1 := by
  rw [cosine, ← SlopeLaw.root_sq,inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (SlopeLaw.root_pos t).ne')]

lemma root_one (t) : 1 ≤ SlopeLaw.root t := by
  nlinarith [SlopeLaw.root_pos t, SlopeLaw.root_sq t]

lemma cosine_unit (t) : cosine t ≤ 1 := inv_le_one_of_one_le₀ (root_one t)

lemma cosine_near {t u η} (ht : 1 ≤ t) (htu : t ≤ u) (hu : u ≤ 2)
    (near : u ≤ t+η) :
    cosine u ∈ Icc (cosine t - 2*η) (cosine t) := by
  have rt := root_one t
  have ru := root_one u
  have le : SlopeLaw.root t ≤ SlopeLaw.root u := by
    nlinarith [SlopeLaw.root_sq t,SlopeLaw.root_sq u]
  have gap : SlopeLaw.root u - SlopeLaw.root t ≤ 2*η := by
    have sq := mul_le_mul (show u-t ≤ η by linarith)
      (show u+t ≤ 4 by linarith) (by linarith) (by linarith)
    nlinarith only [sq,SlopeLaw.root_sq t,SlopeLaw.root_sq u,
      mul_le_mul_of_nonneg_left (add_le_add ru rt) (sub_nonneg.mpr le)]
  unfold cosine
  refine ⟨?_,inv_anti₀ (SlopeLaw.root_pos t) le⟩
  rw [sub_le_comm,inv_sub_inv (SlopeLaw.root_pos t).ne' (SlopeLaw.root_pos u).ne']
  exact (div_le_self (sub_nonneg.mpr le) (one_le_mul_of_one_le_of_one_le rt ru)).trans gap

lemma broad (τ : Dial) (x₀ : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ t + τ.η ≤ 2 ∧ cosine t = ratio x₀ := by
  have ct : Continuous cosine := by
    unfold cosine
    apply Continuous.inv₀ _ (fun t => (SlopeLaw.root_pos t).ne')
    unfold SlopeLaw.root
    fun_prop
  have low : cosine 1.9 ≤ 0.5 := by nlinarith [cosine_eq 1.9]
  have high : 0.501 ≤ cosine 1 := by nlinarith [cosine_eq 1,cosine_pos 1]
  obtain ⟨t,⟨l,r⟩,eq⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 1.9)
    ct.continuousOn ⟨low.trans (ratio_low x₀),(ratio_high x₀).trans high⟩
  exact ⟨t,l,by linarith [τ.tiny],eq⟩

namespace Slit
variable {τ : Dial} (s : Slit τ)

private lemma geometry {t x} (ht : t ∈ Icc (1:ℝ) 2)
    (gap : |cosine t - ratio x| ≤ 4*τ.η)
    {E Z H N : ℝ} (pos : 0 < E) (m : Z/E ∈ Icc s.l s.r)
    (left : H = cosine t * (E - t * Z))
    (right : N = cosine t * (t * E + Z)) :
    (0 < H ∧ N/H ∈ Icc (t - 50*s.δ) (t + 50*s.δ)) ∧
      H ∈ Icc (τ.lo x * E) (τ.hi x * E) := by
  have small : |Z| ≤ s.δ * E :=
    (div_le_iff₀ pos).mp (by
      rw [← abs_of_pos pos, ← abs_div,abs_le,δ]
      constructor <;> linarith [m.1,m.2,s.low,s.high])
  have a := s.pos
  have t0 := one_pos.trans_le ht.1
  have cq := cosine_pos t
  have prod := mul_le_mul (cosine_unit t) ht.2 t0.le zero_le_one
  have d : |H - cosine t * E| ≤ (1 * 2) * (τ.η * E) := by
    rw [left,mul_sub,sub_right_comm,sub_self,zero_sub, abs_neg, ← mul_assoc,abs_mul,abs_of_pos (mul_pos cq t0)]
    exact mul_le_mul prod (small.trans (mul_le_mul_of_nonneg_right
      (by linarith [s.small]) pos.le)) (abs_nonneg _) (by norm_num)
  rw [abs_le] at gap d
  have ratio : H ∈ Icc (τ.lo x * E) (τ.hi x * E) := by
    unfold Dial.lo Dial.hi
    have e := τ.η_pos.le
    constructor
    · linear_combination E * gap.1 + d.1 + (4*E)*e
    · linear_combination E * gap.2 + d.2 + (4*E)*e
  have high : 0.1 * E ≤ H := (mul_le_mul_of_nonneg_right
    (by linarith [τ.lo_low x]) pos.le).trans ratio.1
  have hp : 0 < H := by linarith only [high,pos]
  have slope : |N - t * H| ≤ 50 * s.δ * H := calc
    _ = |cosine t * (1 + t^2) * Z| := by rw [left,right]; congr 1; ring
    _ ≤ (1*5) * (s.δ * E) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < cosine t * (1+t^2))]
      exact mul_le_mul (mul_le_mul (cosine_unit t) (by nlinarith only [ht.2,t0])
        (by positivity) zero_le_one) small (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linear_combination (50*s.δ) * high
  refine ⟨⟨hp,?_⟩,ratio⟩
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [abs_le.mp slope]

lemma aim {n : Axis} (perp : ⟪s.e.val,n.val⟫ = 0)
    {A B t} (ht : t ∈ Icc (1:ℝ) 2)
    (low : A ≤ t - 50*s.δ) (high : t + 50*s.δ ≤ B) :
    ∃ v : Frame, ∀ u : Frame, ∀ x, |cosine t - ratio x| ≤ 4*τ.η →
      τ.Hits x (.slab (u.turn s.e) (u.turn n) A B) (s.atFrame (u*v)) := by
  let a := cosine t • (s.e.val - t • s.z.val)
  let b := cosine t • (t • s.e.val + s.z.val)
  have ortho := s.orth
  have rev := (real_inner_comm ..).trans ortho
  have aa : ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 := by
    have iff (x : Base) : ‖x‖ = 1 ↔ ⟪x,x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      constructor
      · intro h; rw [h,one_pow]
      · intro h; nlinarith only [h,norm_nonneg x]
    rw [iff,iff b]
    simp only [a,b, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, ortho, rev, (iff _).mp s.e.prop,
      (iff _).mp s.z.prop]
    refine ⟨?_,?_,?_⟩
    · linear_combination cosine_eq t
    · linear_combination cosine_eq t
    · ring
  obtain ⟨v,va,vb⟩ := match_frame aa.1 aa.2.1 aa.2.2 perp
  refine ⟨v,?_⟩
  intro u x gap q hq
  rw [atFrame,Sector.mem_slab] at hq
  obtain ⟨⟨pos,m⟩,r⟩ := s.geometry ht gap hq.1 hq.2
    (H := horizontal (u.turn s.e) q) (N := horizontal (u.turn n) q)
    (by
      rw [horizontal_fst,Frame.turn_val, ← va]
      simp only [a,map_sub,map_smul,real_inner_smul_left,inner_sub_left,horizontal_fst]
      rfl)
    (by
      rw [horizontal_fst,Frame.turn_val, ← vb]
      simp only [b,map_add,map_smul,real_inner_smul_left,inner_add_left,horizontal_fst]
      rfl)
  exact ⟨Sector.mem_slab.mpr ⟨pos, Icc_subset_Icc low high m⟩,r⟩

/-- Number of fine slabs per broad slab. -/
def k := ⌊τ.η / (100*s.δ)⌋₊

lemma k_high : (s.k:ℝ) * (100*s.δ) ≤ τ.η := by
  have := s.pos
  have := τ.η_pos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

lemma k_low : τ.η ≤ s.k * (3200 * s.share) := by
  have a := s.pos
  have hi : τ.η ≤ ((s.k:ℝ)+1) * (100*s.δ) :=
    ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
  have b : τ.η ≤ s.k * (200*s.δ) := by linarith [s.small]
  linear_combination b + (3200 * (s.k:ℝ)) * s.share_ge

lemma k_pos : (0:ℝ) < s.k :=
  pos_of_mul_pos_left (τ.η_pos.trans_le s.k_low) (by have := s.share_pos; positivity)

lemma grid {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x₁)
    (hx₁ : x₁ ≤ 1) (near : x₁ ≤ x₀ + τ.η) :
    ∃ f : ℕ → ℝ, Monotone f ∧ 1 ≤ f 0 ∧ f s.k = f 0 + τ.η ∧
      ∀ n : Axis, ⟪s.e.val,n.val⟫ = 0 →
      ∀ i : Fin s.k, ∃ v : Frame, ∀ u : Frame, ∀ x ∈ Icc x₀ x₁,
        τ.Hits x (.slab (u.turn s.e) (u.turn n) (f i) (f (i.val+1))) (s.atFrame (u*v)) := by
  obtain ⟨t,lo,hi,eq⟩ := broad τ x₀
  let w := τ.η / s.k
  let f (i : ℕ) := t + i*w
  have wp : 0 < w := div_pos τ.η_pos s.k_pos
  have wide : 100*s.δ ≤ w := (le_div_iff₀' s.k_pos).mpr s.k_high
  have zero : f 0 = t := by simp [f]
  have last : f s.k = t + τ.η := congrArg (t+·) (mul_div_cancel₀ _ s.k_pos.ne')
  have mono : Monotone f := fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) wp.le)
  refine ⟨f,mono,zero.symm ▸ lo,last.trans (by rw [zero]),?_⟩
  intro n perp i
  let c := f i + w/2
  have succ : f (i.val+1) = f i + w := by simp [f]; ring
  have tc : t ≤ c := (zero.ge.trans (mono (Nat.zero_le i.val))).trans
    (le_add_of_nonneg_right (by positivity))
  have ct : c ≤ t + τ.η := by
    apply le_trans _ ((mono i.isLt).trans_eq last)
    rw [succ]
    unfold c
    linarith only [wp]
  obtain ⟨v,hv⟩ := s.aim perp ⟨lo.trans tc,ct.trans hi⟩
    (A := f i) (B := f (i.val+1))
    (by unfold c; linarith only [wide])
    (by rw [succ]; unfold c; linarith only [wide])
  refine ⟨v,fun u x m => hv u x ?_⟩
  have d := cosine_near lo tc (ct.trans hi) ct
  rw [eq,ratio_eq ⟨hx₀,hx.trans hx₁⟩] at d
  rw [ratio_eq ⟨hx₀.trans m.1,m.2.trans hx₁⟩,abs_le]
  constructor <;> linarith only [m.1,m.2,d.1,d.2,near]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Slit
