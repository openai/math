module
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Profile mass, comass and pseudometric
-/

@[expose] public noncomputable section
open Set Function MeasureTheory Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Profile
variable {G : QGroup}

variable {ι : Type*} (P Q T : Profile G)
variable {S : Set (Z G)} {a b : ℝ}

/-! ### Mass -/

lemma mass_nonneg : 0 ≤ P.mass := integral_nonneg P.nonneg

lemma mass_mono {P Q : Profile G} (h : P ≤ Q) : P.mass ≤ Q.mass :=
  integral_mono P.integrable Q.integrable h

lemma mass_eq_zero_iff : P.mass = 0 ↔ P.toFun =ᵐ[kappa G] 0 :=
  integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall P.nonneg) P.integrable

@[simp] lemma mass_zero : (0 : Profile G).mass = 0 := integral_zero _ _

lemma Lsc.mass_pos {P : Profile G} (h : P.Lsc) (hne : P ≠ 0) : 0 < P.mass := by
  apply (integral_pos_iff_support_of_nonneg P.nonneg P.integrable).mpr
  apply h.isOpen_support.measure_pos (kappa G)
  by_contra h'
  exact hne (ext fun z => P.eq_zero_of_notMem_support (fun hz => h' ⟨z, hz⟩))

@[simp] lemma mass_add : (P + Q).mass = P.mass + Q.mass :=
  integral_add P.integrable Q.integrable

lemma mass_sum (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum (⟨⟨mass, mass_zero⟩, mass_add⟩ : Profile G →+ ℝ) f s

lemma mass_sub {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).mass = P.mass - Q.mass :=
  eq_sub_of_add_eq (by rw [← mass_add, tsub_add_cancel_of_le h])

lemma mass_scale (c : ℝ) : (P.scale c).mass = max 0 c * P.mass :=
  integral_const_mul _ P

lemma mass_scale_of_nonneg (ha : 0 ≤ a) : (P.scale a).mass = a * P.mass := by
  rw [mass_scale, max_eq_right ha]

lemma mass_piece (h : MeasurableSet S) :
    (P.piece S).mass = ∫ z in S, P z ∂kappa G := by
  simp only [mass, piece_apply _ h, integral_indicator h]

lemma mass_step (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (b : ℝ) :
    (step S b).mass = (kappa G).real S * max 0 b := by
  simp only [mass, step_apply hm hs, integral_indicator hm, setIntegral_const, smul_eq_mul]

lemma mass_step_of_nonneg (hm : MeasurableSet S) (hs : Bornology.IsBounded S) (hb : 0 ≤ b) :
    (step S b).mass = (kappa G).real S * b := by
  rw [mass_step hm hs, max_eq_right hb]

@[simp] lemma mass_rt (x : Z G) : (P.rt x).mass = P.mass :=
  integral_mul_right_eq_self P x⁻¹

@[simp] lemma mass_ltv (x : Z G) : (P.ltv x).mass = P.mass :=
  integral_mul_left_eq_self P x⁻¹

lemma mass_sub_eq_zero_iff :
    (P - Q).mass = 0 ↔ P.toFun ≤ᵐ[kappa G] Q := by
  rw [mass_eq_zero_iff]
  unfold EventuallyLE EventuallyEq
  simp [sub_apply]

/-! ### Comass -/

@[simp] lemma mass_rev : P.rev.mass = P.comass :=
  integral_inv_eq_self (fun z => z.R * P z) _

@[simp] lemma comass_rev : P.rev.comass = P.mass := by rw [← mass_rev, rev_rev]

lemma comass_nonneg : 0 ≤ P.comass := by rw [← mass_rev]; exact P.rev.mass_nonneg

lemma comass_mono {P Q : Profile G} (h : P ≤ Q) : P.comass ≤ Q.comass := by
  rw [← mass_rev, ← mass_rev]
  exact mass_mono (rev_mono h)

@[simp] lemma comass_zero : (0 : Profile G).comass = 0 := by rw [← mass_rev, rev_zero, mass_zero]

@[simp] lemma comass_add : (P + Q).comass = P.comass + Q.comass := by
  rw [← mass_rev, rev_add, mass_add, mass_rev, mass_rev]

lemma comass_sum (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).comass = ∑ i ∈ s, (f i).comass :=
  map_sum (⟨⟨comass, comass_zero⟩, comass_add⟩ : Profile G →+ ℝ) f s

lemma comass_sub {P Q : Profile G} (h : Q ≤ P) :
    (P - Q).comass = P.comass - Q.comass :=
  eq_sub_of_add_eq (by rw [← comass_add, tsub_add_cancel_of_le h])

lemma comass_scale (c : ℝ) : (P.scale c).comass = max 0 c * P.comass := by
  rw [← mass_rev, rev_scale, mass_scale, mass_rev]

lemma comass_scale_of_nonneg (ha : 0 ≤ a) : (P.scale a).comass = a * P.comass := by
  rw [comass_scale, max_eq_right ha]

@[simp] lemma comass_rt (x : Z G) : (P.rt x).comass = x.R * P.comass := by
  rw [← mass_rev, rev_rt, mass_scale_of_nonneg _ x.R_pos.le, mass_ltv, mass_rev]

@[simp] lemma comass_ltv (x : Z G) : (P.ltv x).comass = x.R * P.comass := by
  rw [← mass_rev, rev_ltv, mass_scale_of_nonneg _ x.R_pos.le, mass_rt, mass_rev]

lemma comass_le (h : ∀ z ∈ P.support, z.R ≤ b) : P.comass ≤ b * P.mass := by
  rw [mass, ← integral_const_mul]
  refine integral_mono P.integrable_R (P.integrable.const_mul _) (fun z => ?_)
  by_cases hz : P z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (h z hz) (P.nonneg z)

lemma le_comass (h : ∀ z ∈ P.support, a ≤ z.R) : a * P.mass ≤ P.comass := by
  rw [mass, ← integral_const_mul]
  refine integral_mono (P.integrable.const_mul _) P.integrable_R (fun z => ?_)
  by_cases hz : P z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (h z hz) (P.nonneg z)

/-! ### Distance -/

lemma dist_eq_mass_sub_add_mass_sub : dist P Q = (P - Q).mass + (Q - P).mass := by
  rw [dist_eq, ← mass_add]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [add_apply, sub_apply, sub_apply, ← posPart_add_negPart, ← neg_sub (P z)]
  rfl

lemma dist_eq_mass_sub_of_le {P Q : Profile G} (h : Q ≤ P) :
    dist P Q = P.mass - Q.mass := by
  rw [dist_eq_mass_sub_add_mass_sub, tsub_eq_zero_of_le h, mass_zero, add_zero, mass_sub h]

@[simp] lemma dist_zero : dist P 0 = P.mass := by
  rw [dist_eq_mass_sub_of_le zero_le, mass_zero, sub_zero]

@[simp] lemma zero_dist : dist 0 P = P.mass := by rw [dist_comm, dist_zero]

lemma dist_eq_zero_iff : dist P Q = 0 ↔ P.toFun =ᵐ[kappa G] Q := by
  rw [dist_eq_mass_sub_add_mass_sub,
    add_eq_zero_iff_of_nonneg (mass_nonneg _) (mass_nonneg _), mass_sub_eq_zero_iff, mass_sub_eq_zero_iff]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le, h.symm.le⟩⟩

lemma abs_mass_sub_le_dist : |P.mass - Q.mass| ≤ dist P Q := by
  simpa only [dist_zero] using abs_dist_sub_le P Q 0

@[fun_prop] lemma continuous_mass : Continuous (mass (G := G)) := by
  simpa only [dist_zero, id_eq] using
    (continuous_id.dist (continuous_const (y := (0 : Profile G))))

@[simp] lemma dist_rt (x : Z G) : dist (P.rt x) (Q.rt x) = dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← rt_sub, ← rt_sub, mass_rt, mass_rt,
    dist_eq_mass_sub_add_mass_sub]

@[simp] lemma dist_ltv (x : Z G) : dist (P.ltv x) (Q.ltv x) = dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← ltv_sub, ← ltv_sub, mass_ltv, mass_ltv,
    dist_eq_mass_sub_add_mass_sub]

lemma dist_rev_le (hp : ∀ z ∈ P.support, z.R ≤ b) (hq : ∀ z ∈ Q.support, z.R ≤ b) :
    dist P.rev Q.rev ≤ b * dist P Q := by
  rw [dist_eq_mass_sub_add_mass_sub, ← rev_sub, ← rev_sub, mass_rev, mass_rev,
    dist_eq_mass_sub_add_mass_sub P Q, mul_add]
  exact add_le_add (comass_le _ <| fun z h => hp z (support_mono tsub_le_self h))
    (comass_le _ <| fun z h => hq z (support_mono tsub_le_self h))

lemma continuousOn_rev (h : Bornology.IsBounded S) :
    ContinuousOn rev {P | P.support ⊆ S} := by
  obtain ⟨b, hb⟩ := h.isCompact_closure.bddAbove_image Z.continuous_R.continuousOn
  apply LipschitzOnWith.continuousOn (K := b.toNNReal)
  refine LipschitzOnWith.of_dist_le_mul fun P hp Q hq =>
    dist_rev_le _ _ (fun z h => ?_) (fun z h => ?_)
  · exact le_trans (hb ⟨z, subset_closure (hp h), rfl⟩) (le_max_left ..)
  · exact le_trans (hb ⟨z, subset_closure (hq h), rfl⟩) (le_max_left ..)

lemma continuousOn_comass (h : Bornology.IsBounded S) :
    ContinuousOn comass {P | P.support ⊆ S} :=
  (continuous_mass.comp_continuousOn (continuousOn_rev h)).congr fun _ _ => (mass_rev _).symm

lemma dist_scale (c : ℝ) : dist (P.scale c) (Q.scale c) = max 0 c * dist P Q := by
  rw [dist_eq, dist_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [scale_apply, scale_apply, ← mul_sub, abs_mul, abs_of_nonneg (le_max_left _ _)]

lemma dist_scale_left_le (a b : ℝ) :
    dist (P.scale a) (P.scale b) ≤ |a - b| * P.mass := by
  rw [dist_eq, mass, ← integral_const_mul]
  refine integral_mono (((P.scale a).integrable.sub (P.scale b).integrable).abs)
    (P.integrable.const_mul _) (fun z => ?_)
  rw [scale_apply, scale_apply, ← sub_mul, abs_mul, abs_of_nonneg (P.nonneg z)]
  apply mul_le_mul_of_nonneg_right _ (P.nonneg z)
  rw [max_comm _ a, max_comm _ b]
  exact abs_max_sub_max_le_abs a b 0

lemma dist_scale_le (a b : ℝ) :
    dist (P.scale a) (Q.scale b) ≤ |a - b| * P.mass + max 0 b * dist P Q :=
  (dist_triangle _ (P.scale b) _).trans
    (add_le_add (dist_scale_left_le ..) (dist_scale ..).le)

@[fun_prop]
lemma continuous_scale {X : Type*} [TopologicalSpace X] {p : X → Profile G} {c : X → ℝ}
    (hp : Continuous p) (hc : Continuous c) :
    Continuous fun x => (p x).scale (c x) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_scale_le ..) ?_
  have : Continuous (fun y =>
      |c y - c x| * (p y).mass + max 0 (c x) * dist (p y) (p x)) := by fun_prop
  simpa using this.tendsto x

lemma dist_mono {P Q T U : Profile G}
    (h : ∀ z, |P z - Q z| ≤ |T z - U z|) : dist P Q ≤ dist T U := by
  rw [dist_eq, dist_eq]
  exact integral_mono (P.integrable.sub Q.integrable).abs
    (T.integrable.sub U.integrable).abs h

lemma dist_piece_le : dist (P.piece S) (Q.piece S) ≤ dist P Q := by
  by_cases hs : MeasurableSet S
  · apply dist_mono
    intro z
    rw [piece_apply _ hs, piece_apply _ hs]
    by_cases hz : z ∈ S <;> simp [hz]
  · simp [piece, hs]

instance : IsIsometricVAdd (Profile G) (Profile G) where
  isometry_vadd p :=
    Isometry.of_dist_eq fun x y => by
      change dist (p + x) (p + y) = _
      rw [dist_eq, dist_eq]
      simp

private lemma continuous_bin (op : Profile G → Profile G → Profile G)
    (hl : ∀ x y z, dist (op x z) (op y z) ≤ dist x y)
    (hr : ∀ x y z, dist (op z x) (op z y) ≤ dist x y) :
    Continuous fun p : Profile G × Profile G => op p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun z => LipschitzWith.of_dist_le_mul fun x y => by simpa using hr x y z)
    (fun z => (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hl x y z).continuous)

instance : ContinuousAdd (Profile G) :=
  ⟨continuous_bin _ (fun _ _ _ => (dist_add_right ..).le) (fun _ _ _ => (dist_add_left ..).le)⟩

lemma dist_sup_right_le : dist (P ⊔ T) (Q ⊔ T) ≤ dist P Q :=
  dist_mono fun _ => abs_sup_sub_sup_le_abs ..

lemma dist_sup_left_le : dist (T ⊔ P) (T ⊔ Q) ≤ dist P Q := by
  rw [sup_comm T P, sup_comm T Q]; exact dist_sup_right_le ..

instance : ContinuousSup (Profile G) :=
  ⟨continuous_bin _ dist_sup_right_le dist_sup_left_le⟩

lemma dist_inf_right_le : dist (P ⊓ T) (Q ⊓ T) ≤ dist P Q :=
  dist_mono fun _ => abs_inf_sub_inf_le_abs ..

lemma dist_inf_left_le : dist (T ⊓ P) (T ⊓ Q) ≤ dist P Q := by
  rw [inf_comm T P, inf_comm T Q]; exact dist_inf_right_le ..

instance : ContinuousInf (Profile G) :=
  ⟨continuous_bin _ dist_inf_right_le dist_inf_left_le⟩

lemma dist_sub_right_le : dist (P - T) (Q - T) ≤ dist P Q := by
  refine dist_mono fun z => ?_
  rw [sub_apply, sub_apply]
  simpa using abs_max_sub_max_le_abs (P z - T z) (Q z - T z) 0

lemma dist_sub_left_le : dist (T - P) (T - Q) ≤ dist P Q := by
  refine dist_mono fun z => ?_
  rw [sub_apply, sub_apply, abs_sub_comm (P z)]
  simpa using abs_max_sub_max_le_abs (T z - P z) (T z - Q z) 0

instance : ContinuousSub (Profile G) :=
  ⟨continuous_bin _ dist_sub_right_le dist_sub_left_le⟩

lemma tendsto_of_dominated {s : ℕ → Profile G} (B : Profile G)
    (h : ∀ n, s n ≤ B) (ht : ∀ z, Tendsto (fun n => s n z) atTop (𝓝 (P z))) :
    Tendsto s atTop (𝓝 P) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq]
  rw [← integral_zero (Z G) ℝ (μ := kappa G)]
  refine tendsto_integral_of_dominated_convergence (B + P)
    (fun n => ((s n).integrable.sub P.integrable).abs.aestronglyMeasurable)
    (B + P).integrable
    (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans <| add_le_add
      ((abs_of_nonneg ((s n).nonneg z)).le.trans (h n z)) (abs_of_nonneg (P.nonneg z)).le
  · simpa using ((ht z).sub_const (P z)).abs

end OAI.NumberTheory.BSD.RADCOM.Profile
