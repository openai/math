module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C08.Induce.Stable
public import OAI.NumberTheory.BSD.C08.Induce.Key
public import OAI.NumberTheory.BSD.C08.Induce.Bands
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C07.Profile.Slope
import OAI.NumberTheory.BSD.Prob.Label.Stage

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR MeasureTheory Function

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
  {M : Masks x G} {B C D : Box} {w : ℝ}

namespace Masks.Stable

public theorem follows {L : ∀ w, (x.slot B w).Cut} (h : M.Stable B L) (p : pr) :
    (x.slotRad B).Follows p L := h.rad p

end Masks.Stable

variable [A.Tensor] {V : PlaceEnv A pr}

namespace Box.Chop
variable (c : B.Chop C D)
include c

theorem pair_le : ∀ i : Bool, (cond i C D) ≤ B
| true => c.left
| false => c.right

theorem pair_apart : Pairwise fun i j => (cond i C D).Apart (cond j C D) := by
  rintro (_|_) (_|_) h
  · exact False.elim (h rfl)
  · exact c.apart.symm
  · exact c.apart
  · exact False.elim (h rfl)

theorem pair_sum : ∑ i, (cond i C D).m = B.m := by rw [Fintype.sum_bool]; exact c.m_add

variable [SlotAPI]

public theorem len_le (h : x.Pre V) (U : (x.slot B w).Cut) :
    len U ≤ len ((x.res c.left w).fiber.map U) + len ((x.res c.right w).fiber.map U) := by
  have t := h.len_le_sum c.pair_le c.pair_apart c.pair_sum U
  rw [Fintype.sum_bool] at t
  exact t

public theorem gain_le (h : x.Pre V) (p : pr) {a b : ℝ} (hab : a ≤ b)
    {U : (x.slot B a).Cut} (hu : (x.slot B a).Good U) :
    (x.srad B p hab).gain U ≤
      (x.srad C p hab).gain ((x.res c.left a).fiber.map U) +
        (x.srad D p hab).gain ((x.res c.right a).fiber.map U) := by
  have t := h.gain_le_sum c.pair_le c.pair_apart c.pair_sum p hab hu
  rw [Fintype.sum_bool] at t
  exact t

end Box.Chop

namespace Masks.Base

variable (h : M.Base V) {U : (x.slot B w).Cut} {L : ∀ w, (x.slot B w).Cut}
include h

public theorem stable_res [SlotAPI] (g : M.Stable B L) (hle : C ≤ B) :
    M.Stable C (fun w => (x.res hle w).fiber.map (L w)) where
  good w := (g.good w).map _
  preserves w := (h.res hle w).preserves_map (g.preserves w)
  rad p := h.pre.follows_res hle (g.follows p)

variable [GenericAPI]

public theorem ae_zone_massOn (U : (x.slot B w).Cut) :
    ∀ᵐ z ∂(M.label B w).massOn U, z ∈ B.band.zone G :=
  (((M.label B w).ev_eq_top (B.band.measurableSet_zone G)).mp
    (h.slot.part_zone B w)).filter_mono ((M.label B w).massOn_ac U).ae_le

public theorem integrable_massOn (U : (x.slot B w).Cut) {ψ : Z G → ℝ}
    (hc : ContinuousOn ψ (closure (B.band.zone G))) :
    Integrable ψ ((M.label B w).massOn U) := by
  rw [← Measure.restrict_eq_self_of_ae_mem
    ((h.ae_zone_massOn U).mono fun _ hz => subset_closure hz)]
  exact hc.integrableOn_compact (B.band.isBounded_zone G).isCompact_closure

theorem integrable_freq_massOn (U : (x.slot B w).Cut) :
    Integrable Z.freq ((M.label B w).massOn U) :=
  h.integrable_massOn U Z.continuous_freq.continuousOn

public theorem integral_massOn_sub {ψ : Z G → ℝ} (hc : ContinuousOn ψ (closure (B.band.zone G)))
    {U W : (x.slot B w).Cut}
    (hu : (M.label B w).Preserves U) (hw : (M.label B w).Preserves W)
    (μ : Measure (Z G)) [IsFiniteMeasure μ]
    (hm : ∀ F : Set (Z G), MeasurableSet F →
      μ.real F = len (W ⊓ M.part B w F) - len (U ⊓ M.part B w F)) :
    (∫ z, ψ z ∂(M.label B w).massOn W) - ∫ z, ψ z ∂(M.label B w).massOn U
      = ∫ z, ψ z ∂μ := by
  have e : (M.label B w).massOn W = μ + (M.label B w).massOn U := by
    refine Measure.ext fun F hF => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).mp ?_
    rw [← Measure.real, ← Measure.real, measureReal_add_apply, hw.massOn_real, hu.massOn_real]
    exact (eq_sub_iff_add_eq.mp (hm F hF)).symm
  have hi := h.integrable_massOn W hc
  rw [e, integrable_add_measure] at hi
  rw [e, integral_add_measure hi.1 hi.2, add_sub_cancel_right]

theorem moment_bounds (hu : (M.label B w).Preserves U) :
    M.moment B w U ∈ Set.Icc (len U * B.band.lower) (len U * B.band.upper) := by
  have a := h.ae_zone_massOn U
  have i := h.integrable_freq_massOn U
  have const (r : ℝ) : len U * r = ∫ _, r ∂(M.label B w).massOn U := by
    rw [integral_const, smul_eq_mul, hu.massOn_real, Label.ev_univ, inf_top_eq]
  rw [const, const]
  exact ⟨integral_mono_ae (integrable_const _) i
    (a.mono fun _ hz => (Band.freq_mem_Ioo hz).1.le),
    integral_mono_ae i (integrable_const _)
    (a.mono fun _ hz => (Band.freq_mem_Ioo hz).2.le)⟩

theorem res_massOn_le (hu : (M.label B w).Preserves U) (he : C ≤ B) :
    (M.label C w).massOn ((x.res he w).fiber.map U) ≤
      ((M.label B w).massOn U).restrict (C.band.zone G) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (h.ae_zone_massOn ((x.res he w).fiber.map U))]
  refine Measure.restrict_mono Set.Subset.rfl ?_
  rw [(h.res he w).massOn hu]
  exact Label.massBetween_le _ _ _

variable [SlotAPI]

theorem chop_measure (hu : (M.label B w).Preserves U) (c : B.Chop C D) :
    (M.label B w).massOn U =
      (M.label C w).massOn ((x.res c.left w).fiber.map U) +
      (M.label D w).massOn ((x.res c.right w).fiber.map U) := by
  have s := add_le_add (h.res_massOn_le hu c.left) (h.res_massOn_le hu c.right)
  rw [← Measure.restrict_union (Band.Apart.disjoint_zone c.apart)
    (D.band.measurableSet_zone G)] at s
  have l := s.trans Measure.restrict_le_self
  refine (Measure.eq_of_le_of_measure_univ_eq l ((l _).antisymm ?_)).symm
  rw [Measure.add_apply, hu.massOn_univ, ((h.res c.left w).preserves_map hu).massOn_univ,
    ((h.res c.right w).preserves_map hu).massOn_univ,
    ← ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (c.len_le h.pre U)

public theorem chop_length (hu : (M.label B w).Preserves U) (c : B.Chop C D) :
    len U = len ((x.res c.left w).fiber.map U) + len ((x.res c.right w).fiber.map U) := by
  have e := congrArg (fun μ : Measure (Z G) => μ.real Set.univ) (h.chop_measure hu c)
  simpa only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    hu.massOn_real,
    ((h.res c.left w).preserves_map hu).massOn_real,
    ((h.res c.right w).preserves_map hu).massOn_real,
    Label.ev_univ, inf_top_eq] using e

theorem chop_moment (hu : (M.label B w).Preserves U) (c : B.Chop C D) :
    M.moment B w U =
      M.moment C w ((x.res c.left w).fiber.map U) + M.moment D w ((x.res c.right w).fiber.map U) := by
  unfold moment
  rw [h.chop_measure hu c]
  exact integral_add_measure (h.integrable_freq_massOn _) (h.integrable_freq_massOn _)

theorem chop_rate (g : M.Stable B L) {p q : pr} (hpq : p ≠ q) (c : B.Chop C D) :
    (x.slotRad B).rate L =
      (x.slotRad C).rate (fun w => (x.res c.left w).fiber.map (L w)) +
      (x.slotRad D).rate (fun w => (x.res c.right w).fiber.map (L w)) := by
  have t := h.pre.rate_eq_sum c.pair_le c.pair_apart c.pair_sum hpq g.good
    (g.follows p) (g.follows q) 0
  rw [Fintype.sum_bool, Fintype.sum_bool] at t
  exact t (h.chop_length (g.preserves 0) c)

variable [A.TorsionComplete]

omit h [GenericAPI] [SlotAPI] in
private theorem both_small {l u x y d ε : ℝ}
    (hx : x ∈ Set.Icc (d*l) (d*u)) (hy : y ∈ Set.Icc (d*l) (d*u))
    (hd : 0 ≤ d) (hε : u - l ≤ ε) :
    |x - y| ≤ d * ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hε hd)
  rw [mul_sub, abs_sub_le_iff]
  exact ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩

theorem rate_approx {p q : pr} (hpq : p ≠ q) (g : M.Stable B L) (w : ℝ) {ε : ℝ} (he : 0 < ε) :
    |(x.slotRad B).rate L - M.moment B w (L w)| ≤ len (L w) * ε := by
  induction B using Box.induct_freq he with
  | small B hB =>
    exact both_small (h.pre.rate_bounds hpq g.good (g.follows p) (g.follows q) w)
      (h.moment_bounds (g.preserves w)) (len_nonneg _) hB
  | step B C D c ihc ihd =>
    rw [h.chop_rate g hpq c, h.chop_moment (g.preserves w) c,
      h.chop_length (g.preserves w) c, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      (ihc (h.stable_res g c.left))
      (ihd (h.stable_res g c.right)))

open Filter Topology

theorem rate_eq (g : M.Stable B L) (w : ℝ) :
    (x.slotRad B).rate L = M.moment B w (L w) := by
  obtain ⟨q⟩ := V.exists_prime
  obtain ⟨p, hpq⟩ := V.exists_ne q
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  rw [← mul_zero (len (L w))]
  have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ge_of_tendsto (t.const_mul _)
    (mem_of_superset self_mem_nhdsWithin fun _ he => h.rate_approx hpq g w he)

variable [SharpAPI]

theorem stableLaw_impl : M.StableLaw where
  stable_top B :=
    ⟨fun _ => Bundle.good_top _, fun _ => Label.preserves_top _, fun p _ _ hab =>
      (Obj.Hom.map_top _).trans (Obj.Hom.range_eq_top.mpr (h.pre.sharp B p hab).bijective.2)⟩
  stable_slotKer {B P} g :=
    ⟨g, fun w => h.slot.preserves_slotKer B w P, fun p _ _ hab => h.slot.map_srad B p hab P⟩
  len_eq {B _} g := (h.pre.isSharp B).len_eq (g.follows (Classical.choice V.exists_prime))
  affine {B _} g w v := by
    obtain ⟨q⟩ := V.exists_prime
    obtain ⟨p, hpq⟩ := V.exists_ne q
    rw [← h.rate_eq g w, ← sub_eq_iff_eq_add']
    exact (h.pre.isSharp B).price_affine hpq g.good (g.follows p) (g.follows q) w v
  moment_eq g w v := (h.rate_eq g w).symm.trans (h.rate_eq g v)
  moment_sub := h.integral_massOn_sub Z.continuous_freq.continuousOn

end Masks.Base

public theorem stableAPI_impl [Masks.GenericAPI] [SlotAPI] [SharpAPI] :
    StableAPI where
  law h := h.stableLaw_impl

/-! ## Slot keys -/

namespace Masks.Base

variable [GenericAPI] (h : M.Base V) {K : SlotKey G} (k : M.BagGood B K)
include h k

theorem key_ker (w : ℝ) :
    (M.bagProj B K w).fiber.ker = M.slotKer B w (K.profile B) := by
  cases K with
  | full =>
    rw [SlotKey.profile_full, h.slot.slotKer_box]
    exact Obj.Hom.ker_eq_bot.mpr injective_id
  | part P => exact M.ker_bagProj_part B w P (k.slotGood w)

theorem key_rad (p : pr) {a b : ℝ} (e : a ≤ b) :
    M.brad B K p e ∘ᵦ M.bagProj B K a = M.bagProj B K b ∘ᵦ x.srad B p e := by
  refine (M.bagProj_rad_of_exists B K p e ?_).symm
  simp_rw [eq_comm (a := _ ∘ᵦ x.srad B p e)]
  apply Bundle.Hom.exists_desc _ (M.bagProj_surjective B K a)
  rw [Bundle.Hom.comp_fiber, Obj.Hom.ker_comp, h.key_ker k, h.key_ker k,
    h.slot.comap_srad]

theorem key_rank (w : ℝ) :
    (M.bag B K w).rank = x.rho * M.law.mass (K.profile B) := by
  rw [Bundle.rank, ← Obj.Hom.rk_of_surjective (M.bagProj_fiber_surjective B K w),
    Obj.Hom.rk_eq_sub, h.key_ker k]
  exact h.slot.colen_slotKer w k.le

theorem key_mass (w : ℝ) : (M.bag B K w).mass = M.slotCost B w (K.profile B) := by
  have t := (M.bagProj B K w).price_range
    ((M.bagProj B K w).isStrict_of_surjective (M.bagProj_surjective B K w))
  rw [h.key_ker k, Obj.Hom.range_eq_top.mpr (M.bagProj_fiber_surjective B K w),
    Bundle.price_top] at t
  exact t

theorem key_sharp [SharpAPI] (p : pr) {a b : ℝ} (e : a ≤ b) :
    (M.brad B K p e).Sharp (V.place p) := by
  have sharp := h.pre.sharp B p e
  refine sharp.sharp_quot (M.bagProj_surjective B K a) (M.bagProj_surjective B K b)
    ?_ (h.key_rad k p e)
  have s : Surjective (M.brad B K p e).fiber := by
    apply Surjective.of_comp (g := (M.bagProj B K a).fiber)
    change Surjective (M.brad B K p e ∘ᵦ M.bagProj B K a).fiber
    rw [h.key_rad k]
    exact (M.bagProj_fiber_surjective B K b).comp sharp.bijective.2
  exact ⟨Obj.Hom.rk_eq_src.mp ((Obj.Hom.rk_of_surjective s).trans
    ((h.key_rank k b).trans (h.key_rank k a).symm)), s⟩

omit h k [GenericAPI] [A.Tensor] in
theorem radLaw_down {T S : RadDiag A pr} (l : T.RadLaw)
    (f : ∀ a, T.obj a ⟶ᵦ S.obj a) (hf : ∀ a, Surjective (f a).obj)
    (nat : ∀ p : pr, ∀ {a b : ℝ} (e : a ≤ b), S.rad p e ∘ᵦ f a = f b ∘ᵦ T.rad p e) :
    S.RadLaw := by
  have nat2 (p q : pr) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
      (S.rad q hbd ∘ᵦ S.rad p hab) ∘ᵦ f a = f d ∘ᵦ (T.rad q hbd ∘ᵦ T.rad p hab) := by
    rw [Bundle.Hom.comp_assoc, nat, ← Bundle.Hom.comp_assoc, nat, Bundle.Hom.comp_assoc]
  constructor
  · intro p a
    apply ((f a).cancel_right (hf a)).mp
    rw [nat, l.rad_id, Bundle.Hom.comp_id, Bundle.Hom.id_comp]
  · intro p a b c hab hbc
    apply ((f a).cancel_right (hf a)).mp
    rw [nat2, l.rad_comp, nat]
  · intro p q a b c d hab hbd hac hcd he
    apply ((f a).cancel_right (hf a)).mp
    rw [nat2, nat2, l.rad_comm p q hab hbd hac hcd he]

theorem bagLaw_impl [SharpAPI] [StableAPI] [A.TorsionComplete] :
    M.BagLaw V B K where
  ker_bagProj := h.key_ker k
  bagProj_rad p _ _ e := (h.key_rad k p e).symm
  sharp p := h.key_sharp k p
  radLaw := radLaw_down (h.pre.slot_law B) (M.bagProj B K) (M.bagProj_surjective B K)
    (h.key_rad k)
  rank_law := h.key_rank k
  mass_law w v := by
    rw [h.key_mass k, h.key_mass k, ← sub_eq_iff_eq_add']
    exact h.slotCost_sub v w k.le k.slotGood
  mass_eq := h.key_mass k

end Masks.Base

public theorem bagAPI_impl [Masks.GenericAPI] [SharpAPI] [StableAPI] :
    BagAPI where
  bagGood_full h B := ⟨le_rfl, B.profile_lsc _, h.cost.slotGood_box B⟩
  bagLaw h _ _ k := h.bagLaw_impl k

end OAI.NumberTheory.BSD
