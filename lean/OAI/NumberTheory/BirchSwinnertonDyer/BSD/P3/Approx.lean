module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore

/-! # Global centers for jumps

One algebraic center approximates an arbitrary Cp target uniformly at
all places above p (for the chosen continuous transports). Hence one center
can supply labels approximating a desired tilt scalar at every place.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set TopologicalSpace Filter Topology

namespace BSD.P3
open P2 Common.Hodge
open IsUltrametricDist

variable {p : Nat.Primes}

attribute [local instance] PhasePlace.compactSpace

lemma PhasePlace.eventually_mem_of_res (s : Clopens (PhasePlace p)) :
    ∀ᶠ F : Level in atTop, ∀ u v : PhasePlace p, u.val.res F = v.val.res F → u ∈ s → v ∈ s := by
  obtain ⟨F,hF⟩ := PhasePlace.exists_level s
  filter_upwards [eventually_ge_atTop F] with G hG u v huv
  exact hF u v (by simpa using congrArg (Level.below hG) huv)

/-- A continuous target is uniformly approximable. -/
lemma exists_approx_read {f : PhasePlace p → Cp p} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Qbar, ∀ w, dist (f w) (w.read a) < ε := by
  classical
  let s (a : Qbar) : Clopens (PhasePlace p) :=
    ⟨(fun w => f w - w.read a) ⁻¹' Metric.ball 0 ε,
      (isClopen_ball 0 ε).preimage
        (hf.sub (PhasePlace.isLocallyConstant_read a).continuous)⟩
  have hs a w : w ∈ s a ↔ dist (f w) (w.read a) < ε := by simp [s, dist_eq_norm]
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover (fun a => (s a : Set (PhasePlace p)))
    (fun a => (s a).isOpen) (fun w _ => by
      obtain ⟨a,ha⟩ := (Cp.denseRange_qbar w.read).exists_dist_lt (f w) he
      exact mem_iUnion.mpr ⟨a,(hs a w).mpr ha⟩)
  obtain ⟨F,hmem,hsplit⟩ := ((Level.eventually_mem_all (fun a : A => a.val)).and
    (eventually_all.mpr (fun a : A => PhasePlace.eventually_mem_of_res (s a)))).exists


  let r (w : PhasePlace p) := w.val.res F
  let : Fintype (range r) :=
    (isCompact_range ((AbsPlace.continuous_res F).comp continuous_subtype_val)).finite_of_discrete.fintype
  have (v : range r) : ∃ x : F, ∀ w, r w = v.val → dist (f w) (w.read x) < ε := by
    obtain ⟨u,hu⟩ := v.property
    obtain ⟨a,ha,hau⟩ := mem_iUnion₂.mp (hA (mem_univ u))
    exact ⟨⟨a,hmem ⟨a,ha⟩⟩, fun w hw => (hs a w).mp
      (hsplit ⟨a,ha⟩ u w (hu.trans hw.symm) hau)⟩
  choose x hx using this
  obtain ⟨y,hy⟩ := (Place.denseRange_pi (fun v : range r => v.val)
    Subtype.val_injective).exists_dist_lt (fun v => algebraMap F _ (x v)) he
  refine ⟨y, fun w => ?_⟩
  let v : range r := ⟨r w, mem_range_self _⟩
  apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (w.read (x v)) _) (max_lt (hx v w rfl) ?_)
  rw [dist_eq_norm, ← map_sub, PhasePlace.norm_read]
  change w.val.abs ((x v - y : F) : Qbar) < ε
  rw [AbsPlace.abs_coe, map_sub, ← dist_eq_norm]
  exact (dist_pi_lt_iff he).mp hy v


lemma exists_approx_center (x : CpInt p) {ε : ℝ} (he : 0 < ε) :
    ∃ a, PInt p a ∧ (‖x.val‖ = 1 → PUnitAt p a) ∧
      ∀ w : PhasePlace p, ‖x.val - w.read a‖ < ε := by
  obtain ⟨a,ha⟩ := exists_approx_read (p := p) (continuous_const (y := x.val)) (lt_min he zero_lt_one)
  simp only [dist_eq_norm, lt_min_iff] at ha
  have hi : PInt p a := fun w => by
    rw [← w.norm_read]
    rw [← sub_sub_self x.val (w.read a)]
    rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le x.2 ((norm_neg _).trans_le (ha w).2.le))
  refine ⟨a,hi, fun h w => le_antisymm (hi w) ?_, fun w => (ha w).1⟩
  rw [← w.norm_read]
  by_contra! hh
  have := (norm_add_le_max ..).trans_lt (max_lt (ha w).2 hh)
  simp [h] at this


/-- One global center supplies approximate labels on every place. -/
lemma exists_approx_label (x : TiltInt p) (D : ℝ) :
    ∃ a, PInt p a ∧ (‖x.val‖ = 1 → PUnitAt p a) ∧
      ∀ w : PhasePlace p, ∃ b : TiltInt p, w.read a = (TiltInt.sharp b).val ∧
        ↑D ≤ Tilt.v (x.val - b.val) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_ge_atTop D)).exists
  change D ≤ (p : ℝ)^n at hn
  have hN := pow_pos p.prop.pos n
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x.val hN
  have hy' : ‖y‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp (by
    rw [← norm_pow, hy]; exact x.2)
  let s := TiltInt.sharp (⟨y,hy'⟩ : TiltInt p)
  have hpos : 0 < ‖(p : Cp p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  obtain ⟨a,ha,hu,hclose⟩ := exists_approx_center s hpos
  refine ⟨a^(p.val ^ n), fun w => ?_, fun hx w => ?_, fun w => ?_⟩
  · rw [map_pow]
    exact pow_le_one₀ (AbsoluteValue.nonneg ..) (ha w)

  · have hs : ‖s.val‖ = 1 := by
      apply pow_left_inj₀ (norm_nonneg _) zero_le_one hN.ne' |>.mp
      change ‖Tilt.sharp y‖ ^ _ = _
      rw [Tilt.norm_sharp, ← norm_pow, hy, hx, one_pow]
    rw [map_pow, hu hs w, one_pow]
  · obtain ⟨z,hz⟩ := TiltInt.sharp_surjective
      (⟨w.read a, (w.norm_read _).trans_le (ha w)⟩ : CpInt p)
    refine ⟨z ^ (p.val ^ n), by rw [map_pow, map_pow, hz]; rfl, ?_⟩
    change _ ≤ Tilt.v (x.val - z.val ^ _)
    rw [← hy, ← sub_pow_expChar_pow, AddValuation.map_pow]
    have he : 1 ≤ Tilt.v (y - z.val) := by
      apply (TiltInt.sharp_v_sub_iff (⟨y,hy'⟩ : TiltInt p) z).mp
      rw [hz, ← valp_p (K := Cp p) p, valp_le_valp_iff]
      exact (hclose w).le
    apply le_trans _ (nsmul_le_nsmul_right he _)
    have := WithTop.coe_le_coe.mpr (show D ≤ (p.val ^ n) • (1:ℝ) by simpa using hn)
    rwa [WithTop.coe_nsmul] at this

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
