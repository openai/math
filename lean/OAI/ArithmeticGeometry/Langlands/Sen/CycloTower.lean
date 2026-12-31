module

public import OAI.ArithmeticGeometry.Langlands.Sen.ZetaBasis
public import OAI.ArithmeticGeometry.Langlands.Cyclo
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The cyclotomic character over ℚp
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open IntermediateField

variable (p : ℕ) [hp : Fact p.Prime]

public lemma zeta_apply (g : Gp p) (n : ℕ) :
    g (zeta p n) = zeta p n ^ ((cyclo ℚ_[p] p g).val.toZModPow n).val :=
  cyclo_spec p g _ (zeta_primitive ..).pow_eq_one

public lemma zeta_apply_iff (g : Gp p) (n : ℕ) (u : ℤ_[p]) :
    g (zeta p n) = zeta p n ^ (u.toZModPow n).val ↔
      ‖cycloQ ℚ_[p] p g - u‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [zeta_apply]
  change _ ↔ ‖(cyclo ℚ_[p] p g).val - u‖ ≤ _
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact ZMod.val_injective _ ((zeta_primitive ..).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

public lemma zeta_apply_nat_iff (g : Gp p) (n k : ℕ) :
    g (zeta p n) = zeta p n ^ k ↔
      ‖cycloQ ℚ_[p] p g - k‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  simpa only [map_natCast, ZMod.val_natCast, (zeta_primitive p n).eq_orderOf, pow_mod_orderOf,
    PadicInt.coe_natCast] using zeta_apply_iff p g n k

public lemma zeta_fix_iff (g : Gp p) (n : ℕ) :
    g (zeta p n) = zeta p n ↔
      ‖cycloQ ℚ_[p] p g - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  simpa using zeta_apply_nat_iff p g n 1

open Polynomial

private lemma small (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, (p : ℝ) ^ (-((n+1 : ℕ) : ℤ)) < ε := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp')
  refine ⟨n, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (inv_lt_one_of_one_lt₀ hp').le) hn

public lemma cyclo_surjective : Function.Surjective (cyclo ℚ_[p] p) := by
  intro u
  suffices (u.val : ℚ_[p]) ∈ closure (Set.range (cycloQ ℚ_[p] p)) by
    have hc : Continuous (cycloQ ℚ_[p] p) := (cycloQ ℚ_[p] p).continuous
    rw [(isCompact_range hc).isClosed.closure_eq] at this
    obtain ⟨g, hg⟩ := this
    exact ⟨g, Units.ext (Subtype.ext hg)⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := small p ε hε
  let k := (u.val.toZModPow (n+1)).val
  have hk : k.Coprime (p ^ (n+1)) :=
    ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow (n+1)).toMonoidHom u)
  let z := zeta p (n+1)
  have hz : IsAlgebraic ℚ_[p] z := Algebra.IsAlgebraic.isAlgebraic _
  have he : aeval (z ^ k) (minpoly ℚ_[p] z) = 0 := by
    rw [minpoly_zeta, ← eval_map_algebraMap, map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr ((zeta_primitive ..).pow_of_coprime k hk)
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' hz he
  refine ⟨_, ⟨g, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact ((zeta_apply_iff p g _ _).mp hg).trans_lt hn

public lemma norm_cycloQ (g : Gp p) : ‖cycloQ ℚ_[p] p g‖ = 1 :=
  PadicInt.isUnit_iff.mp (cyclo ℚ_[p] p g).isUnit

public lemma cycloQ_range (x : ℚ_[p]) : x ∈ Set.range (cycloQ ℚ_[p] p) ↔ ‖x‖ = 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact norm_cycloQ p g
  · let z : ℤ_[p] := ⟨x, h.le⟩
    have hz : IsUnit z := PadicInt.isUnit_iff.mpr h
    obtain ⟨g, hg⟩ := cyclo_surjective p hz.unit
    exact ⟨g, by rw [cycloQ_apply, hg, IsUnit.unit_spec]⟩

public lemma isOpenMap_cycloQ : IsOpenMap (cycloQ ℚ_[p] p) := by
  let f := cycloQ ℚ_[p] p
  have hr : IsOpen (Set.range f) := by
    have : Set.range f = Metric.sphere 0 1 := by
      ext; rw [cycloQ_range, Metric.mem_sphere, dist_zero_right]
    rw [this]; exact IsUltrametricDist.isOpen_sphere _ one_ne_zero
  intro s hs
  have ho : IsOpen (f ⁻¹' (f '' s)) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨y, hy, h⟩
    let u := y * x⁻¹
    have hx : u*x=y := by simp [u]
    have hu : f u = 1 := mul_right_cancel₀ (cycloQ_ne_zero _ x)
      (by change f u * f x = _; rw [← map_mul, hx, h, one_mul])
    refine ⟨(u * ·) ⁻¹' s, ?_, hs.preimage (continuous_const.mul continuous_id),
      Set.mem_preimage.mpr (hx.symm ▸ hy)⟩
    exact fun z hz ↦ ⟨u*z, hz, by rw [map_mul, hu, one_mul]⟩
  have hc : IsClosed (f '' (f ⁻¹' (f '' s))ᶜ) :=
    (show Continuous f from f.continuous).isClosedMap _ ho.isClosed_compl
  have he : f '' s = Set.range f \ (f '' (f ⁻¹' (f '' s))ᶜ) := by
    ext z
    refine ⟨fun hz ↦ ⟨Set.image_subset_range _ _ hz, ?_⟩, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx hz
    · rintro ⟨⟨x, rfl⟩, hx⟩
      by_contra h
      exact hx ⟨x, h, rfl⟩
  change IsOpen (f '' s)
  rw [he]; exact hr.sdiff hc

/-- The cyclotomic extension. -/
public def tower : IntermediateField ℚ_[p] (QpBar p) :=
  ⨆ n, level p (n+1)

public lemma mem_tower {x : QpBar p} : x ∈ tower p ↔ ∃ n, x ∈ level p (n+1) := by
  have hm : Monotone (fun n ↦ level p (n+1)) :=
    fun _ _ h ↦ level_mono p (Nat.succ_le_succ h)
  rw [tower, ← SetLike.mem_coe, coe_iSup_of_directed hm.directed_le, Set.mem_iUnion]
  rfl

public lemma mem_fixing_level (g : Gp p) (n : ℕ) :
    g ∈ (level p (n+1)).fixingSubgroup ↔
      ‖cycloQ ℚ_[p] p g - 1‖ ≤ (p : ℝ) ^ (-((n+1 : ℕ) : ℤ)) := by
  rw [IntermediateField.mem_fixingSubgroup_iff, ← zeta_fix_iff]
  refine ⟨fun h ↦ h _ (zeta_mem p _), fun h y hy ↦ ?_⟩
  obtain ⟨q, -, rfl⟩ := level_expansion p hy
  rw [← aeval_algHom_apply, h]

public lemma mem_fixing_tower (g : Gp p) :
    g ∈ (tower p).fixingSubgroup ↔ cycloQ ℚ_[p] p g = 1 := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · by_contra he
    obtain ⟨n, hn⟩ := small p _ (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    exact hn.not_ge ((zeta_fix_iff ..).mp
      (h _ ((mem_tower p).mpr ⟨_, zeta_mem p (n+1)⟩)))
  · obtain ⟨n, hn⟩ := (mem_tower p).mp hy
    have hg : g ∈ (level p (n+1)).fixingSubgroup := by
      rw [mem_fixing_level, h, sub_self, norm_zero]
      positivity
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ hn

end OAI.ArithmeticGeometry.Langlands.Sen
