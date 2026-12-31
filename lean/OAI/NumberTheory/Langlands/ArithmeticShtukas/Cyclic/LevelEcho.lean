module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Labels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.ScopeAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Vacuum
import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.MGL.Congruence

/-!
# Level factorization

The coefficient space's smooth unit-invariants are precisely the
bounded label functions. Echo (through vacuum) identifies them.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open MGL LatticeModifications

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {p : Nat.Primes} {b : ℕ}
  (h : ¬ p.val ∣ b)
include h

private lemma above_level (v : AbovePrime F p) :
    levelAt n b v.1.toPlace = maxK n v.1.Comp := by
  have hb : b ≠ 0 := fun e => h (e ▸ dvd_zero _)
  have e : levelOrd v.1 b = 0 := by
    rw [← Nat.cast_inj (R := WithTop ℤ), levelOrd_ord _ hb, Nat.cast_zero, ord_eq_zero,
      ← map_natCast (algebraMap ℚ_[p.val] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr h
  rw [levelAt_finite hb, e, congrK_zero]

private lemma level_lift (g : AtPrime n F p) (hg : g ∈ AtPrime.maxK n F p) :
    insertPrime g ∈ levelK n F b := by
  refine mem_levelK.mpr fun v => ?_
  rw [eval_insertPrime]
  cases v with
  | infinite v => exact Subgroup.one_mem _
  | finite v =>
    by_cases hv : v.p = p
    · erw [above_level h ⟨v,hv⟩, factorsPrime, dite_eq_left hv]
      exact hg _ (Set.mem_univ _)
    rw [factorsPrime, dite_eq_right hv]
    exact Subgroup.one_mem _

variable (l : Atlas F p n)

private lemma level_label (w : coeffSpace n F p b) (hw : w ∈ MarkCH.ear (message l b)) :
    w.val ∈ labels n F b := by
  refine ⟨fun k hk => ?_, w.prop.1.2⟩
  let g := primePart p k
  have hg : g ∈ AtPrime.maxK n F p := fun v _ =>
    mem_adelK.mp (levelK_le_adelK hk) v.1.toPlace
  have away : (insertPrime g)⁻¹ * k ∈ awayK n F p (levelK n F b) := by
    refine ⟨(levelK ..).mul_mem ((levelK ..).inv_mem (level_lift h g hg)) hk, ?_⟩
    change primePart p ((insertPrime g)⁻¹ * k) = 1
    rw [map_mul, map_inv, primePart_insertPrime, inv_mul_cancel]
  rw [← mul_inv_cancel_left (insertPrime g) k, translate_mul, w.prop.1.1 _ away]
  have hj : l.rise g ∈ J.unit .. :=
    (l.unit _).mp (by simpa using hg)
  rw [← l.rise.symm_apply_apply g, ← message_at, hw _ hj]

variable [J.Valid p.val (Base p) n l.perm]

include l in
private lemma level_coeff (φ : labels n F b) : φ.val ∈ coeffSpace n F p b := by
  refine ⟨⟨fun k hk => φ.prop.1 k hk.1, φ.prop.2⟩, ?_⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  let f := fun t => l.rise (g⁻¹ * t)
  have fc := l.rise.continuous.comp (continuous_const.mul continuous_id' (f := fun _ => g⁻¹))
  refine ⟨f ⁻¹' (J.unit p.val (Base p) n l.perm : Set l.J), J.Valid.co.isOpen.preimage fc, ?_, fun t ht => ?_⟩
  · simp [f]
  · have et : l.rise (g⁻¹ * t) ∈ J.unit .. := ht
    have eq : g⁻¹ * t ∈ AtPrime.maxK n F p := by simpa using (l.unit _).mpr et
    rw [← mul_inv_cancel_left g t, map_mul, translate_mul, φ.prop.1 _ (level_lift h _ eq)]

private def levelEar : labels n F b ≃ₗ[ℂ] MarkCH.ear (message l b) where
  toFun φ := ⟨⟨φ.val, level_coeff h l φ⟩, fun j hj =>
    Subtype.ext (φ.prop.1 _ (level_lift h _ ((l.unit j).mpr hj)))⟩
  invFun w := ⟨w.val.val, level_label h l w.val w.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma level_spherical (φ : labels n F b) {roots}
    (he : Eigen (p := p) φ roots) :
    Spherical l (message l b) (levelEar h l φ).val roots := by
  refine ⟨(levelEar h l φ).prop, fun v r hr => ?_⟩
  unfold hecke
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_smul_of_tower]
  simp_rw [message_at, ContinuousMulEquiv.symm_apply_apply]
  exact he v r hr

open AG AG.Space

variable [ChowBM (Base p)] [Biv (Space (Base p))] [Good (pt (Base p))]
  [MarkActionLaws p.val (Base p) n l.Emb] [ChowPointAPI (Base p)]
  [PostmarkAPI p.val (Base p) n l.Emb] [MarkProper p.val (Base p) n l.Emb]
  [CycleAPI (Base p)] [Orientation (Base p)] [FlatBasic (Base p)]

theorem label_level :
    ∃ f : labels n F b ≃ₗ[ℂ] (markArena (message l b)).middle.space [],
    ∀ φ, ∃ w : coeffSpace n F p b, w.val = φ.val ∧ vacuum (message l b) w = f φ ∧
      ∀ roots, Eigen φ roots → Spherical l (message l b) w roots := by
  let ρ := message l b
  let L : MarkCH.ear ρ →ₗ[ℂ] (markArena ρ).middle.space [] :=
    { toFun := fun w => vacuum ρ w.val
      map_add' := fun _ _ => Subtype.ext (map_add (MarkCH.std ρ) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (MarkCH.std ρ) _ _) }
  have hv : Function.Bijective L := by
    have s := MarkCH.std_ear_bijective ρ (message_lc l b)
    refine ⟨fun u v e => s.injective (congrArg (markArena ρ).out e), fun y => ?_⟩
    obtain ⟨w,hw⟩ := s.surjective ((markArena ρ).out y)
    exact ⟨w, Subtype.ext hw⟩
  exact ⟨(levelEar h l).trans (.ofBijective L hv),
    fun φ => ⟨(levelEar h l φ).val, rfl, rfl, fun _ => level_spherical h l φ⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
