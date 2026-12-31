module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Coordinates
public import OAI.NumberTheory.Langlands.PicPair

/-!
# Balanced sections of the Picard parameters

Choice of an integral ideal and archimedean scale V over each z,
so the pair has class −z. Use the same integral ideal whenever
possible; keep V (normalized by the prescribed scalar) in a
bounded region.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField _root_.Filter Topology Sensors
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
local notation "D" => Module.finrank ℚ F

def cl (J : FI F) (A : Arch F) : Z F :=
  let p := PicZero.pair F (J,A)
  (p.1.toAdd, Additive.ofMul p.2)

def place (A : Arch F) : Z F := cl 1 A
def shape (J : FI F) : Z F := cl J 1

lemma place_one : place (1 : Arch F) = 0 := map_one (PicZero.pair F)

lemma cl_mul (I J : FI F) (A B : Arch F) :
    cl (I*J) (A*B) = cl I A + cl J B := map_mul (PicZero.pair F) (I,A) (J,B)

lemma cl_split (J : FI F) (A : Arch F) : cl J A = shape J + place A := by
  simpa only [mul_one, one_mul, shape, place] using cl_mul J 1 1 A

lemma place_mul (A B : Arch F) : place (A*B) = place A + place B := by
  simpa only [one_mul, place] using cl_mul 1 1 A B

lemma shape_one : shape (1 : FI F) = 0 := place_one

lemma shape_mul (I J : FI F) : shape (I*J) = shape I + shape J := by
  simpa only [one_mul, shape] using cl_mul I J 1 1

lemma shape_pow (J : FI F) (a : ℕ) : shape (J^a) = a • shape J := by
  induction a with
  | zero => simp [shape_one]
  | succ a ih => rw [pow_succ, shape_mul, ih, succ_nsmul]

lemma shape_prime (w : FinPlace F) : shape w.asFractionalIdeal = Δ w :=
  PicZero.pair_prime w

lemma continuous_place : Continuous (place (F := F)) := PicZero.continuous_pair_arch F

lemma open_place : IsOpenMap (place (F := F)) := PicZero.isOpenMap_pair_arch F

lemma cl_hits (z : Z F) : ∃ J A, cl J A = z := by
  obtain ⟨⟨J,A⟩,h⟩ := PicZero.pair_surjective F (Multiplicative.ofAdd z.1, z.2.toMul)
  exact ⟨J,A,h⟩

lemma principal_zero (a : Fˣ) : cl (principal a) (mixedUnit F a) = 0 :=
  (PicZero.pair_eq_one F _).mpr ⟨a,rfl⟩

lemma cl_eq {I J : FI F} {A B : Arch F} (h : cl I A = cl J B) :
    ∃ a, principal a * J = I ∧ mixedUnit F a * B = A := by
  change PicZero.pair F (I,A) = PicZero.pair F (J,B) at h
  rw [← div_eq_one, ← map_div, PicZero.pair_eq_one] at h
  obtain ⟨a,e⟩ := h
  rw [eq_div_iff_mul_eq'] at e
  exact ⟨a, congrArg Prod.fst e, congrArg Prod.snd e⟩

lemma shape_injective : Function.Injective (shape (F := F)) := by
  intro I J h
  obtain ⟨a,e,e'⟩ := cl_eq h
  rw [mul_one] at e'
  have ea : a = 1 := by
    rw [← map_one (mixedUnit F)] at e'
    exact Units.ext (mixedEmbedding_injective F (congrArg Units.val e'))
  rwa [ea, map_one, one_mul, eq_comm] at e

lemma place_add (I : FI F) (A B : Arch F) :
    cl I (A * B) = cl I A + place B := by
  rw [cl_split, place_mul, cl_split I A, add_assoc]

lemma place_sub (I : FI F) (A B : Arch F) :
    cl I (A / B) = cl I A - place B := by
  rw [eq_sub_iff_add_eq, ← place_add, div_mul_cancel]

/-- Positive scalar shift. -/
lemma scalar_shift (t : ℝ) : ∃ a : Arch F,
    place a = (-t,0) ∧ a.val = algebraMap ℝ _ (Real.exp (t / D)) := by
  let u : ℝˣ := Units.mk0 _ (Real.exp_pos (t / D)).ne'
  let a : Arch F := Units.map (algebraMap ℝ _).toMonoidHom u
  have h := PicZero.pair_scalar F a _ (Real.exp_pos (t / D)) rfl
  have hD : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  rw [Real.log_exp, mul_div_cancel₀ _ hD.ne'] at h
  exact ⟨a,h,rfl⟩

lemma integral_hits (z : Z F) : ∃ I A, cl (idealFI I) A = z := by
  obtain ⟨J,V,rfl⟩ := cl_hits z
  obtain ⟨a,I,rfl⟩ := exists_integral J
  refine ⟨I,V / mixedUnit F a,?_⟩
  have h := cl_mul (principal a) (idealFI I) (mixedUnit F a) (V / mixedUnit F a)
  rw [principal_zero, zero_add, mul_div_cancel] at h
  exact h.symm

/-- Representative ideal for parameter z. -/
def base (z : Z F) : II F := (integral_hits (-z)).choose

lemma base_shift (z : Z F) (A : Arch F) : base (z - place A) = base z := by
  unfold base
  congr 1
  funext I
  exact propext ⟨fun ⟨V,h⟩ => ⟨V / A, by rw [place_sub, h]; abel⟩,
    fun ⟨V,h⟩ => ⟨V*A, by rw [place_add, h]; abel⟩⟩

private def HasLifts (s : Set (Z F)) : Prop :=
  (base '' s).Finite ∧ ∃ C : ℝ, ∀ z ∈ s, ∃ A,
    cl (idealFI (base z)) A = -z ∧ max ‖A.val‖ ‖(A⁻¹).val‖ ≤ C

private lemma hasLifts_compact {s : Set (Z F)} (hs : IsCompact s) : HasLifts s := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨by simp, 0, by simp⟩
  · rintro _ _ h ⟨hf,C,hc⟩
    exact ⟨hf.subset (Set.image_mono h), C, fun z hz => hc z (h hz)⟩
  · rintro _ _ ⟨hf,C,hc⟩ ⟨hf',C',hc'⟩
    refine ⟨by rw [Set.image_union]; exact hf.union hf', max C C', ?_⟩
    rintro z (hz|hz)
    · exact (hc z hz).imp fun _ h => ⟨h.1,h.2.trans (le_max_left ..)⟩
    · exact (hc' z hz).imp fun _ h => ⟨h.1,h.2.trans (le_max_right ..)⟩
  intro z _
  obtain ⟨A,hA⟩ : ∃ A, cl (idealFI (base z)) A = -z := (integral_hits _).choose_spec
  let f (u : Arch F) := max ‖(A*u).val‖ ‖((A*u)⁻¹).val‖
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := exists_gt (f 1)
  have hu : {u | f u ≤ C} ∈ 𝓝 (1 : Arch F) := hf.continuousAt (ge_mem_nhds hC)
  have ho : IsOpenMap (fun u => z - place u) :=
    (isOpenMap_sub_left z).comp open_place
  have hn := ho.image_mem_nhds hu
  rw [place_one, sub_zero] at hn
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hn, ?_, C, ?_⟩
  · refine (Set.finite_singleton (base z)).subset ?_
    rintro _ ⟨_,⟨u,-,rfl⟩,rfl⟩
    exact base_shift z u
  · rintro _ ⟨u,h,rfl⟩
    rw [base_shift]
    exact ⟨A * u, by change _ = -(z - place u); rw [place_add, hA]; abel, h⟩

structure SectionData (F : Type) [Field F] [NumberField F] where
  finite : (Set.range (base (F := F))).Finite
  V : Z F → Arch F
  class_eq z : cl (idealFI (base z)) (V z) = -z
  C : ℝ
  upper z : ‖(V z).val‖ ≤ Real.exp (z.1 / Module.finrank ℚ F) * C
  lower : Tendsto (fun z => ((V z)⁻¹).val) (horizon F) (𝓝 0)

open Real

lemma sectionData : Nonempty (SectionData F) := by
  let s := Set.range fun c => ((0,c) : Z F)
  obtain ⟨hf,C,h⟩ := hasLifts_compact
    (show IsCompact s from isCompact_range (by fun_prop))
  have aux (z : Z F) :
      base z ∈ base '' s ∧ ∃ V, cl (idealFI (base z)) V = -z ∧
      ‖V.val‖ ≤ exp (z.1/D) * C ∧ ‖(V⁻¹).val‖ ≤ (exp (z.1/D))⁻¹ * C := by
    let z' : Z F := (0,z.2)
    have hz : z' ∈ s := ⟨_, rfl⟩
    obtain ⟨A,hA,hc⟩ := h z' hz
    obtain ⟨a,ha,hv⟩ := scalar_shift (F := F) z.1
    have e : z' - place a = z := by rw [ha]; ext <;> simp [z']
    have hb : base z = base z' := (congrArg base e.symm).trans (base_shift ..)
    rw [hb]
    refine ⟨⟨_,hz,rfl⟩,A*a, by rw [place_add, hA, ← e]; abel, ?_, ?_⟩
    · rw [Units.val_mul, mul_comm, hv, ← Algebra.smul_def, norm_smul,
        Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (max_le_iff.mp hc).1 (exp_pos _).le
    · rw [← div_eq_inv_mul, le_div_iff₀' (exp_pos _)]
      have himp : exp (z.1/D) • ((A*a)⁻¹).val = (A⁻¹).val := by
        rw [Algebra.smul_def, ← hv, mul_inv_rev, Units.val_mul, Units.mul_inv_cancel_left]
      apply le_trans _ (max_le_iff.mp hc).2
      rw [← himp, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  choose V he hu hl using fun z => (aux z).2
  refine ⟨⟨hf.subset (Set.range_subset_iff.mpr fun z => (aux z).1), V, he, C, hu, ?_⟩⟩
  have hD : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  have ht : Tendsto (fun z : Z F => (exp (z.1/D))⁻¹) (horizon F) (𝓝 0) :=
    (tendsto_exp_atTop.comp (fst_high.atTop_div_const hD)).inv_tendsto_atTop
  exact squeeze_zero_norm hl (by simpa using ht.mul_const C)

lemma frame_from_class {z : Z F} {w : FinPlace F}
    (hi : IsCoprime (base z).val w.asIdeal) (s : SectionData F)
    {J : FI F} {A : Arch F} (h : -z + Δ w = cl J A) :
    ∃ T : Frame (Idx F) w, T.I = (base z).val ∧
      ∀ y, T.x y = coord J ((A / s.V z).val * mixedEmbedding F y) := by
  have h' : cl (idealFI (base z) * w.asFractionalIdeal) (s.V z) = cl J A := by
    rw [← h, ← shape_prime w, ← s.class_eq z]
    simp only [shape, ← cl_mul, mul_one]
  obtain ⟨a,he,ha⟩ := cl_eq h'
  have e : A / s.V z = (mixedUnit F a)⁻¹ := by rw [div_eq_iff_eq_mul, ← ha, inv_mul_cancel_left]
  rw [e]
  apply exists_frame hi
  rw [FractionalIdeal.coeIdeal_mul, ← coe_toPrincipalIdeal, ← w.asFractionalIdeal_val]
  exact congrArg Units.val he

lemma transversal_displacement {γ : Additive (PicZero F)} (hγ : γ ≠ 0) :
    ∃ x J A, MapClusterPt x atTop (fun n : ℕ => n • γ) ∧ cl J A = -(0,x) ∧
      Transversal (through J A) := by
  let f : Additive (PicZero F) → Z F := fun x => -(0,x)
  let s := f ⁻¹' Set.range shape
  have := countable_FI (F := F)
  have hs : s.Countable :=
    (Set.countable_range _).preimage (fun _ _ e =>
      congrArg Prod.snd (neg_injective e))
  have ht : ∀ x ∈ s, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0 := by
    rintro x ⟨I,hi⟩ n hn e
    change shape I = -(0,x) at hi
    have h : I = 1 := by
      apply torsion_FI hn
      apply shape_injective
      rw [shape_one, shape_pow, hi, smul_neg, Prod.smul_mk, smul_zero, e]
      exact neg_zero
    rw [h, shape_one, eq_comm, neg_eq_zero] at hi
    exact congrArg Prod.snd hi
  have : T2Space (Additive (PicZero F)) := inferInstanceAs (T2Space (PicZero F))
  obtain ⟨x,hx,hc⟩ := generic_displacement hγ hs ht
  obtain ⟨J,A,e⟩ := cl_hits (f x)
  refine ⟨x,J,A,hc,e,through_transversal _ _ ?_⟩
  rintro ⟨a,rfl⟩
  apply hx
  refine ⟨J / principal a, ?_⟩
  have h := cl_mul (J / principal a) (principal a) 1 (mixedUnit F a)
  rw [div_mul_cancel, one_mul, principal_zero, add_zero, e] at h
  exact h.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
