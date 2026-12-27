module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Fourier

/-!
# Local Fourier estimate with elliptic symbol

We isolate simple assumptions on the symbol. On any compact on
which q is a smooth submersion, we show that joint estimates of
iterates (`Scale.Iter`, as in elliptic regularity) imply that
scalar distributions tested via q have smooth densities.
We also show a compactness property.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Filter Module Function MeasureTheory
open Complex (I)
open scoped Topology RealInnerProductSpace ContDiff

variable {X : Type} [TopologicalSpace X] {C : Scene X}

@[expose] def wave {M : Stage X} (w : Weight M) := (w.c.times I).exp

section

variable (D : End ℂ C.dR)

@[expose] def sym (w : Weight C.toStage) := I • (D * w.c.act - w.c.act * D)

lemma sym_add (w v) : sym D (w+v) = sym D w + sym D v := by
  unfold sym
  rw [Weight.act_add,mul_add,add_mul,add_sub_add_comm,smul_add]

lemma sym_smul (w) (r : ℝ) : sym D (r • w) = (r:ℂ) • sym D w := by
  have h : (r • w).c.act = (r:ℂ) • w.c.act :=
    LinearMap.ext fun a ↦ by
      rw [LinearMap.smul_apply, Scalar.act_def, Scalar.act_def, Weight.form_smul, smul_mul_assoc]
  unfold sym; rw [h,mul_smul_comm,smul_mul_assoc, smul_comm (r:ℂ) I, smul_sub (r:ℂ)]

end

structure Elliptic (g : Kahler C) (D : End ℂ C.dR) where
  short : Short D
  first (w : Weight C.toStage) : sym D w * w.c.act = w.c.act * sym D w
  wave_law (w : Weight C.toStage) (a) :
    D ((wave w).act a) = (wave w).act (D a) + (wave w).act (sym D w a)
  coeff : Weight C.toStage → Weight C.toStage
  sq (w) : sym D w ^ 2 = (coeff w).c.act
  length (w a x) : g.length (sym D w a).val x =
    √(coeff w x) * g.length a.val x
  pos (w x) : C.dv w.val x ≠ 0 → 0 < coeff w x

namespace Elliptic

variable {g : Kahler C} {D : End ℂ C.dR} (el : Elliptic g D)

include el in
lemma short_sym (w) : Short (sym D w) :=
  ((el.short.mul w.c.short).sub (w.c.short.mul el.short)).smul I

private lemma form_comm {V : Type*} [AddCommGroup V] [Module ℂ V] (D p : End ℂ V)
    (h : I • (D*p - p*D) * p = p * (I • (D*p - p*D))) (v : V) :
    p (p (D v)) = (2:ℂ) • p (D (p v)) - D (p (p v)) := by
  rw [smul_mul_assoc, mul_smul_comm,
    smul_right_inj Complex.I_ne_zero] at h
  have z := DFunLike.congr_fun h v
  simp only [LinearMap.sub_apply, End.mul_apply, map_sub] at z
  rw [two_smul ℂ, ← sub_add_eq_add_sub, ← neg_sub, z]
  abel

include el in
lemma sur {K : Set X} (hK : IsCompact K)
    (w) (hp : ∀ x ∈ K, 0 < el.coeff w x)
    (a : C.dR) (ha : C.supp a.val ⊆ K) :
    ∃ b : C.dR, C.supp b.val ⊆ K ∧ sym D w b = a := by
  let q := (el.coeff w).c
  have h0 : ∀ x ∈ K, q x ≠ 0 := fun x hx ↦
    Complex.ofReal_ne_zero.mpr (hp x hx).ne'
  let r := fun x ↦ (q x)⁻¹
  have hs : C.supp (r • a.val) ⊆ K :=
    (C.supp_smul_fn r a.val).trans (Set.inter_subset_right.trans ha)
  have ht := Stage.test_of_subset hK hs
    (fun x hx ↦ (a.2 x).smul_fn ((q.smooth x).inv (h0 x hx)))
  let b : C.dR := ⟨r • a.val, ht.good⟩
  refine ⟨sym D w b, (el.short_sym w b).trans hs, ?_⟩
  rw [← End.mul_apply, ← pow_two, el.sq]
  apply Subtype.ext
  funext x
  rw [Scalar.act_apply]
  change q x • (q x)⁻¹ • a.val x = _
  by_cases hx : x ∈ K
  · exact smul_inv_smul₀ (h0 x hx) _
  · rw [C.eq_zero_of_notMem_supp (mt (@ha x) hx), smul_zero, smul_zero]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma quad {R : Type*} [Ring R] [Algebra ℝ R]
    (L : E →ₗ[ℝ] R) (u : R →ₗ[ℝ] (X → ℂ)) (hu : ∀ r, Continuous (u r)) :
    Continuous (fun z : E × X ↦ u ((L z.1)^2) z.2) := by
  let b := Module.finBasis ℝ E
  have h : ∀ i, Continuous (fun z : E × X ↦ b.repr z.1 i) :=
    fun i ↦ (b.coord i).continuous_of_finiteDimensional.comp continuous_fst
  have eq : ∀ t : E, (L t)^2 =
      ∑ i, ∑ j, b.repr t i • b.repr t j • (L (b j) * L (b i)) := by
    intro t
    conv_lhs => rw [← b.sum_repr t]
    simp only [pow_two,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
  simp only [eq,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (h i).smul ((h j).smul ((hu _).comp continuous_snd))

private def beam (ξ : E) : E →ₗ[ℝ] ℝ :=
  (2 * Real.pi) • (innerₗ E ξ)

variable {q : X → E} (hq : C.Smooth (Room E) q)

def pulse (ξ : E) : Weight C.toStage :=
  ⟨fun x ↦ beam ξ (q x), hq.linear (beam ξ)⟩

lemma pulse_apply (ξ x) : pulse hq ξ x = 2 * Real.pi * ⟪ξ, q x⟫ := by rfl

lemma pulse_add (ξ η) : pulse hq (ξ + η) = pulse hq ξ + pulse hq η := by
  ext x; simp [pulse_apply,inner_add_left,mul_add]

lemma pulse_smul (ξ) (r : ℝ) : pulse hq (r • ξ) = r • pulse hq ξ := by
  ext x; simp [pulse_apply,real_inner_smul_left,mul_left_comm]

lemma joint :
    Continuous (fun z : E × X ↦ el.coeff (pulse hq z.1) z.2) := by
  let L : E →ₗ[ℝ] End ℂ C.dR := {
    toFun ξ := sym D (pulse hq ξ)
    map_add' := by intros; rw [pulse_add, sym_add]
    map_smul' := by
      intro r ξ
      rw [pulse_smul, sym_smul]
      exact IsScalarTower.algebraMap_smul ℂ r (sym D (pulse hq ξ))
  }
  let u : End ℂ C.dR →ₗ[ℂ] (X → ℂ) :=
    C.scalar.toLinearMap ∘ₗ C.dRVal.toLinearMap ∘ₗ LinearMap.applyₗ 1
  have hu : ∀ T, Continuous (u T) := by
    intro T; exact Stage.Smooth.continuous (fun x ↦ ((T 1).2 x).scalar)
  refine (Complex.continuous_re.comp (quad L (u.restrictScalars ℝ) hu)).congr ?_
  intro z
  change (C.scalar (((sym D (pulse hq z.1))^2) 1).val z.2).re = _
  rw [el.sq, Stage.scalar_apply, Scalar.act_apply, map_smul]
  change ((el.coeff (pulse hq z.1)).c z.2 • Blade.scalar 1).re = _
  simp

lemma coeff_pos {ξ : E} (hξ : ‖ξ‖ = 1) {x} (hx : Surjective (C.dv q x)) :
    0 < el.coeff (pulse hq ξ) x := by
  apply el.pos
  intro hz
  change C.dv (fun x ↦ beam ξ (q x)) x = 0 at hz
  rw [(hq x).dv_linear] at hz
  obtain ⟨v,hv⟩ := hx ξ
  have h : 2 * Real.pi * ⟪ξ, C.dv q x v⟫ = 0 := DFunLike.congr_fun hz v
  rw [hv, real_inner_self_eq_norm_sq, hξ] at h
  exact (by positivity : 2 * Real.pi * 1^2 ≠ 0) h

lemma coeff_min {K : Set X} (hK : IsCompact K)
    (hqj : ∀ x ∈ K, Surjective (C.dv q x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : E, ‖ξ‖ = 1 →
      ∀ x ∈ K, c ≤ √(el.coeff (pulse hq ξ) x) := by
  have hc := ((isCompact_sphere (0 : E) 1).prod hK).exists_forall_le'
    (el.joint hq).sqrt.continuousOn (a := 0)
  simp only [Set.mem_prod, mem_sphere_zero_iff_norm] at hc
  obtain ⟨c,hc,h⟩ := hc (fun z hz ↦ Real.sqrt_pos.mpr (el.coeff_pos hq hz.1 (hqj _ hz.2)))
  exact ⟨c,hc, fun ξ hξ x hx ↦ h (ξ,x) ⟨hξ,hx⟩⟩

private lemma wave_pulse (ξ x) : wave (pulse hq ξ) x = phase ξ (q x) := by
  simp [wave,pulse_apply,phase,mul_comm]

variable {s : Scale C} (e : Elliptic s.g D)

include e in
lemma rapid {K : Set X} (hK : IsCompact K) (hqj : ∀ x ∈ K, Surjective (C.dv q x))
    {U : ℕ → C.dR →ₗ[ℂ] ℂ} (hU : s.Iter D U)
    {a : C.dR} (ha : C.supp a.val ⊆ K) (k : ℕ) :
    ∃ B, ∀ n ξ, (1 + ‖ξ‖)^k * ‖U n ((wave (pulse hq ξ)).act a)‖ ≤ B := by
  let R := supported C.toStage K
  have hr : R ≤ tests C.toStage := fun _ ↦ Test.of_supp hK
  refine s.inner.rapid R hr D (fun ξ ↦ (wave (pulse hq ξ)).act)
    (fun ξ ↦ sym D (pulse hq ξ)) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ e.wave_law _) ?_ ?_ ?_ U hU ha k
  · exact fun _ hv ↦ (e.short _).trans hv
  · exact fun _ _ hv ↦ (Scalar.short _ _).trans hv
  · exact fun _ _ hv ↦ (e.short_sym _ _).trans hv
  · intros; rw [pulse_add,sym_add]
  · intros; rw [pulse_smul,sym_smul]
  · intro ξ v hv
    exact s.bound_act_one (hr hv) _ (fun x ↦ by rw [wave_pulse,norm_phase])
  · intro ξ m v
    rw [pow_mul, e.sq, ← Weight.act_pow]
    exact form_comm _ _ (e.first _) _
  · intro ξ hξ v hv
    exact e.sur hK _ (fun _ hx ↦ e.coeff_pos hq hξ (hqj _ hx)) v hv
  · obtain ⟨c,hc,h⟩ := e.coeff_min hq hK hqj
    refine ⟨c⁻¹, by positivity, fun ξ hξ v hv ↦ ?_⟩
    refine s.bound (hr hv) ((e.short_sym _).test (hr hv)) (by positivity) ?_
    intro x
    rw [e.length, le_inv_mul_iff₀ hc]
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (h ξ hξ x hx) (s.g.length_nonneg ..)
    · have hs : C.supp v.val ⊆ K := hv
      rw [(s.g.length_zero_iff ..).mpr (C.eq_zero_of_notMem_supp (mt (@hs x) hx))]
      simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma push_aux (U : C.dR →ₗ[ℂ] ℂ) (a : C.dR) :
    ∃ V : (E → ℂ) →ₗ[ℂ] ℂ, ∀ (b : Scalar C.toStage) (t : E → ℂ),
      (∀ x, b x = t (q x)) → U (b.act a) = V t := by
  obtain ⟨U',e⟩ := LinearMap.exists_extend (p := C.smoothForms.toSubmodule) U
  let L : (E → ℂ) →ₗ[ℂ] C.Form := {
    toFun t x := t (q x) • a.val x
    map_add' _ _ := funext fun _ ↦ add_smul ..
    map_smul' _ _ := funext fun _ ↦ mul_smul ..
  }
  refine ⟨U' ∘ₗ L, fun b t h ↦ ?_⟩
  have hv : (b.act a).val = L t := funext fun x ↦ by rw [b.act_apply, h]; rfl
  exact (DFunLike.congr_fun e (b.act a)).symm.trans (congrArg U' hv)

variable [MeasurableSpace E] [BorelSpace E]

include e hq in
lemma smooth_density {K : Set X} (hK : IsCompact K) (hqj : ∀ x ∈ K, Surjective (C.dv q x))
    {U : ℕ → C.dR →ₗ[ℂ] ℂ} (hU : s.Iter D U)
    {a : C.dR} (ha : C.supp a.val ⊆ K) :
    ∃ f : ℕ → E → ℂ,
      (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n (b : Scalar C.toStage) (t : E → ℂ),
        ContDiff ℝ ∞ t → HasCompactSupport t →
        (∀ x, b x = t (q x)) →
        U n (b.act a) = ∫ y, t y * f n y) ∧
      (Scale.WeakZero U → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, ‖f n y‖ < ε) := by
  choose V he using fun n ↦ push_aux (q := q) (U n) a
  have ht := Test.of_supp hK ha
  have hc : ∀ n, CompactBound (V n) := by
    intro n
    obtain ⟨B,hB⟩ := hU 0
    simp only [pow_zero, End.one_apply] at hB
    refine ⟨q '' K, hK.image hq.continuous, max 0 B * s.nrm a,
      mul_nonneg (le_max_left ..) (s.nonneg _), ?_⟩
    intro t ht' M hM hMt
    let b : Scalar C.toStage := ⟨_,hq.trans (Stage.smooth_room_iff.mpr ht')⟩
    rw [← he n b t (fun _ ↦ rfl), mul_assoc, mul_comm _ M]
    exact (hB n _ (b.test ht)).trans (mul_le_mul (le_max_right ..)
      (s.bound_act ht b hM (fun x hx ↦ hMt _ ⟨x,ha hx,rfl⟩))
      (s.nonneg _) (le_max_left ..))
  have hw : ∀ n ξ, V n (phase ξ) = U n ((wave (pulse hq ξ)).act a) :=
    fun n ξ ↦ (he n _ _ (wave_pulse hq ξ)).symm
  have hr : ∀ k : ℕ, ∃ B, ∀ n ξ, (1 + ‖ξ‖)^k * ‖V n (phase ξ)‖ ≤ B := by
    simp only [hw]; exact e.rapid hq hK hqj hU ha
  have hm := fun n ↦ moment_density (hc n) (fun k ↦ (hr k).imp (fun _ h ↦ h n))
  refine ⟨fun n ↦ density (V n), fun n ↦ (hm n).1, ?_, ?_⟩
  · exact fun n b t h1 h2 h3 ↦ (he n b t h3).trans ((hm n).2 t h1 h2)
  · intro h
    refine density_uniform hc hr (fun ξ ↦ ?_)
    simp only [hw]
    exact h _ ((wave _).test ht)

end Elliptic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
