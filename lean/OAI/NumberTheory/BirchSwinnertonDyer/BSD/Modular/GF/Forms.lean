module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Cyclo
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Weight bookkeeping

By weight k we mean a family indexed by torsion labels (for convenience,
always GL₂(Z/NZ)), transforming in weight k, with corresponding
cyclotomic q-expansions. No holomorphy assumption. This formalism lets
us use Fricke functions without getting too hung up on normalizations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Modular.GF

open Auto UpperHalfPlane
open scoped MatrixGroups LaurentSeries

/-- Denominator factor. -/
def den (γ : SL(2,ℤ)) : Mer := Mer.ofHol
  (fun z ↦ γ 1 0 * (z:ℂ) + γ 1 1)
  (fun z ↦ (AnalyticAt.mul analyticAt_const
    (analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm)).add analyticAt_const)

lemma den_apply (γ : SL(2,ℤ)) (z : ℍ) :
    den γ z = γ 1 0 * (z:ℂ) + γ 1 1 := by rfl


lemma den_eq (γ : SL(2,ℤ)) (z : ℍ) :
    den γ z = denom (γ.mapGL ℝ) z := by simp [den_apply,denom]

lemma den_nz (γ : SL(2,ℤ)) (z : ℍ) : den γ z ≠ 0 := by
  rw [den_eq]; exact denom_ne_zero _ _

lemma den_ne (γ : SL(2,ℤ)) : den γ ≠ 0 := fun h ↦ den_nz γ I (by rw [h,Mer.zero_apply])

lemma Mer.zpow_apply {f : Mer} {z} (h : f z ≠ 0) (k : ℤ) :
    (f^k) z = f z ^ k := by
  cases k with
  | ofNat n => simpa using (Reg.of_ne h).pow_apply n
  | negSucc n => rw [zpow_negSucc,zpow_negSucc,inv_apply,(Reg.of_ne h).pow_apply]

lemma den_reg (γ : SL(2,ℤ)) (z : ℍ) (k : ℤ) : (den γ ^ k).Reg z := Mer.Reg.of_ne
  (by rw [Mer.zpow_apply (den_nz _ _)]; exact zpow_ne_zero _ (den_nz _ _))

/-- Weight on a family of meromorphic functions, including Galois covariance. -/
structure Weight (N : ℕ) [NeZero N] (k : ℤ) (f : GL2 (ZMod N) → Mer) : Prop where
  slash (A) (γ : SL(2,ℤ)) :
    Mer.slash (GQ.int γ) (f A) = den γ ^ k * f (A * red N γ)
  q (A) (σ) : ∃ s, (f A).HasQ N s ∧ (f (A * dmat N σ)).HasQ N (coeffMap σ s)


namespace Weight

variable {N : ℕ} [NeZero N] {k l : ℤ}
variable {f g : GL2 (ZMod N) → Mer}

lemma has (h : Weight N k f) (A) : ∃ s, (f A).HasQ N s :=
  let ⟨_,e,_⟩ := h.q A 1
  ⟨_,e⟩

lemma coeff (h : Weight N k f) {A s} (e : (f A).HasQ N s) (σ) :
    (f (A * dmat N σ)).HasQ N (coeffMap σ s) := by
  obtain ⟨_,a,b⟩ := h.q A σ
  rwa [e.unique a]

lemma zero : Weight N k (fun _ ↦ 0) where
  slash _ _ := by simp
  q _ _ := ⟨_,Mer.q_zero (NeZero.pos N),by rw [map_zero]; exact Mer.q_zero (NeZero.pos N)⟩

lemma rat (c : ℚ) : Weight N 0 (fun _ ↦ c) where
  slash _ _ := by simp
  q _ _ := by
    have h := Mer.q_const (NeZero.pos N) c
    rw [map_ratCast,map_ratCast] at h
    exact ⟨_,h,by rw [map_ratCast]; exact h⟩

lemma one : Weight N 0 (fun _ ↦ 1) := by simpa using (rat (N := N) 1)


lemma add (h : Weight N k f) (r : Weight N k g) : Weight N k (fun A ↦ f A + g A) where
  slash _ _ := by rw [map_add,h.slash,r.slash,mul_add]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    obtain ⟨_,c,d⟩ := r.q A σ
    exact ⟨_,a.add c,by rw [map_add]; exact b.add d⟩

lemma neg (h : Weight N k f) : Weight N k (fun A ↦ -f A) where
  slash _ _ := by rw [map_neg,h.slash,mul_neg]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    exact ⟨_,a.neg,by rw [map_neg]; exact b.neg⟩

lemma sub (h : Weight N k f) (r : Weight N k g) : Weight N k (fun A ↦ f A - g A) := by
  simp_rw [sub_eq_add_neg]; exact h.add r.neg

lemma mul (h : Weight N k f) (r : Weight N l g) :
    Weight N (k+l) (fun A ↦ f A * g A) where
  slash _ _ := by rw [map_mul,h.slash,r.slash,zpow_add₀ (den_ne _),mul_mul_mul_comm]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    obtain ⟨_,c,d⟩ := r.q A σ
    exact ⟨_,a.mul c,by rw [map_mul]; exact b.mul d⟩

lemma inv (h : Weight N k f) : Weight N (-k) (fun A ↦ (f A)⁻¹) where
  slash _ _ := by rw [map_inv₀,h.slash,zpow_neg,mul_inv]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    exact ⟨_,a.inv,by rw [map_inv₀]; exact b.inv⟩


lemma div (h : Weight N k f) (r : Weight N l g) :
    Weight N (k-l) (fun A ↦ f A / g A) := by
  simp_rw [div_eq_mul_inv,sub_eq_add_neg]; exact h.mul r.inv

lemma pow (h : Weight N k f) (n : ℕ) : Weight N (k*n) (fun A ↦ f A ^ n) where
  slash _ _ := by rw [map_pow,h.slash,mul_pow,zpow_mul,zpow_natCast]
  q A σ := by
    obtain ⟨_,a,b⟩ := h.q A σ
    exact ⟨_,a.pow _,by rw [map_pow]; exact b.pow _⟩

lemma left (h : Weight N k f) (g) :
    Weight N k (fun A ↦ f (g * A)) where
  slash _ _ := by rw [h.slash,mul_assoc]
  q _ _ := by rw [← mul_assoc]; exact h.q _ _

lemma lift (h : Weight N k f) {M : ℕ} [NeZero M] (d : N ∣ M) :
    Weight M k (fun A ↦ f (GL2.map (ZMod.castHom d _) A)) where
  slash _ _ := by rw [h.slash,map_mul,cast_red]
  q A σ := by
    rw [map_mul,cast_dmat]
    obtain ⟨_,a,b⟩ := h.q (GL2.map (ZMod.castHom d _) A) σ
    obtain ⟨t,rfl⟩ := d
    have : NeZero t := ⟨right_ne_zero_of_mul (NeZero.ne (N*t))⟩
    exact ⟨_,a.dilate t,by rw [coeffMap_dilate]; exact b.dilate t⟩

lemma lift_const {a} (h : Weight 1 k (fun _ ↦ a)) (M : ℕ) [NeZero M] :
    Weight M k (fun _ ↦ a) := h.lift (one_dvd M)


lemma slash_apply (h : Weight N k f) (r : ∀ A, (f A).Hol) (A γ) (z : ℍ) :
    f A (γ • z) = den γ z ^ k * f (A * red N γ) z := by
  rw [← Mer.slash_int,h.slash,(den_reg ..).mul_apply (r _ _),Mer.zpow_apply (den_nz _ _)]

lemma of_apply (r : ∀ A, (f A).Hol)
    (sl : ∀ A γ (z : ℍ), f A (γ • z) = den γ z ^ k * f (A * red N γ) z)
    (q : ∀ A σ, ∃ s, (f A).HasQ N s ∧ (f (A * dmat N σ)).HasQ N (coeffMap σ s)) :
    Weight N k f where
  slash A γ := Mer.ext fun z ↦ by
    rw [Mer.slash_int,(den_reg ..).mul_apply (r _ _),Mer.zpow_apply (den_nz _ _)]
    exact sl ..
  q := q

lemma invariance (h : Weight N 0 f) (A) : (f A).Invariance N := by
  intro γ m
  rw [h.slash,(mem_gamma γ).mp m,mul_one,zpow_zero,one_mul]

lemma modular (h : Weight N 0 f) (A) : (f A).IsModular where
  level := ⟨N,NeZero.pos _,h.invariance _⟩
  growth_int γ := by
    rw [h.slash,zpow_zero,one_mul]
    exact (h.has _).choose_spec.growth

/-- Each entry of a weight-zero family gives a modular function. -/
def toF (h : Weight N 0 f) (A : GL2 (ZMod N)) : F := F.mk _ (h.modular A)


@[simp] lemma mer_toF (h : Weight N 0 f) (A) : (h.toF A).mer = f A := F.mer_mk ..

lemma level (h : Weight N 0 f) (A) : (h.toF A).Level N := by
  rw [F.level_iff,mer_toF]; exact h.invariance _

lemma slash_toF (h : Weight N 0 f) (A γ) :
    F.slash (GQ.int γ) (h.toF A) = h.toF (A * red N γ) := F.ext (by simp [h.slash])

lemma level_of {u : GL2 (ZMod N) → F} (h : Weight N 0 fun A ↦ (u A).mer) (A) :
    (u A).Level N := F.level_iff.mpr (h.invariance A)

lemma slash_of {u : GL2 (ZMod N) → F} (h : Weight N 0 fun A ↦ (u A).mer) (A γ) :
    F.slash (GQ.int γ) (u A) = u (A * red N γ) := F.ext (by simp [h.slash])

lemma congr' (h : Weight N k f) (e : ∀ A, f A = g A) : Weight N k g :=
  (funext e) ▸ h

end Weight
end BSD.Modular.GF

end

/-! E₄, E₆, Δ, j and their integral expansions. -/

noncomputable section

namespace BSD.Modular.GF
open UpperHalfPlane ModularForm
open scoped LaurentSeries MatrixGroups


section
variable {T : Type*} [FunLike T ℍ ℂ] {k : ℤ} [ModularFormClass T 𝒮ℒ k] (f : T)

private def form : Mer := Mer.ofHol f fun z ↦
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticAt
    ((Complex.continuous_im.tendsto z).eventually (Ioi_mem_nhds z.im_pos))

private lemma hol_form : (form f).Hol := Mer.hol_ofHol _ _

private def expan (f : ℍ → ℂ) : ℂ⸨X⸩ := (qExpansion 1 f : ℂ⸨X⸩)

private lemma q_form : (form f).HasQ 1 (expan f) :=
  ⟨by decide, .of_forall fun z ↦ by
    rw [expan,Reads.powerSeries]
    simpa [qp] using! hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z⟩

private lemma wt_form {i} (h : Good (expan f) i) : Weight 1 k (fun _ ↦ form f) := by
  refine Weight.of_apply (fun _ ↦ hol_form _) ?_ (fun _ σ ↦ ⟨_,q_form _,by rw [h.fixed]; exact q_form _⟩)
  intro A γ z
  rw [den_eq]
  exact SlashInvariantForm.slash_action_eqn' f (show γ.mapGL ℝ ∈ 𝒮ℒ from ⟨γ,rfl⟩) z

end


public section

def e4 : Mer := form E₄
def e6 : Mer := form E₆
def delta : Mer := form CuspForm.discriminant

lemma hol_e4 : e4.Hol := hol_form _
lemma hol_e6 : e6.Hol := hol_form _
lemma hol_delta : delta.Hol := hol_form _

lemma e4_apply (z) : e4 z = E₄ z := by rfl
lemma e6_apply (z) : e6 z = E₆ z := by rfl
lemma delta_nz (z) : delta z ≠ 0 := discriminant_ne_zero z

lemma delta_apply (z) : delta z = (e4 z ^ 3 - e6 z ^ 2) / 1728 :=
  discriminant_eq_E₄_cube_sub_E₆_sq _

def e4q := expan E₄
def e6q := expan E₆
def deltaQ := expan CuspForm.discriminant

lemma q_e4 : e4.HasQ 1 e4q := q_form _
lemma q_e6 : e6.HasQ 1 e6q := q_form _
lemma q_delta : delta.HasQ 1 deltaQ := q_form _


lemma delta_eq : delta = (e4 ^ 3 - e6 ^ 2) / 1728 := by
  ext z
  rw [delta_apply]
  exact (((hol_e4 z).spec.pow 3 |>.sub ((hol_e6 z).spec.pow 2)).div (.ofNat _) (by norm_num)).eq.symm

lemma deltaQ_eq : deltaQ = (e4q ^ 3 - e6q ^ 2) / 1728 := by
  have h := q_delta
  rw [delta_eq] at h
  exact h.unique (((q_e4.pow _).sub (q_e6.pow _)).div (Mer.q_ofNat (by decide) _))

end

section Integrality
open HahnSeries


private def lam (k : ℕ) : ℂ⸨X⸩ :=
  (PowerSeries.mk (fun n ↦ (ArithmeticFunction.sigma k n : ℂ)) : PowerSeries ℂ)

private lemma lam_coeff (k : ℕ) (i : ℤ) :
    (lam k).coeff i = ArithmeticFunction.sigma k i.toNat := by
  rw [lam,PowerSeries.coeff_coe]
  split
  · rw [show i.toNat = 0 by omega]; simp
  · rw [PowerSeries.coeff_mk,show i.natAbs = i.toNat by omega]

private lemma lam_int (k : ℕ) : CoeffIn ⊥ (lam k) :=
  fun i ↦ by rw [lam_coeff]; exact natCast_mem _ _

open EisensteinSeries in
private lemma lam_eq {k : ℕ} (h : 3 ≤ k) (e : Even k) :
    expan (E h) = 1 + lam (k-1) * C (PowerSeries.coeff 1 (qExpansion 1 (E h))) := by
  ext i
  rw [expan, PowerSeries.coeff_coe,coeff_add,coeff_one]
  change _ = _ + (lam _ * single 0 _).coeff i
  rw [coeff_mul_single,sub_zero,lam_coeff]
  rcases lt_trichotomy i 0 with n|rfl|p
  · simp [show i.toNat = 0 by omega, n,n.ne]
  · simp [E_qExpansion_coeff_zero h e]
  · rw [_root_.ite_eq_right (not_lt.mpr p.le),_root_.ite_eq_right p.ne',E_qExpansion_coeff h e,E_qExpansion_coeff h e]
    simp [show i.natAbs = i.toNat by omega,show i.toNat ≠ 0 by omega,mul_comm]


private lemma lan4 : e4q = 1 + lam 3 * 240 := by
  rw [e4q,lam_eq _ ⟨2,rfl⟩,E₄_qExpansion_coeff_one,map_ofNat]
private lemma lan6 : e6q = 1 + lam 5 * (-504) := by
  rw [e6q,lam_eq _ ⟨3,rfl⟩,E₆_qExpansion_coeff_one,map_neg,map_ofNat]

private lemma cong (n : ℕ) :
    ∃ a : ℤ, (ArithmeticFunction.sigma 3 n : ℂ) - ArithmeticFunction.sigma 5 n = 12 * a := by
  suffices (12:ℤ) ∣ (ArithmeticFunction.sigma 3 n : ℤ) - ArithmeticFunction.sigma 5 n by
    obtain ⟨a,h⟩ := this
    exact ⟨a, by exact_mod_cast h⟩
  have z : (ArithmeticFunction.sigma 3 n : ZMod 12) = ArithmeticFunction.sigma 5 n := by
    simp only [ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow]
    exact Finset.sum_congr rfl (fun i _ ↦ (show ∀ x : ZMod 12, x^3 = x^5 by decide) _)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  simp [z]


private lemma ofNat (n : ℕ) [n.AtLeastTwo] : CoeffIn ⊥ (ofNat(n)) := CoeffIn.natCast n

private lemma int_delta : CoeffIn ⊥ deltaQ := by
  have h : CoeffIn ⊥ ((lam 3 - lam 5)/12) := by
    intro i
    rw [← map_ofNat (C : ℂ →+* ℂ⸨X⸩) 12,div_eq_mul_inv,← map_inv₀]
    change ((lam 3 - lam 5)*single 0 _).coeff i ∈ _
    rw [coeff_mul_single,coeff_sub,lam_coeff,lam_coeff,sub_zero]
    obtain ⟨a,e⟩ := cong i.toNat
    rw [e,mul_right_comm,mul_inv_cancel₀ (by norm_num),one_mul]
    exact intCast_mem _ _
  have d : deltaQ = 5 * ((lam 3-lam 5)/12) + lam 5 + 100 * lam 3 ^ 2 +
      8000 * lam 3 ^ 3 - 147 * lam 5 ^ 2 := by
    rw [deltaQ_eq,lan4,lan6]
    have : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
    ring
  rw [d]
  have a := lam_int 3
  have b := lam_int 5
  exact (((((ofNat _).mul h).add b).add ((ofNat _).mul (a.pow _))).add
    ((ofNat _).mul (a.pow _))).sub ((ofNat _).mul (b.pow _))


private lemma expan_neg (f) (i) (n : i < 0) : (expan f).coeff i = 0 := by
  rw [expan,PowerSeries.coeff_coe,_root_.ite_eq_left n]

end Integrality

public section

lemma good_e4 : Good e4q 0 := Good.of_coeff
  (by rw [lan4]; exact CoeffIn.one.add ((lam_int _).mul (ofNat _)))
  (expan_neg _) (by rw [e4q,expan,PowerSeries.coeff_coe,_root_.ite_eq_right (by decide)]
                    exact EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2,rfl⟩)

lemma good_e6 : Good e6q 0 := Good.of_coeff
  (by rw [lan6]; exact CoeffIn.one.add ((lam_int _).mul (ofNat _).neg))
  (expan_neg _) (by rw [e6q,expan,PowerSeries.coeff_coe,_root_.ite_eq_right (by decide)]
                    exact EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3,rfl⟩)

lemma good_delta : Good deltaQ 1 := by
  apply Good.of_coeff int_delta
  · intro i n
    rcases lt_or_eq_of_le (show i ≤ 0 by omega) with p|rfl
    · exact expan_neg _ i p
    · rw [deltaQ,expan,PowerSeries.coeff_coe,_root_.ite_eq_right (by decide)]
      exact CuspFormClass.qExpansion_coeff_zero _ one_pos one_mem_strictPeriods_SL
  · rw [deltaQ,expan,PowerSeries.coeff_coe,_root_.ite_eq_right (by decide)]
    exact discriminant_qExpansion_coeff_one

lemma wt_e4 : Weight 1 4 (fun _ ↦ e4) := wt_form _ good_e4
lemma wt_e6 : Weight 1 6 (fun _ ↦ e6) := wt_form _ good_e6
lemma wt_delta : Weight 1 12 (fun _ ↦ delta) := wt_form _ good_delta


lemma e4_ne : e4 ≠ 0 := fun e ↦ good_e4.ne (q_e4.zero_iff.mp e)
lemma e6_ne : e6 ≠ 0 := fun e ↦ good_e6.ne (q_e6.zero_iff.mp e)
lemma delta_ne : delta ≠ 0 := fun e ↦ good_delta.ne (q_delta.zero_iff.mp e)

namespace F

private lemma w : Weight 1 0 (fun _ ↦ e4 ^ 3 / delta) := (wt_e4.pow 3).div wt_delta

def j : F := w.toF 1

lemma mer_j : j.mer = e4 ^ 3 / delta := w.mer_toF _
lemma level_j : j.Level 1 := w.level _

private lemma j_spec (z) : j.mer.Spec z (e4 z ^ 3 / delta z) := by
  rw [mer_j]; exact ((hol_e4 z).spec.pow _).div (hol_delta z).spec (delta_nz z)

lemma hol_j : j.Hol := fun z ↦ (j_spec z).reg
lemma j_apply (z) : j.mer z = e4 z ^ 3 / delta z := (j_spec z).eq

lemma wt_j : Weight 1 0 (fun _ ↦ j.mer) := w.congr' (fun _ ↦ mer_j.symm)

lemma good_j : Good (qexp 1 j) (-1) := by
  have h : j.mer.HasQ 1 (e4q ^ 3 / deltaQ) := by
    rw [mer_j]; exact (q_e4.pow _).div q_delta
  rw [qexp_eq h]
  exact (good_e4.pow 3).div good_delta

lemma q_j : j.mer.HasQ 1 (qexp 1 j) := level_j.hasQ (by decide)

lemma j_ne : j ≠ 0 := fun e ↦ good_j.ne (q_j.zero_iff.mp (by rw [e,map_zero]))

end F
end
end BSD.Modular.GF

end
end OAI.NumberTheory.BirchSwinnertonDyer
