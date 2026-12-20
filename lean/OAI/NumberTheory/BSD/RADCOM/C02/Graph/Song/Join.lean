module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Pivot
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
import OAI.NumberTheory.RankCircuits.Place.Product

/-! # Join volume at binary levels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open Module
open scoped Classical Matrix

variable {K R : Type} [Field K] [Fintype R] [DecidableEq R]

/-- Binary levels and joint space of solutions to column equations. -/
structure Pair (t : ℝ) (x y : Flat K R) (W : Submodule K (R → K)) : Prop where
  pos : 0 < t
  shape (z : Flat K R) : z = x ∨ z = y → ∀ j, z.wt j = 0 ∨ z.wt j = -t
  mem (u) : u ∈ W ↔ ∀ (z : Flat K R), z = x ∨ z = y →
    ∀ j, z.wt j = 0 → (u ᵥ* z.mat) j = 0

namespace Pair

open Selection

variable {x y : Flat K R} {t : ℝ} {W : Submodule K (R → K)} {f : R → Bool × R}

lemma sel (p : Pair t x y W) (u : R → K) (hu : u ∈ W) (j) (h : wt x y f j = 0) :
    (u ᵥ* mat x y f) j = 0 :=
  (p.mem u).mp hu (if (f j).1 then y else x) (by split <;> simp) _ h

lemma max_wt (p : Pair t x y W) :
    ∃ f, Good x y f ∧
      (∑ i, wt x y f i) = -t * finrank K W ∧
      ∀ g, Good x y g → (∑ i, wt x y g i) ≤ -t * finrank K W := by
  have := goodNonempty x y
  obtain ⟨⟨f,h⟩, top⟩ := Finite.exists_max (fun f : {f // Good x y f} => ∑ i, wt x y f.1 i)
  refine ⟨f,h,?_⟩
  suffices (∑ i, wt x y f i) = -t * finrank K W from
    ⟨this, fun g hg => (top ⟨g,hg⟩).trans_eq this⟩
  let s := flat h
  have low (i) (hi : s.wt i ≠ 0) : s.wt i = -t :=
    (p.shape (if (f i).1 then y else x) (by split <;> simp) (f i).2).resolve_left hi
  have exchange (i) (hi : s.wt i ≠ 0) (z : Flat K R) (hz : z = x ∨ z = y)
      (j) (hj : z.wt j = 0) : s.trans z i j = 0 := by
    obtain ⟨b,rfl⟩ : ∃ b : Bool, z = if b then y else x := hz.elim
      (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    by_contra ne
    have g : Good x y (Function.update f i (b,j)) := by
      rw [Good,det_update h]; exact mul_ne_zero ne h
    have v := top ⟨_,g⟩
    dsimp at v
    rw [wt_update,hj,show wt x y f i = -t from low i hi] at v
    linarith [p.pos]
  let L := {i // s.wt i ≠ 0}
  let q : W →ₗ[K] L → K := LinearMap.pi fun i =>
    (LinearMap.proj i.val).comp (s.mat.vecMulLinear.comp W.subtype)
  have inj : Function.Injective q := by
    intro u v e
    have r : (u.val ᵥ* s.mat) = (v.val ᵥ* s.mat) := by
      funext i
      by_cases hi : s.wt i = 0
      · exact (p.sel _ u.property i hi).trans (p.sel _ v.property i hi).symm
      · exact congrFun e ⟨i,hi⟩
    apply Subtype.ext
    simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* s.inv) r
  have surj : Function.Surjective q := by
    intro v
    let u i := if hi : s.wt i ≠ 0 then v ⟨i,hi⟩ else 0
    refine ⟨⟨u ᵥ* s.inv, (p.mem _).mpr ?_⟩, ?_⟩
    · intro z hz j hj
      rw [Matrix.vecMul_vecMul]
      change ∑ i, u i * s.trans z i j = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : s.wt i = 0
      · simp [u,hi]
      · rw [exchange i hi z hz j hj, mul_zero]
    · funext i
      change (u ᵥ* s.inv ᵥ* s.mat) i = _
      simp [Matrix.vecMul_vecMul,u,i.property]
  rw [(LinearEquiv.ofBijective q ⟨inj,surj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]
  change (∑ i, s.wt i) = _
  unfold L
  rw [Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [mul_one, low i ‹_›]
  · rw [mul_zero]; exact not_not.mp ‹_›

end Pair

open OAI.NumberTheory.RankCircuits NumberField Filter Real

variable [NumberField K]

omit [NumberField K] in
lemma Cost.pay_integral (C : Cost K) {x : K} (hx : IsIntegral ℤ x) : C.Pay x 0 := by
  rw [Cost.pay_iff,zero_mul,exp_zero]
  exact finEmb_norm_le_one _ ⟨x,hx⟩

private lemma price_lower (C : Cost K) {x : K} (hx : x ≠ 0)
    (integral : ∀ D : Cost K, D.Pay x 0) (B : ℝ) (h : ∀ σ : Arch K, ‖σ x‖ ≤ exp B) :
    |C.val x| ≤ finrank ℚ K * B / C.h := by
  let b := log ‖C.v.2 x‖
  let g : Place K → ℝ
    | .fin v => if v = C.v then b else 0
    | .arch _ => B
  have cof : ∀ᶠ v in cofinite, g v = 0 := by
    rw [cofinite_place]
    filter_upwards [eventually_cofinite_ne C.v] with v hv using ite_eq_right hv
  have hp : 0 ≤ psum g := by
    rw [← psum_log x]
    apply psum_mono (cofinite_log x) cof
    rintro (σ | v)
    · exact (log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx))).mpr (h σ)
    · simp only [g]
      split
      · subst v; exact le_rfl
      · simpa [Cost.val] using integral ⟨v,1,one_pos⟩ hx
  rw [psum_finite_basic {C.v}] at hp
  · simp [g] at hp
    have e : Fintype.card (Arch K) = _ := Embeddings.card K ℂ
    rw [e,le_div_iff₀ (by exact_mod_cast Module.finrank_pos)] at hp
    rw [abs_of_nonpos (integral C hx),Cost.val,← neg_div]
    apply div_le_div_of_nonneg_right _ C.pos.le
    unfold b at hp; linarith
  · exact fun _ hv => ite_eq_right (by simpa using hv)

variable [Nonempty R]

-- As in ShaFiniteness/Adelic/Discriminant.lean det_complex.
omit [NumberField K] in
private lemma det_complex (M : Matrix R R K) (σ : Arch K) (B : ℝ)
    (h : ∀ i j, ‖σ (M i j)‖ ≤ exp B) :
    ‖σ M.det‖ ≤ exp (Fintype.card R * (log (Fintype.card R) + B)) := by
  rw [σ.map_det,Matrix.det_apply]
  calc
    _ ≤ ∑ _ : Equiv.Perm R, exp B ^ Fintype.card R := by
      apply (norm_sum_le ..).trans
      refine Finset.sum_le_sum fun p _ => ?_
      have unit (u : ℤˣ) (z : ℂ) : ‖u • z‖ = ‖z‖ := by
        rcases Int.units_eq_one_or u with g|g <;> simp [g]
      rw [unit,norm_prod,← Finset.card_univ,← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _)
    _ ≤ _ := by
      rw [mul_add,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by positivity),
        Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.factorial_le_pow _

open Selection

/-- For binary scores (-t,0) on integral columns, normalized volume of the join
approximates -t times solution fraction; error controlled by archimedean height. -/
lemma Pair.join_error {x y : Flat K R} {t : ℝ} {W : Submodule K (R → K)}
    (p : Pair t x y W) (C : Cost K) (B : ℝ)
    (integ : ∀ z : Flat K R, z = x ∨ z = y → ∀ i j, IsIntegral ℤ (z.mat i j))
    (arch : ∀ z : Flat K R, z = x ∨ z = y → ∀ i j (σ : Arch K), ‖σ (z.mat i j)‖ ≤ exp B) :
    |C.joinVol x y / Fintype.card R + t * (finrank K W / (Fintype.card R : ℝ))| ≤
      finrank ℚ K * (log (Fintype.card R) + B) / C.h := by
  rw [← mul_div_assoc,← add_div,abs_div,abs_of_pos (show 0 < (Fintype.card R : ℝ) by positivity),
    div_le_iff₀ (by positivity)]
  have error (f) (h : Good x y f) :
      |C.vol (flat h) - ∑ i, wt x y f i| ≤
      finrank ℚ K * (log (Fintype.card R) + B) / C.h * Fintype.card R := by
    change |C.val (mat x y f).det + _ - _| ≤ _
    rw [add_sub_cancel_right, div_mul_eq_mul_div, mul_assoc, mul_comm (_+_)]
    apply price_lower C h
    · intro D
      have b : D.Bound 0 0 (mat x y f) := by
        intro i j
        simp only [Pi.zero_apply, sub_self]
        exact D.pay_integral (integ (if (f j).1 then y else x) (by split <;> simp) _ _)
      simpa using b.det
    · intro σ
      apply det_complex
      intro i j
      exact arch (if (f j).1 then y else x) (by split <;> simp) _ _ σ
  obtain ⟨f,h,e,upper⟩ := p.max_wt
  rw [abs_le]
  constructor
  · have v := (C.chart x y).lub
    have le : C.vol (flat h) ≤ C.joinVol x y := Cost.vol_le_joinVol (fits v.left v.right h)
    linarith [(abs_le.mp (error f h)).1]
  · obtain ⟨g,hg,lub⟩ := exists_lub C x y
    have eq : C.vol (flat hg) = C.joinVol x y := lub.vol (C.chart x y).lub
    linarith [(abs_le.mp (error g hg)).2, upper g hg]

end OAI.NumberTheory.BSD.RADCOM.Graph.Song

/-! ## Graph codes -/

namespace OAI.NumberTheory.BSD.RADCOM.Graph.Song

open OAI.NumberTheory.HeckeWeil.G
open scoped Classical Matrix

variable {K : Type} [Field K] {I : Slots} {n : ℕ}
variable (c c' : Code K I n) (D : ℕ) (t : ℝ)

lemma tail_diag (i) : c.mat D i i = 0 := by
  by_contra h
  obtain ⟨a,b⟩ := c.support D _ _ h
  simp_all

lemma tails_mul (e : c.src = c'.src) : c.mat D * c'.mat D = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra h
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp h
  have a := (c.support D _ _ p).2
  rw [e, (c'.support D _ _ q).1] at a
  contradiction

def left := 1 + c.mat D
def right := (1 - c.mat D)ᵀ

lemma dual : right c D * (left c D)ᵀ = 1 := by
  rw [left,right,← Matrix.transpose_mul,mul_sub,mul_one,add_mul,one_mul,tails_mul c c D rfl]
  simp

def sheet : Flat K (Ix I n D) where
  mat := right c D
  det := by
    have h := congrArg Matrix.det (dual c D)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  wt i := if c.src i.1 then -t else 0

lemma sheet_inv : (sheet c D t).inv = (left c D)ᵀ := Matrix.inv_eq_right_inv (dual c D)

lemma left_apply (i j) : left c D i j = if i = j then 1 else c.mat D i j := by
  by_cases e : i = j <;> simp [left,e,tail_diag]

lemma right_apply (i j) : right c D i j = (if i = j then 1 else 0) - c.mat D j i := by
  simp [right,Matrix.one_apply,eq_comm]

lemma left_int (i j) : IsIntegral ℤ (left c D i j) := by
  rw [left_apply]
  split
  · exact isIntegral_one
  · exact c.integral ..

lemma right_int (i j) : IsIntegral ℤ (right c D i j) := by
  rw [right_apply]
  refine IsIntegral.sub ?_ (c.integral ..)
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma left_arch (i j) (σ : K →+* ℂ) :
    ‖σ (left c D i j)‖ ≤ Real.exp (D^2 * c.fee) := by
  rw [left_apply]
  split
  · simpa [Real.one_le_exp_iff] using mul_nonneg (sq_nonneg (D : ℝ)) c.nonneg
  · exact c.bound ..

lemma right_arch (i j) (σ : K →+* ℂ) :
    ‖σ (right c D i j)‖ ≤ Real.exp (D^2 * c.fee) := by
  rw [right_apply]
  split
  · subst j
    simpa [tail_diag,left_apply] using left_arch c D i i σ
  · simpa using c.bound D j i σ

lemma sheet_shape (i) : (sheet c D t).wt i = 0 ∨ (sheet c D t).wt i = -t := by
  by_cases h : c.src i.1 <;> simp [sheet,h]

variable {t}

lemma equations (ht : 0 < t) (u) :
    u ∈ c.literal D ↔
      ∀ j, (sheet c D t).wt j = 0 → (u ᵥ* (sheet c D t).mat) j = 0 := by
  change c.eqns D *ᵥ u = 0 ↔ _
  rw [funext_iff, show (sheet c D t).mat = (1 - c.mat D)ᵀ from rfl,
    Matrix.vecMul_transpose]
  apply forall_congr'
  intro j
  simp only [Code.eqns,Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal,
    Matrix.one_mulVec,Pi.zero_apply]
  by_cases h : c.src j.1
  · have van : (c.mat D *ᵥ u) j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : c.mat D j i = 0 := by
        by_contra g
        rw [(c.support D j i g).1] at h
        contradiction
      exact mul_eq_zero_of_left this _
    simp [van,h,sheet,ht.ne']
  · simp [h,sheet]

lemma sheet_pair (ht : 0 < t) :
    Pair t (sheet c D t) (sheet c' D t) (c.literal D ⊓ c'.literal D) where
  pos := ht
  shape := by rintro _ (rfl|rfl) i <;> exact sheet_shape ..
  mem u := by
    rw [Submodule.mem_inf,equations _ _ ht,equations _ _ ht]
    simp [or_imp,forall_and]

lemma sheet_fits {C : Cost K} (ht : 0 < t) (e : c.src = c'.src)
    (h : ∀ i j, C.Pay (c.mat D i j - c'.mat D i j) (-t)) :
    C.Fits (sheet c' D t) (sheet c D t) := by
  have tr : (sheet c D t).trans (sheet c' D t) = (1 + (c.mat D - c'.mat D))ᵀ := by
    rw [Flat.trans,sheet_inv]
    change (1 + c.mat D)ᵀ * (1 - c'.mat D)ᵀ = _
    rw [← Matrix.transpose_mul,sub_mul,one_mul,mul_add,mul_one,tails_mul _ _ _ e.symm]
    congr 1; abel
  intro i j
  rw [tr,Matrix.transpose_apply,Matrix.add_apply]
  apply Cost.Pay.add
  · by_cases hij : i = j
    · subst j; simp [sheet,e]
    · simp [Ne.symm hij]
  · refine (h j i).mono ?_
    rcases sheet_shape c D t i with wi|wi <;>
      rcases sheet_shape c' D t j with wj|wj <;> rw [wi,wj] <;> linarith

lemma sheet_same {C : Cost K} (ht : 0 < t) (e : c.src = c'.src)
    (h : ∀ i j, C.Pay (c.mat D i j - c'.mat D i j) (-t)) :
    C.Same (sheet c D t) (sheet c' D t) :=
  ⟨sheet_fits _ _ _ ht e.symm (fun i j => by simpa using (h i j).neg), sheet_fits _ _ _ ht e h⟩

variable {R : Type} [Fintype R] [DecidableEq R]

lemma pull_based (e : R ≃ Ix I n D) (C : Cost K) (ht : 0 ≤ t) :
    C.Based t ((sheet c D t).pull e) := by
  apply Cost.Based.of_integral
  · exact fun _ _ => C.pay_integral (right_int ..)
  · rw [Flat.pull_inv,sheet_inv]
    exact fun _ _ => C.pay_integral (left_int ..)
  · intro i
    rcases sheet_shape c D t (e i) with h|h <;> simpa [h] using ht

lemma pull_error [NumberField K] [Nonempty R] (e : R ≃ Ix I n D) (C : Cost K) (ht : 0 < t) :
    |C.joinVol ((sheet c D t).pull e) ((sheet c' D t).pull e) / Fintype.card R +
      t * c.overlap c' D| ≤
    Module.finrank ℚ K * (Real.log (Fintype.card R) + D^2 * max c.fee c'.fee) / C.h := by
  have : Nonempty (Ix I n D) := Nonempty.map e inferInstance
  rw [Cost.joinVol_pull,Fintype.card_congr e]
  apply (sheet_pair c c' D ht).join_error
  · rintro _ (rfl|rfl) i j <;> exact right_int ..
  · rintro _ (rfl|rfl) i j σ
    · exact (right_arch ..).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)))
    · exact (right_arch ..).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)))

end OAI.NumberTheory.BSD.RADCOM.Graph.Song
