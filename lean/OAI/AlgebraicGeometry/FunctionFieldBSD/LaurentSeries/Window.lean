module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Local
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Bound

/-!
# Window quotient

On pairs of Laurent series, quotienting by the sum of globals and deep
tails leaves a finite module of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open Function OAI.NumberTheory.Transcendence LaurentSeries

section

variable {R : Type*} [CommRing R] {j : ℕ}

/-- Subtract coefficients on the overlap. -/
def project (j : ℕ) : (Bool → LaurentSeries R) →+ (win j → R) where
  toFun x i := (x false).coeff i - (x true).coeff (-i.val)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; abel

lemma project_apply (x : Bool → LaurentSeries R) (i : win j) :
    project j x i = (x false).coeff i - (x true).coeff (-i.val) := rfl

lemma project_ι (x : LaurentPolynomial R) : project j (fun v => ι v x) = 0 := by
  funext; simp [project_apply,coeff_ι,sgn]

lemma project_tail {x : Bool → LaurentSeries R}
    (h : ∀ v, HasOrder (x v) j) : project j x = 0 := by
  funext i
  rw [project_apply, (h false).coeff_eq_zero i.2.2,
    (h true).coeff_eq_zero (neg_lt.mp i.2.1), sub_zero]; rfl

lemma project_kernel {x : Bool → LaurentSeries R} (h : project j x = 0) :
    ∃ g : LaurentPolynomial R, ∀ v, HasOrder (x v - ι v g) j := by
  let f (i : ℤ) := if i < 0 then (x false).coeff i else (x true).coeff (-i)
  let s := Finset.Icc (min (x false).order 0) (max (-(x true).order) 0)
  have fin (i) : f i ≠ 0 → i ∈ s := by
    intro h'
    dsimp only [s]
    rw [Finset.mem_Icc]
    unfold f at h'
    split at h'
    · have : (x false).order ≤ i := le_of_not_gt (fun e =>
        h' ((hasOrder_order _).coeff_eq_zero e))
      omega
    · have : (x true).order ≤ -i := le_of_not_gt (fun e =>
        h' ((hasOrder_order _).coeff_eq_zero e))
      omega
  have e (i : ℤ) (hi : i ∈ win j) :
      (x false).coeff i = (x true).coeff (-i) :=
    sub_eq_zero.mp (congrFun h ⟨i,hi⟩)
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset s f fin),
    fun v => hasOrder_iff.mpr (fun i hi => ?_)⟩
  rw [HahnSeries.coeff_sub, coeff_ι, sub_eq_zero]
  change _ = f _
  cases v with
  | false =>
    rw [sgn, one_mul]; unfold f; split
    · rfl
    · exact e i ⟨by omega,hi⟩
  | true =>
    rw [sgn, neg_one_mul]; unfold f; split
    · rw [e (-i) ⟨by omega,by omega⟩, neg_neg]
    · rw [neg_neg]

lemma tail_global (hj : 0 < j) {g : LaurentPolynomial R}
    (h : ∀ v, HasOrder (ι v g) j) : g = 0 := by
  ext i
  change g.coeff i = 0
  rcases le_total i 0 with hi|hi
  · simpa only [coeff_ι,sgn,one_mul] using (h false).coeff_eq_zero (show i < j by omega)
  · simpa [coeff_ι,sgn] using (h true).coeff_eq_zero (show -i < j by omega)

def framePoly (x : win j → R) : LaurentPolynomial R :=
  ∑ i : win j, AddMonoidAlgebra.single i.val (x i)

def frameSeries (x : win j → R) : Bool → LaurentSeries R
  | false => ι false (framePoly x)
  | true => 0

lemma frame_coeff (x : win j → R) (i : win j) : (framePoly x).coeff i = x i := by
  rw [framePoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
  · intro k _ h
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (fun e => h (Subtype.ext e))]
  · simp

lemma project_frame (x : win j → R) : project j (frameSeries x) = x := by
  funext i
  simpa [project_apply, frameSeries, coeff_ι, sgn] using frame_coeff x i

lemma project_mul_σ (p : ℕ) [Fact p.Prime] (f : R →+* R)
    (a : LaurentPolynomial R) (ha : ∀ v, HasOrder (ι v a) (-j))
    (x : Bool → LaurentSeries R) (i : win j) :
    project j (fun v => ι v a * Lσ p f (x v)) i =
      ∑ k : win j, a.coeff (i.val - p*k.val) * f (project j x k) := by
  let y := project j x
  obtain ⟨g,hg⟩ := project_kernel (x := x - frameSeries y)
    (by rw [map_sub, project_frame, sub_eq_zero])
  have cmp :
      project j (fun v => ι v a * Lσ p f (x v)) =
      project j (fun v => ι v a * Lσ p f (frameSeries y v)) := by
    rw [← sub_eq_zero, ← project_ι (j := j) (a * Gσ p f g),
      ← sub_eq_zero, ← map_sub, ← map_sub]
    apply project_tail
    intro v
    simp only [Pi.sub_apply, map_mul, ι_Gσ]
    rw [← mul_sub, ← mul_sub, ← map_sub, ← map_sub]
    have hp : (2:ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    exact ((ha v).mul (Lσ_order p f (hg v))).mono (by
      have := mul_le_mul_of_nonneg_right hp (Int.natCast_nonneg j)
      omega)
  rw [cmp, project_apply, frameSeries, frameSeries, map_zero, mul_zero, HahnSeries.coeff_zero,
    sub_zero, ← ι_Gσ, ← map_mul, coeff_ι, sgn, one_mul, framePoly,
    map_sum, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Gσ_single,AddMonoidAlgebra.coeff_mul_single_apply]; rfl

end

/-! Reading modulo powers. -/

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def readG : ModPower p (Gc p) n →+* LaurentPolynomial (Wn p n) :=
  ModPower.factor p (rGn p n) (reduction_rGn p n).powKill

def readF : ModPower p (Lf p) n →+* LaurentSeries (Wn p n) :=
  ModPower.factor p (rLfn p n) (reduction_rLfn p n).powKill

def readL : ModPower p (Lc p) n →+* LaurentSeries (Wn p n) :=
  (readF p n).comp (ModPower.map p n (full p))

lemma readG_mk (x : Gc p) : readG p n (ModPower.mk p n x) = rGn p n x :=
  ModPower.factor_mk ..
lemma readF_mk (x : Lf p) : readF p n (ModPower.mk p n x) = rLfn p n x :=
  ModPower.factor_mk ..
lemma readL_mk (x : Lc p) : readL p n (ModPower.mk p n x) = rLn p n x := by
  rw [readL,RingHom.comp_apply, ModPower.map_mk, readF_mk]; rfl

lemma readG_bijective : Bijective (readG p n) :=
  (pow_reduce_iff _).mp (reduction_rGn p n)
lemma readF_bijective : Bijective (readF p n) :=
  (pow_reduce_iff _).mp (reduction_rLfn p n)
lemma readL_injective : Injective (readL p n) :=
  (readF_bijective p n).injective.comp (full_mp_injective p n)

lemma readL_ι (v : Bool) (x : ModPower p (Gc p) n) :
    readL p n (ModPower.map p n (ιc p v) x) = ι v (readG p n x) := by
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  rw [ModPower.map_mk, readG_mk, readL_mk, rLn_ιc]

lemma readL_φ (x : ModPower p (Lc p) n) :
    readL p n (ModPower.map p n (φLc p) x) = Lequiv (φWn p n) (readL p n x) := by
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  rw [ModPower.map_mk, readL_mk, readL_mk]
  exact rLn_φ p n x

lemma readL_σ (x : ModPower p (Lc p) n) :
    readL p n (ModPower.map p n (σLc p) x) = Lσ p (aWn p n) (readL p n x) := by
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  rw [ModPower.map_mk, readL_mk, readL_mk, rLn_σ]

def ltail (j : ℤ) : AddSubgroup (ModPower p (Lc p) n) where
  carrier := {x | HasOrder (readL p n x) j}
  zero_mem' := by simp [hasOrder_zero]
  add_mem' {a b} ha hb := by
    change HasOrder _ _
    rw [map_add]; exact HasOrder.add ha hb
  neg_mem' {a} ha := by
    change HasOrder _ _
    rw [map_neg]; exact HasOrder.neg ha

lemma mem_ltail {j : ℤ} {x} :
    x ∈ ltail p n j ↔ HasOrder (readL p n x) j := Iff.rfl

lemma ltail_φ {j : ℤ} {x} (hx : x ∈ ltail p n j) :
    ModPower.map p n (φLc p) x ∈ ltail p n j := by
  rw [mem_ltail, readL_φ]
  rw [hasOrder_iff]
  intro i hi
  rw [coeff_Lequiv, ((mem_ltail p n).mp hx).coeff_eq_zero hi, map_zero]

variable (j : ℕ)

/-- Window projection. -/
def proj : (Bool → ModPower p (Lc p) n) →+ (win j → Wn p n) where
  toFun x := project j (fun v => readL p n (x v))
  map_zero' := by
    simp only [Pi.zero_apply,map_zero]
    exact map_zero (project j)
  map_add' x y := by
    rw [← map_add]
    simp only [Pi.add_apply,map_add (readL p n)]
    rfl

lemma proj_apply (x : Bool → ModPower p (Lc p) n) :
    proj p n j x = project j (fun v => readL p n (x v)) := rfl

lemma proj_surjective : Surjective (proj p n j) := by
  intro y
  obtain ⟨x,hx⟩ := (readG_bijective p n).surjective (framePoly y)
  refine ⟨fun v => if v then 0 else ModPower.map p n (ιc p false) x, ?_⟩
  rw [proj_apply]
  convert project_frame y using 2
  funext v; cases v <;> simp [frameSeries,readL_ι,hx]

lemma proj_eq_zero (x : Bool → ModPower p (Lc p) n) :
    proj p n j x = 0 ↔ ∃ g : ModPower p (Gc p) n,
      ∀ v, x v - ModPower.map p n (ιc p v) g ∈ ltail p n j := by
  simp only [mem_ltail,map_sub,readL_ι,proj_apply]
  constructor
  · intro h
    obtain ⟨g,hg⟩ := project_kernel h
    obtain ⟨g,rfl⟩ := (readG_bijective p n).surjective g
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    rw [← project_ι (j := j) (readG p n g), ← sub_eq_zero, ← map_sub]
    exact project_tail hg

lemma eq_zero_of_ltail (hj : 0 < j) (x : ModPower p (Gc p) n)
    (h : ∀ v, ModPower.map p n (ιc p v) x ∈ ltail p n j) : x = 0 := by
  simp only [mem_ltail, readL_ι] at h
  apply (readG_bijective p n).injective
  rw [tail_global hj h, map_zero]

lemma proj_φ (x : Bool → ModPower p (Lc p) n) (i : win j) :
    proj p n j (fun v => ModPower.map p n (φLc p) (x v)) i =
      φWn p n (proj p n j x i) := by
  simp [proj_apply, project_apply, readL_φ, coeff_Lequiv]

lemma coeff_rGn_cGW (a : GW p) (i : ℤ) :
    (rGn p n (cGW p a)).coeff i = zWn p n (a.coeff i) := by
  rw [rGn_cGW, coeff_Gmap, coeff_rGWn, ModPower.map_mk]
  rfl

lemma ι_rGn_order (a : GW p) {c} (ha : a.Support c) (v : Bool) :
    HasOrder (ι v (rGn p n (cGW p a))) (-(c*n : ℤ)) := by
  rw [hasOrder_iff]
  intro i hi
  rw [coeff_ι, rGn_cGW, coeff_Gmap, ha, map_zero]
  rw [← Nat.cast_mul] at hi
  cases v <;> simp [sgn] <;> omega

lemma proj_mul_σ (a : GW p) {c} (ha : a.Support c) (hj : c*n ≤ j)
    (x : Bool → ModPower p (Lc p) n) (i : win j) :
    proj p n j (fun v =>
      ModPower.mk p n (ιc p v (cGW p a)) * ModPower.map p n (σLc p) (x v)) i =
      ∑ k : win j,
        zWn p n (a.coeff (i.val - p*k.val)) * aWn p n (proj p n j x k) := by
  have ho (v) : HasOrder (ι v (rGn p n (cGW p a))) (-j) :=
    (ι_rGn_order p n a ha v).mono (by rw [neg_le_neg_iff]; exact_mod_cast hj)
  simp only [proj_apply,map_mul,readL_mk,rLn_ιc,readL_σ]
  rw [project_mul_σ p _ _ ho (fun v => readL p n (x v))]
  simp only [coeff_rGn_cGW]; rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
