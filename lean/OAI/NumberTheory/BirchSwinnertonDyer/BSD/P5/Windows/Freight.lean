module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable [Linear ℂ C] [CostLinear ℂ C] [ShrinkRank C]

/-- Rank bound on any column family, through depth h. -/
structure Loads {X Y : EntCat C} (W : X ⟶ Y) (h : ℝ) (r : ℝ≥0∞) : Prop where
  bound : ∀ {α β : Type} [Fintype α] [Fintype β] {A B : C}
    (x : α → X.seq.ι) (z : α → ℂ) (l : α → ℕ)
    (p : ∀ a, A ⟶ X.seq.base.obj (x a))
    (y : β → Y.seq.ι) (q : ∀ b, Y.seq.base.obj (y b) ⟶ B),
    (∀ b, (Y.seq.d (y b) : ℝ) ≤ h) →
      ShrinkRank.rk
        (∑ b, ∑ a, p a ≫ (specimen (z a) (l a) W).mat (y b) (x a) ≫ q b) ≤ r

section

variable {X : EntCat C} {h : ℝ}

lemma Loads.mono {Y : EntCat C} {W : X ⟶ Y} {r s : ℝ≥0∞}
    (w : Loads W h r) (le : r ≤ s) : Loads W h s :=
  ⟨fun x z l p y q hy => (w.bound x z l p y q hy).trans le⟩

variable {J : Type} [Fintype J] {Y : J → EntCat C}

/-- Bound on each output part ⇒ bound on the whole. -/
lemma Loads.sum {W : X ⟶ (DCat.sum Y).obj} {r : J → ℝ≥0∞}
    (w : ∀ j, Loads (W ≫ (DCat.sum Y).π j) h (r j)) :
    Loads W h (∑ j, r j) := by
  constructor
  intro α β _ _ A B x z l p y q hy
  classical
  let tag (b : β) := (y b).1
  rw [← (Equiv.sigmaFiberEquiv tag).sum_comp, Fintype.sum_sigma]
  refine (ShrinkRank.sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have g (b : β) (hb : tag b = j) :
      ∃ v : (Y j).seq.ι, ∃ t : (Y j).seq.base.obj v ⟶ B,
        ((Y j).seq.d v : ℝ) ≤ h ∧
        ∀ a, (specimen (z a) (l a) W).mat (y b) (x a) ≫ q b =
         (specimen (z a) (l a) (W ≫ (DCat.sum Y).π j)).mat v (x a) ≫ t := by
    subst j
    refine ⟨(y b).2, q b, hy b, fun a => ?_⟩
    simp only [specimen_mat, Mat.coeff_apply, Mat.center_apply, MatSystem.mat_comp,
      Mat.comp_proj_apply]
    rfl
  choose v t hv he using fun b : {b // tag b = j} => g b.1 b.2
  refine le_trans ?_ ((w j).bound x z l p v t hv)
  exact le_of_eq (congrArg ShrinkRank.rk
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      congrArg (p a ≫ ·) (he b a)))

end

open Real

/-- Extraction of 2^{-N}; also 3^{-N} up to exp(48 N/T),
in particular giving 3^{-N} up to constant at bounded N/T. -/
def density (T N : ℝ) : ℝ :=
  min (exp (-log 2 * N)) (exp ((-log 3 + 48/T) * N))

lemma density_pos (T N) : 0 < density T N :=
  lt_min (exp_pos _) (exp_pos _)

lemma pow_le_density {T r : ℝ} (hr : 0 ≤ r) (hi : r ≤ 0.5)
    (lo : r ≤ 1/3 + 16/T) (n : ℕ) :
    r ^ n ≤ density T n := by
  rw [density,mul_comm _ (n : ℝ),mul_comm (-log 3 + _),exp_nat_mul,exp_nat_mul]
  refine le_min (pow_le_pow_left₀ hr ?_ _) (pow_le_pow_left₀ hr ?_ _)
  · rw [exp_neg,exp_log (by norm_num)]
    linarith
  · rw [exp_add,exp_neg,exp_log (by norm_num)]
    refine lo.trans ?_
    have := add_one_le_exp (48/T)
    linarith [show 48/T = 3 * (16/T) by ring]

/-- Of exponential growth at the smaller scale. -/
def wagon (c T N : ℝ) : ℝ :=
  exp (c * (T + ell N))

variable {I : Type*}

def Freight (T N : I → ℝ) {X Y : I → EntCat C} (W : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ c > 0, ∀ i h, 0 ≤ h →
    Loads (W i) h (ENNReal.ofReal (wagon c (T i) (N i) * density (T i) (N i) * (1+h)))

abbrev sizeTrack (T N : I → ℝ) := fun i => T i + ell (N i)

variable {T N : I → ℝ} {X Y : I → EntCat C} {W : ∀ i, X i ⟶ Y i}

lemma wagon_cost (T N : I → ℝ) (c : ℝ) :
    ExpLin (sizeTrack T N) (fun i => wagon c (T i) (N i)) :=
  ((Lin.refl _).const_mul _).exp

lemma wagon_above {g : I → ℝ} (ht : ∀ i, 1 ≤ T i)
    (hg : ExpLin (sizeTrack T N) g) :
    ∃ c > 0, ∀ i, g i ≤ wagon c (T i) (N i) := by
  obtain ⟨d,h,p⟩ := hg.bound
  refine ⟨2*d+1,by positivity,fun i => (le_abs_self _).trans ((p i).trans
    (exp_le_exp.mpr ?_))⟩
  have h' : 1 ≤ T i + ell (N i) :=
    (ht _).trans (le_add_of_nonneg_right (ell_nonneg _))
  rw [abs_of_nonneg (zero_le_one.trans h')]
  linarith [mul_le_mul_of_nonneg_left h' h]

lemma Freight.reindex {I' : Type*} (f : Freight T N W) (e : I' → I) :
    Freight (fun i => T (e i)) (fun i => N (e i)) (fun i => W (e i)) :=
  let ⟨c,h,w⟩ := f; ⟨c,h,fun i => w (e i)⟩

lemma Freight.of_cost {g : I → ℝ}
    (ht : ∀ i, 1 ≤ T i) (hg : ExpLin (sizeTrack T N) g)
    (h : ∀ i h, 0 ≤ h →
      Loads (W i) h (ENNReal.ofReal (g i * density (T i) (N i) * (1+h)))) :
    Freight T N W := by
  obtain ⟨c,p,b⟩ := wagon_above ht hg
  exact ⟨c,p,fun i u hu => (h i _ hu).mono (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b i)
      (density_pos ..).le) (by positivity)))⟩

lemma Freight.sum {J : I → Type} [∀ i, Finite (J i)]
    {Y : ∀ i, J i → EntCat C} {W : ∀ i, X i ⟶ (DCat.sum (Y i)).obj}
    (ht : ∀ i, 1 ≤ T i) (hc : ExpLin (sizeTrack T N) (fun i => Nat.card (J i)))
    (h : Freight (fun p : Sigma J => T p.1) (fun p => N p.1)
      (fun p => W p.1 ≫ (DCat.sum (Y p.1)).π p.2)) :
    Freight T N W := by
  obtain ⟨c,_,w⟩ := h
  refine .of_cost ht (hc.mul (wagon_cost T N c)) (fun i u hu => ?_)
  let := Fintype.ofFinite (J i)
  refine (Loads.sum (W := W i) (fun j : J i => w ⟨i,j⟩ u hu)).mono ?_
  rw [mul_assoc,mul_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp [Nat.card_eq_fintype_card, mul_assoc]

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
