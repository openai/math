module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gal

/-!
# Auxiliary deep generator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open Common

/-- A step along Γ by a large p-power. -/
structure Step (p : Nat.Primes) where
  t : ℕ
  b : ℕ
  pos : 0 < b
  u : ℕ
  unit : ‖(u : ℚ_[p])‖ = 1
  shape : (1 + q p) ^ (p.val ^ t) = 1 + p.val ^ (b+1) * u

namespace Step
variable (s : Step p)

def m := p.val ^ s.t

def σ := gamma p ^ s.m

lemma chi : chiQp p s.σ = ↑(1 + p.val ^ (s.b+1) * s.u : ℕ) := by
  rw [σ,m,map_pow,chi_gamma, ← s.shape]
  push_cast
  rfl

lemma exists_step (p : Nat.Primes) (t : ℕ) (h : 0 < t) :
    ∃ s : Step p, s.t = t := by
  have p0 := p.2.pos
  have q0 : 0 < q p := by unfold q; split <;> omega
  have gt : 1 < (1+q p) ^ (p.val ^ t) := one_lt_pow₀ (by omega) (by positivity)
  have d : p.val ^ (t+1) ∣ (1+q p) ^ (p.val ^ t) - 1 := by
    have z : (p.val:ℤ) ∣ (1 + q p) - 1 := by rw [add_sub_cancel_left]; exact_mod_cast dvd_q p
    have e := dvd_sub_pow_of_dvd_sub z t
    rw [one_pow] at e
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub gt.le]
    push_cast
    exact e
  obtain ⟨x,e⟩ := d
  have : x ≠ 0 := by intro h; rw [h,mul_zero] at e; omega
  obtain ⟨b,u,nd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd this _ p.2.ne_one
  exact ⟨⟨t,b+t,by omega,u,
    Padic.norm_natCast_eq_one_iff.mpr (p.2.coprime_iff_not_dvd.mpr nd),
    by rw [show b+t+1=t+1+b by omega,pow_add,mul_assoc,← e]; omega⟩,rfl⟩

end Step

open S Band IsUltrametricDist

variable {a : Rad} {n : ℕ}

lemma rad_mono (p : Nat.Primes) (a : Rad) : StrictMono (B.radX p a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [← rad_pow_step]
  simpa using pow_lt_pow_right_of_lt_one₀ (Ready.rad_pos ..) (Ready.rad_lt_one ..) p.2.one_lt

lemma rad_anti (p : Nat.Primes) (n : ℕ) : StrictAnti (fun a => B.radX p a n) := by
  intro a b h
  exact Real.rpow_lt_rpow_of_exponent_lt (Ready.p1 p)
    (neg_lt_neg (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right h (Ready.depth p)) (by have := Ready.p1 p; positivity)))

lemma rad_gt (h : Ready p (pt a) n) : (p.val:ℝ)⁻¹ < B.radX p a n := by
  rw [← inv_inv (B.radX ..)]
  exact (inv_lt_inv₀ (by have := Ready.p1 p; positivity) (inv_pos.mpr (Ready.rad_pos ..))).mpr
    (by simpa [norm_mon_pt h] using norm_neg_one_lt h)

lemma norm_X (h : Ready p (pt a) n) : ‖X p (pt a) n‖ = B.radX p a n := by
  rw [← mon_one h,norm_mon_pt h,zpow_one]

lemma ypow_many (h : Ready p J n) (i : ℤ) (m : ℕ) :
    ypow p J (n+m) (p.val^m*i) = ypow p J n i := by
  induction m with
  | zero => simp
  | succ _ ih => rw [pow_succ',mul_assoc, ← add_assoc, ypow_step (h.mono (by omega)),ih]


namespace Step

variable (s : Step p)

/-- Finite-level coefficient ring for frequency indexed by n. -/
def k (n : ℕ) := n+(s.b+1)

lemma kn (n : ℕ) : n+1 < s.k n := by unfold k; have := s.pos; omega

lemma km : StrictMono s.k := fun _ _ h => by unfold k; omega

lemma ks (n : ℕ) : s.k (n+1) = s.k n + 1 := by unfold k; omega

lemma rk (h : Ready p J n) : Ready p J (s.k n) := h.mono (by unfold k; omega)

lemma rk' (h : Ready p J n) : Ready p J (s.k n+1) :=
  (s.rk h).mono (Nat.le_succ _)

lemma act (h : Ready p J n) (i : ℤ) :
    gal s.σ (ypow p J (s.k n) i) = ypow p J (s.k n) i * ypow p J n (s.u*i) := by
  rw [gal_ypow (s.rk h) _ _ _ s.chi]
  push_cast
  rw [add_mul,one_mul,mul_assoc,ypow_add,k,ypow_many h]

/-- Vertical differential along σ. -/
def D : S p J →L[ℚ_[p]] S p J :=
  (⟨(gal s.σ).toLinearMap,continuous_gal_right _⟩ : S p J →L[ℚ_[p]] S p J) - 1

lemma D_apply (x : S p J) : s.D x = gal s.σ x - x := rfl

lemma D_mem (h : Ready p J n) {x} (hx : x ∈ level p J n) : s.D x ∈ level p J n :=
  sub_mem (gal_mem h _ hx) hx

lemma res_D (e : I ≤ J) (x : S p J) : res e (s.D x)=s.D (res e x) := by
  simp [D_apply,res_gal]


def δ (a : Rad) (n : ℕ) := B.radX p a n / B.radX p a (s.k n)

lemma δ_pos : 0 < s.δ a n := div_pos (Ready.rad_pos ..) (Ready.rad_pos ..)

lemma δ_lt : s.δ a n < B.radX p a (n+1) := by
  rw [δ,div_lt_iff₀ (Ready.rad_pos ..), ← rad_pow_step]
  apply lt_of_le_of_lt (pow_le_pow_of_le_one (Ready.rad_pos ..).le (Ready.rad_lt_one ..).le p.2.two_le)
  rw [sq]
  exact mul_lt_mul_of_pos_left (rad_mono _ _ (s.kn _)) (Ready.rad_pos ..)

lemma y_diff (h : Ready p (pt a) n) (j : ℕ) :
    ‖ypow p (pt a) n j - 1‖ ≤ B.radX p a n := by
  induction j with
  | zero => simp [Ready.rad_pos _ _ _ |>.le]
  | succ j ih =>
    rw [Nat.cast_succ,ypow_add,show ypow p (pt a) n 1=1+X p (pt a) n by simp [ypow,Y_eq h],
      mul_add,mul_one,add_sub_right_comm]
    exact (norm_add_le_max ..).trans (max_le ih (by rw [norm_ypow_mul h,norm_X h]))

lemma norm_D_X (h : Ready p (pt a) n) :
    ‖s.D (X p (pt a) (s.k n))‖ ≤ B.radX p a n := by
  have z : ypow p (pt a) (s.k n) 1=1+X p (pt a) (s.k n) := by simp [ypow,Y_eq (s.rk h)]
  rw [← add_sub_cancel_left 1 (X ..), ← z,D_apply,map_sub,map_one,sub_sub_sub_cancel_right,
    s.act h,mul_one, ← mul_sub_one, norm_ypow_mul (s.rk h)]
  exact y_diff h _

lemma mul_iff {x y : S p (pt a)} {d : ℝ} (hy : ‖s.D y‖ ≤ d*‖y‖) (hy' : 0 < ‖y‖) :
    ‖s.D (x*y)‖ ≤ d*‖x*y‖ ↔ ‖s.D x‖ ≤ d*‖x‖ := by
  have e : s.D (x*y) = s.D x * y + gal s.σ x * s.D y := by simp [D_apply]; ring
  have q : ‖gal s.σ x * s.D y‖ ≤ d*‖x‖*‖y‖ := by
    rw [norm_mul,norm_gal,mul_comm d,mul_assoc]; gcongr
  rw [norm_mul,← mul_assoc,← mul_le_mul_iff_left₀ hy' (b := ‖s.D x‖), ← norm_mul]
  constructor
  · intro h; rw [eq_sub_of_add_eq e.symm,sub_eq_add_neg]; exact (norm_add_le_max ..).trans (max_le h (by rwa [norm_neg]))
  · intro h; rw [e]; exact (norm_add_le_max ..).trans (max_le h q)

lemma D_mon (h : Ready p (pt a) n) (i : ℤ) :
    ‖s.D (mon p (pt a) (s.k n) i)‖ ≤ s.δ a n * ‖mon p (pt a) (s.k n) i‖ := by
  have step (x) := s.mul_iff (x:=x) (d:=s.δ a n) (y:=X p (pt a) (s.k n)) (by
    rw [norm_X (s.rk h),δ,div_mul_cancel₀ _ (Ready.rad_pos ..).ne']; exact s.norm_D_X h)
    (by rw [norm_X (s.rk h)]; apply Ready.rad_pos)
  induction i using Int.induction_on with
  | zero => simp [D_apply,s.δ_pos.le]
  | succ _ ih => rwa [mon_add,mon_one (s.rk h),step]
  | pred _ ih => rwa [← step,← mon_one (s.rk h), ← mon_add,sub_add_cancel]

lemma D_level (h : Ready p (pt a) n) {x} (hx : x ∈ level p (pt a) (s.k n)) :
    ‖s.D x‖ ≤ s.δ a n * ‖x‖ := by
  have e := (level_frame (s.rk h)).op_le
    (s.D.comp ((level p _ _).toSubmodule.subtypeL)) s.δ_pos.le (s.D_mon h)
  rw [mul_one] at e
  exact ContinuousLinearMap.le_of_opNorm_le _ e ⟨x,hx⟩

/-- Phase factor in a new-frequency block. -/
def phase (J : Band) (n i : ℕ) := ypow p J (s.k n+1) i

def desk (n i : ℕ) : S p J →L[ℚ_[p]] S p J where
  toFun x := ypow p J (n+1) ↑(s.u*i:ℕ) * gal s.σ x - x
  map_add' _ _ := by rw [map_add,mul_add]; abel
  map_smul' _ _ := by rw [map_smul,mul_smul_comm, ← smul_sub]; rfl
  cont := by fun_prop

lemma desk_apply (i : ℕ) (x : S p J) :
    s.desk n i x = ypow p J (n+1) ↑(s.u*i:ℕ) * gal s.σ x - x := rfl

lemma D_phase (h : Ready p J n) (i : ℕ) (x : S p J) :
    s.D (s.phase J n i * x) = s.phase J n i * s.desk n i x := by
  rw [D_apply,phase,desk_apply,map_mul, ← ks,s.act (h.mono (Nat.le_succ _)),Nat.cast_mul,mul_sub,mul_assoc]

lemma res_desk (h : Ready p J n) (e : I ≤ J) (i : ℕ) (x : S p J) :
    res e (s.desk n i x) = s.desk n i (res e x) := by
  rw [desk_apply,desk_apply,map_sub,map_mul,res_ypow (h.mono (Nat.le_succ _)),res_gal]

lemma desk_mem (h : Ready p J n) (i : ℕ) {x} (hx : x ∈ level p J (s.k n)) :
    s.desk n i x ∈ level p J (s.k n) :=
  have h' := h.mono (Nat.le_succ _)
  sub_mem (mul_mem (level_mono h' (s.kn _).le (ypow_mem h' _))
    (gal_mem (s.rk h) _ hx)) hx

def lin (J : Band) (n i : ℕ) : S p J := ↑(s.u*i:ℕ)*X p J (n+1)

def err (a : Rad) (n : ℕ) := max (s.δ a n) (B.radX p a (n+1)^2)

lemma err_lt : s.err a n < B.radX p a (n+1) :=
  max_lt s.δ_lt (by rw [sq]; exact mul_lt_of_lt_one_right (Ready.rad_pos ..) (Ready.rad_lt_one ..))

lemma desk_error (h : Ready p (pt a) n) (i : ℕ) {x} (hx : x ∈ level p (pt a) (s.k n)) :
    ‖s.desk n i x - s.lin _ n i * x‖ ≤ s.err a n * ‖x‖ := by
  have h' := h.mono (Nat.le_succ _)
  have e : _ - _ = ypow p (pt a) (n+1) ↑(s.u*i:ℕ)*s.D x +
        (ypow p (pt a) (n+1) ↑(s.u*i:ℕ) - 1 - s.lin _ n i)*x :=
    show s.desk n i x - s.lin _ n i*x = _ by rw [desk_apply,D_apply]; ring
  rw [e]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_ypow_mul h']; exact (s.D_level h hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · rw [norm_mul,lin,ypow_nat h']
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (approx_pow _ (norm_X_lt h').le _).trans (by rw [norm_X h']; exact le_max_right ..)

def New (p : Nat.Primes) (i : ℕ) := 0 < i ∧ i < p.val

variable {i : ℕ}

lemma nu (hi : New p i) : ‖(↑(s.u*i:ℕ) : ℚ_[p])‖ = 1 := by
  rw [Nat.cast_mul,norm_mul,s.unit,one_mul]
  exact Padic.norm_natCast_eq_one_iff.mpr (p.2.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hi.1 h).not_gt hi.2))

lemma norm_lin (h : Ready p (pt a) n) (hi : New p i) :
    ‖s.lin (pt a) n i‖ = B.radX p a (n+1) := by
  rw [lin,← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul,s.nu hi,one_mul,norm_X (h.mono (Nat.le_succ _))]

lemma norm_desk_pt (h : Ready p (pt a) n) (hi : New p i) {x} (hx : x ∈ level p (pt a) (s.k n)) :
    ‖s.desk n i x‖ = B.radX p a (n+1) * ‖x‖ := by
  by_cases z : x = 0
  · simp [z]
  have e := (s.desk_error h i hx).trans_lt
    (mul_lt_mul_of_pos_right s.err_lt (norm_pos_iff.mpr z))
  rw [← s.norm_lin h hi, ← norm_mul] at e ⊢
  nth_rw 1 [← sub_add_cancel (s.desk n i x) (s.lin _ n i*x)]
  rw [norm_add_eq_max_of_norm_ne_norm e.ne,max_eq_right e.le]

def pre (J : Band) (n i : ℕ) : S p J :=
  (↑(s.u*i:ℕ) : ℚ_[p])⁻¹ • mon p J (n+1) (-1)

lemma pre_mem (h : Ready p J n) : s.pre J n i ∈ level p J (s.k n) :=
  level_mono (h.mono (Nat.le_succ _)) (s.kn _).le
    (Subalgebra.smul_mem _ (mon_mem _ _) _)

lemma lin_pre (h : Ready p J n) (hi : New p i) : s.lin J n i * s.pre J n i = 1 := by
  have : (↑(s.u*i:ℕ) : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [s.nu hi]; simp)
  rw [lin,pre,← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℚ_[p],smul_mul_assoc,mul_smul_comm,
    smul_inv_smul₀ this,X_mul_neg_one (h.mono (Nat.le_succ _))]

lemma res_pre (h : Ready p J n) (e : I ≤ J) :
    res e (s.pre J n i) = s.pre I n i := by
  rw [pre,pre,map_smul,res_mon (h.mono (Nat.le_succ _))]

def shrink (a : Rad) (n : ℕ) := s.err a n / B.radX p a (n+1)
lemma shrink_lt : s.shrink a n < 1 :=
  (div_lt_one (Ready.rad_pos ..)).mpr s.err_lt
lemma shrink_pos : 0 < s.shrink a n :=
  div_pos (lt_of_lt_of_le s.δ_pos (le_max_left ..)) (Ready.rad_pos ..)


lemma pre_pt (h : Ready p (pt a) n) (hi : New p i) {x}
    (hx : x ∈ level p (pt a) (s.k n)) :
    ‖x - s.desk n i (s.pre _ n i * x)‖ ≤ s.shrink a n * ‖x‖ := by
  have eq : s.lin _ n i * (s.pre _ n i * x) = x := by rw [←mul_assoc,s.lin_pre h hi,one_mul]
  rw [norm_sub_rev]
  have z := s.desk_error h i (mul_mem (s.pre_mem (i:=i) h) hx)
  rw [eq] at z
  refine z.trans (le_of_eq ?_)
  conv_rhs => rw [←eq,norm_mul,s.norm_lin h hi,←mul_assoc,shrink,div_mul_cancel₀ _ (Ready.rad_pos ..).ne']

lemma pre_ok (h : Ready p J n) (hi : New p i) {x} (hx : x ∈ level p J (s.k n)) :
    ‖x - s.desk n i (s.pre _ n i * x)‖ ≤ max (s.shrink J.lo n) (s.shrink J.hi n) * ‖x‖ := by
  rw [norm_boundary]
  simp only [map_sub,s.res_desk h,map_mul,s.res_pre h]
  exact max_le
    ((s.pre_pt (h.sub J.pt_lo) hi (res_mem (s.rk h) _ hx)).trans
      (mul_le_mul (le_max_left ..) (norm_res ..) (norm_nonneg _)
        (s.shrink_pos.le.trans (le_max_left ..))))
    ((s.pre_pt (h.sub J.pt_hi) hi (res_mem (s.rk h) _ hx)).trans
      (mul_le_mul (le_max_right ..) (norm_res ..) (norm_nonneg _)
        (s.shrink_pos.le.trans (le_max_right ..))))

abbrev L (J : Band) (n : ℕ) := level p J (s.k n)

def op (h : Ready p J n) (i : ℕ) : s.L J n →L[ℚ_[p]] s.L J n :=
  (s.desk n i).restrict (p := (s.L J n).toSubmodule) (q := (s.L J n).toSubmodule)
    (fun _ => s.desk_mem h i)

lemma coe_op (h : Ready p J n) (i : ℕ) (x) :
    (s.op h i x).val=s.desk n i x.val := rfl


lemma surj_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [CompleteSpace E]
    (g f : E →L[ℚ_[p]] E) {c : ℝ} (hc : 0 ≤ c) (h : c < 1) (e : ∀ x, ‖x-g (f x)‖ ≤ c*‖x‖) :
    Function.Surjective g := by
  have z : ‖1 - g * f‖ < 1 := lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hc e) h
  let u := Units.oneSub _ z
  have eq : g * f = u.val := (sub_sub_cancel 1 _).symm
  intro y
  exact ⟨f ((u⁻¹).val y), DFunLike.congr_fun (show (g * f) * (u⁻¹).val = 1 by rw [eq]; simp) y⟩

lemma surj_op (h : Ready p J n) (hi : New p i) : Function.Surjective (s.op h i) :=
  surj_approx (p:=p) (E:=s.L J n) (s.op h i) (ContinuousLinearMap.mul ℚ_[p] (s.L J n) ⟨s.pre J n i,s.pre_mem h⟩)
    (s.shrink_pos.le.trans (le_max_left ..)) (max_lt s.shrink_lt s.shrink_lt)
    (fun x => s.pre_ok h hi x.property)

lemma op_norms (h : Ready p J n) (hi : New p i) (x) :
    B.radX p J.hi (n+1)*‖x‖ ≤ ‖s.op h i x‖ ∧ ‖s.op h i x‖ ≤ B.radX p J.lo (n+1)*‖x‖ := by
  change _*‖x.val‖ ≤ ‖s.desk n i x.val‖ ∧ ‖s.desk n i x.val‖ ≤ _*‖x.val‖
  rw [norm_boundary x.val,norm_boundary (s.desk n i x.val),s.res_desk h,s.res_desk h,
    s.norm_desk_pt (h.sub J.pt_lo) hi (res_mem (s.rk h) _ x.property),
    s.norm_desk_pt (h.sub J.pt_hi) hi (res_mem (s.rk h) _ x.property),
    mul_max_of_nonneg _ _ (Ready.rad_pos ..).le,
    mul_max_of_nonneg _ _ (Ready.rad_pos ..).le]
  constructor <;> gcongr <;> exact (rad_anti p _).antitone J.le

lemma inj_op (h : Ready p J n) (hi : New p i) : Function.Injective (s.op h i) := by
  intro x y e
  by_contra ne
  have q := lt_of_lt_of_le
    (mul_pos (Ready.rad_pos ..) (norm_pos_iff.mpr (sub_ne_zero.mpr ne))) (s.op_norms h hi (x-y)).1
  rw [map_sub,e] at q
  simp at q

end Step
end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
