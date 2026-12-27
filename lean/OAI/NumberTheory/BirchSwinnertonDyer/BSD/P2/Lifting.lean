module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Offers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sound.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial

/-!
# Lift truncated series by block division

Given a fast-vanishing integral section S (speed m/k), lift series
in blocks of width m. Divide the series-tail recursively by the unit.
Costs counted adaptively at a constant rate per degree or recurrence step.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P2.Iris
open Pencil PowerSeries

variable {P : Pencil} {v : AbsPlace} {x : P.Point} (d : P.Disk v x)

structure Stair (m k : ℕ) where
  S : P.USec
  U : PowerSeries Qbar
  pure : P.At k S
  whole : P.WholeAt v S
  exp : d.expansion k S = U * X^m
  lead : constantCoeff U = 1

variable {m k : ℕ}

def tail (m : ℕ) : PowerSeries Qbar →ₗ[Qbar] PowerSeries Qbar where
  toFun f := PowerSeries.mk fun i => coeff (i+m) f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma coeff_tail (m : ℕ) (f) (i) : coeff i (tail m f) = coeff (i+m) f :=
  coeff_mk i (fun i => coeff (i+m) f)

def stamp (n i : ℕ) := d.T^i * d.E^(n-P.very*i)

lemma stamped (n i) (hi : P.very*i ≤ n) :
    P.At n (stamp d n i) ∧ d.expansion n (stamp d n i) = X^i := by
  have t (j) : P.At (P.very*j) (d.T^j) ∧ d.expansion (P.very*j) (d.T^j) = X^j := by
    induction j with
    | zero =>
      rw [pow_zero,pow_zero,mul_zero]
      exact ⟨Sec.pure_one _,d.one⟩
    | succ j ih =>
      rw [pow_succ,pow_succ,Nat.mul_succ,d.mul,d.expansion_T,ih.2]
      exact ⟨ih.1.mul d.at_T,rfl⟩
  obtain ⟨j,rfl⟩ := exists_add_of_le hi
  rw [stamp,Nat.add_sub_cancel_left,d.mul,(t i).2,(d.stamp_pow _).2.1,mul_one]
  exact ⟨(t i).1.mul (d.stamp_pow _).1,rfl⟩

namespace Stair
variable {d} (p : Stair d m k)

def step := LinearMap.mulLeft Qbar p.U⁻¹ ∘ₗ tail m

lemma recover (f) : p.U * p.step f = tail m f := by
  rw [step,LinearMap.comp_apply,LinearMap.mulLeft_apply,← mul_assoc,
    PowerSeries.mul_inv_cancel _ (by rw [p.lead]; exact one_ne_zero),one_mul]

/-- Recursive lift with r blocks to degree n. Only through the indicated
length affects the result, as also follows from the cost lemma. -/
def climb : ℕ → ℕ → (PowerSeries Qbar →ₗ[Qbar] P.USec)
  | 0, _ => 0
  | r+1, n => LinearMap.mulLeft Qbar p.S ∘ₗ climb r (n-k) ∘ₗ p.step
    + ∑ i ∈ Finset.range m, (coeff i).smulRight (stamp d n i)

lemma climb_succ (r n f) :
    p.climb (r+1) n f =
      p.S * p.climb r (n-k) (p.step f) + ∑ i ∈ Finset.range m, coeff i f • stamp d n i := by
  simp [climb]

lemma climbs (r n f) (room : P.very*m + r*k ≤ n) :
    P.At n (p.climb r n f) ∧
      (↑(r*m) : ℕ∞) ≤ (f - d.expansion n (p.climb r n f)).order := by
  induction r generalizing n f with
  | zero =>
    rw [climb,LinearMap.zero_apply,zero_mul]
    exact ⟨Sec.pure_zero _ _,zero_le⟩
  | succ r ih =>
    rw [Nat.succ_mul] at room
    have base i (hi : i ∈ Finset.range m) : P.very*i ≤ n :=
      (Nat.mul_le_mul_left _ (Finset.mem_range.mp hi).le).trans (by omega)
    obtain ⟨n,rfl⟩ := exists_add_of_le (show k ≤ n by omega)
    specialize ih n (p.step f) (by omega)
    rw [climb_succ,Nat.add_sub_cancel_left]
    constructor
    · apply (p.pure.mul ih.1).add
      exact Sec.pure_sum (fun i hi => (stamped d _ _ (base i hi)).1.smul _)
    · have e :
          d.expansion (k+n) (∑ i ∈ Finset.range m, coeff i f • stamp d (k+n) i) =
            f - (p.U * p.step f) * X^m := by
        rw [map_sum,recover]
        simp_rw [map_smul]
        rw [Finset.sum_congr rfl (fun i hi =>
          congrArg (coeff i f • ·) (stamped d _ _ (base i hi)).2)]
        ext i
        by_cases h : m ≤ i
        · simp [coeff_mul_X_pow',coeff_tail,coeff_X_pow,h,Nat.sub_add_cancel h,
            not_lt.mpr h]
        · simp [coeff_mul_X_pow',coeff_X_pow,h,lt_of_not_ge h]
      rw [map_add,e,d.mul,p.exp, sub_add_eq_sub_sub_swap,sub_sub_cancel,
        mul_right_comm p.U, ← mul_sub,order_mul,order_mul,order_X_pow,
        Nat.succ_mul,Nat.cast_add,add_comm ((r*m:ℕ):ℕ∞)]
      exact add_le_add le_add_self ih.2

/-- Stair costs via elementary bookkeeping operations. -/
structure Budget where
  a : ℕ → Qbar → Prop
  s : ℕ → P.USec → Prop
  up {i j u} : a i u → i ≤ j → a j u
  zero (i) : a i 0
  add {i u y} : a i u → a i y → a (i+1) (u+y)
  sub {i u y} : a i u → a i y → a (i+1) (u-y)
  mul {i u} : a i u → ∀ j, 0 < j → a (i+j) (coeff j p.U * u)
  upS {i j u} : s i u → i ≤ j → s j u
  zeroS (i) : s i 0
  addS {i u y} : s i u → s i y → s (i+1) (u+y)
  mulS {i u} : s i u → s (i+2) (p.S * u)
  emit {j u} : a j u → ∀ n i, s (j+2*i+2*n+1) (u • stamp d n i)

namespace Budget
variable {p} (B : p.Budget)

lemma step {f N k₀}
    (hf : ∀ i < N+m, B.a (k₀+4*i) (coeff i f)) (i : ℕ) (hi : i < N) :
    B.a (k₀+4*m+1+4*i) (coeff i (p.step f)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e := congrArg (coeff i) (p.recover f)
    rw [coeff_tail,mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at e
    simp only [Nat.sub_self,coeff_zero_eq_constantCoeff,p.lead,mul_one] at e
    rw [eq_sub_of_add_eq' e]
    have h (j : ℕ) (hj : j ≤ i) :
        B.a (k₀+4*m+3*i+j) (∑ t ∈ Finset.range j, coeff t (p.step f) * coeff (i-t) p.U) := by
      induction j with
      | zero =>
        rw [Finset.sum_range_zero]
        apply B.zero
      | succ j ih' =>
        rw [Finset.sum_range_succ,mul_comm _ (coeff _ p.U)]
        exact B.add (i := k₀+4*m+3*i+j) (ih' (by omega))
          (B.up (B.mul (ih j (by omega) (by omega)) _ (by omega)) (by omega))
    exact B.up (B.sub (B.up (hf _ (by omega)) (by omega)) (h i le_rfl)) (by omega)

lemma climb (f n r k₀)
    (hf : ∀ i < r*m, B.a (k₀+4*i) (coeff i f)) :
    B.s (k₀+2*n+r*(8*m+8)) (p.climb r n f) := by
  induction r generalizing f n k₀ with
  | zero =>
    rw [Stair.climb,LinearMap.zero_apply]
    apply B.zeroS
  | succ r ih =>
    rw [Nat.succ_mul] at hf
    have s (j) (hj : j ≤ m) :
        B.s (k₀+2*n+6*m+1+j) (∑ i ∈ Finset.range j, coeff i f • stamp d n i) := by
      induction j with
      | zero =>
        rw [Finset.sum_range_zero]
        apply B.zeroS
      | succ j ih' =>
        rw [Finset.sum_range_succ]
        exact B.addS (i := k₀+2*n+6*m+1+j) (ih' (by omega))
          (B.upS (B.emit (hf _ (by omega)) _ _) (by omega))
    rw [climb_succ,Nat.succ_mul r]
    exact B.upS (B.addS (i := k₀+2*n+r*(8*m+8)+(8*m+7))
      (B.upS (B.mulS (ih _ _ _ (B.step hf))) (by omega))
      (B.upS (s m le_rfl) (by omega))) (by omega)

end Budget

lemma coeff_U (i) : coeff i p.U = coeff (i+m) (d.expansion k p.S) := by
  rw [p.exp,coeff_mul_X_pow]

def localCost (hv : ¬v.IsArch) (M : ℝ) (hM : 0 ≤ M) : p.Budget where
  a _ u := v.abs u ≤ M
  s _ s := s.l1 v ≤ M
  up h _ := h
  zero _ := by simpa
  add h k := (AbsPlace.nonarch hv ..).trans (max_le h k)
  sub h k := by
    rw [sub_eq_add_neg]
    exact (AbsPlace.nonarch hv ..).trans (max_le h (by rwa [AbsoluteValue.map_neg]))
  mul h j _ := by
    rw [map_mul,p.coeff_U]
    exact (mul_le_of_le_one_left (v.abs.nonneg _)
      (d.integral p.pure p.whole _)).trans h
  upS h _ := h
  zeroS _ := by simpa
  addS h k := (Sec.l1_nonarch _ (AbsPlace.nonarch hv) ..).trans (max_le h k)
  mulS h := (Sec.l1_mul_nonarch _ (AbsPlace.nonarch hv) ..).trans
    ((mul_le_of_le_one_left (Sec.l1_nonneg ..) (p.whole.l1_le hv)).trans h)
  emit h n i := by
    rw [Sec.l1_smul,stamp]
    exact (mul_le_of_le_one_right (v.abs.nonneg _)
      (((d.whole_T.pow hv _).mul hv (d.whole_E.pow hv _)).l1_le hv)).trans h

open Real
def pay (q : Pole) (i : ℕ) := (i:ℝ) • q

@[simp] lemma pay_one (q : Pole) : pay q 1 = q := by simp [pay]
lemma pay_add (q) (i j) : pay q (i+j) = pay q i + pay q j := by simp [pay,add_smul]
lemma pay_le {q} (h : 0 ≤ q) : Monotone (pay q) := fun _ _ le =>
  smul_le_smul_of_nonneg_right (Nat.cast_le.mpr le) h

def Swatch (F : Level) (q : Pole) (a : Qbar) := a ∈ F.toIntermediateField ∧ q.Fits a

variable {F : Level} {q c : Pole}

lemma Swatch.mono {a} (h : Swatch F q a) (le : q ≤ c) : Swatch F c a :=
  ⟨h.1,h.2.mono le⟩

lemma Swatch.add {a b} (h : Swatch F q a) (k : Swatch F q b) (hc : Pole.H ≤ c) :
    Swatch F (q+c) (a+b) :=
  ⟨add_mem h.1 k.1, (h.2.add k.2).mono (by
    gcongr
    exact (smul_le_of_le_one_left Pole.H_nonneg
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])).trans hc)⟩

lemma Swatch.act {a} (h : Swatch F q a) {s} (hs : P.Tint F c s) :
    P.Tint F (q+c) (a • s) :=
  ⟨fun w => by
    rw [Sec.l1_smul,Pole.add_apply,exp_add]
    exact mul_le_mul (h.2 w) (hs.bound w) (Sec.l1_nonneg ..) (exp_pos _).le,
    hs.level.smul h.1⟩

/-- A fee calibrated for the stair's inputs and sections. -/
structure Fund (F : Level) (q : Pole) : Prop where
  nn : 0 ≤ q
  arch : Pole.H ≤ q
  fee : P.lFee ≤ q
  here : P.AtLevel F
  S : P.Tint F q p.S
  E : P.Tint F q d.E
  T : P.Tint F q d.T
  U (j) : 0 < j → Swatch F (pay q j) (coeff j p.U)
  read (n j) (a : P.HMon n) :
    Swatch F (pay q (n+j+1)) (coeff j (d.expansion n (P.uMon a.1)))

namespace Fund
variable {p} (C : p.Fund F q)
include C

lemma mul {s t} {i j} (hs : P.Tint F (pay q i) s) (ht : P.Tint F (pay q j) t) :
    P.Tint F (pay q (1+i+j)) (s*t) := by
  rw [pay_add,pay_add,pay_one]
  apply (hs.mul ht C.here).mono
  gcongr; exact C.fee

lemma pow {s} (hs : P.Tint F q s) (n : ℕ) : P.Tint F (pay q (2*n)) (s^n) := by
  induction n with
  | zero =>
    have h : P.Tint F 0 1 := Tint.mon
    simpa [pay]
  | succ n ih =>
    rw [pow_succ,show 2*(n+1)=1+2*n+1 by omega]
    exact C.mul ih (by simpa)

def budget : p.Budget where
  a i := Swatch F (pay q i)
  s i := P.Tint F (pay q i)
  up h le := h.mono (pay_le C.nn le)
  zero _ := ⟨zero_mem _, fun _ => by simp [exp_nonneg]⟩
  add h k := by
    rw [pay_add,pay_one]
    exact h.add k C.arch
  sub h k := by
    rw [sub_eq_add_neg,pay_add,pay_one]
    exact h.add ⟨neg_mem k.1,k.2.neg⟩ C.arch
  mul h j pos := by
    rw [pay_add,add_comm]
    exact ⟨mul_mem (C.U j pos).1 h.1,(C.U j pos).2.mul h.2⟩
  upS h le := h.mono (pay_le C.nn le)
  zeroS _ := Tint.zero
  addS h k := by
    rw [pay_add,pay_one]
    apply (h.add k).mono
    gcongr; exact C.arch
  mulS h := by
    rw [add_comm]
    exact C.mul (i:=1) (by simpa using C.S) h
  emit h n i := by
    apply (h.act (C.mul (C.pow C.T i) (C.pow C.E (n-P.very*i)))).mono
    rw [← pay_add]
    apply pay_le C.nn
    omega

end Fund

private lemma linear {f : P.USec →ₗ[Qbar] Qbar} {n s}
    (h : ∀ a : P.HMon n, Swatch F q (f (P.uMon a.1))) (hs : P.At n s) (w : P.Tint F c s) :
    Swatch F (q+c) (f s) := by
  constructor
  · rw [← s.sum_ofMon,map_sum]
    refine sum_mem fun a ha => ?_
    rw [map_smul,smul_eq_mul,P.ofMon_unit]
    exact mul_mem (w.level _) (h ⟨_, hs.ws (by
      rw [Sec.uni_apply]; exact Finsupp.mem_support_iff.mp ha)⟩).1
  · intro v
    rw [Pole.add_apply,exp_add]
    exact (At.linear_le hs f v (exp_pos _).le (fun a => (h a).2 v)).trans
      (mul_le_mul_of_nonneg_left (w.bound v) (exp_pos _).le)

open Filter

lemma funding : ∃ q : Pole, q.IsFee ∧ ∀ᶠ F in atTop, p.Fund F q := by
  obtain ⟨F₀,c,cp,cn,h⟩ := d.cost
  obtain ⟨b,bf,_,t⟩ := exists_tint ![p.S,d.E,d.T]
  let e := Pole.H + P.lFee + b
  let q := pay c (k+m+2) + e
  have ef : e.IsFee := (Pole.IsFee.arch.add P.mul_fee).add bf
  have cf : c.IsFee := ⟨cn,cp⟩
  have pf : (pay c (k+m+2)).IsFee := cf.smul (Nat.cast_nonneg _)
  have be : b ≤ e := le_add_of_nonneg_left (add_nonneg Pole.H_nonneg P.lFee_nonneg)
  have eq : e ≤ q := le_add_of_nonneg_left pf.nonneg
  have cq : c ≤ q := by
    rw [← pay_one c]
    exact (pay_le cn (show 1 ≤ k+m+2 by omega)).trans (le_add_of_nonneg_right ef.nonneg)
  refine ⟨q,pf.add ef,?_⟩
  filter_upwards [t,eventually_ge_atTop F₀,P.eventually_atLevel] with F t FF P'
  have read (n j) (a : P.HMon n) :
      Swatch F (pay c (n+j+1)) (coeff j (d.expansion n (P.uMon a.1))) :=
    ⟨FF (h n j a v).1,fun w => by simpa [pay] using (h n j a w).2⟩
  have eq' : Pole.H + P.lFee ≤ q := (le_add_of_nonneg_right bf.nonneg).trans eq
  have paid i := (t i).mono (be.trans eq)
  refine ⟨ef.nonneg.trans eq,(le_add_of_nonneg_right P.lFee_nonneg).trans eq',
    (le_add_of_nonneg_left Pole.H_nonneg).trans eq',P',paid 0,paid 1,paid 2,?_,
    fun n j a => (read n j a).mono (smul_le_smul_of_nonneg_left cq (Nat.cast_nonneg _))⟩
  intro j hj
  rw [p.coeff_U]
  apply (linear (f:= (coeff (j+m)).comp _) (read k (j+m)) p.pure (t 0)).mono
  unfold q pay
  rw [smul_add,smul_smul,← Nat.cast_mul]
  refine add_le_add (pay_le cn ?_) (be.trans (le_smul_of_one_le_left ef.nonneg
    (by exact_mod_cast hj)))
  have := Nat.mul_le_mul_right (k+m+1) (show 1 ≤ j from hj)
  rw [Nat.mul_add j (k+m+1) 1]
  omega

end Stair
end BSD.P2.Iris
end

/-!
## Lifting truncated power series
-/

@[expose] public noncomputable section

namespace BSD.P2.Diagonal

open Pencil Filter
variable {P : Pencil} {a : ℚ} {v : AbsPlace}

structure Lifts (v : AbsPlace) (x : P.Point) (u : ℚ) (F : Level) (c : Pole)
    (d K : ℕ) (L : Unary P) : Prop where
  tint : Tints L d F ((K:ℝ) • c + 0)
  pure {s} : P.At d s → P.At d (L s)
  rows {s} : P.At d s → (↑⌊(K:ℚ)*u⌋₊ : ℕ∞) ≤ (s-L s).order () x
  high {s} : P.At d s → ∀ {l h}, 0 ≤ l → GaussLB v s x l h →
    HighRoot v (L s) (h - K * u * l)

open Iris Stair PowerSeries

private lemma stair (g : P.Sound v) {x} (d : P.Disk v x) {m k : ℕ}
    (large : m+P.interpCost ≤ k * P.deg) : Nonempty (Stair d m k) := by
  obtain ⟨s,hs,ws,cs⟩ := g.interpolant (n:=k) d (m+1) (by omega)
    (fun i => if i = m then 1 else 0) (by intro i; split <;> simp)
  refine ⟨⟨s,tail m (d.expansion k s),hs,ws,?_,?_⟩⟩
  · ext i
    rw [coeff_mul_X_pow']
    split
    · rw [coeff_tail,Nat.sub_add_cancel ‹_›]
    · rw [cs i (by omega),_root_.ite_eq_right (by omega)]
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_tail,zero_add,cs m (by omega),_root_.ite_eq_left rfl]

private lemma steps (b u : ℚ) (hu : 0 ≤ u) (hlt : u < b*P.deg) :
    ∃ m k : ℕ, m+P.interpCost ≤ k * P.deg ∧
      ∃ r₀ : ℚ, 0 ≤ r₀ ∧ r₀*m = u ∧ r₀*k < b := by
  have pos : (0:ℚ) < P.deg := by exact_mod_cast P.deg_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (P.interpCost * u / (b*P.deg-u))
  have gap := sub_pos.mpr hlt
  have npos : 0 < (N:ℚ) := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ gap] at hN
  refine ⟨N*P.deg,N+P.interpCost,?_,u/(N*P.deg),by positivity,?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ P.deg_pos) _
  · push_cast; exact div_mul_cancel₀ _ (by positivity)
  · push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith

private lemma full_high {x : P.Point} {n s} {l h : ℝ}
    (p : P.At n s) (low : GaussLB v s x l h) :
    HighRoot v s (h - (n*P.deg : ℕ)*l) := by
  intro ne
  rw [sub_le_iff_le_add]
  refine (low ne).trans (add_le_add le_rfl ?_)
  rw [← p.zeros_sum ne]
  simp only [Finsupp.sum,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold cap; split; exact le_rfl; exact min_le_left _ _

private lemma stair_lift (g : P.Sound v) {x : P.Point} {d : P.Disk v x} {m k}
    {p : Stair d m k} {F q} (C : p.Fund F q)
    (u : ℚ) (K n r : ℕ) (room : P.very*m + r*k ≤ n)
    (blocks : (K:ℚ)*u = (r*m : ℕ)) {c : Pole}
    (paid : pay q (n+1+2*n+r*(8*m+8)) ≤ (K:ℝ) • c) :
    ∃ L, Lifts v x u F c n K L := by
  refine ⟨p.climb r n ∘ₗ d.expansion n, ?_, fun {_} _ =>
    (p.climbs _ _ _ room).1, fun {_} _ => ?_, ?_⟩
  · intro a
    rw [add_zero]
    refine Tint.mono (?_ : P.Tint ..) paid
    apply C.budget.climb
    intro i _
    exact C.budget.up (C.read n i a) (by omega)
  · rw [blocks,Nat.floor_natCast,← d.order n,map_sub]
    exact (p.climbs _ _ _ room).2
  · intro s hs l h hl low
    rw [highRoot_iff]
    let M := Real.exp (-(h-K*u*l))
    let B := p.localCost g.nonarch M (Real.exp_nonneg _)
    intro i
    rw [Sec.uni_apply]
    refine (Sec.abs_coeff_le ..).trans (B.climb (d.expansion n s) n r 0 ?_)
    intro j hj
    have le : (j:ℝ) ≤ K * u := by exact_mod_cast (blocks.symm ▸
      Nat.cast_le.mpr hj.le : (j:ℚ) ≤ K * u)
    exact ((g.value d hs hl).mp low j).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right le hl]))

lemma exists_lifts (g : P.Sound v) (x : P.Point)
    (u : ℚ) (ha : 0 < a) (ulo : 0 ≤ u) (uhi : u ≤ a) :
    ∃ c : Pole, c.IsFee ∧ ∀ᶠ F in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ L, Lifts v x u F c (P.power a n.factorial) n.factorial L := by
  have pos : (0:ℚ) < P.deg := by exact_mod_cast P.deg_pos
  let b := a / P.deg
  have bn : 0 ≤ b := by unfold b; positivity
  have mass : b*P.deg=a := div_mul_cancel₀ _ pos.ne'
  have pow : ∀ᶠ n : ℕ in atTop,
      (P.power a n.factorial : ℚ) = b * n.factorial := by
    simpa [Pencil.power,b,div_mul_eq_mul_div] using Factorial.eventually_floor bn
  rcases uhi.eq_or_lt with rfl | lt
  · refine ⟨0,.zero,.of_forall fun _ => pow.mono (fun n hn => ?_)⟩
    refine ⟨LinearMap.id, fun _ => by simp only [smul_zero,add_zero]; exact Tint.mon,
      fun {_} => id,by simp, ?_⟩
    intro s hs l h _ low
    have e : ((P.power u n.factorial * P.deg : ℕ):ℝ) = n.factorial * u := by
      have k : ((P.power u n.factorial * P.deg : ℕ):ℚ) = n.factorial * u := by
        rw [Nat.cast_mul,hn,mul_right_comm,mass,mul_comm]
      exact_mod_cast k
    rw [← e]; exact full_high hs low
  obtain ⟨m,k,large,r₀,rn,rmu,rk⟩ := steps (P:=P) b u ulo (by rwa [mass])
  obtain ⟨p⟩ := stair g (g.disk x) large
  obtain ⟨q,qf,good⟩ := p.funding
  let cost := 3*(b:ℝ)+1+r₀*(8*(m:ℝ)+8)
  refine ⟨cost • q,qf.smul (by unfold cost; positivity),?_⟩
  have big : ∀ᶠ n : ℕ in atTop, P.very*m / (b-r₀*k) ≤ n.factorial :=
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)).eventually (eventually_ge_atTop _)
  filter_upwards [good] with F C
  filter_upwards [pow,Factorial.eventually_floor rn,big] with n hn hr hi
  rw [div_le_iff₀ (sub_pos.mpr rk)] at hi
  refine stair_lift g C _ _ _ ⌊r₀*n.factorial⌋₊ ?_ ?_ ?_
  · rw [← Nat.cast_le (α:=ℚ),Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hr,hn]
    linarith
  · rw [Nat.cast_mul,hr,mul_right_comm,rmu,mul_comm]
  · rw [smul_smul]
    apply smul_le_smul_of_nonneg_right _ qf.nonneg
    push_cast
    rw [show (P.power a n.factorial : ℝ) = b*n.factorial by exact_mod_cast hn,
      show (⌊r₀*n.factorial⌋₊ : ℝ) = r₀*n.factorial by exact_mod_cast hr]
    have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    unfold cost
    linarith only [h]

end BSD.P2.Diagonal

end
end OAI.NumberTheory.BirchSwinnertonDyer
