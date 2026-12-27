module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Cost

/-!
Imposing tests by scaling and shearing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

open Function

structure Strip {ι : Type} [DecidableEq ι] (v : ι) where
  low : Score ι
  ind : ∀ x y, low (update x v y) = low x
  H : ℝ
  nn : 0 ≤ H

namespace Strip

variable {ι : Type} [DecidableEq ι] {v : ι} (S : Strip v)

def set : Set (ι → ℝ) := {x | x v ∈ Ioc (S.low x) (S.low x + S.H)}

lemma mem {x : ι → ℝ} : x ∈ S.set ↔ S.low x < x v ∧ x v ≤ S.low x + S.H := Iff.rfl

def coord (i : ι) : Score ι := (LinearMap.proj i).toAffineMap

def top (h : ℝ) : Score ι := S.low + AffineMap.const ℝ _ h - coord v

lemma top_eq (h : ℝ) (x : ι → ℝ) : S.top h x = S.low x + h - x v := rfl

lemma top_ne (h : ℝ) : S.top h ≠ 0 := by
  intro eq
  have e := S.top_eq h (update 0 v (S.low 0 + h - 1))
  rw [eq,S.ind,update_self] at e
  change 0 = _ at e
  linarith

lemma ridge : Ridge 2 (bit S.set) := by
  have h := (Ridge.one _ (S.top_ne S.H)).add (Ridge.one _ (S.top_ne 0)).neg
  refine Eq.mp ?_ h
  congr 1
  funext x
  simp only [Pi.add_apply,Pi.neg_apply,bit,indicator,mem,_root_.Set.mem_ofPred_eq,top_eq]
  have := S.nn
  split_ifs <;> grind

def y (x : ι → ℝ) := (x v - S.low x)/S.H

def floor (j : ι) (p : Line) : Score ι :=
  S.low + S.H • p.comp (coord j)

lemma floor_eq (j : ι) (p : Line) (x : ι → ℝ) :
    S.floor j p x = S.low x + S.H * p (x j) := rfl

variable {j : ι}

lemma y_le (hS : 0 < S.H) (x : ι → ℝ) (z : ℝ) :
    S.y x ≤ z ↔ x v ≤ S.low x + S.H * z := by
  rw [y,div_le_iff₀ hS]
  constructor <;> intro <;> linarith

lemma floor_ind (hj : j ≠ v) (p : Line) (x : ι → ℝ) (z : ℝ) :
    S.floor j p (update x v z) = S.floor j p x := by
  rw [floor_eq,S.ind,update_of_ne hj,floor_eq]

def child (hj : j ≠ v) (p : Line) {h : ℝ} (hh : 0 ≤ h) : Strip v where
  low := S.floor j p
  ind := S.floor_ind hj p
  H := S.H * h
  nn := mul_nonneg S.nn hh

lemma child_mem (hj : j ≠ v) (p : Line) {h : ℝ} (hh : 0 ≤ h) (x : ι → ℝ) :
    x ∈ (S.child hj p hh).set ↔
      x v ∈ Ioc (S.low x + S.H * p (x j)) (S.low x + S.H * (p (x j) + h)) := by
  rw [mul_add,← add_assoc]
  rfl

lemma child_gap (hS : 0 < S.H) (hj : j ≠ v) (p : Line) {h : ℝ} (hh : 0 ≤ h)
    {I : Window} {x : ι → ℝ} (hx : x j ∈ I.set) :
    gap I p (p + constant h) (x j) (S.y x) = bit (S.child hj p hh).set x := by
  rw [gap_apply,_root_.ite_eq_left hx]
  change (if S.y x ≤ p (x j) + h then _ else _) - _ = _
  simp only [y_le S hS,bit,indicator,child_mem,mem_Ioc]
  have := mul_nonneg hS.le hh
  split_ifs <;> grind

def pull (j : ι) (r : Output ι) (T : Target) : Output ι :=
  fun x => T (x j) (S.y x) * r x

variable [Fintype ι]

lemma meas : MeasurableSet S.set :=
  (measurableSet_lt (S.low.continuous_of_finiteDimensional.measurable)
    (measurable_pi_apply v)).inter
    (measurableSet_le (measurable_pi_apply v)
      (S.low.continuous_of_finiteDimensional.measurable.add measurable_const))

variable {B : Box ι}

private lemma drop (hS : 0 < S.H) (hj : j ≠ v) (hv : B v = whole) (bj : B j = whole)
    (r : Output ι) {I : Window} {l u : Line} {w : ℝ} (hw : 0 ≤ w)
    (width : ∀ z ∈ I.set, l z ≤ u z ∧ u z - l z ≤ w) :
    Cover B S.set (S.pull j r (gap I l u)) 0 (size B * S.H * (I.len*w)) := by
  refine ⟨0,by simp,0,Ridge.zero,fun _ _ _ => rfl,?_⟩
  let K := S.child hj l hw
  have h := slice (B := update B j I) (v := v) (by rwa [update_of_ne hj.symm])
    K.meas K.nn (by
      intro x _
      have e : {y | update x v y ∈ K.set} = Ioc (K.low x) (K.low x + K.H) := by
        ext y
        rw [_root_.Set.mem_ofPred_eq,mem,K.ind,update_self]
        rfl
      rw [e,Real.volume_Ioc,add_sub_cancel_left])
  rw [size_update bj] at h
  rw [show size B * S.H * (I.len*w) = size B * I.len * K.H by
    change _ = _ * (S.H*w)
    ring]
  apply le_trans _ h
  refine measureReal_mono ?_
  rintro x ⟨hx,ne⟩
  rw [Pi.zero_apply,pull,gap_apply] at ne
  split_ifs at ne with hz hu hl hl
  · simp at ne
  · refine ⟨(region_update bj).mpr ⟨hx,hz⟩,(S.child_mem hj l hw x).mpr ?_⟩
    refine ⟨not_le.mp (mt (S.y_le hS _ _).mpr hl), (S.y_le hS _ _).mp ?_⟩
    linarith [(width _ hz).2]
  · exact (hu (hl.trans (width _ hz).1)).elim
  · simp at ne
  · simp at ne

variable {I : Window} {p : ℕ → Line} {n : ℕ} {h w : ℝ}

private lemma leak (hj : j ≠ v) (hv : B v = whole) (bj : B j = whole)
    (s : Spray I n p h w) :
    (prob ι).real {x | x ∈ region B ∧ x ∉ region (update B j I) ∧
      x ∈ ⋃ i ∈ Finset.range n, (S.child hj (p i) s.height).set}
    ≤ size B * (S.H*w) := by
  let U := ⋃ i ∈ Finset.range n, (S.child hj (p i) s.height).set
  have m : MeasurableSet ({x : ι → ℝ | x j ∉ I.set} ∩ U) :=
    (measurableSet_Ioc.preimage (measurable_pi_apply j)).compl.inter
      (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => meas _)
  apply le_trans _ (slice hv m (mul_nonneg S.nn s.nn) ?_)
  · refine measureReal_mono ?_
    rintro x ⟨hx,hx',hU⟩
    exact ⟨hx,fun e => hx' ((region_update bj).mpr ⟨hx,e⟩),hU⟩
  intro x hx
  simp only [U,mem_inter_iff,_root_.Set.mem_ofPred_eq,mem_iUnion,child_mem,update_self,
    update_of_ne hj,S.ind]
  by_cases e : x j ∈ I.set
  · simp [e]
  apply le_trans _ (s.leak _ (inside hx j) e (S.low x) _ S.nn)
  refine measure_mono ?_
  rintro y ⟨_,i,hi,hy⟩
  exact mem_iUnion₂.mpr ⟨i,hi,hy⟩

lemma impose (hS : 0 < S.H) (hj : j ≠ v) (hv : B v = whole) (bj : B j = whole)
    {r : Output ι} {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hr : ∀ I (K : Strip v), Cover (update B j I) K.set (bit K.set * r) c
      (size (update B j I) * K.H * e))
    {T d a w} (q : Patch T d a w) :
    Cover B S.set (S.pull j r T) (d*c) (size B * S.H * (w + a*e)) := by
  induction q with
  | zero =>
    have z : S.pull j r 0 = 0 := by ext; simp [pull]
    rw [z]
    exact Cover.zero (by simp) (by simp)
  | drop _ _ _ _ hw width =>
    rw [zero_mul,zero_mul,add_zero]
    exact S.drop hS hj hv bj r hw width
  | @neg T _ _ _ _ ih =>
    have z : S.pull j r (-T) = -S.pull j r T := by ext; simp [pull]
    rw [z]
    exact ih.neg
  | @add T _ _ _ T' _ _ _ _ _ ih ih' =>
    have z : S.pull j r (T + T') = S.pull j r T + S.pull j r T' := by ext; simp [pull,add_mul]
    rw [z,add_mul]
    exact (ih.add ih').mono le_rfl (le_of_eq (by ring))
  | mono _ hd ha hw ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right hd hc)
      (mul_le_mul_of_nonneg_left (add_le_add hw (mul_le_mul_of_nonneg_right ha he))
        (mul_nonneg (size_nn _) S.nn))
  | @place I n p h w s =>
    let K (i : ℕ) := S.child hj (p i) s.height
    let U := ⋃ i ∈ Finset.range n, (K i).set
    have sum : Cover (update B j I) U
        (∑ i ∈ Finset.range n, bit (K i).set * r) (n*c)
        (n*(size (update B j I)*(S.H*h)*e)) :=
      Cover.sum fun i hi => (hr I (K i)).enlarge fun _ _ hx =>
        mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩
    rw [show size B * S.H * (w + n * I.len * h * e) =
        n*(size (update B j I)*(S.H*h)*e) + size B * (S.H*w) by
      rw [size_update bj]; ring]
    refine (sum.gate ?_ ?_ (S.leak hj hv bj s)).enlarge ?_
    · intro x hx
      simp only [pull,Finset.sum_apply,Finset.sum_mul,Pi.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.child_gap hS hj (p i) s.height ((region_update bj).mp hx).2]
    · intro x hx hx'
      have hz : x j ∉ I.set := fun e => hx' ((region_update bj).mpr ⟨hx,e⟩)
      simp [pull,gap_apply,hz]
    · intro x hx hu
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hu
      have ⟨h₁,h₂⟩ := (S.child_mem hj (p i) s.height x).mp hx'
      obtain ⟨u,t⟩ := s.confines _ (inside hx j) _ (Finset.mem_range.mp hi)
      exact ⟨by nlinarith,by nlinarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Strip
