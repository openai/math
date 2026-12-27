module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Orientation, Taylor jets and the interpolation recurrence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite

open Ori Polynomial P2 P2.Pencil
open scoped PowerSeries
open Real (exp log)

variable (u : Ori) {n : ℕ}


def poly (x : Vec n) : Number[X] :=
  ∑ i, C (x i) * X ^ (u.powIndex n i).val

lemma coeff_poly (x : Vec n) (i) :
    (poly u x).coeff (u.powIndex n i) = x i := by
  classical
  simp [poly,finsetSum_coeff,coeff_X_pow, ←Fin.ext_iff]

lemma coeff_poly_high (x : Vec n) {m : ℕ} (hm : n < m) :
    (poly u x).coeff m = 0 := by
  have h (i : Fin (n+1)) : m ≠ i := by omega
  simp [poly,finsetSum_coeff,coeff_X_pow,h]

lemma natDegree_poly (x : Vec n) : (poly u x).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => coeff_poly_high u x h

lemma poly_coeff (P : Number[X]) (h : P.natDegree ≤ n) :
    poly u (fun i => P.coeff (u.powIndex n i)) = P := by
  ext m
  by_cases hm : n < m
  · rw [coeff_poly_high u _ hm, coeff_eq_zero_of_natDegree_lt (h.trans_lt hm)]
  · obtain ⟨i,e⟩ := (u.powIndex n).surjective ⟨m,by omega⟩
    rw [← show (u.powIndex n i).val = m from congrArg Fin.val e, coeff_poly]


private lemma order_aeval_iff (s : Number⟦X⟧) (hs : s.order = 1)
    (P : Number[X]) (d : ℕ) :
    d ≤ (aeval s P).order ↔ X^d ∣ P := by
  have e : PowerSeries.constantCoeff s = 0 :=
    PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp hs.ge
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    by_cases hx : X ∣ P
    · obtain ⟨Q,rfl⟩ := hx
      rw [map_mul,aeval_X,PowerSeries.order_mul,hs,Nat.cast_succ,add_comm (d:ℕ∞),
        ENat.add_le_add_iff_left (by simp),pow_succ',mul_dvd_mul_iff_left X_ne_zero]
      exact ih _
    constructor
    · intro h
      have z : PowerSeries.constantCoeff (aeval s P) = 0 :=
        PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp ((by norm_cast; omega :
          (1:ℕ∞) ≤ ↑(d+1 : ℕ)).trans h)
      exfalso; apply hx
      set g := PowerSeries.constantCoeff.comp (aeval s (R := Number)).toRingHom
      have eq : g = Polynomial.constantCoeff := by
        ext <;> simp [g,e]
      change g P = 0 at z
      rw [eq] at z
      exact X_dvd_iff.mpr z
    · exact fun h => (hx ((dvd_pow_self _ (by omega)).trans h)).elim

private lemma ratio (c : Number) :
    let x := line.tX (u.point c)
    let y := line.tY (u.point c)
    let w := if u.rev then x else y
    w.order = 0 ∧ ∃ s : Number⟦X⟧, s.order = 1 ∧
      (if u.rev then y else x) = w * (s + PowerSeries.C c) := by
  classical
  dsimp only
  split_ifs with h
  · simp only [point,h,↓reduceIte]
    split_ifs with hc
    · subst c
      exact ⟨by simp, PowerSeries.X, by simp, by simp⟩
    rw [line_tX_some,line_tY_some]
    have hu : IsUnit (PowerSeries.C c⁻¹ + PowerSeries.X) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hc])
    obtain ⟨v,hv⟩ := hu
    refine ⟨_root_.PowerSeries.order_zero_of_isUnit ⟨v,hv⟩, (v⁻¹).val * PowerSeries.C (-c) * PowerSeries.X, ?_, ?_⟩
    · rw [PowerSeries.order_mul,_root_.PowerSeries.order_zero_of_isUnit ((Units.isUnit _).mul
        ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hc)).map _))]
      simp
    · rw [mul_add, ← mul_assoc,←mul_assoc,←hv,Units.mul_inv, hv,add_mul, ←map_mul,
        inv_mul_cancel₀ hc, map_neg,map_one]
      ring
  · rw [point,_root_.ite_eq_right h,line_tX_some,line_tY_some]
    exact ⟨by simp, PowerSeries.X, by simp, by ring⟩

lemma van_iff (c : Number) (d : ℕ) (v : Vec n) :
    u.Van c d v ↔ X^d ∣ Polynomial.taylor c (poly u v) := by
  obtain ⟨hw,s,hs,he⟩ := ratio u c
  let w := if u.rev then line.tX (u.point c) else line.tY (u.point c)
  change w.order = _ at hw
  have exp : line.expansion (u.point c) (line.inflate n v) =
      w^n * aeval s (Polynomial.taylor c (poly u v)) := by
    rw [expansion_inflate, poly, map_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylor_mul,taylor_C,taylor_X_pow,map_mul,map_pow,map_add,aeval_X,
      aeval_C,aeval_C,PencilData.term,line_tGen,one_mul,Algebra.smul_def,powIndex_val]
    have eq := i.2; rw [line_weight] at eq
    have pw : w^n = w^i.val.x * w^i.val.y := by rw [← pow_add,eq]
    rw [pw]
    unfold w
    split_ifs at * <;> rw [he,mul_pow] <;> ring!
  rw [Van,taylor_mulVec_eq_zero_iff,exp,PowerSeries.order_mul,
    PowerSeries.order_pow,hw]
  simpa using order_aeval_iff s hs _ d

lemma van_zero (x : Vec n) (d : ℕ) :
    u.Van 0 d x ↔ ∀ i, (u.powIndex n i).val < d → x i = 0 := by
  rw [van_iff,taylor_zero,X_pow_dvd_iff]
  constructor
  · intro h i hi; rw [← coeff_poly u x i]; exact h _ hi
  · intro h j hj
    by_cases h' : n < j
    · exact coeff_poly_high u x h'
    obtain ⟨i,e⟩ := (u.powIndex n).surjective ⟨j,by omega⟩
    have e' : (u.powIndex n i).val = j := congrArg Fin.val e
    rw [← e',coeff_poly]; exact h i (by omega)

lemma power (c : Number) {k} (hk : k ≤ n) :
    u.Van c k (fun i : line.HMon n =>
      let j := (u.powIndex n i).val
      (k.choose j : Number) * (-c) ^ (k-j)) := by
  let p := (X + C (-c))^k
  suffices u.Van c k (fun i => p.coeff (u.powIndex n i)) by
    simpa only [p,coeff_X_add_C_pow,mul_comm] using this
  rw [van_iff,poly_coeff u p (by rwa [natDegree_pow_X_add_C])]
  unfold p
  rw [taylor_pow,map_add,taylor_X,taylor_C,map_neg,add_neg_cancel_right]


/-! ### Interpolation by a coefficient recurrence -/

def quotient (a : Number) (s : ℕ → Number) : ℕ → Number
| 0 => s 0 / a
| j+1 => (s (j+1) - quotient a s j) / a

def step (c z : Number) (P : Number[X]) :=
  C z + (X - C c)*P

lemma step_zero (c z : Number) (P : Number[X]) :
    (step c z P).coeff 0 = z - c*P.coeff 0 := by
  simp [step]; ring

lemma step_succ (c z : Number) (P : Number[X]) (j) :
    (step c z P).coeff (j+1) = P.coeff j - c*P.coeff (j+1) := by
  simp [step,sub_mul]

def base (c : Number) : ℕ → (ℕ → Number) → Number[X]
| 0,_ => 0
| d+1,s => step c (s 0) (base c d (fun j => s (j+1)))

def adjust (c : Number) (d : ℕ) : List Number → (ℕ → Number) → Number[X]
| [],s => base c d s
| a::l,s => step a 0 (adjust c d l (quotient (c-a) s))

variable (c : Number)

-- Avoid clash with Pencil.taylor
abbrev translate := Polynomial.taylor c

lemma translate_step (a z : Number) (P : Number[X]) :
    translate c (step a z P) = step (-(c-a)) z (translate c P) := by
  unfold translate step
  rw [map_add,taylor_mul,map_sub,taylor_C,taylor_C,taylor_X,map_neg,map_sub]
  ring

lemma base_jet (d : ℕ) (s : ℕ → Number) {j} (hj : j < d) :
    (translate c (base c d s)).coeff j = s j := by
  induction d generalizing s j with
  | zero => omega
  | succ d ih =>
    rw [base,translate_step,sub_self,neg_zero]
    cases j with
    | zero => rw [step_zero,zero_mul,sub_zero]
    | succ j => rw [step_succ,zero_mul,sub_zero]; exact ih _ (by omega)

lemma adjust_jet (d : ℕ) (l : List Number) (hl : c ∉ l)
    (s : ℕ → Number) {j} (hj : j < d) :
    (translate c (adjust c d l s)).coeff j = s j := by
  induction l generalizing s j with
  | nil => exact base_jet c d s hj
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at hl
    have h := sub_ne_zero.mpr hl.1
    rw [adjust, translate_step]
    cases j with
    | zero =>
      rw [step_zero, ih hl.2 _ hj, quotient, neg_mul, mul_div_cancel₀ _ h]
      simp
    | succ j =>
      rw [step_succ, ih hl.2 _ hj, quotient, neg_mul, mul_div_cancel₀ _ h,
        ih hl.2 _ (by omega)]
      abel

lemma adjust_high (d : ℕ) (l : List Number) (s : ℕ → Number)
    {j} (hj : l.length + d ≤ j) : (adjust c d l s).coeff j = 0 := by
  induction l generalizing s j with
  | cons a l ih =>
    simp only [List.length_cons] at hj
    obtain _|j := j; · omega
    rw [adjust,step_succ, ih _ (by omega), ih _ (by omega)]
    simp
  | nil =>
    rw [adjust]
    simp only [List.length_nil,zero_add] at hj
    induction d generalizing s j with
    | zero => simp [base]
    | succ d ih =>
      obtain _|j := j; · omega
      rw [base,step_succ, ih _ (by omega), ih _ (by omega)]
      simp

theorem adjust_mem (F : Subfield Number) (hc : c ∈ F) (d : ℕ)
    (l : List Number) (hl : ∀ i ∈ l, i ∈ F)
    (s : ℕ → Number) (hs : ∀ i, s i ∈ F) :
    ∀ j, (adjust c d l s).coeff j ∈ F := by
  have step' {a z} {P : Number[X]} (ha : a ∈ F) (hz : z ∈ F) (h : ∀ i, P.coeff i ∈ F) :
      ∀ j, (step a z P).coeff j ∈ F := by
    rintro (_|j)
    · rw [step_zero]; exact F.sub_mem hz (F.mul_mem ha (h _))
    rw [step_succ]; exact F.sub_mem (h _) (F.mul_mem ha (h _))
  induction l generalizing s with
  | nil =>
    simp only [adjust]
    induction d generalizing s with
    | zero => simp [base]
    | succ d ih => simp only [base]; exact step' hc (hs _) (ih _ fun _ => hs _)
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hl
    simp only [adjust]
    refine step' hl.1 F.zero_mem (ih hl.2 _ ?_)
    intro j
    induction j with
    | zero => exact F.div_mem (hs _) (F.sub_mem hc hl.1)
    | succ j ih =>
      rw [quotient]
      exact F.div_mem (F.sub_mem (hs _) ih) (F.sub_mem hc hl.1)

open scoped Classical

lemma adjust_zero (a : Number) (d : ℕ) (l : List Number) (s : ℕ → Number) :
    X^(l.count a) ∣ translate a (adjust c d l s) := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    rw [adjust,translate_step,step,map_zero,zero_add]
    by_cases h : b = a
    · subst b
      rw [List.count_cons_self,pow_succ',sub_self,neg_zero,map_zero,sub_zero]
      exact mul_dvd_mul_left _ (ih _)
    · rw [List.count_cons_of_ne h]
      exact dvd_mul_of_dvd_right (ih _) _

variable {ι : Type} [Fintype ι]

structure Word (k : ℕ) (b : ι → Number) (r : ι → ℕ) (l : List Number) : Prop where
  length : l.length = k + ∑ i, r i
  left : k ≤ l.count 0
  points (i) : r i ≤ l.count (b i)
  letter (a) : a ∈ l → (0 < k ∧ a = 0) ∨ ∃ i, 0 < r i ∧ a = b i

lemma exists_word (k : ℕ) (b : ι → Number) (r : ι → ℕ) :
    ∃ l, Word k b r l := by
  have aux (s : Finset ι) :
      ∃ l : List Number,
        l.length = k + ∑ i ∈ s, r i ∧
        k ≤ l.count 0 ∧ (∀ i ∈ s, r i ≤ l.count (b i)) ∧
        ∀ a ∈ l, (0 < k ∧ a = 0) ∨ ∃ i, 0 < r i ∧ a = b i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨List.replicate k 0,by simp,by simp,by simp,?_⟩
      intro a h
      obtain ⟨h,e⟩ := List.mem_replicate.mp h
      exact .inl ⟨by omega,e⟩
    | @insert i s hi ih =>
      obtain ⟨l,h,g,f,p⟩ := ih
      refine ⟨List.replicate (r i) (b i) ++ l,?_,?_,?_,?_⟩
      · simp [hi,h]; omega
      · rw [List.count_append]; omega
      · intro j hj
        rw [List.count_append]
        rcases Finset.mem_insert.mp hj with rfl|hh
        · simp
        · have := f j hh; omega
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · rw [List.mem_replicate] at ha; exact .inr ⟨_,Nat.pos_of_ne_zero ha.1,ha.2⟩
        · exact p a ha
  obtain ⟨l,h,g,f,p⟩ := aux .univ
  exact ⟨l,h,g,fun i => f i (Finset.mem_univ _),p⟩

def column (d : ℕ) (l : List Number) (i : ℕ) :=
  adjust c d l (translate c (X^i)).coeff

def interp (d : ℕ) (l : List Number) : Mat n :=
  .of fun j i =>
    (column c d l (u.powIndex n i)).coeff (u.powIndex n j)

lemma coeff_translate (d : ℕ) (l : List Number) (h : l.length + d ≤ n+1)
    (x : Vec n) (a : Number) (j : ℕ) :
    (translate a (poly u ((interp u c d l).mulVec x))).coeff j =
    ∑ i, x i * ((translate a (column c d l (u.powIndex n i))).coeff j) := by
  have e : poly u ((interp u c d l).mulVec x) =
      ∑ i, x i • column c d l (u.powIndex n i) := by
    ext k
    rw [finsetSum_coeff]
    by_cases hk : n < k
    · rw [coeff_poly_high u _ hk]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [coeff_smul,column,adjust_high c _ _ _ (by omega),smul_zero]
    obtain ⟨j,e⟩ := (u.powIndex n).surjective ⟨k,by omega⟩
    rw [← show (u.powIndex n j).val = k from congrArg Fin.val e,coeff_poly]
    simp [Matrix.mulVec,dotProduct,interp,mul_comm]
  rw [e,map_sum,finsetSum_coeff]
  simp

lemma poly_sub (x y : Vec n) : poly u (x-y) = poly u x - poly u y := by
  simp [poly,sub_mul,Finset.sum_sub_distrib]

theorem spec (d k : ℕ) (b : ι → Number) (r : ι → ℕ)
    (h : k + (∑ i, r i) + d ≤ n+1)
    (hc : 0 < k → c ≠ 0) (hb : ∀ i, 0 < r i → c ≠ b i)
    {l : List Number} (w : Word k b r l) :
    Interp u c d k b r (interp (n:=n) u c d l) := by
  rw [← w.length] at h
  have hl : c ∉ l := by
    intro ct
    rcases w.letter c ct with ⟨kn,e⟩|⟨i,hi,e⟩
    · exact hc kn e
    · exact hb i hi e
  constructor
  · intro x
    rw [van_iff, X_pow_dvd_iff,poly_sub,map_sub]
    intro j hj
    rw [coeff_sub, coeff_translate _ _ _ _ h,sub_eq_zero]
    rw [poly,map_sum,finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylor_mul,taylor_C,coeff_C_mul,column,adjust_jet c _ _ hl _ hj]
  · intro x i
    rw [van_iff,X_pow_dvd_iff]
    intro j hj
    rw [coeff_translate _ _ _ _ h]
    refine Finset.sum_eq_zero fun i' _ => mul_eq_zero_of_right _ ?_
    exact X_pow_dvd_iff.mp (adjust_zero ..) j (hj.trans_le (w.points _))
  · intro j i hj
    have z := adjust_zero c 0 d l
    unfold translate at z
    simp only [taylor_zero] at z
    exact X_pow_dvd_iff.mp (z _) _ (hj.trans_le w.left)
  · intro j i hj; rw [← w.length] at hj
    exact adjust_high _ _ _ _ hj
  · intro F cf bf j i
    have lf : ∀ a ∈ l, a ∈ F := by
      intro a ha
      rcases w.letter a ha with ⟨_,rfl⟩|⟨i,_,rfl⟩
      · exact F.zero_mem
      · exact bf _
    exact adjust_mem c F cf d l lf (translate c (X^(u.powIndex n i).val)).coeff (fun j => by
      rw [translate,taylor_X_pow,coeff_X_add_C_pow]
      exact F.mul_mem (F.pow_mem cf _) (natCast_mem F _)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Hermite
