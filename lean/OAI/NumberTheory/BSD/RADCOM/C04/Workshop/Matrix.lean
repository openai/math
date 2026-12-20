module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.First.Small
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# Exact and local matrix operators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.First.Workshop

open OAI.NumberTheory.BSD.RADCOM Tape First OAI.NumberTheory.RankCircuits NumberField Filter Function
open scoped Classical
variable {K : NF} {M : WeightPlan} {d e f : Dim M} {p : Nat.Primes}

def inc (K : NF) : 𝓞 K →+* KB :=
  (algebraMap K KB).comp (algebraMap (𝓞 K) K)

private lemma inc_inj : Injective (inc K) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

private lemma ext_emb {C : Type} [Field C] [IsAlgClosed C] (σ : K →+* C) :
    ∃ τ : KB →+* C, ∀ x : K, τ x = σ x := by
  let := σ.toAlgebra
  let τ : KB →ₐ[K] C := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.commutes⟩

def gm (K : NF) (A : IMat d e) : Mat K e d :=
  fun i => (A i).map (invFun (inc K))

def op (K : NF) (A : IMat d e) : Op K e K d :=
  Op.ofMatrix (gm K A)

lemma op_congr {A B : IMat d e} (h : ∀ᶠ i in limFilter, A i = B i) :
    ∀ᶠ i in limFilter, op K A i = op K B i := by
  filter_upwards [h] with i hi
  simp only [op, Op.ofMatrix, gm, hi]

private lemma gm_spec {A : IMat d e} (h : A.Integral K) :
    ∀ᶠ i in limFilter, ∀ j k, inc K (gm K A i j k) = A i j k := by
  filter_upwards [h.over, h.integ] with i hi hx j k
  apply invFun_eq
  let z : K := ⟨_, hi j k⟩
  have hz : IsIntegral ℤ z :=
    (isIntegral_algHom_iff (algebraMap K KB).toIntAlgHom (algebraMap K KB).injective).mp (hx j k)
  exact ⟨⟨z, hz⟩, rfl⟩

private lemma recover {A : IMat d e} {i}
    (C : Matrix (d.idx i) (e.idx i) (𝓞 K)) (h : ∀ j k, inc K (C j k) = A i j k) (x) :
    op K A i x = C.mulVec x := by
  change (gm K A i).mulVec _ = _
  congr 1
  ext j k : 1
  change invFun _ (A i j k) = _
  rw [← h]
  exact leftInverse_invFun inc_inj _

lemma op_zero : op K (0 : IMat d e) = 0 := by
  funext i
  apply AddMonoidHom.ext; intro x
  rw [recover 0 (fun _ _ => map_zero _), Matrix.zero_mulVec]
  rfl

lemma op_scalar (a : ℕ → ℕ) :
    op K (IMat.scalar d (fun i => a i)) = Op.scalar K d a := by
  funext i
  apply AddMonoidHom.ext; intro x
  rw [recover (a i • 1), Matrix.smul_mulVec, Matrix.one_mulVec]
  · rfl
  intro j k
  simp [IMat.scalar_apply, Matrix.one_apply, apply_ite (inc K)]

lemma op_one : op K (IMat.one d) = Op.id K d := by
  funext i; simpa [IMat.scalar_one, Op.scalar] using congrFun (op_scalar (K := K) (d := d) (fun _ => 1)) i

lemma op_add {A B : IMat d e} (hA : A.Integral K) (hB : B.Integral K) :
    ∀ᶠ i in limFilter, op K (A+B) i = (op K A + op K B) i := by
  filter_upwards [gm_spec hA, gm_spec hB] with i h k
  apply AddMonoidHom.ext; intro x
  rw [recover (gm K A i + gm K B i), Matrix.add_mulVec]
  · rfl
  simp [h,k]

lemma op_neg {A : IMat d e} (hA : A.Integral K) :
    ∀ᶠ i in limFilter, op K (-A) i = (-op K A) i := by
  filter_upwards [op_add hA.neg hA] with i hi
  rw [neg_add_cancel, op_zero] at hi
  exact eq_neg_of_add_eq_zero_left hi.symm

lemma op_mul {A : IMat d e} {B : IMat e f} (hA : A.Integral K) (hB : B.Integral K) :
    ∀ᶠ i in limFilter, op K (A.mul B) i = (op K A).comp (op K B) i := by
  filter_upwards [gm_spec hA, gm_spec hB] with i h k
  apply AddMonoidHom.ext; intro x
  rw [recover (gm K A i * gm K B i), ← Matrix.mulVec_mulVec]
  · rfl
  simp [Matrix.mul_apply, h,k, IMat.mul]

lemma op_bound {A : IMat d e} {a} (h : A.Small K a) : (op K A).Bound a := by
  apply Mat.Bound.op
  intro ε hε
  filter_upwards [h.bound ε hε, gm_spec h.toIntegral] with i hi hx σ j k
  obtain ⟨τ, ht⟩ := ext_emb σ
  rw [← ht]
  change ‖τ (inc K _)‖ ≤ _
  exact (hx j k).symm ▸ hi τ j k

lemma op_injective {A : IMat d d} (h : A.Integral K) (hf : A.Full) :
    ∀ᶠ i in limFilter, Injective (op K A i) := by
  filter_upwards [gm_spec h, hf] with i hi ha
  have hu : Injective (A i).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, ← Matrix.vecMul_surjective_iff_isUnit]
    change Surjective (A i).vecMulLinear
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by simp⟩
  intro x y he
  have he' : inc K ∘ x = inc K ∘ y := by
    apply hu
    have ht : (gm K A i).map (inc K) = A i := Matrix.ext hi
    rw [←ht]
    funext j
    rw [← RingHom.map_mulVec, ← RingHom.map_mulVec]
    exact congrArg _ (congrFun he j)
  exact funext fun j => inc_inj (congrFun he' j)

def Good (p : Nat.Primes) (r : ℝ) (x : KB) (y : 𝓞 K) : Prop :=
  ∀ τ : FinEmb KB p, ‖τ (inc K y) - τ x‖ ≤ r ∧ ‖τ (inc K y)‖ = ‖τ x‖

def select (K : NF) (p : Nat.Primes) (r : ℝ) (x : KB) : 𝓞 K :=
  if Good p r x (invFun (inc K) x) then invFun (inc K) x else
  if h : ∃ y : 𝓞 K, Good p r x y then h.choose else 0

private lemma select_good {r : ℝ} (hr : 0 < r) {x : KB}
    (hx : x ∈ K) (hint : ∀ τ : FinEmb KB p, ‖τ x‖ ≤ 1) :
    Good p r x (select K p r x) := by
  let y : K := ⟨x,hx⟩
  obtain ⟨z,hu,he,h⟩ := clear_outside {p} y (fun _ => r) (fun _ => hr)
  have hn (τ : FinEmb K p) : ‖τ (z*y)‖ = ‖τ y‖ := by
    rw [map_mul, norm_mul, map_intCast, hu p (by simp), one_mul]
  have hi : IsIntegral ℤ ((z : K) * y) := by
    apply integral_of_fin
    intro q v
    by_cases hq : q = p
    · subst q
      rw [hn]
      obtain ⟨τ,hτ⟩ := ext_emb v
      rw [← hτ]
      exact hint τ
    · exact h ⟨q,v⟩ (by simpa)
  have ex : ∃ u : 𝓞 K, Good p r x u := by
    refine ⟨⟨_,hi⟩, fun τ => ?_⟩
    let v := τ.comp (algebraMap K KB)
    refine ⟨?_, hn v⟩
    change ‖v _ - v y‖ ≤ r
    rw [← map_sub]
    exact (he ⟨p,v⟩ (by simp)).le
  unfold select
  rw [dite_eq_left ex]
  split
  · assumption
  · exact ex.choose_spec

def prec (p : Nat.Primes) (w : ℝ) (i : ℕ) :=
  ‖((radix p w).val i : Cp p)‖

lemma prec_pos (p : Nat.Primes) (w : ℝ) (i : ℕ) : 0 < prec p w i :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ((radix p w).pos i).ne')

def pm (K : NF) (p : Nat.Primes) (w : ℝ) (A : IMat d e) : Mat K e d :=
  fun i => (A i).map (select K p (prec p w i))

def pop (K : NF) (p : Nat.Primes) (w : ℝ) (A : IMat d e) : Op K e K d :=
  Op.ofMatrix (pm K p w A)

lemma pop_congr {A B : IMat d e} (h : ∀ᶠ i in limFilter, A i = B i) (w : ℝ) :
    ∀ᶠ i in limFilter, pop K p w A i = pop K p w B i := by
  filter_upwards [h] with i hi
  simp only [pop, Op.ofMatrix, pm, hi]

lemma pm_spec {A : IMat d e} (h : A.IntegralAt K p) (w : ℝ) :
    ∀ᶠ i in limFilter, ∀ j k, Good p (prec p w i) (A i j k) (pm K p w A i j k) := by
  filter_upwards [h.over, h.local_le] with i hi hx j k
  exact select_good (prec_pos ..) (hi j k) (fun τ => hx τ j k)

lemma pop_integral {A : IMat d e} (h : A.Integral K) (p : Nat.Primes) (w : ℝ) :
    ∀ᶠ i in limFilter, pop K p w A i = op K A i := by
  filter_upwards [gm_spec h] with i hi
  have he : pm K p w A i = gm K A i := by
    ext j k : 1
    apply ite_eq_left
    intro τ
    change ‖τ (inc K (gm K A i j k)) - _‖ ≤ _ ∧ ‖τ (inc K (gm K A i j k))‖ = _
    rw [hi, sub_self, norm_zero]
    exact ⟨(prec_pos ..).le,rfl⟩
  simp [pop, op, Op.ofMatrix, he]

open IsUltrametricDist

private lemma rel_add {r : ℝ} {x y u v : Cp p} (hx : ‖x-y‖ ≤ r) (hu : ‖u-v‖ ≤ r) :
    ‖x+u-(y+v)‖ ≤ r := by
  rw [show x+u-(y+v) = (x-y)+(u-v) by ring]
  exact (norm_add_le_max ..).trans (max_le hx hu)

private lemma rel_sum {ι : Type} {r : ℝ} (hr : 0 < r) {x y : ι → Cp p}
    (h : ∀ j, ‖x j - y j‖ ≤ r) (s : Finset ι) : ‖s.sum x - s.sum y‖ ≤ r := by
  induction s using Finset.induction with
  | empty => simpa using hr.le
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact rel_add (h j) ih

private lemma rel_mul {r : ℝ} {x y u v : Cp p}
    (hx : ‖x-y‖ ≤ r) (hu : ‖u-v‖ ≤ r) (ha : ‖x‖ ≤ 1) (hb : ‖v‖ ≤ 1) :
    ‖x*u-y*v‖ ≤ r := by
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  apply (norm_add_le_max ..).trans
  rw [norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hu)
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hx)

private lemma rel_unique {r : ℝ} {x y u : Cp p}
    (hx : ‖x-u‖ ≤ r) (hy : ‖y-u‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [show x-y=(x-u)+(u-y) by ring]
  apply (norm_add_le_max ..).trans
  rwa [max_le_iff, and_iff_right hx, norm_sub_rev]

private lemma rel_dvd {w : ℝ} {i : ℕ} (x : 𝓞 K)
    (h : ∀ τ : FinEmb KB p, ‖τ (inc K x)‖ ≤ prec p w i) :
    ∃ y, x = (radix p w).val i • y := by
  let m := (radix p w).val i
  have hm : 0 < m := (radix p w).pos _
  have hint : IsIntegral ℤ ((x : K) / m) := by
    apply integral_of_fin
    intro q v
    rw [map_div₀, map_natCast, norm_div,
      div_le_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm.ne'))]
    by_cases he : q = p
    · subst q
      obtain ⟨τ,hτ⟩ := ext_emb v
      rw [← hτ]
      exact h τ
    · have hn : ¬q.val ∣ m := by
        rw [show m = _ from radix_val ..]
        exact fun hq => he (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp
          (q.prop.dvd_of_dvd_pow hq)))
      rw [cp_norm_nat_unit.mpr hn]
      exact finEmb_norm_le_one ..
  refine ⟨⟨_, hint⟩, Subtype.ext ?_⟩
  change (x : K) = m • ((x : K) / m)
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

abbrev deval (p : Nat.Primes) (w : ℝ) (A : Op K e K d) :=
  A.eval (radix p w) (radix p w)

private lemma rel_eval {A : IMat d e} (hA : A.IntegralAt K p) {w : ℝ} (B : Mat K e d)
    (h : ∀ᶠ i in limFilter, ∀ j k (τ : FinEmb KB p),
      ‖τ (inc K (B i j k)) - τ (A i j k)‖ ≤ prec p w i) :
    ∀ᶠ i in limFilter, deval p w (pop K p w A) i = deval p w (Op.ofMatrix B) i := by
  filter_upwards [pm_spec hA w, h] with i hi hx
  let C := pm K p w A i
  let N := radix p w
  have hd (j k) : ∃ y, (C - B i) j k = N.val i • y :=
    rel_dvd _ fun τ => by
      rw [Matrix.sub_apply, map_sub, map_sub]
      exact rel_unique (hi j k τ).1 (hx j k τ)
  choose Y hY using hd
  have hC : C - B i = N.val i • Matrix.of Y := Matrix.ext hY
  funext x
  change encode K d N i (C.mulVec _) = encode _ _ _ _ ((B i).mulVec _)
  rw [← sub_eq_zero, ← map_sub, ← Matrix.sub_mulVec, hC, Matrix.smul_mulVec,
    map_nsmul, cell_smul_eq_zero (dvd_refl _)]

lemma pop_add {A B : IMat d e}
    (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) (w : ℝ) :
    ∀ᶠ i in limFilter, deval p w (pop K p w (A+B)) i =
      deval p w (pop K p w A + pop K p w B) i := by
  rw [pop, pop, pop, ← Mat.ofMatrix_add]
  apply rel_eval (hA.add hB)
  filter_upwards [pm_spec hA w, pm_spec hB w] with i ha hb j k τ
  change ‖τ (inc K (pm K p w A i j k + pm K p w B i j k)) -
    τ (A i j k + B i j k)‖ ≤ _
  simp only [map_add]
  exact rel_add (ha j k τ).1 (hb j k τ).1

lemma pop_mul {A : IMat d e} {B : IMat e f}
    (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) (w : ℝ) :
    ∀ᶠ i in limFilter, deval p w (pop K p w (A.mul B)) i =
      deval p w ((pop K p w A).comp (pop K p w B)) i := by
  rw [pop, pop, pop, ← Mat.ofMatrix_mul]
  apply rel_eval (hA.mul hB)
  filter_upwards [pm_spec hA w, pm_spec hB w, hB.local_le] with i ha hb hx j k τ
  simp only [IMat.mul, Matrix.mul_apply, map_sum, map_mul]
  refine rel_sum (prec_pos ..) (fun r => rel_mul (ha j r τ).1 (hb r k τ).1 ?_ (hx τ r k)) _
  exact finEmb_norm_le_one (τ.comp (algebraMap K KB)) _

end OAI.NumberTheory.BSD.RADCOM.First.Workshop
