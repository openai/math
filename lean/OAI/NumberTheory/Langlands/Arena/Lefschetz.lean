module

public import OAI.NumberTheory.Langlands.Arena.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Lefschetz algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

/-!
A Weyl trick for the Lefschetz isomorphism in either completion.
Write W for the Weyl operator (unary: identity on forms,
1 → c e, c e → -1), V for its inverse, U multiplication
by exp(ℓ). The identity

    U V U = W exp(-ℓ) V

holds by unary check. Thus U V U is the identity plus strictly lowering.

On x primitive of degree i, k=n-i, U x runs from degree i to degree
n+k, last term ℓ^k x / k!. In degree i, then, U V U x is V applied
to that term; but it's also x.

On y in degree n+k, V U y has degrees ≤ i. In U V U y, the term of
degree n+k is thus in the image of ℓ^k; but it's y.
-/

variable (A : Arena)

local instance : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)

/-- Algebraic exponential (for nilpotent argument). -/
def expo (a : A) : A := IsNilpotent.exp a

variable {i j : ℤ} {a x : A} {k : ℕ}

lemma expo_mul (ha : IsNilpotent a) (h : a^k * x = 0) :
    A.expo a * x = ∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ • (a^n*x) := by
  have e := IsNilpotent.exp_smul_eq_sum (m := x) (k := k) h ha
  rw [smul_eq_mul] at e
  simp only [smul_eq_mul, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv,Rat.cast_natCast] at e
  exact e

lemma exists_expo_mul (ha : IsNilpotent a) (x) :
    ∃ k > 0, A.expo a * x = ∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ • (a^n*x) := by
  obtain ⟨k,h⟩ := ha
  exact ⟨k+1,k.succ_pos,A.expo_mul ⟨k,h⟩ (by rw [pow_succ,h,zero_mul,zero_mul])⟩

lemma map_expo {B : Arena} (f : A.Hom B) (ha : IsNilpotent a) :
    f (A.expo a) = B.expo (f a) := ha.map_exp f

lemma expo_add {b : A} (ha : IsNilpotent a) (hb : IsNilpotent b) (h : Commute a b) :
    A.expo (a+b) = A.expo a * A.expo b := IsNilpotent.exp_add_of_commute h ha hb

lemma expo_sq (ha : a*a = 0) : A.expo a = 1+a := by
  rw [← sq] at ha
  rw [← mul_one (A.expo a),A.expo_mul (k := 2) ⟨2,ha⟩ (by rw [ha,zero_mul])]
  simp [Finset.sum_range_succ]

lemma power_two (ha : A.gr.Homog 2 a) (k : ℕ) : A.gr.Homog (2*k) (a^k) := by
  induction k with
  | zero => simpa using A.homog_one
  | succ k ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact A.homog_mul ih ha

lemma nilpotent_two (ha : A.gr.Homog 2 a) : IsNilpotent a :=
  ⟨A.gr.height+1,(A.power_two ha _).zero_high (by omega)⟩

lemma proj_expo_mul (ha : A.gr.Homog 2 a) (hx : A.gr.Homog i x) (h : j ≤ i) :
    A.gr.proj j (A.expo a * x) = if j = i then x else 0 := by
  obtain ⟨n, hn, e⟩ := A.exists_expo_mul (A.nilpotent_two ha) x
  rw [e,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp [hx.proj]
  · intro k _ hk
    rw [map_smul,(A.homog_mul (A.power_two ha _) hx).proj,ite_eq_right (by omega),smul_zero]

lemma proj_expo_range (ha : A.gr.Homog 2 a) (hx : A.gr.Homog i x) (h : 2*k+i ≤ j) :
    A.gr.proj j (A.expo a * x) ∈ (A.mul (a^k)).range := by
  obtain ⟨n, _, e⟩ := A.exists_expo_mul (A.nilpotent_two ha) x
  rw [e,map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul,(A.homog_mul (A.power_two ha _) hx).proj]
  refine Submodule.smul_mem _ _ ?_
  split
  · refine ⟨a^(t-k)*x,?_⟩
    change a^k * (a^(t-k)*x) = _
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  · exact Submodule.zero_mem _

lemma proj_mul_left (ha : A.gr.Homog i a) (j x) :
    A.gr.proj (i+j) (a*x) = a * A.gr.proj j x := by
  induction x using A.gr.induction with
  | homog k x _ _ hx =>
    simp only [(A.homog_mul ha hx).proj,hx.proj,add_right_inj]
    split <;> simp
  | add _ _ hx hy => simp only [mul_add,map_add,hx,hy]

/-- A Lefschetz system, with Weyl element and inverse. -/
structure Weyl (n : ℤ) (a : A) where
  w : A ≃L[ℂ] A
  ample : A.gr.Homog 2 a
  reverse {i : ℤ} {x : A} : A.gr.Homog i x → A.gr.Homog (2*n-i) (w x)
  bruhat (x : A) : A.expo a * w.symm (A.expo a * x) =
    w (A.expo (-a) * w.symm x)

namespace Weyl

variable {A} {n : ℤ} (r : A.Weyl n a)

lemma proj_w (i x) : A.gr.proj i (r.w x) = r.w (A.gr.proj (2*n-i) x) := by
  induction x using A.gr.induction with
  | homog j x _ _ hx =>
    rw [(r.reverse hx).proj,hx.proj]
    simp only [show i = 2*n-j ↔ 2*n-i = j by omega]
    split <;> simp
  | add _ _ hx hy => simp only [map_add,hx,hy]

lemma reverse_symm (hx : A.gr.Homog i x) :
    A.gr.Homog (2*n-i) (r.w.symm x) := by
  have e : r.w.symm x = A.gr.proj (2*n-i) (r.w.symm x) := by
    apply r.w.injective
    rw [← r.proj_w,r.w.apply_symm_apply,hx.proj_self]
  rw [e]
  exact A.gr.homog_proj _ _

lemma proj_identity (hx : A.gr.Homog i x) :
    A.gr.proj i (A.expo a * r.w.symm (A.expo a * x)) = x := by
  have ha : A.gr.Homog 2 (-a) := by simpa using r.ample.smul (-1)
  rw [r.bruhat,r.proj_w,A.proj_expo_mul ha (r.reverse_symm hx) le_rfl,ite_eq_left rfl,
    r.w.apply_symm_apply]

lemma primitive (hx : A.gr.Homog i x) (hk : i+k = n) (hp : a^(k+1) * x = 0) :
    r.w x = (k.factorial : ℂ)⁻¹ • (a^k * x) := by
  rw [← r.w.symm.injective.eq_iff,r.w.symm_apply_apply,map_smul]
  refine (r.proj_identity hx).symm.trans ?_
  rw [A.expo_mul (A.nilpotent_two r.ample) hp, map_sum,Finset.mul_sum,map_sum,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr k.lt_succ_self)]
  · rw [map_smul,mul_smul_comm,map_smul,A.proj_expo_mul r.ample
      (r.reverse_symm (A.homog_mul (A.power_two r.ample _) hx)) (by omega),ite_eq_left (by omega)]
  · intro t ht h
    rw [Finset.mem_range] at ht
    rw [map_smul,mul_smul_comm,map_smul,A.proj_expo_mul r.ample
      (r.reverse_symm (A.homog_mul (A.power_two r.ample _) hx)) (by omega),ite_eq_right (by omega),
      smul_zero]

include r

lemma onto (hx : A.gr.Homog (2*n-i) x) (hk : i+k = n) :
    ∃ y, A.gr.Homog i y ∧ a^k * y = x := by
  have : x ∈ (A.mul (a^k)).range := by
    obtain ⟨N, _, e⟩ := A.exists_expo_mul (A.nilpotent_two r.ample) x
    rw [← r.proj_identity hx,e,map_sum,Finset.mul_sum,map_sum]
    refine Submodule.sum_mem _ fun t _ => A.proj_expo_range r.ample
      (r.reverse_symm ((A.homog_mul (A.power_two r.ample t) hx).smul _)) (by omega)
  obtain ⟨y,e⟩ := this
  refine ⟨_,A.gr.homog_proj i y,?_⟩
  change a^k * y = x at e
  rw [← A.proj_mul_left (A.power_two r.ample _),e,show 2*k+i = 2*n-i by omega,hx.proj_self]

lemma mono (hx : A.gr.Homog i x) (hk : i+k = n) (h : a^k * x = 0) : x = 0 := by
  apply r.w.injective
  rw [r.primitive hx hk (by rw [pow_succ',mul_assoc,h,mul_zero]),h,smul_zero,map_zero]

theorem lef (hk : i+k = n) :
    ∃ f : A.gr.piece i ≃L[ℂ] A.gr.piece (2*n-i), ∀ x, (f x).val = a^k * x.val := by
  let f : A.gr.piece i →L[ℂ] A.gr.piece (2*n-i) :=
    (A.mul (a^k)).restrict fun x hx => by
      rw [show 2*n-i = 2*k+i by omega]
      exact A.homog_mul (A.power_two r.ample k) hx
  refine ⟨.ofBijective f ?_ ?_, fun _ => rfl⟩
  · exact LinearMap.ker_eq_bot'.mpr fun x h =>
      Subtype.ext (r.mono x.prop hk (congrArg Subtype.val h))
  · refine LinearMap.range_eq_top.mpr fun x => ?_
    obtain ⟨y,hy,e⟩ := r.onto x.prop hk
    exact ⟨⟨y,hy⟩,Subtype.ext e⟩

end Weyl
end OAI.NumberTheory.Langlands.Arena
