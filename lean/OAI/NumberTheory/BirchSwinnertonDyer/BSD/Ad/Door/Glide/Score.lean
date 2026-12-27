module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Laurent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Laurent

/-!
# Algebra of finite modes

Modes are polynomial coefficients, low indices first. Basic actions:

* `lane`: scalar polynomial translation, then truncate
* `toe`: truncated multiplication by analytic germs

We also use
* `inflate` for register inflation,
* `block` for matrix-valued toe,
* `wheel` for diagonal scaling,
* `leanIn` for output-mode adjustments in a meromorphic certificate,
  involving both scaling and a weight function.
`source` and `target` are Laurent-coefficient criteria as needed
in such certificates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
open Laurent Filter Topology Matrix

variable {n m l : ℕ} {f g : ℂ → ℂ}

abbrev Solo (n : ℕ) := Fin n → ℂ
abbrev Duo (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def exponent (i : Fin n) : ℤ := i.val

lemma exponent_injective : Function.Injective (@exponent n) := fun _ _ h =>
  Fin.ext (Int.ofNat_inj.mp h)

lemma exponent_hits (k : ℤ) (h : 0 ≤ k) (hk : k < n) :
    ∃ i : Fin n, exponent i = k :=
  ⟨⟨k.toNat,by omega⟩, Int.toNat_of_nonneg h⟩

def parse (n : ℕ) (f : ℂ → ℂ) : Solo n := fun i => coeff (exponent i) f

def play (v : Solo n) : ℂ → ℂ := poly exponent v

lemma play_apply (v : Solo n) (z) : play v z = ∑ i, z ^ i.val * v i := by
  simp [play,poly,exponent]

lemma analytic_play (v : Solo n) (z) : AnalyticAt ℂ (play v) z := by
  simp only [funext (play_apply v)]
  fun_prop

lemma parse_play (v : Solo n) : parse n (play v) = v :=
  funext (coeff_poly_apply exponent_injective v)

lemma parse_congr (n : ℕ) (h : f =ᶠ[𝓝 0] g) : parse n f = parse n g :=
  funext fun _ => coeff_congr _ (h.filter_mono nhdsWithin_le_nhds)

lemma parse_tail (n : ℕ) (hf : AnalyticAt ℂ f 0) :
    Starts n (f - play (parse n f)) :=
  (starts_holo hf).tail exponent_injective exponent_hits

def toe (n : ℕ) (f : ℂ → ℂ) : Duo n n :=
  .of fun i j => coeff (exponent i - exponent j) f

lemma toe_mulVec (n : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    toe n f *ᵥ parse n g = parse n (f*g) := by
  funext i
  exact ((starts_holo hf).convolve exponent_injective (starts_holo hg)
    (exponent i) (fun _ h hk => exponent_hits _ h (by unfold exponent at hk; omega))).symm

lemma toe_cancel (n : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : f*g =ᶠ[𝓝 0] (1 : ℂ → ℂ)) :
    toe n f * toe n g = 1 := by
  apply mulVec_injective
  funext v
  rw [← parse_play v,← mulVec_mulVec,toe_mulVec n hg (analytic_play ..),
    toe_mulVec n hf (hg.mul (analytic_play ..)),← mul_assoc,one_mulVec]
  exact parse_congr n (by simpa using (h.mul (EventuallyEq.refl _ (play v))))

def lane (m n : ℕ) (d : ℂ) : Duo m n :=
  .of fun i j => j.val.choose i.val * d ^ (j.val - i.val)

lemma play_lane (hm : n ≤ m) (v : Solo n) (d z : ℂ) :
    play (lane m n d *ᵥ v) z = play v (d+z) := by
  rw [play_apply,play_apply]
  simp only [lane,mulVec,dotProduct,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have e : (d+z)^j.val = ∑ i : Fin m, z ^ i.val *
      d ^ (j.val - i.val) * j.val.choose i.val := by
    rw [add_comm, add_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i => z ^ i * d ^ (j.val - i) * j.val.choose i)]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show j.val < i by omega)]
  rw [e,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros; ring

lemma lane_mulVec (m : ℕ) (v : Solo n) (d) :
    lane m n d *ᵥ v = parse m (fun z => play v (d+z)) := by
  rw [← funext (play_lane (le_max_left n m) v d)]
  funext i
  exact (congrFun (parse_play (lane (max n m) n d *ᵥ v)) (i.castLE (le_max_right ..))).symm

lemma lane_zero (n : ℕ) : lane n n 0 = 1 := by
  apply mulVec_injective
  funext v
  simp only [lane_mulVec,zero_add,parse_play,one_mulVec]

lemma lane_mul (m : ℕ) (hl : n ≤ l) (d e) :
    lane m l d * lane l n e = lane m n (e+d) := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,lane_mulVec m,lane_mulVec m]
  simp only [play_lane hl,add_assoc]

/-! ### Register -/

abbrev Chorus (Z : Type) (n : ℕ) := Fin n × Z → ℂ
abbrev Dance (Z : Type) (m n : ℕ) := Matrix (Fin m × Z) (Fin n × Z) ℂ

variable {Z : Type}

def part (a : Z) (v : Chorus Z n) : Solo n := fun i => v (i,a)

lemma chorus_ext {v w : Chorus Z n} (h : ∀ a, part a v = part a w) : v = w :=
  funext fun i => congrFun (h i.2) i.1

section
variable (Z) [DecidableEq Z]

def inflate (A : Duo m n) : Dance Z m n :=
  .of fun i j => A i.1 j.1 * (1 : Matrix Z Z ℂ) i.2 j.2

lemma inflate_one (n : ℕ) : inflate Z (1 : Duo n n) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [inflate,one_apply,h]

variable [Fintype Z]

lemma inflate_mulVec (A : Duo m n) (v : Chorus Z n) (a) :
    part a (inflate Z A *ᵥ v) = A *ᵥ part a v := by
  funext i
  simp [part,mulVec,dotProduct,Fintype.sum_prod_type,inflate,one_apply]

lemma inflate_mul (A : Duo m l) (B : Duo l n) :
    inflate Z A * inflate Z B = inflate Z (A*B) := by
  apply mulVec_injective
  funext v
  apply chorus_ext
  intro a
  simp only [← mulVec_mulVec,inflate_mulVec]
end

def block (n : ℕ) (F : Z → Z → ℂ → ℂ) : Dance Z n n :=
  .of fun i j => toe n (F i.2 j.2) i.1 j.1

variable [Fintype Z] {F : Z → Z → ℂ → ℂ}

lemma block_mulVec (v : Chorus Z n) (a) (hf : ∀ i j, AnalyticAt ℂ (F i j) 0)
    {G : Z → ℂ → ℂ} (hg : ∀ i, AnalyticAt ℂ (G i) 0)
    (hv : ∀ i, part i v = parse n (G i)) :
    part a (block n F *ᵥ v) =
      parse n (fun z => ∑ b, F a b z * G b z) := by
  funext i
  simp only [part,mulVec,dotProduct,Fintype.sum_prod_type,block,of_apply,
    parse,coeff_fun_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact congrFun (show toe n (F a b) *ᵥ part b v = _ by
    rw [hv,toe_mulVec n (hf ..) (hg _)]) i

lemma block_cancel [DecidableEq Z] (n : ℕ)
    {G : Z → Z → ℂ → ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (F i j) 0)
    (hg : ∀ i j, AnalyticAt ℂ (G i j) 0)
    (h : ∀ i k z, ∑ j, F i j z * G j k z = if i = k then 1 else 0) :
    block n F * block n G = 1 := by
  apply mulVec_injective
  funext v
  rw [one_mulVec,← mulVec_mulVec]
  apply chorus_ext
  intro a
  have hx (i) := analytic_play (part i v) 0
  have hv (i) := block_mulVec v i hg hx fun j => (parse_play (part j v)).symm
  have hh (i) : AnalyticAt ℂ (fun z => ∑ j, G i j z * play (part j v) z) 0 := by fun_prop
  rw [block_mulVec _ a hf hh hv]
  refine Eq.trans (congrArg (parse n) ?_) (parse_play (part a v))
  funext z
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,h]

/-! ### Scale changes -/

def wheel (m q : ℕ) (s : ℂ) : Duo m m :=
  diagonal fun i => s ^ (exponent i - q)

variable {d s : ℂ}

lemma wheel_cancel (m q) (hs : s ≠ 0) :
    wheel m q s⁻¹ * wheel m q s = 1 := by
  rw [wheel,wheel,diagonal_mul_diagonal,← diagonal_one]
  congr
  funext i
  exact (congrArg (· * _) (inv_zpow ..)).trans (inv_mul_cancel₀ (zpow_ne_zero _ hs))

def weight (l : ℤ) (d z : ℂ) := (d + z) ^ l

lemma analytic_weight (l : ℤ) (hd : d ≠ 0) : AnalyticAt ℂ (weight l d) 0 := by
  unfold weight
  exact (analyticAt_const.add analyticAt_id).zpow (by simpa)

def leanIn (m q : ℕ) (s d : ℂ) := wheel m 0 s * toe m (weight (-q) d)

def leanOut (m q : ℕ) (s d : ℂ) := toe m (weight q d) * wheel m 0 s⁻¹

lemma lean_cancel (m q) (hs : s ≠ 0) (hd : d ≠ 0) :
    leanOut m q s d * leanIn m q s d = 1 := by
  rw [leanOut,leanIn,Matrix.mul_assoc,← Matrix.mul_assoc (wheel m 0 s⁻¹),wheel_cancel _ _ hs,
    Matrix.one_mul]
  refine toe_cancel m (analytic_weight _ hd) (analytic_weight _ hd) ?_
  filter_upwards [(continuousAt_const.add continuousAt_id).eventually_ne
    (show d + 0 ≠ 0 by simpa)] with z hz
  exact (zpow_add₀ hz _ _).symm.trans (by simp)

lemma wheel_mulVec (m q) (hs : s ≠ 0) (hf : AnalyticAt ℂ f 0) :
    wheel m q s *ᵥ parse m f =
      parse m (fun z => s ^ (-(q:ℤ)) * f (s*z)) := by
  funext i
  rw [wheel,mulVec_diagonal]
  simp only [parse,coeff_const_mul,mul_comm s,Radius.coeff_scale hf.meromorphicAt hs]
  rw [← mul_assoc,← zpow_add₀ hs]
  congr 2
  abel

private lemma scaled (hf : AnalyticAt ℂ f 0) (s : ℂ) :
    AnalyticAt ℂ (fun z => f (s*z)) 0 :=
  (show AnalyticAt ℂ f (s*0) by simpa).comp (analyticAt_const.mul analyticAt_id)

lemma source (q : ℕ) (hs : s ≠ 0) (hf : AnalyticAt ℂ f 0)
    (he : g =ᶠ[𝓝 0] (fun z => (s*z) ^ (-(q:ℤ)) * f (s*z)))
    {v : Solo q} (hv : wheel q q s *ᵥ parse q f = v) :
    Starts 0 (fun z => g z - ∑ i, z ^ ((i.val:ℤ)-q) * v i) := by
  have h := (starts_zpow (-(q:ℤ))).mul
    (parse_tail q (analyticAt_const.mul (scaled hf s)) (f:=fun z =>
      s ^ (-(q:ℤ)) * f (s*z)))
  rw [← wheel_mulVec q q hs hf,hv,neg_add_cancel] at h
  apply h.congr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
  change z ≠ 0 at hz'
  rw [Pi.mul_apply, Pi.sub_apply, hz,mul_zpow,mul_sub]
  congr 1
  · ring
  rw [play_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← zpow_natCast,← zpow_add₀ hz',add_comm,← sub_eq_add_neg]

lemma target (m q : ℕ) (hs : s ≠ 0) (hd : d ≠ 0) (hf : AnalyticAt ℂ f 0)
    (he : g =ᶠ[𝓝 0] (fun z => (d+s*z) ^ (-(q:ℤ)) * f (s*z)))
    {v : Solo m} (hv : leanIn m q s d *ᵥ parse m f = v) :
    Starts m (fun z => g z - ∑ i, z ^ i.val * v i) := by
  have hw := analytic_weight (-(q:ℤ)) hd
  rw [leanIn,← mulVec_mulVec,toe_mulVec m hw hf,wheel_mulVec m 0 hs (hw.mul hf)] at hv
  simp only [Nat.cast_zero, neg_zero, zpow_zero,one_mul] at hv
  have h := parse_tail m (scaled (hw.mul hf) s)
  rw [hv] at h
  apply h.congr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  rw [Pi.sub_apply,hz,play_apply]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
