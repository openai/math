module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Free
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams.PBW

/-! # Lie filtration with generators of weight one and two -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams

open scoped TensorProduct

variable {Z : Type} [TopologicalSpace Z] {a : Z} {d : ℕ}
local notation "R" => P ℚ d a a
variable {x y z : P ℚ d a a}

/-- Ordered positive decomposition into two weights. -/
structure Fork (n : ℕ) where
  i : ℕ
  j : ℕ
  pos : 0 < i
  pos' : 0 < j
  total : i+j = n

lemma Fork.lt {n} (t : Fork n) : t.i < n ∧ t.j < n := by
  have := t.pos
  have := t.pos'
  have := t.total
  omega

instance (n) : Finite (Fork n) := by
  let f (t : Fork n) : Fin n × Fin n := (⟨t.i,t.lt.1⟩, ⟨t.j,t.lt.2⟩)
  exact Finite.of_injective f (by
    rintro ⟨i,j,_⟩ ⟨i',j',_⟩
    simp [f])

variable (d a) in
structure Tint where
  second : Submodule ℚ R
  le_lie : second ≤ lie
  contains : ∀ {x y}, x ∈ lie → y ∈ lie → br x y ∈ second

namespace Tint
variable (T : Tint a d) {i j : ℕ}

def W (n : ℕ) : Submodule ℚ R :=
  if n ≤ 1 then lie else
  if n = 2 then T.second else
  ⨆ t : Fork n, Submodule.map₂ br (W t.i) (W t.j)
termination_by n
decreasing_by
  · exact t.lt.1
  · exact t.lt.2

lemma low (hi : i ≤ 1) : T.W i = lie := by
  rw [W, _root_.ite_eq_left hi]

lemma one : T.W 1 = lie := T.low le_rfl

lemma two : T.W 2 = T.second := by
  rw [W, _root_.ite_eq_right (by decide), _root_.ite_eq_left rfl]

lemma split (hi : 3 ≤ i) :
    T.W i = ⨆ t : Fork i, Submodule.map₂ br (T.W t.i) (T.W t.j) := by
  rw [W, _root_.ite_eq_right (by omega), _root_.ite_eq_right (by omega)]

lemma split_le (hi : 3 ≤ i) (S : Submodule ℚ R) :
    T.W i ≤ S ↔ ∀ t : Fork i, ∀ x ∈ T.W t.i, ∀ y ∈ T.W t.j, br x y ∈ S := by
  simp only [T.split hi, iSup_le_iff, Submodule.map₂_le]

lemma bracket_pos (hi : 0 < i) (hj : 0 < j) (hx : x ∈ T.W i) (hy : y ∈ T.W j) :
    br x y ∈ T.W (i+j) := by
  by_cases h : 3 ≤ i+j
  · exact (T.split_le h _).mp le_rfl ⟨i,j,hi,hj,rfl⟩ x hx y hy
  have hi' : i=1 := by omega
  have hj' : j=1 := by omega
  subst i j
  rw [T.one] at hx hy
  rw [T.two]
  exact T.contains hx hy

lemma anti : Antitone T.W := by
  apply antitone_nat_of_succ_le
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rw [T.one,T.low (by decide)]
    · rw [T.two,T.one]
      exact T.le_lie
    rw [T.split_le (by omega)]
    rintro ⟨i,j,h,k,e⟩ x hx y hy
    change x ∈ T.W i at hx
    change y ∈ T.W j at hy
    by_cases s : 2 ≤ i
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [show n+2=i+j by omega]
      exact T.bracket_pos (by omega) k (ih i (by omega) hx) hy
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
      rw [show n+2=i+j by omega]
      exact T.bracket_pos h (by omega) hx (ih j (by omega) hy)

lemma bracket (hx : x ∈ T.W i) (hy : y ∈ T.W j) :
    br x y ∈ T.W (i+j) := by
  have bump (i : ℕ) : T.W i ≤ T.W (max i 1) := by
    rcases le_or_gt i 1 with h|h
    · rw [max_eq_right h,T.one,T.low h]
    · rw [max_eq_left h.le]
  exact T.anti (Nat.add_le_add (le_max_left i 1) (le_max_left j 1))
    (T.bracket_pos (by omega) (by omega) (bump i hx) (bump j hy))

abbrev hue : Hue a d where
  F := T.W
  low := fun _ => T.low
  anti := T.anti
  bracket := T.bracket

abbrev S := T.hue.shade

lemma in_lie : T.W i ≤ lie := fun _ => T.hue.to_lie

lemma euler_length (hx : x ∈ length i) : euler x ∈ T.W i :=
  T.hue.shade_euler (T.hue.length_shade i hx)

lemma from_length (hx : x ∈ length i) (hl : x ∈ lie) : x ∈ T.W i :=
  euler_eq hl ▸ T.euler_length hx

lemma to_length (i) : T.W i ≤ length ((i+1)/2) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : 3 ≤ i
    · rw [T.split_le hi]
      intro t x hx y hy
      apply length_anti _ (br_length (ih _ t.lt.1 hx) (ih _ t.lt.2 hy))
      have := t.total
      omega
    intro x hx
    exact length_anti (by omega) (lie_one (T.in_lie hx))

section Naturality
variable {Z' : Type} [TopologicalSpace Z'] {b : Z'} {e : ℕ} (T' : Tint b e)
local notation "R'" => P ℚ e b b

structure Flows (f : R →ₗ[ℚ] R') : Prop where
  unit : f 1 = 1
  mul : ∀ x y, f (x*y) = f x * f y
  first : ∀ ⦃x⦄, x ∈ lie → f x ∈ lie
  second : ∀ ⦃x⦄, x ∈ T.second → f x ∈ T'.second

lemma id_flows : T.Flows T LinearMap.id :=
  ⟨rfl,fun _ _ => rfl,fun _ => id,fun _ => id⟩

variable {T T'} {f g : P ℚ d a a →ₗ[ℚ] P ℚ e b b}
namespace Flows
variable (hf : T.Flows T' f)
include hf

lemma map_br (x y) : f (br x y) = br (f x) (f y) := by
  rw [br_apply,map_sub,hf.mul,hf.mul,br_apply]

lemma map_W (hx : x ∈ T.W i) : f x ∈ T'.W i := by
  suffices T.W i ≤ (T'.W i).comap f from this hx
  clear hx
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i 1 with hi|hi
    · rw [T.low hi,T'.low hi]
      exact fun _ hx => hf.first hx
    rcases (show 2 ≤ i from hi).eq_or_lt with rfl|hi
    · rw [T.two,T'.two]
      exact fun _ hx => hf.second hx

    rw [T.split_le hi]
    intro t x hx y hy
    rw [Submodule.mem_comap,hf.map_br]
    exact t.total ▸ T'.bracket (ih _ t.lt.1 hx) (ih _ t.lt.2 hy)

lemma map_S (hx : x ∈ T.S i) : f x ∈ T'.S i := by
  obtain ⟨_,hx⟩ := hx
  induction hx with
  | one => rw [hf.unit]; exact ⟨_,.one⟩
  | cons hx _ q =>
    rw [hf.mul]
    exact T'.hue.shade_mul (T'.hue.to_shade (hf.map_W hx)) q
  | zero => simp
  | add _ _ p q => rw [map_add]; exact add_mem p q
  | smul _ _ p => rw [map_smul]; exact Submodule.smul_mem _ _ p
  | weaken _ h _ p => exact T'.hue.shade_anti h p

variable (hg : T.Flows T' g)
  (low : ∀ x ∈ lie, f x - g x ∈ T'.second)
  (two : ∀ x ∈ T.second, f x - g x ∈ T'.W 3)
include hg low two

lemma compare_W (hx : x ∈ T.W i) : f x - g x ∈ T'.W (i+1) := by
  suffices T.W i ≤ (T'.W (i+1)).comap (f-g) from this hx
  clear hx
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i 1 with hi|hi
    · intro x hx
      suffices f x - g x ∈ T'.W 2 from T'.anti (by omega) this
      rw [T'.two]
      exact low _ (T.in_lie hx)
    rcases (show 2 ≤ i from hi).eq_or_lt with rfl|hi
    · rw [T.two]
      exact fun _ hx => two _ hx
    rw [T.split_le hi]
    intro t x hx y hy
    have p := T'.bracket (ih _ t.lt.1 hx) (hf.map_W hy)
    have q := T'.bracket (hg.map_W hx) (ih _ t.lt.2 hy)
    rw [add_right_comm _ 1,t.total] at p
    rw [← add_assoc,t.total] at q
    have r := add_mem p q
    simp only [LinearMap.sub_apply,map_sub,sub_add_sub_cancel] at r
    rwa [Submodule.mem_comap,LinearMap.sub_apply,hf.map_br,hg.map_br]

lemma compare_S (hx : x ∈ T.S i) : f x - g x ∈ T'.S (i+1) := by
  obtain ⟨_,hx⟩ := hx
  induction hx with
  | one => rw [hf.unit,hg.unit,sub_self]; exact zero_mem _
  | cons hx hy q =>
    have p := T'.hue.shade_mul (T'.hue.to_shade (hf.compare_W hg low two hx)) (hf.map_S ⟨_,hy⟩)
    have q' := T'.hue.shade_mul (T'.hue.to_shade (hg.map_W hx)) q
    rw [add_right_comm _ 1] at p
    rw [← add_assoc] at q'
    have r := add_mem p q'
    rw [sub_mul,mul_sub,sub_add_sub_cancel] at r
    rwa [hf.mul,hg.mul]
  | zero => simp
  | add _ _ p q =>
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem p q
  | smul _ _ p =>
    rw [map_smul,map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ p
  | weaken _ h _ p => exact T'.hue.shade_anti (Nat.succ_le_succ h) p

end Flows
end Naturality
end Tint

/-- With brackets alone in weight two, Lie weights agree exactly with length. -/
def clay : Tint a d where
  second := Submodule.map₂ br lie lie
  le_lie := Submodule.map₂_le.mpr fun _ hx _ hy => br_lie hx hy
  contains := fun {_ _} hx hy => Submodule.map₂_le.mp le_rfl _ hx _ hy

lemma bracket_length_two :
    lie ⊓ length 2 = (Submodule.map₂ br lie lie : Submodule ℚ R) := by

  apply le_antisymm
  · intro x hx
    change x ∈ clay.second
    rw [← clay.two]
    exact clay.from_length hx.2 hx.1
  · exact Submodule.map₂_le.mpr fun _ hx _ hy => ⟨br_lie hx hy,br_length (lie_one hx) (lie_one hy)⟩

lemma Tint.exact_length (T : Tint a d) (h : T.second ≤ length 2) (i) :
    T.W i = lie ⊓ length i := by
  refine le_antisymm (le_inf T.in_lie ?_) (fun _ hx => T.from_length hx.2 hx.1)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _|_|_|i
    · exact fun _ _ => trivial
    · exact fun _ hx => lie_one (T.in_lie hx)
    · rwa [T.two]
    rw [T.split_le (by omega)]
    intro t x hx y hy
    exact t.total ▸ br_length (ih _ t.lt.1 hx) (ih _ t.lt.2 hy)

lemma euler_one : euler (1:R) = 0 := by
  have h := euler_square (1:R)
  change euler (sandwich 1 1) = _ at h
  rw [sandwich_unit,two_smul] at h
  exact (add_eq_right).mp h.symm

abbrev ray (g : Arc a a) : R := euler (cls ℚ d g)

lemma ray_lie (g : Arc a a) : (ray g : R) ∈ lie := euler_lie _

lemma ray_lead (g : Arc a a) : ray g - (cls ℚ d g - 1) ∈ length 2 := by
  simpa only [ray,map_sub,euler_one,sub_zero] using euler_short (cls_sub_one g («R» := ℚ) (d := d))

/-- The class of a loop commutator through second weight. Travel order. -/
lemma ray_comm (T : Tint a d) (g h k : Arc a a)
    (hk : k.trans (h.trans g) = g.trans h) :
    ray k - br (ray g) (ray h) ∈ T.W 3 := by
  let c : Arc a a → R := cls ℚ d
  let b := br (c g - 1) (c h - 1)
  have hb : b ∈ length 2 := br_length (cls_sub_one g) (cls_sub_one h)
  have beq : c k - 1 = b * c (h.trans g).symm := by
    have eq : b = c (g.trans h) - c (h.trans g) := by
      simp only [b,c,br_apply,sub_mul,mul_sub,mul_one,one_mul,mul_def,comp_cls]
      abel
    rw [eq,← hk]
    dsimp only [c]
    rw [sub_mul,mul_def,mul_def,comp_cls,comp_cls,
      Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl,cls_refl]
  have p : c k - 1 - b ∈ length 3 := by
    rw [beq,← mul_one b, mul_assoc, ← mul_sub, one_mul]
    exact mul_length hb (cls_sub_one _)
  have hg := br_length (ray_lead (d := d) g) (cls_sub_one h)
  have hh := br_length (lie_one (ray_lie (d := d) g)) (ray_lead h)
  have q := add_mem hh hg
  rw [map_sub,map_sub br,LinearMap.sub_apply, sub_add_sub_cancel] at q
  change br (ray g) (ray h) - b ∈ length 3 at q
  have v := T.euler_length (sub_mem p q)
  rw [sub_sub_sub_cancel_right,map_sub,map_sub,euler_one,sub_zero,
    euler_eq (br_lie (ray_lie _) (ray_lie _))] at v
  exact v

section Free
variable {ι : Type*} (e : FreeGroup ι ≃* Loop a)
local notation "arc" i:arg => Loop.arc (e (FreeGroup.of i))

private lemma zero_first (f : R →ₗ[ℚ] ℚ)
    (hi : ∀ i, f (cls ℚ d (arc i)-1) = 0)
    (h : ∀ x ∈ length 2, f x = 0) :
    ∀ x ∈ length 1, f x = 0 := by
  rw [← order_iff_length]
  apply order_succ_of_generators _ (freeGen e)
  intro i
  rw [order_zero]
  intro p
  have a := h _ (mul_length (cls_sub_one (arc i)) (cls_sub_one p))
  rwa [mul_sub,mul_one,map_sub,hi,sub_zero,sub_mul,one_mul,map_sub,mul_def,comp_cls] at a

include e

/-- Free words dual step: the rank of products! Given a test in
degree \(n\), and one in degree 1, we can build a test in degree
\(1+n\) reading their tensor product on words (via discrete integration).
-/
lemma extend_word {n : ℕ} (hn : n+1 ≤ d)
    (b p : R →ₗ[ℚ] ℚ) (hb : ∀ x ∈ length 2, b x = 0)
    (hp : ∀ x ∈ length (n+1), p x = 0) :
    ∃ s : R →ₗ[ℚ] ℚ, (∀ x ∈ length (n+2), s x = 0) ∧
      ∀ x ∈ length 1, ∀ y ∈ length n, s (x*y) = b x * p y := by
  let p' := lift ℚ n _ ((order_iff_length _).mpr hp)
  let u i := cls ℚ d (arc i) - 1
  let read := Finsupp.lsum ℚ (fun i => b (u i) • p')
  let E := LinearEquiv.ofBijective _ (stepFamily_bijective ℚ n (.refl a) e)
  let s : R →ₗ[ℚ] ℚ := read ∘ₗ LinearMap.snd .. ∘ₗ E.symm.toLinearMap ∘ₗ trunc hn
  have hs x (hx : x ∈ length (n+2)) : s x = 0 := by
    simp [s,(mem_length_succ hn x).mp hx]
  have h i q : E.symm (trunc hn (u i * cls ℚ d q)) = (0,Finsupp.single i (cls ℚ n q)) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    simp [E,stepFamily,u,sub_mul,mul_def]
    rfl
  have step i : s ∘ₗ comp (u i) = b (u i) • p := by
    ext q
    change read (E.symm (trunc hn (u i * cls ℚ d q))).2 = _
    rw [h]
    simp [read,p']
  refine ⟨s,hs,fun x hx y hy => sub_eq_zero.mp
    (zero_first e (s ∘ₗ comp.flip y - b.smulRight (p y)) ?_ ?_ x hx)⟩
  · intro i
    exact sub_eq_zero.mpr (LinearMap.congr_fun (step i) y)
  · intro z hz
    change s (z*y) - b z * p y = 0
    rw [hb z hz,hs,zero_mul,sub_self]
    rw [add_comm]
    exact mul_length hz hy

end Free
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams
