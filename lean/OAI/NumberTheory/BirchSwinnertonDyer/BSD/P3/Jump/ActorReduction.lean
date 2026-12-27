module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorBasic

/-!
# The p-quotient and rank cost of powering

Suppose our object is killed by p^n. For commuting operators, the distance of large
Frobenius powers is bounded by n times the distance downstairs. To see
this, write the difference of powers as a product, with n geometric-series
factors `harp` whose reduced ranks are bounded by the reduced difference
rank. By `cost` we may peel a factor at that cost and advance one power
of p.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] {X Y : C} {u : Pitch}

/-- A realization of Y = X/p. -/
structure Reduction (p : Nat.Primes) (X Y : C) where
  drop : X ⟶ Y
  drop_surj : Function.Surjective (ap drop)
  drop_kernel : kernelSubobject drop = reach (p : End X)

namespace Reduction

variable (c : Reduction p X Y)

lemma exists_reduction (p : Nat.Primes) (X : C) :
    ∃ Y, Nonempty (Reduction p X Y) := by
  let S := reach (p : End X)
  exact ⟨_, ⟨⟨S.proj, (FM.epi_iff_surjective _).mp inferInstance, by rw [← Subobject.pull_bot, Subobject.pull_proj_bot]⟩⟩⟩

instance : Epi c.drop := (FM.epi_iff_surjective _).mpr c.drop_surj

lemma drop_desc (a : End X) :
    ∃ b, Links c.drop a b := by
  let f := ap c.drop
  have h {x y} (e : f x = f y) : f (a ❯ x) = f (a ❯ y) := by
    rw [← sub_eq_zero,← map_sub] at *
    rw [← map_sub (act _)]
    rw [show f = ap _ from rfl, ← mem_kernelSubobject,c.drop_kernel] at *
    exact Sends.reach_of_comm ((Nat.cast_commute _ _).symm) e
  let r := fun y z => ∃ x, f x = y ∧ f (a ❯ x) = z
  have hex (y) : ∃! z, r y z := by
    obtain ⟨x,rfl⟩ := c.drop_surj y
    refine ⟨_,⟨x,rfl,rfl⟩,?_⟩
    rintro _ ⟨x',e,rfl⟩;exact h e
  obtain ⟨b,hb⟩ := exists_end r hex
    (by
      rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact ⟨x+y,map_add ..,by simp⟩)
    (by rintro _ _ ⟨x,rfl,rfl⟩ z; exact ⟨z • x,map_smul ..,by simp⟩)
  exact ⟨b,fun x => (hex (f x)).unique ⟨x,rfl,rfl⟩ (hb _)⟩

lemma drop_unique {a b b'} (h : Links c.drop a b) (h' : Links c.drop a b') :
    b = b' := by
  refine act_ext fun y => ?_
  obtain ⟨x,rfl⟩ := c.drop_surj y
  rw [← h,← h']


def rho : End X →+* End Y where
  toFun a := (c.drop_desc a).choose
  map_zero' := c.drop_unique (c.drop_desc 0).choose_spec .zero
  map_one' := c.drop_unique (c.drop_desc 1).choose_spec .one
  map_add' a b := c.drop_unique (c.drop_desc _).choose_spec
    ((c.drop_desc a).choose_spec.add (c.drop_desc b).choose_spec)
  map_mul' a b := c.drop_unique (c.drop_desc _).choose_spec
    ((c.drop_desc a).choose_spec.mul (c.drop_desc b).choose_spec)

lemma rho_links (a) : Links c.drop a (c.rho a) := (c.drop_desc _).choose_spec

lemma rho_eq {a b} (h : Links c.drop a b) : c.rho a = b :=
  c.drop_unique (c.rho_links _) h

include c in
lemma hp : (p : End Y) = 0 := by
  rw [← map_natCast c.rho]
  apply c.rho_eq
  intro x
  rw [zero_act, ← mem_kernelSubobject, c.drop_kernel]
  exact act_mem_reach ..

variable [Length C]

lemma norm_rho (a) : ‖c.rho a‖ = rk (a.coeHom ≫ c.drop) := by
  rw [links_square.mp (c.rho_links a),rk_epi_comp];rfl

lemma continuous_rho : Continuous c.rho := by
  refine (show LipschitzWith 1 c.rho from LipschitzWith.of_dist_le_mul ?_).continuous
  intro x y
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul,← map_sub,c.norm_rho] using!
    rk_comp_le_left (x-y).coeHom c.drop


lemma cost (a b) :
    ‖a*b‖ ≤ ‖c.rho b‖ + ‖a * (p : End X)‖ := by
  rw [c.norm_rho]
  change rk (b.coeHom ≫ a.coeHom) ≤ _ + rk ((p : End X).coeHom ≫ a.coeHom)
  rw [rk_comp_eq_dirDist,rk_comp_eq_dirDist,rk_comp_eq_dirDist,c.drop_kernel]
  exact dirDist_triangle ..

def harp {R : Type*} [Ring R] (a b : R) (n : ℕ) :=
  ∑ i ∈ Finset.range n, a^i * b^(n-1-i)

lemma map_harp {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (a b : R) (n) :
    φ (harp a b n) = harp (φ a) (φ b) n := by simp [harp]

lemma harp_eq {R : Type*} [Ring R] {a b : R} (h : Commute a b)
    {n : ℕ} (hn : (n : R) = 0) :
    harp a b n = (a - b) * ∑ i ∈ Finset.range n, harp a b i * b^(n-1-i) := by
  have hg (i) : (a-b)*harp a b i = a^i-b^i := h.mul_geom_sum₂ i
  rw [Finset.mul_sum]
  simp only [←mul_assoc,hg,sub_mul,Finset.sum_sub_distrib]
  have he : ∀ i ∈ Finset.range n, b^i * b^(n-1-i) = b^(n-1) :=
    fun i hi => by rw [← pow_add,Nat.add_sub_of_le (by simp at hi; omega)]
  rw [Finset.sum_congr rfl he]
  simp [harp,nsmul_eq_mul,hn]

lemma rank_mul (a b : End X) : ‖a*b‖ ≤ ‖a‖ := rk_comp_le_right b.coeHom a.coeHom

lemma harp_norm {a b : End X} (h : Commute a b)
    {n : ℕ} (hn : (n : End X) = 0) : ‖harp a b n‖ ≤ ‖a-b‖ := by
  rw [harp_eq h hn]; exact rank_mul ..

lemma rank_pow_sub {a b : End X} (h : Commute a b) (k : ℕ) : ‖a^k-b^k‖ ≤ ‖a-b‖ := by
  rw [← h.mul_geom_sum₂]; exact rank_mul ..

private lemma power_aux {a b : End X} (h : Commute a b) {m k : ℕ} (le : m ≤ k)
    (d : End X) (hd : d * p^m = 0) :
    ‖d * (a^(p^k : ℕ) - b^(p^k : ℕ))‖ ≤ m * dist (c.rho a) (c.rho b) := by
  induction m generalizing k d with
  | zero =>
    simp at hd
    simp [hd]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      let q := (p^k : ℕ)
      have he : _ * harp (a^q) (b^q) p = _ := (h.pow_pow q q).mul_geom_sum₂ p
      rw [pow_succ, pow_mul,pow_mul,← he,← mul_assoc]
      refine (c.cost _ _).trans ?_

      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*_)]
      apply add_le_add
      · rw [map_harp,map_pow,map_pow,dist_eq_norm]
        have hu := h.map c.rho
        exact (harp_norm (hu.pow_pow q q) c.hp).trans (rank_pow_sub hu q)
      · rw [mul_assoc, ← (Nat.cast_commute _ _).eq, ← mul_assoc]
        exact ih (Nat.le_of_succ_le_succ le) _ (by rwa [mul_assoc,← pow_succ'])

lemma power_bound {n : ℕ} (hp : (p : End X)^n = 0)
    {a b : End X} (h : Commute a b) {k : ℕ} (le : n ≤ k) :
    dist (a^(p^k : ℕ)) (b^(p^k : ℕ)) ≤ n * dist (c.rho a) (c.rho b) := by
  rw [dist_eq_norm]
  simpa using c.power_aux h le 1 (by rw [one_mul,hp])

end Reduction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
