module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Spot.Pole
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Principal parts and scalar patching
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField Filter

namespace Spot

variable {q : Nat.Primes}

/-- Principal part projection at one spot. -/
structure Projection (i : Spot q) where
  p : B q → G q
  lip : LipschitzWith 1 p
  zero : p 0 = 0
  here (x : B q) : (x : ProbeField q) - i.shift (p x) ∈ D q
  away (x) (j : Spot q) : j ≠ i → j.shift (p x) ∈ D q
  rat (x : B q) : (x : ProbeField q) ∈ E q → (p x : ProbeField q) ∈ F q

private lemma lip_extend {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompleteSpace Z] {e : X → Y} (he : Isometry e) (hd : DenseRange e)
    {f : X → Z} (hf : LipschitzWith 1 f) :
    ∃ p : Y → Z, LipschitzWith 1 p ∧ ∀ x, p (e x) = f x := by
  obtain ⟨p,hp,ep⟩ : ∃ p : Y → Z, Continuous p ∧ ∀ x, p (e x) = f x :=
    ⟨_, (uniformContinuous_uniformly_extend he.isUniformInducing hd hf.uniformContinuous).continuous,
      uniformly_extend_of_ind he.isUniformInducing hd hf.uniformContinuous⟩
  refine ⟨p,LipschitzWith.of_dist_le_mul ?_,ep⟩
  refine hd.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x y; rw [ep,ep,he.dist_eq]; exact hf.dist_le_mul x y

instance (i : Spot q) : Nonempty (Projection i) := by
  obtain ⟨f,hf,lip,z⟩ := i.select
  let e : E q → B q := fun x => ⟨x,EB x.property⟩
  have hd : DenseRange e := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x,hx,h⟩ := closure_approx (E q) y.property hε
    exact ⟨_,⟨⟨x,hx⟩,rfl⟩, (dist_eq_norm _ _).trans_lt h⟩
  let f' : E q → G q := fun x => ⟨f x, FG (hf x).mem⟩
  obtain ⟨p,hp,ep⟩ := lip_extend (e := e) (fun _ _ => rfl) hd (show LipschitzWith 1 f' from lip)
  have c (j : Spot q) : Continuous (fun x => j.shift (p x)) :=
    j.shift_steady.isometry.continuous.comp hp.continuous
  refine ⟨⟨p,hp,(ep 0).trans (Subtype.ext z),?_,?_,?_⟩⟩
  · intro x
    refine hd.induction_on x ((closedD q).preimage (continuous_subtype_val.sub (c i))) ?_
    intro a; rw [ep]; exact (hf a).here
  · intro x j ne
    refine hd.induction_on x ((closedD q).preimage (c j)) ?_
    intro a; rw [ep]; exact (hf a).away j ne
  · intro x hx
    rw [show x = e ⟨x,hx⟩ from rfl, ep]; exact (hf _).mem

def proj (i : Spot q) : Projection i := Classical.ofNonempty

end Spot

namespace ProbeField

variable {q : Nat.Primes} (S : Finset (Spot q))

/-- Project out a finite set of principal parts. -/
def correct (x : Spot q → B q) : G q :=
  ∑ i ∈ S, i.proj.p (x i)

variable {x y : Spot q → B q} {r : ℝ}

lemma correct_val (x : Spot q → B q) :
    (correct S x : ProbeField q) = ∑ i ∈ S, (i.proj.p (x i) : ProbeField q) :=
  map_sum (G q).subtype _ _

lemma correct_sub (hr : 0 ≤ r) (h : ∀ i ∈ S, ‖x i - y i‖ ≤ r) :
    ‖correct S x - correct S y‖ ≤ r := by
  rw [correct,correct,← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ (fun a => ‖a‖ ≤ r) (fun _ _ => NA.add)
    (by simpa) (fun i hi => le_trans ?_ (h i hi))
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using i.proj.lip.dist_le_mul (x i) (y i)

lemma correct_le (hr : 0 ≤ r) (h : ∀ i ∈ S, ‖x i‖ ≤ r) :
    ‖correct S x‖ ≤ r := by
  have z : correct S (fun _ => 0) = 0 := Finset.sum_eq_zero fun _ _ => Spot.Projection.zero _
  rw [← sub_zero (correct S x),← z]; exact correct_sub S hr (by simpa)

lemma correct_rat (h : ∀ i ∈ S, (x i : ProbeField q) ∈ E q) :
    (correct S x : ProbeField q) ∈ F q := by
  rw [correct_val]; exact sum_mem fun i hi => i.proj.rat _ (h i hi)

lemma correct_away (x : Spot q → B q) {i} (hi : i ∉ S) :
    i.shift (correct S x) ∈ D q := by
  rw [correct_val,map_sum]
  exact sum_mem fun j hj => j.proj.away _ i (fun e => hi (e.symm ▸ hj))

lemma correct_here (x : Spot q → B q) {i} (hi : i ∈ S) :
    (x i : ProbeField q) - i.shift (correct S x) ∈ D q := by
  classical
  rw [correct_val, ← Finset.add_sum_erase _ _ hi, map_add, ← sub_sub,
    ← correct_val (S.erase i) x]
  exact sub_mem (i.proj.here _) (correct_away _ _ (Finset.notMem_erase _ _))


lemma exceptions {α : Type} {P : α → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset α, ∀ i ∉ s, P i :=
  let f : ({i | P i}ᶜ).Finite := h
  ⟨f.toFinset,fun _ hi => by_contra fun hn => hi (f.mem_toFinset.mpr hn)⟩

lemma clear_scalar {a : ProbeField q} (ha : a ∈ G q)
    (h : ∀ i : Spot q, i.shift a ∈ E q)
    (g : ∀ᶠ i : Spot q in cofinite, i.shift a ∈ D q) :
    ∃ b ∈ F q, ‖b‖ ≤ ‖a‖ ∧ ∀ i : Spot q, i.shift (a-b) ∈ D q := by
  obtain ⟨S,hS⟩ := exceptions g
  let x : Spot q → B q := fun i => ⟨i.shift a, EB (h i)⟩
  refine ⟨correct S x,correct_rat S (fun i _ => h i),
    correct_le S (norm_nonneg _) (fun i _ => (i.shift_steady _ ha).le),?_⟩
  intro i; rw [map_sub]
  by_cases hi : i ∈ S
  · exact correct_here S x hi
  exact sub_mem (hS i hi) (correct_away S x hi)

lemma regular_G {a : ProbeField q} (ha : a ∈ G q)
    (h : ∀ i : Spot q, i.shift a ∈ D q) : a ∈ constants q := by
  apply (closed_const q).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,e⟩ := closure_approx _ ha hε
  obtain ⟨b,hb,hbb,hreg⟩ := clear_scalar (sub_mem ha (FG hy))
    (fun i => by rw [map_sub]; exact sub_mem (DE (h i)) (FE (i.shiftF.to hy)))
    ((Spot.eventual_D hy).mono fun i hi => by rw [map_sub]; exact sub_mem (h i) hi)
  refine ⟨y+b,regular_F (add_mem hy hb) (fun i => ?_),?_⟩
  · rw [← sub_sub_cancel a (y+b),← sub_sub]
    rw [map_sub]
    exact sub_mem (h i) (hreg i)
  rw [dist_eq_norm,← sub_sub]
  exact NA.sub_lt e (hbb.trans_lt e)

lemma patch_scalar {a : ProbeField q} (ha : a ∈ G q)
    (h : ∀ i : Spot q, i.shift a ∈ E q)
    (g : ∀ᶠ i : Spot q in cofinite, i.shift a ∈ D q) :
    a ∈ F q :=
  let ⟨b,hb,_,hr⟩ := clear_scalar ha h g
  sub_add_cancel a b ▸ add_mem (constants_F (regular_G (sub_mem ha (FG hb)) hr)) hb

/-- Principal-part Banach solver. -/
lemma solve_principal {J : Type} [Fintype J] (hr : 0 ≤ r)
    (δ : (J → G q) → Spot q → J → B q)
    (small : ∀ i j, ‖δ 0 i j‖ ≤ r)
    (contracts : ∀ x y i j, ‖δ x i j - δ y i j‖ ≤ (1/2 : ℝ) * ‖x-y‖)
    (finite : ∀ᶠ i : Spot q in cofinite, ∀ x j, δ x i j = 0) :
    ∃ x : J → G q, ‖x‖ ≤ r ∧ ∀ i : Spot q, ∀ j, i.shift (x j) + δ x i j ∈ D q := by
  obtain ⟨S,hS⟩ := exceptions finite
  let f : (J → G q) → J → G q := fun x j => -correct S (fun i => δ x i j)
  have h (x y) : ‖f x - f y‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_)
    simp only [f,Pi.sub_apply,neg_sub_neg]
    rw [norm_sub_rev]
    exact correct_sub S (by positivity) (fun i _ => contracts x y i j)
  have hf : ContractingWith ⟨1/2,by norm_num⟩ f :=
    ⟨show (1/2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul (fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact h x y)⟩
  let x := hf.fixedPoint f
  have e : f x = x := hf.fixedPoint_isFixedPt
  refine ⟨x,?_,?_⟩
  · have hz : ‖f 0‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg hr).mpr (fun j => by
        rw [show f 0 j = -_ from rfl,norm_neg]
        exact correct_le S hr (fun i _ => small i j))
    by_contra! hl
    have hh := h x 0
    rw [sub_zero,e] at hh
    suffices ‖x‖ ≤ max (1/2 * ‖x‖) r from
      this.not_gt (max_lt (by linarith) hl)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j => ?_)
    rw [← sub_add_cancel (x j) (f 0 j)]
    exact NA.add ((norm_le_pi_norm (x-f 0) j).trans (hh.trans (le_max_left _ _)))
      ((norm_le_pi_norm (f 0) j).trans (hz.trans (le_max_right _ _)))
  · intro i j
    rw [← congrFun e j]
    let y := fun i => δ x i j
    change i.shift (-(correct S y : ProbeField q)) + y i ∈ D q
    rw [map_neg,neg_add_eq_sub]
    by_cases hi : i ∈ S
    · exact correct_here S y hi
    rw [show y i = 0 from hS i hi x j]
    exact sub_mem (show (0 : ProbeField q) ∈ D q from zero_mem _) (correct_away S y hi)

end ProbeField
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
