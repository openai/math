module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace.SobIntRaw
import Mathlib.Topology.MetricSpace.Contracting

-- internal

/-!
# Raw spaces: bounds, contraction, products
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace

set_option autoImplicit false
open Filter Topology

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (S : RawSpace E) (T : RawSpace F) {x y z : E} {r s : ℝ}

theorem sub_le (hx : S.Has x) (hy : S.Has y) :
    S.size (x - y) ≤ S.size x + S.size y := by
  rw [sub_eq_add_neg, ← S.size_neg hy]
  exact S.add_le hx (S.neg hy)

theorem triangle (hx : S.Has x) (hy : S.Has y) (hz : S.Has z) :
    S.size (x - z) ≤ S.size (x - y) + S.size (y - z) :=
  sub_add_sub_cancel x y z ▸ S.add_le (S.sub hx hy) (S.sub hy hz)

theorem size_sub_comm (hx : S.Has x) (hy : S.Has y) :
    S.size (x - y) = S.size (y - x) := by
  simpa only [neg_sub] using S.size_neg (S.sub hy hx)

theorem size_le_of_sub (hx : S.Has x) (hy : S.Has y) :
    S.size x ≤ S.size y + S.size (x - y) := by
  simpa only [add_sub_cancel] using S.add_le hy (S.sub hx hy)

/-- Raw size bound including membership. -/
structure Bd (r : ℝ) (x : E) : Prop where
  has : S.Has x
  le : S.size x ≤ r

theorem bd_zero : S.Bd 0 0 := ⟨S.zero, le_of_eq S.size_zero⟩

theorem bd_size (hx : S.Has x) : S.Bd (S.size x) x := ⟨hx, le_rfl⟩

namespace Bd
variable {S}

theorem mono (h : S.Bd r x) (hrs : r ≤ s) : S.Bd s x := ⟨h.has, h.le.trans hrs⟩

theorem nonneg (h : S.Bd r x) : 0 ≤ r := (S.nonneg h.has).trans h.le

theorem add (hx : S.Bd r x) (hy : S.Bd s y) : S.Bd (r + s) (x + y) :=
  ⟨S.add hx.has hy.has, (S.add_le hx.has hy.has).trans (add_le_add hx.le hy.le)⟩

theorem neg (h : S.Bd r x) : S.Bd r (-x) :=
  ⟨S.neg h.has, (S.size_neg h.has).le.trans h.le⟩

theorem sub (hx : S.Bd r x) (hy : S.Bd s y) : S.Bd (r + s) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem smul (h : S.Bd r x) (c : ℝ) : S.Bd (|c| * r) (c • x) :=
  ⟨S.smul c h.has, (S.size_smul c h.has).le.trans
    (mul_le_mul_of_nonneg_left h.le (abs_nonneg _))⟩

theorem sum {ι : Type*} {a : Finset ι} {r : ι → ℝ} {f : ι → E}
    (hf : ∀ i ∈ a, S.Bd (r i) (f i)) :
    S.Bd (∑ i ∈ a, r i) (∑ i ∈ a, f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using S.bd_zero
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf _ (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Bd

/-- Solve a contraction on a raw-space ball in the ambient variables. -/
theorem contract [S.Sep] [S.Complete] (f : E → E) {r : ℝ}
    (hf : S.Bd (r/2) (f 0))
    (hc : ∀ x, S.Bd r x → ∀ y, S.Bd r y →
      S.Bd (S.size (x-y)/2) (f x - f y)) :
    ∃ x, S.Bd r x ∧ f x = x := /-impl-/ by
  have h0 := S.bd_zero.mono ((add_nonneg hf.nonneg hf.nonneg).trans_eq (add_halves r))
  have hm x (hx : S.Bd r x) : S.Bd r (f x) := by
    have h := (hc x hx 0 h0).add hf
    rw [sub_zero, sub_add_cancel] at h
    have he := div_le_div_of_nonneg_right hx.le zero_le_two
    exact h.mono ((add_le_add_left he _).trans_eq (add_halves r))
  let U := {y : S.El | ‖y‖ ≤ r}
  have hy (y : U) : S.Bd r y.val.val := ⟨y.val.has, y.2⟩
  let g (y : U) : U := ⟨⟨_, (hm _ (hy y)).has⟩, (hm _ (hy y)).le⟩
  have : CompleteSpace U := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : Nonempty U := ⟨⟨0, h0.le⟩⟩
  have hg : ContractingWith ⟨1/2, by norm_num⟩ g := by
    refine ⟨show (1/2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, S.dist_eq, S.dist_eq]
    change _ ≤ 1/2 * _
    exact (hc _ (hy x) _ (hy y)).le.trans_eq (one_div_mul_eq_div ..).symm
  exact ⟨_, hy _, congrArg (fun x : U => x.val.val) hg.fixedPoint_isFixedPt⟩

section prod

/-- Product with sum size. -/
def prod : RawSpace (E × F) where
  Has p := S.Has p.1 ∧ T.Has p.2
  size p := S.size p.1 + T.size p.2
  zero := ⟨S.zero, T.zero⟩
  add hp hq := ⟨S.add hp.1 hq.1, T.add hp.2 hq.2⟩
  smul c _ hp := ⟨S.smul c hp.1, T.smul c hp.2⟩
  nonneg hp := add_nonneg (S.nonneg hp.1) (T.nonneg hp.2)
  add_le hp hq := (add_le_add (S.add_le hp.1 hq.1)
    (T.add_le hp.2 hq.2)).trans_eq (add_add_add_comm ..)
  size_smul c p hp := by
    rw [Prod.smul_fst, Prod.smul_snd, S.size_smul c hp.1, T.size_smul c hp.2, mul_add]

theorem prod_size (p) : (S.prod T).size p = S.size p.1 + T.size p.2 := rfl

theorem size_fst {p} (hp : (S.prod T).Has p) :
    S.size p.1 ≤ (S.prod T).size p := le_add_of_nonneg_right (T.nonneg hp.2)

theorem size_snd {p} (hp : (S.prod T).Has p) :
    T.size p.2 ≤ (S.prod T).size p := le_add_of_nonneg_left (S.nonneg hp.1)

variable {S T}

theorem Bd.fst {p} (h : (S.prod T).Bd r p) : S.Bd r p.1 :=
  ⟨h.has.1, (S.size_fst T h.has).trans h.le⟩

theorem Bd.snd {p} (h : (S.prod T).Bd r p) : T.Bd r p.2 :=
  ⟨h.has.2, (S.size_snd T h.has).trans h.le⟩

theorem Bd.prod {y : F} (hx : S.Bd r x) (hy : T.Bd s y) :
    (S.prod T).Bd (r + s) (x, y) :=
  ⟨⟨hx.has, hy.has⟩, add_le_add hx.le hy.le⟩

instance [S.Sep] [T.Sep] : (S.prod T).Sep where
  eq_zero {p} hp h := by
    rw [prod_size, add_eq_zero_iff_of_nonneg (S.nonneg hp.1) (T.nonneg hp.2)] at h
    exact Prod.ext (Sep.eq_zero hp.1 h.1) (Sep.eq_zero hp.2 h.2)

instance [S.Complete] [T.Complete] : (S.prod T).Complete where
  limit {p} hp hc := by
    obtain ⟨x, hx, tx⟩ := Complete.limit (fun i => (hp i).1) (fun ε he => (hc ε he).imp
      fun _ h i hi j hj => (S.size_fst T ((S.prod T).sub (hp i) (hp j))).trans_lt (h i hi j hj))
    obtain ⟨y, hy, ty⟩ := Complete.limit (fun i => (hp i).2) (fun ε he => (hc ε he).imp
      fun _ h i hi j hj => (S.size_snd T ((S.prod T).sub (hp i) (hp j))).trans_lt (h i hi j hj))
    have t := Tendsto.add tx ty
    rw [add_zero] at t
    exact ⟨(x, y), ⟨hx, hy⟩, t⟩

end prod

section pi

variable (ι : Type) [Fintype ι]

/-- Finite power with sum size. -/
def pi : RawSpace (ι → E) where
  Has f := ∀ i, S.Has (f i)
  size f := ∑ i, S.size (f i)
  zero _ := S.zero
  add hf hg i := S.add (hf i) (hg i)
  smul c _ hf i := S.smul c (hf i)
  nonneg hf := Finset.sum_nonneg fun i _ => S.nonneg (hf i)
  add_le hf hg := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => S.add_le (hf i) (hg i)
  size_smul c _ hf := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => S.size_smul c (hf i)

variable {ι}

theorem pi_size (f) : (S.pi ι).size f = ∑ i, S.size (f i) := rfl

theorem size_apply {f} (hf : (S.pi ι).Has f) (i) :
    S.size (f i) ≤ (S.pi ι).size f :=
  Finset.single_le_sum (fun j _ => S.nonneg (hf j)) (Finset.mem_univ i)

variable {S}

theorem Bd.apply {f} (hf : (S.pi ι).Bd r f) (i) : S.Bd r (f i) :=
  ⟨hf.has i, (S.size_apply hf.has i).trans hf.le⟩

theorem Bd.pi {f} {r : ι → ℝ} (hf : ∀ i, S.Bd (r i) (f i)) :
    (S.pi ι).Bd (∑ i, r i) f :=
  ⟨fun i => (hf i).has, Finset.sum_le_sum fun i _ => (hf i).le⟩

instance [S.Sep] : (S.pi ι).Sep where
  eq_zero hf h := funext fun i =>
    Sep.eq_zero (hf i) (((S.size_apply hf i).trans_eq h).antisymm (S.nonneg (hf i)))

instance [S.Complete] : (S.pi ι).Complete where
  limit {p} hp hc := by
    choose x hx tx using fun k => Complete.limit (fun i => hp i k) (fun ε he => (hc ε he).imp
      fun _ h i hi j hj => (S.size_apply ((S.pi ι).sub (hp i) (hp j)) k).trans_lt (h i hi j hj))
    have t := tendsto_finsetSum Finset.univ fun k _ => tx k
    rw [Finset.sum_const_zero] at t
    exact ⟨x, hx, t⟩

end pi

section rescale

/-- Multiply the size by a positive constant. -/
def rescale (hr : 0 < r) : RawSpace E where
  Has := S.Has
  size x := r * S.size x
  zero := S.zero
  add := S.add
  smul := S.smul
  nonneg hx := mul_nonneg hr.le (S.nonneg hx)
  add_le hx hy := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (S.add_le hx hy) hr.le
  size_smul c _ hx := by
    rw [S.size_smul c hx, mul_left_comm]

variable (hr : 0 < r)

theorem rescale_size (x) : (S.rescale hr).size x = r * S.size x := rfl

instance [S.Sep] : (S.rescale hr).Sep where
  eq_zero hx h := Sep.eq_zero (S := S) hx ((mul_eq_zero.mp h).resolve_left hr.ne')

instance [S.Complete] : (S.rescale hr).Complete where
  limit {p} hp hc := by
    obtain ⟨x, hx, tx⟩ := Complete.limit (S := S) hp (fun ε he => (hc _ (mul_pos hr he)).imp
      fun _ h i hi j hj => (mul_lt_mul_iff_right₀ hr).mp (h i hi j hj))
    have t := Tendsto.const_mul r tx
    rw [mul_zero] at t
    exact ⟨x, hx, t⟩

end rescale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RawSpace
