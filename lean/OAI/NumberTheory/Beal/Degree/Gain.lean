module

public import OAI.NumberTheory.Beal.Degree.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Available scaled monomials. `pen` is the total penalty. -/
def Load [Fintype I] (M : Leg L X) (z : I → X → L.K) (pen : (I → ℕ) → ℝ) : Prop :=
  ∀ k, L.scl (pen k) • ∏ i, z i ^ k i ∈ M.space

namespace Load

variable [Fintype I] {M : Leg L X} {z : I → X → L.K} {pen : (I → ℕ) → ℝ}

theorem comap (h : Load M z pen) {Y : Type} (p : Y → X) :
    Load (M.comap p) (fun i => z i ∘ p) pen := by
  intro k
  refine Leg.mem_comap.mpr ⟨_,h k,?_⟩
  ext
  simp [Finset.prod_apply]

theorem translate (h : Load M z pen) (hm : Monotone pen) {E : Leg L X}
    (hc : E.Closed) {y : I → X → L.K} (hy : ∀ i, y i - z i ∈ E.space) :
    Load (M+E) y pen := by
  classical
  intro k
  let b i (m : Fin (k i + 1)) := (y i - z i) ^ (k i - m.val) * (k i).choose m.val
  have e i : y i ^ k i = ∑ m : Fin (k i + 1), z i ^ m.val * b i m := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using
      add_pow (z i) (y i - z i) (k i)
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul
    (L.shrink_scl (hm (show (fun i => (m i).val) ≤ k from
      fun i => Nat.lt_succ_iff.mp (m i).isLt)) (h _)) ?_
  exact hc.subring.prod_mem (fun i _ => hc.mul_mem (hc.pow_mem (hy i) _) (natCast_mem hc.subring _))

end Load

def net [Fintype I] (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) (k : I → ℕ) : ℝ :=
  (∑ i, (k i:ℝ) * s i j) - g j k

theorem load_net [Fintype I] (M : Leg L X) (z : I → X → L.K)
    (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) :
    Load M z (net s g j) ↔
    ∀ k, L.scl (-g j k) • ∏ i, (L.scl (s i j) • z i) ^ k i ∈ M.space := by
  refine forall_congr' fun k => ?_
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl (net s g j k)) =
      L.av (L.scl (-g j k) * ∏ i, L.scl (s i j) ^ k i) := by
    simp [net, sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib, exp_add, exp_sum,
      ← exp_nat_mul]
  exact ⟨L.shrink h.ge, L.shrink h.le⟩

theorem tap_pi (L : PriceModel) {Y : I → Type} [Fintype I] [∀ i, Finite (Y i)] (d : Plane) :
    ∑ i, tap L d (fun x : ∀ i, Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext (fun _ _ _ =>
    ⟨fun h ha => funext fun i => h i ha, fun h i ha => congrFun (h ha) i⟩))

namespace Scene

variable (C : Scene L X I J)

/-- All the lifts: error coordinatewise at most `exp (-q)`. -/
def Near (q : ℝ) (w : Data L X I n) : Prop :=
  ∀ x i r, L.av (w x i r - C.z i (x r)) ≤ exp (-q)

def err (w : Data L X I n) (r : Fin n) (i : I) : (Fin n → X) → L.K :=
  fun x => w x i r - C.z i (x r)

variable [Finite X]

theorem copies_base (n : ℕ) :
    copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]

variable [Fintype I]

def plus (M : Leg L X) (w : Data L X I n) : Leg L (Fin n → X) :=
  copiesLeg M n + ∑ r, ∑ i, Leg.power L (C.err w r i)

variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}

def factor (L : PriceModel) (g : J → (I → ℕ) → ℝ)
    (j : J) (k : Fin n → I → ℕ) : L.Kˣ :=
  ∏ r, Units.mk0 (L.scl (-g j (k r))) (L.scl_ne_zero _)

theorem Near.mem_plus (hw : C.Near q w) (hq : 0 < q) (j : J) (M : Leg L X)
    (h : Load M C.z (net s g j)) (hm : Monotone (net s g j))
    (k : Fin n → I → ℕ) :
    (fun x => (factor L g j k : L.K) * entry s j w k x) ∈ (C.plus M w).space := by
  let obs (r : Fin n) (i : I) : (Fin n → X) → L.K := fun x => w x i r
  have e : (fun x => (factor L g j k : L.K) * entry s j w k x) =
      ∏ r, L.scl (-g j (k r)) • ∏ i, (L.scl (s i j) • obs r i) ^ k r i := by
    ext
    simp [factor, entry, obs, Finset.prod_apply, Finset.prod_mul_distrib]
  rw [e, plus, copiesLeg, ← Finset.sum_add_distrib]
  refine Leg.prod_mem_sum _ (fun r _ => (load_net _ _ _ _ _).mp ?_ (k r))
  apply (h.comap _).translate hm (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  intro i
  have hl : Leg.power L (C.err w r i) ≤ ∑ i, Leg.power L (C.err w r i) :=
    Finset.single_le_sum (fun i _ => Leg.nonneg (Leg.power L (C.err w r i))) (Finset.mem_univ i)
  exact hl (Leg.mem_power fun x => (hw x i r).trans (by simpa using hq.le))

open Matrix

variable [Fintype J]

/-- Lift error budget per copy. -/
def budget (I : Type) [Fintype I] (d : Plane) (h : J → Plane) (q : ℝ) : ℝ :=
  ∑ j, ∑ _ : I, boseCost (dist d (h j)) q

variable [Costs] [Nonempty X]

theorem Near.plus_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
      n * ((C.body M).ord + budget I C.d C.h q) := by
  let T := tap L C.d (id : (Fin n → X) → _)
  have he : (T + ∑ j, ∑ r, ∑ i, (Leg.power L (C.err w r i)).atSite (C.h j)).FrameLE
      T (∑ j, ∑ _ : Fin n, ∑ _ : I, boseCost (dist C.d (C.h j)) q) := by
    refine frameLE_pay_sum _ _ fun j _ => frameLE_pay_sum _ _ fun r _ =>
      frameLE_pay_sum _ _ fun i _ =>
      wire_power (fun _ _ e => congrArg _ e) hq (fun x => hw x i r) _ _
  let B := copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)
  have hT : B + T = B := by
    unfold B T
    rw [C.copies_base, add_right_comm, add_assoc (copies C.c n), tap_add_self]
  have h := he id B ((C.copies_sep n).add_right _)
  rw [comap_id, comap_id, ← add_assoc, hT] at h
  simp only [plus, Leg.atSite_add, Leg.place_sum, Finset.sum_add_distrib]
  rw [← add_assoc, mul_add, ← C.ord_copies]
  simpa [B, budget, Finset.mul_sum] using h

variable [DecidableEq I]

def mat (L : PriceModel) (g : J → (I → ℕ) → ℝ) (n : ℕ) (d : J → I → ℕ) (j : J) :
    GL (Keys n (d j)) L.K :=
  dia (fun m => factor L g j (parts m))

theorem Near.val_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X)
    (h : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j))
    (d : J → I → ℕ) :
    (C.stage n).val ((block s d w).act (mat L g n d)) ≤
      ↑(n * ((C.body M).ord + budget I C.d C.h q)) := by
  apply le_trans _ (WithBot.coe_le_coe.mpr (hw.plus_bound hq M))
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  unfold mat
  simp only [Lines.act_dia]
  exact hw.mem_plus hq j _ (h j) (hm j) (parts m)

end Scene
end OAI.NumberTheory.Beal.Degree
