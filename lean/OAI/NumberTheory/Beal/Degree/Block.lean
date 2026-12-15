module

import OAI.NumberTheory.Beal.Gauss.Power
public import OAI.NumberTheory.Beal.Degree.Tensor
public import OAI.NumberTheory.Beal.Degree.PowerBody
public import OAI.NumberTheory.Beal.Degree.Action
public import OAI.NumberTheory.Beal.Degree.LegSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Cone Body Real

/-- Fixed one-copy scene. The context normally includes the rear. -/
structure Scene (L : PriceModel) (X I J : Type) where
  c : Body L X
  h : J → Plane
  z : I → X → L.K
  d : Plane
  int : ∀ i x, L.av (z i x) ≤ 1

variable {L : PriceModel} {X I J : Type} {n : ℕ}

def copies (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ r, b.comap (fun x => x r)

def copiesLeg (M : Leg L X) (n : ℕ) : Leg L (Fin n → X) :=
  ∑ r, M.comap (fun x => x r)

abbrev Data (L : PriceModel) (X I : Type) (n : ℕ) :=
  (Fin n → X) → I → Fin n → L.K

namespace Scene
variable [Finite X] (C : Scene L X I J)

def base : Body L X := C.c + tap L C.d id

theorem sep_base : C.base.Sep := (sep_tap _).add_left _

def stage (n : ℕ) : Stage L (Fin n → X) J :=
  ⟨Fam.tpi (fun r => C.base.out.comap (fun x => x r)), C.h⟩

theorem stage_gen (n : ℕ) : (copies C.base n).Gen (C.stage n).c :=
  gen_sum fun _ => C.base.out_gen.comap _

theorem copies_sep (n : ℕ) : (copies C.base n).Sep :=
  sep_pi fun _ => C.sep_base

def data (n : ℕ) : Data L X I n := fun x i r => C.z i (x r)

def input (s : I → J → ℝ) (j : J) (i : I) : X → L.K :=
  L.scl (s i j) • C.z i

omit [Finite X] in
theorem input_int {s : I → J → ℝ} (hs : 0 ≤ s) (j i x) : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem (L.scl_mem_int.mpr (hs i j)) (C.int i x)

section
variable [Fintype J]

def body (M : J → Leg L X) : Body L X :=
  C.base + ∑ j, (M j).atSite (C.h j)

theorem ord_copies [Costs] [Nonempty X] (n : ℕ) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  have h : (C.body M).Sep := C.sep_base.add_right _
  have e := Costs.ord_pi (fun _ : Fin n => h)
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using e

end

variable [Fintype I]

def raw (s : I → J → ℝ) (j : J) : Leg L X :=
  ∑ i, Leg.power L (C.input s j i)

end Scene

section
variable [Fintype I]

def entry (s : I → J → ℝ) (j : J) (w : Data L X I n) (k : Fin n → I → ℕ)
    (x : Fin n → X) : L.K :=
  ∏ r, ∏ i, (L.scl (s i j) * w x i r) ^ k r i

def parts {d : I → ℕ} (m : Keys n d) (r : Fin n) (i : I) : ℕ :=
  (m i).val r

def block (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n) :
    Lines L (Fin n → X) (fun j => Keys n (d j)) :=
  fun j x m => entry s j w (parts m) x

theorem block_eq (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n)
    (j : J) (x : Fin n → X) :
    block s d w j x = blockMon (d j) (fun i => L.scl (s i j) • w x i) :=
  by
    funext m
    unfold block entry blockMon
    rw [Finset.prod_comm]
    rfl

end

namespace Scene

variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}

private theorem gen_raw {D : Type} (n : ℕ) (j : J) (e : D → ℕ)
    (h : ∀ i, (Leg.power L (C.input s j i)).Gen (fun k => C.input s j i ^ e k)) :
    (copiesLeg (C.raw s j) n).Gen
      (fun k : Fin n → I → D => entry s j (C.data n) (fun r i => e (k r i))) := by
  have g := Leg.gen_sum fun r : Fin n =>
    (Leg.gen_sum h).comap (fun x : Fin n → X => x r)
  refine (congrArg ((copiesLeg (C.raw s j) n).Gen) ?_).mp g
  funext k x
  simp [entry, data, input, Finset.prod_apply]

variable [Fintype J] [Nonempty X]

theorem block_le [Costs] (hs : 0 ≤ s) (d : J → I → ℕ) (n : ℕ) :
    (C.stage n).val (block s d (C.data n)) ≤ ↑(n * (C.body (C.raw s)).ord) := by
  rw [← C.ord_copies]
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  exact (C.gen_raw n j id (fun i => Leg.gen_power (C.input_int hs j i))).mem (parts m)

/-- A high-priced block in an `n`-copy scene. -/
def Good (s : I → J → ℝ) (ε : ℝ) (n : ℕ) (d : J → I → ℕ) : Prop :=
  ↑(n * ((C.body (C.raw s)).ord - ε)) ≤ (C.stage n).val (block s d (C.data n))

open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

private theorem choose_n (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.tendsto_log_linear m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h

theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ d, C.Good s ε n d := by
  classical
  let T : Finset Plane := insert 0
    (C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h)
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) (J := J) (Flat.width T) (Nat.card X) hε
  let S := C.stage n
  have hc : S.c.lay.supp ⊆ T := by
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_)
    change C.base.out.lay.supp ⊆ T
    intro x hx
    simp [T,hx]
  have hh (j) : S.h j ∈ T := by change C.h j ∈ T; simp [T]
  let D := Fin n → I → Fin (Nat.card X)
  let f : Lines L (Fin n → X) (fun _ : J => D) := fun j x k =>
    entry s j (C.data n) (fun r i => (k r i).val) x
  let label (_ : J) (k : D) (i : I) : Fin (n * Nat.card X + 1) :=
    ⟨∑ r, (k r i).val, Nat.lt_succ_of_le (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (k r i).isLt.le))⟩
  obtain ⟨a,ha⟩ := S.proj (Finset.insert_nonempty ..) hc hh label f
  let d j i := (a j i).val
  have hv : S.val f = ↑(n * (C.body (C.raw s)).ord) := by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ (C.stage_gen n) (C.copies_sep n)
    exact fun j => C.gen_raw n j Fin.val (fun i => Leg.gen_power_card (C.input_int hs j i))
  refine ⟨n,hn,d,?_⟩
  unfold Good
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (n:ℝ) * ε)),
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← hv]
  refine ha.trans (add_le_add (S.val_mono ?_) (WithBot.coe_le_coe.mpr ht))
  intro j k
  by_cases hk : label j k = a j
  · simp only [hk, ↓reduceIte]
    let m : Keys n (d j) :=
      fun i => ⟨fun r => (k r i).val, congrArg Fin.val (congrFun hk i)⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _

variable {C}

/-- The block degrees per copy give approximate negative subgradients in score. -/
theorem Good.perturb [Costs] [NeZero n] {d : J → I → ℕ} {ε : ℝ} {t : I → J → ℝ}
    (h : C.Good s ε n d) (ht : 0 ≤ t) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) ≤ (C.body (C.raw t)).ord := by
  let c j i := L.scl (t i j) / L.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  have nc j i : c j i ≠ 0 := by simp [c]
  have na j : a j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nc j i))
  have be j x m : block t d (C.data n) j x m = a j * block s d (C.data n) j x m := by
    rw [block_eq, block_eq]
    unfold a blockMon
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e : c j i ^ d j i = ∏ r, c j i ^ (m i).val r := by
      rw [Finset.prod_pow_eq_pow_sum, (m i).property]
    rw [e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by
      simp [← mul_pow, c, ← mul_assoc])
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have logeq j :
      (n:ℝ) * ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) = log (L.av (a j)) := by
    unfold a
    rw [map_prod, log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold c
      rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
        log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
    · exact fun i _ => L.av.eq_zero.not.mpr (pow_ne_zero _ (nc j i))
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  apply le_trans _ (C.block_le ht d n)
  rw [(C.stage n).val_scale _ _ a na be]
  exact add_le_add h le_rfl

end Scene
end OAI.NumberTheory.Beal.Degree
