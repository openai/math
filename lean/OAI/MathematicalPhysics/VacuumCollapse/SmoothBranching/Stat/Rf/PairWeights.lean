module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairStreak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# Weighing pairs at two tiers

We test an operator `Acts` by its action on rapid pairs in `Weighs`.
At the strong tier this means preserving operator and HS bounds;
at the weak tier carrying operator to HS bounds. Useful to allow
operators without shift envelopes among those used on rough-marked
covariances. The tiers correspond to shift regularities `high`
and zero.

Then we show how to get rapid pairs with any paint
(`Pearl`), including the basic rules for the pair slot
actions (`Pearl.left`, `Pearl.right`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Streak
open Micro Ultra
open Freq (N)

/-- Two tiers of pair bounds. -/
inductive Tier
  | weak | strong

open Tier

/-- Related regularity index. -/
def Tier.s : Tier → ℝ
  | weak => 0
  | strong => high

variable [Freq] {I J K L : Type} {a : Tier}

/-- Rapid HS bounds (weak tier) or rapid operator bounds (strong). -/
def Weighs (a : Tier) (T : Hy (FPair I J)) (C : Hy ℝ) : Prop :=
  match a with
  | weak => PairCost sharp T C
  | strong => PairOpCost sharp T C

/-- Tame composition rule for bounds. -/
inductive Mix : Tier → Tier → Tier → Prop
  | left {a : Tier} : Mix strong a a
  | right {a : Tier} : Mix a strong a

variable {b c d e : Tier}

omit [Freq] in
theorem Mix.assoc (h : Mix a b c) (g : Mix c d e) :
    ∃ f, Mix b d f ∧ Mix a f e := by
  cases h with
  | left => exact ⟨_, g, .left⟩
  | right => exact ⟨_, .left, g⟩

/-- Test on strong pairs; for strong tier, also test on weak pairs. -/
structure Acts (a : Tier) (A : Hy (FOp 3 I K)) (C : Hy ℝ) : Prop where
  reg : Regular A
  test {b c : Tier} {J : Type} {T : Hy (FPair I J)} {D : Hy ℝ}
    (g : Mix a b c) (h : Weighs b T D) : Weighs c (onFst (Port J) A T) (C * D)

variable {A B : Hy (FOp 3 I K)} {T S : Hy (FPair I J)} {C D : Hy ℝ}

attribute [local instance] makePairBounds makePairing

namespace Weighs

theorem pair [Fintype I] (h : Weighs a T C) : PairCost sharp T C := by
  cases a
  · exact h
  · exact PairingAPI.toPairBall h

theorem pairOp (h : Weighs strong T C) : PairOpCost sharp T C := h

theorem down [Fintype I] (h : Weighs strong T C) (a : Tier) : Weighs a T C := by
  cases a
  · exact h.pair
  · exact h

theorem trans (h : Weighs a T C) (hc : C ≲[sharp] D) : Weighs a T D := by
  cases a
  · exact PairBall.trans h hc
  · exact PairBd.trans h hc

theorem congr (h : Weighs a T C) (he : Ev (T = S)) : Weighs a S C := by
  cases a
  · exact PairBall.congr h he
  · exact PairBd.congr h he

theorem zero : Weighs a (0 : Hy (FPair I J)) C := by
  cases a
  · exact PairBall.zero
  · exact PairBd.zero

theorem add (h : Weighs a T C) (g : Weighs a S C) : Weighs a (T+S) C := by
  cases a
  · exact PairBall.add h g
  · exact PairBd.add h g

theorem smul (h : Weighs a T C) {z : Hy ℂ} (hz : ‖z‖ ≲[sharp] D) :
    Weighs a (z • T) (D*C) := by
  cases a
  · exact PairBall.smul h hz
  · exact PairBd.smul h hz

theorem smul_const (h : Weighs a T C) (z : ℂ) : Weighs a (z • T) C :=
  (h.smul (.const ‖z‖)).trans (.of_ev_eq (.of_forall (one_mul _)))

theorem neg (h : Weighs a T C) : Weighs a (-T) C := by
  simpa only [neg_one_smul] using h.smul_const (-1)

theorem sub (h : Weighs a T C) (g : Weighs a S C) : Weighs a (T-S) C := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type} {f : Hy (ι → FPair I J)} {r : Finset ι}
    (h : ∀ i ∈ r, Weighs a (f i) C) :
    Weighs a (∑ i ∈ r, f i) C := by
  cases a
  · exact PairBall.sum h
  · exact PairBd.sum h

theorem swap (h : Weighs a T C) : Weighs a (swapPair T) C := by
  cases a
  · exact PairBoundsAPI.swapHS h
  · exact PairBoundsAPI.swapOp h

theorem left (h : Weighs b T D) (ha : Acts a A C) (g : Mix a b c) :
    Weighs c (onFst (Port J) A T) (C * D) :=
  ha.test g h

theorem right (h : Weighs b T D) {R : Hy (FOp 3 J L)} (hr : Acts a R C) (g : Mix a b c) :
    Weighs c (onSnd (Port I) R T) (C * D) :=
  (h.swap.left hr g).swap

end Weighs

namespace Acts

theorem trans (h : Acts a A C) (hc : C ≲[sharp] D) : Acts a A D :=
  ⟨h.reg, fun g ht => (h.test g ht).trans (hc.mul .rfl)⟩

theorem congr (h : Acts a A C) (he : Ev (A = B)) : Acts a B C :=
  ⟨h.reg.congr he, fun g ht => (h.test g ht).congr (he.mono fun g => by rw [g])⟩

theorem zero : Acts a (0 : Hy (FOp 3 I K)) C :=
  ⟨fun _ => ⟨0, .of_forall Maps.zero⟩, fun _ _ => by
    simp only [map_zero, LinearMap.zero_apply]; exact .zero⟩

theorem add (h : Acts a A C) (k : Acts a B C) : Acts a (A+B) C :=
  ⟨h.reg.add k.reg, fun g ht => by
    simp only [map_add, LinearMap.add_apply]
    exact (h.test g ht).add (k.test g ht)⟩

theorem smul (h : Acts a A C) {z : Hy ℂ} (hz : ‖z‖ ≲[sharp] D) :
    Acts a (z • A) (D*C) :=
  ⟨h.reg.smul _, fun g ht => by
    simp only [map_smul, LinearMap.smul_apply, mul_assoc]
    exact (h.test g ht).smul hz⟩

theorem neg (h : Acts a A C) : Acts a (-A) C :=
  ((h.smul (z := -1) (.const _)).trans (.of_ev_eq (.of_forall (one_mul _)))).congr
    (.of_forall (neg_one_smul ℂ A))

theorem sub (h : Acts a A C) (k : Acts a B C) : Acts a (A-B) C := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} {f : Hy (ι → FOp 3 I K)} {r : Finset ι}
    (h : ∀ i ∈ r, Acts a (f i) C) : Acts a (∑ i ∈ r, f i) C := by
  classical
  induction r using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i r hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp {P : Hy (FOp 3 L I)} (h : Acts a A C) (hp : Acts b P D) (g : Mix a b c) :
    Acts c (A ∘ₗ P) (C * D) where
  reg := h.reg.comp hp.reg
  test k ht := by
    obtain ⟨_, g₁, g₂⟩ := g.assoc k
    simp only [mul_assoc, onFst_comp, LinearMap.comp_apply]
    exact h.test g₂ (hp.test g₁ ht)

theorem mk_strong (ha : Regular A)
    (hs : ∀ {J : Type} {T : Hy (FPair I J)} {D : Hy ℝ}, PairCost sharp T D →
      PairCost sharp (onFst (Port J) A T) (C * D))
    (op : ∀ {J : Type} {T : Hy (FPair I J)} {D : Hy ℝ}, PairOpCost sharp T D →
      PairOpCost sharp (onFst (Port J) A T) (C * D)) :
    Acts strong A C where
  reg := ha
  test {x} _ _ _ _ g ht := by
    cases g
    · cases x
      · exact hs ht
      · exact op ht
    · exact op ht

end Acts

theorem acts_ord {m : ℝ} (h : OrdOp sharp m A) : Acts strong A (N ^ m) :=
  .mk_strong (fun d => ⟨_, (h.bd d).maps⟩)
    (fun ht => by simpa only [mul_one] using PairBoundsAPI.leftHS ht h.bd)
    (fun ht => by simpa only [mul_one] using PairBoundsAPI.leftOp ht h.bd)

section

variable [Fintype I] [Fintype J]

theorem Holds.weighs (h : Holds a.s T C) : Weighs a T C := by
  cases a
  · exact h.pair le_rfl
  · exact h.pairOp

end

/-! ## Sufficient shift estimates -/

private theorem belt_op (h : PairOpCost sharp T D) (f e : ℝ) :
    OBd sharp (vsob e)⁻¹ (beltWt N f).fiber (asOp T) (N ^ e * D) := by
  refine .of_ap_one fun x hx => ?_
  have g (d : ℝ) : OBall sharp (sw N d).fiber (asOp T x) (N ^ e * D) := by
    refine (((h d e).ap_one hx).wmono_mul (c := (N ^ d)⁻¹) ?_).trans ?_
    · intro i
      exact .of_ev_eq (Freq.huge.pos.mono fun hp => by
        rw [Wt.fiber_apply, sw_apply hp, div_eq_mul_inv, mul_comm, vsob_apply])
    · fgrow [Freq.huge.pos]
  exact rBall_sup (g f) (g (-f))

variable [Fintype I] [Fintype K]

private theorem carry_strong (h : Carries high A C) : Acts strong A C := by
  refine .mk_strong h.reg (fun ht => h.leftHS ht) ?_
  intro J T D ht
  refine PairBd.congr ?_ (h.reg.via_lift (PairingAPI.toPairBall ht))
  intro d e
  obtain ⟨f, hf⟩ := h.bd d
  have g := hf.comp (belt_op ht f e)
  refine ((rBd_liftK_iff.mpr g.test).congr (.of_forall ?_)).trans (by fgrow [Freq.huge.pos])
  intro
  have eq := vecOp_comp (liftK (mat A)) (asOp T)
  rw [vecOp_asOp] at eq
  beta_reduce
  symm
  rw [← eq, asOp_def]
  rfl

private theorem weak_hs (h : Carries 0 A C) (d : ℝ) :
    ∃ f : ℝ, OBall sharp ((vsob d).prod (beltWt N f).fiber⁻¹)
      (vecOp A) (N ^ d * (bern N * C)) := by
  obtain ⟨e, he⟩ := h.entry (|d|+2)
  let r : Port K × Port I → Port K × Port I := fun p => (p.1, revFreq p.2)
  have rr (p) : r (r p) = p := by simp only [r, revFreq, neg_neg]
  let w : Hy (Wt (Port K × Port I)) := (vsob d).prod (beltWt N |e|).fiber⁻¹
  have g : OBall sharp (w.pull r) (toPair A) (N ^ d * (bern N * C)) := by
    refine (he.right (neg_abs_le e)).hs ?_
    intro i j
    refine .of_le (.of_forall (Wt.nonneg ..)) ?_
    filter_upwards [Freq.huge.pos] with _ hn
    simp only [w, r, Wt.pull_apply, Wt.prod_apply, sob_apply, Wt.inv_apply,
      Wt.fiber_apply, beltWt_apply hn (abs_nonneg _), revFreq, belt_neg, Real.rpow_zero, mul_one,
      Real.rpow_neg (belt_pos hn _).le]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (span_hi hn d _)
      (inv_nonneg.mpr (Real.rpow_nonneg (belt_pos hn _).le _))
  have hi : Ev (Function.Injective r) := .of_forall fun [_] => Function.LeftInverse.injective rr
  refine ⟨|e|, ((g.reindex hi).wmono_ev (.of_forall ?_)).congr (.of_forall ?_)⟩
  · intro _ p
    rw [Wt.pull_apply, Wt.pull_apply, rr]
  · intro
    funext p
    simp only [reindexOp_apply, toPair_apply, r, revFreq, neg_neg]
    rfl

private theorem carry_weak (h : Carries 0 A C) : Acts weak A C where
  reg := h.reg
  test {_ _ J T D} g ht := by
    cases g
    have he : Ev (onSnd (Port K) (transp (asOp T)) (vecOp A) = onFst (Port J) A T) := by
      obtain ⟨v, hv⟩ := h.reg 0
      filter_upwards [hv, col_pair ht.pair v] with _ ha ht
      funext ⟨k,j⟩
      rw [transp_eq, onSnd_apply, onFst_apply]
      apply produces_liftK
      convert ha.hasSum (ht j) k using 1
      funext i
      rw [mat_asOp, mul_comm]
      rfl
    intro d e
    obtain ⟨f, hf⟩ := weak_hs h d
    have b := (belt_op ht f e).transp
    simp only [inv_inv] at b
    exact (((b.onSnd (vsob d)).ap hf).congr he).trans (by fgrow [Freq.huge.pos])

/-- Shift estimates supply tests. In the weak tier, we have HS
control after attenuation at the input leg (`weak_hs`); the
attenuation loss is paid by the rapid pair we test with. -/
theorem Carries.acts (h : Carries a.s A C) : Acts a A C := by
  cases a
  · exact carry_weak h
  · exact carry_strong h

end Streak
end

/-!
# Pearls

Paint estimates at every rescaling give rapid covariance pairs.
Here and below we use sharp estimates.
-/

open scoped FilterAll
open Micro Ultra
open Freq (N)

variable {p : Paint} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m l : ℝ}

/-- Adjoint closure. -/
class Paint.Mirror (p : Paint) : Prop where
  adj [QTAPI] {I J : Type} [Fintype I] [Fintype J] {m : ℝ} {A : Hy (FOp 3 I J)} :
    InkOp p sharp m A → InkOp p sharp m (adj A)

namespace InkOp
export Paint.Mirror (adj)
end InkOp

instance : Paint.Mirror .std where
  adj := StdOp.adj

variable [Freq]

/-- Rapid paint estimate. -/
def RapidInk (p : Paint) (m : ℝ) (A : Hy (FOp 3 I J)) : Prop :=
  ∀ s : ℝ, InkOp p sharp (m+s) ((N ^ s : ℝ) • A)

/-- A pair represented by a rapid operator. -/
def Pearl (p : Paint) (m : ℝ) (T : Hy (FPair I J)) : Prop :=
  ∃ A : Hy (FOp 3 J I), RapidInk p m A ∧ Ev (toPair A = T)

variable {A B : Hy (FOp 3 I J)} {T S : Hy (FPair I J)}

namespace RapidInk

theorem pearl (h : RapidInk p m A) : Pearl p m (toPair A) :=
  ⟨A, h, .of_forall rfl⟩

theorem ink (h : RapidInk p m A) : InkOp p sharp m A := by
  simpa only [add_zero, Real.rpow_zero, one_smul] using h 0

theorem cong_order (h : RapidInk p m A) (e : m = l) : RapidInk p l A := e ▸ h

variable [p.Law]

theorem congr (h : RapidInk p m A) (e : Ev (A = B)) : RapidInk p m B :=
  fun s => (h s).congr (e.mono fun g => by beta_reduce; rw [g])

theorem mono_order (h : RapidInk p m A) (e : m ≤ l) : RapidInk p l A :=
  fun s => (h s).mono_order (by gcongr)

theorem zero : RapidInk p m (0 : Hy (FOp 3 I J)) := by
  intro; simp only [smul_zero]; exact .zero

theorem add (h : RapidInk p m A) (g : RapidInk p m B) : RapidInk p m (A+B) := by
  intro s
  simp only [smul_add]
  exact (h s).add (g s)

theorem sub (h : RapidInk p m A) (g : RapidInk p m B) : RapidInk p m (A-B) := by
  intro s
  simp only [smul_sub]
  exact (h s).sub (g s)

theorem neg (h : RapidInk p m A) : RapidInk p m (-A) := by
  simpa only [zero_sub] using zero.sub h

theorem sub_trans {C : Hy (FOp 3 I J)} (h : RapidInk p m (A-B)) (g : RapidInk p m (B-C)) :
    RapidInk p m (A-C) :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem sub_symm (h : RapidInk p m (A-B)) : RapidInk p m (B-A) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem of_sub (h : RapidInk p m A) (g : RapidInk p m (B-A)) : RapidInk p m B :=
  (g.add h).congr (.of_forall (sub_add_cancel ..))

variable [QTAPI]

theorem left {C : Hy (FOp 3 J K)} (h : RapidInk p m A) (g : InkOp p sharp l C) :
    RapidInk p (l+m) (C ∘ₗ A) := by
  intro s
  simpa only [LinearMap.comp_smul, add_assoc] using g.comp (h s)

theorem right {C : Hy (FOp 3 K I)} (h : RapidInk p m A) (g : InkOp p sharp l C) :
    RapidInk p (m+l) (A ∘ₗ C) := by
  intro s
  simpa only [LinearMap.smul_comp, add_right_comm m s] using (h s).comp g

theorem adj [p.Mirror] (h : RapidInk p m A) : RapidInk p m (adj A) := by
  intro s
  refine (h s).adj.congr (.of_forall ?_)
  intro
  simpa only [Complex.conj_ofReal] using! adj_smul (↑(N^s:ℝ)) A

/-- Any Sobolev order. -/
theorem maps (h : RapidInk p m A) (r d : ℝ) :
    OBd sharp (vsob r) (vsob d) A (N ^ (d-r+m)) := by
  have g := ((h (r-d-m)).ord.bd d).rsmul (.refl (N ^ (d-r+m)))
  simp only [add_sub_cancel, smul_smul, mul_one] at g
  refine g.congr (Freq.huge.pos.mono fun hp => ?_)
  rw [← Real.rpow_add hp, show d-r+m+(r-d-m) = 0 by abel, Real.rpow_zero, one_smul]

end RapidInk

section

omit [Fintype I] [Fintype J] [Freq]

private theorem rev_rev (i : Port I) : revFreq (revFreq i) = i := by
  simp only [revFreq, neg_neg]

private theorem bd_rev (d : ℝ) :
    OBd sharp (vsob d) (vsob d) (reindexOp (revFreq (I := I))) 1 := by
  refine .of_ap_one fun x hx => ?_
  have g : Ev (Function.Injective (revFreq (I := I))) :=
    .of_forall fun [_] => Function.LeftInverse.injective rev_rev
  refine (hx.reindex g).wmono_ev (.of_forall ?_)
  intro _ i
  simp only [Wt.pull_apply, revFreq, vsob_apply, sob_apply, freq_neg, brk_neg]
  exact le_rfl

theorem mat_comp_rev (A : FOp 3 I J) (j i) :
    mat (A ∘ₗ reindexOp revFreq) j i = mat A j (revFreq i) := by
  classical
  rw [mat, LinearMap.comp_apply, mat]
  have g : reindexOp revFreq (unit i) = unit (revFreq i) := by
    funext l
    simp only [reindexOp_apply, unit_apply]
    simp only [show revFreq l = i ↔ l = revFreq i from
      ⟨fun h => by rw [← h, rev_rev], fun h => by rw [h, rev_rev]⟩]
  rw [g]

theorem toPair_rev (T : FPair I J) :
    toPair (asOp T ∘ₗ reindexOp revFreq) = T := by
  funext ⟨i,j⟩
  rw [toPair_apply, mat_comp_rev, rev_rev, mat_asOp]

theorem asOp_toPair (A : FOp 3 I J) :
    asOp (toPair A) = liftK (mat (A ∘ₗ reindexOp revFreq)) := by
  rw [asOp_def]
  congr 1
  funext j i
  rw [toPair_apply, mat_comp_rev]

end

theorem RapidInk.cost [p.Law] [QTAPI] (h : RapidInk p m A) :
    PairOpCost sharp (toPair A) (N ^ m) := by
  intro d e
  simp only [asOp_toPair]
  have g := (h.maps (-e) d).comp (bd_rev (-e))
  simp only [vsob_neg] at g
  exact (rBd_liftK_iff.mpr g.test).trans (by fgrow [Freq.huge.pos])

/-- Negligible pairs are automatically painted to any rapid order. -/
theorem Pearl.of_negligible [p.Law] (h : ∀ r : ℝ, PairOpCost sharp T (N ^ r)) :
    Pearl p m T := by
  refine ⟨_, ?_, .of_forall (toPair_rev _)⟩
  intro s
  refine .of_std (.of_smoothing fun l => .of_bd fun d => ?_)
  have g := h (l-s) d (-(d+l))
  simp only [vsob_neg, inv_inv] at g
  exact ((g.comp (bd_rev _)).rsmul .rfl).trans (by fgrow [Freq.huge.pos])

/-! ## Right action -/

section

omit [Fintype I] [Fintype J] [Fintype K] [Freq]

private theorem row (A : FOp 3 J I) (i : Port I) :
    (fun j => toPair A (i, j)) = vflipConj (adj A (unit i)) := by
  funext j
  rw [toPair_apply, vflipConj_apply]
  change _ = starRingEnd ℂ (mat (adj A) (revFreq j) i)
  rw [mat_adj, starRingEnd_self_apply]

theorem toPair_right {w : Wt (Port I)} {v : Wt (Port J)} {u : Wt (Port K)}
    {A : FOp 3 J I} {B : FOp 3 J K}
    (ha : Maps v⁻¹ w A) (hb : Maps v u B) (hr : RealOp B) :
    toPair (A ∘ₗ adj B) = onSnd (Port I) B (toPair A) := by
  funext ⟨i, k⟩
  rw [onSnd_apply, row, congrFun (row _ i) k, ← hr]
  have hi := (ball_unit w⁻¹ i).fits
  have hj := ha.adj.ap hi
  rw [inv_inv] at hj
  rw [ha.adj_comp hb.adj hi, hb.adj_adj hj]

theorem ev_toPair_right {A : Hy (FOp 3 J I)} {B : Hy (FOp 3 J K)}
    (ha : OrdOp sharp m A) (hb : OrdOp sharp l B) (hr : Ev (RealOp B)) :
    Ev (toPair (A ∘ₗ adj B) = onSnd (Port I) B (toPair A)) := by
  have a := (ha.bd (-l-m)).maps
  have b := (hb.bd 0).maps
  simp only [sub_add_cancel, vsob_neg] at a
  simp only [zero_add] at b
  exact filter_all _i => toPair_right ¡a ¡b ¡hr

end

namespace Pearl

theorem cong_order (h : Pearl p m T) (e : m = l) : Pearl p l T := e ▸ h

theorem congr (h : Pearl p m T) (e : Ev (T = S)) : Pearl p m S :=
  let ⟨_, ha, ht⟩ := h
  ⟨_, ha, filter_all _i => (¡ht).trans ¡e⟩

variable [p.Law]

theorem mono_order (h : Pearl p m T) (e : m ≤ l) : Pearl p l T :=
  let ⟨_, ha, ht⟩ := h; ⟨_, ha.mono_order e, ht⟩

theorem zero : Pearl p m (0 : Hy (FPair I J)) :=
  ⟨0, .zero, .of_forall (map_zero _)⟩

theorem add (h : Pearl p m T) (g : Pearl p m S) : Pearl p m (T+S) := by
  obtain ⟨_, ha, ht⟩ := h
  obtain ⟨_, hb, hs⟩ := g
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [ht, hs] with _ ht hs
  rw [map_add, ht, hs]

theorem neg (h : Pearl p m T) : Pearl p m (-T) := by
  obtain ⟨_, ha, ht⟩ := h
  refine ⟨_, ha.neg, ?_⟩
  filter_upwards [ht] with _ ht
  rw [map_neg, ht]

theorem sub_trans {Y : Hy (FPair I J)}
    (h : Pearl p m (T-S)) (g : Pearl p m (S-Y)) : Pearl p m (T-Y) :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem sub_symm (h : Pearl p m (T-S)) : Pearl p m (S-T) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem of_sub (h : Pearl p m T) (g : Pearl p m (S-T)) : Pearl p m S :=
  (g.add h).congr (.of_forall (sub_add_cancel ..))

variable [QTAPI]

theorem cost (h : Pearl p m T) : PairOpCost sharp T (N ^ m) :=
  let ⟨_, ha, ht⟩ := h; ha.cost.congr ht

theorem left {C : Hy (FOp 3 I K)} (h : Pearl p m T) (g : InkOp p sharp l C) :
    Pearl p (l+m) (onFst (Port J) C T) := by
  obtain ⟨_, ha, ht⟩ := h
  refine ⟨_, ha.left g, ?_⟩
  filter_upwards [ht] with _ ht
  rw [toPair_comp, ht]

theorem right [p.Mirror] {C : Hy (FOp 3 J K)}
    (h : Pearl p m T) (g : InkOp p sharp l C) (hr : Ev (RealOp C)) :
    Pearl p (m+l) (onSnd (Port I) C T) := by
  obtain ⟨_, ha, ht⟩ := h
  refine ⟨_, ha.right g.adj, ?_⟩
  filter_upwards [ht, ev_toPair_right ha.ink.ord g.ord hr] with _ ht he
  rw [he, ht]

/-! ### Galerkin cutoff -/

open Streak

theorem cut_left (h : Pearl p m T) (l : ℝ) :
    Pearl p l (onFst (Port J) (lpLow (N ^ 2)) T - T) := by
  refine of_negligible fun r => ?_
  have ht : Weighs .strong T (N ^ m) := h.cost
  have g := (ht.left (carries_cut _ (r-m)).acts .left).pairOp
  simp only [map_sub, LinearMap.sub_apply, onFst_id, LinearMap.id_apply] at g
  exact g.trans (by fgrow [Freq.huge.pos])

theorem cut_right (h : Pearl p m T) (l : ℝ) :
    Pearl p l (onSnd (Port I) (lpLow (N ^ 2)) T - T) := by
  refine of_negligible fun r => ?_
  have ht : Weighs .strong T (N ^ m) := h.cost
  have g := (ht.right (carries_cut _ (r-m)).acts .left).pairOp
  simp only [map_sub, LinearMap.sub_apply, onSnd_id, LinearMap.id_apply] at g
  exact g.trans (by fgrow [Freq.huge.pos])

end Pearl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
