module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Almanac
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Extract
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ledger
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists

/-!
# From weak-context to price
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open Filter Topology

/-- Unglued pages. -/
public structure Sand (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] where
  ice : Ice (Pages S) K
  lists : Lists rad ice
  flat (i : Ray) (u v : Duet S ℝ) : ice.dist (i,u) (i,v) = dist u v
  stitch (i j : Ray) (x : S) : ice.dist (seam i x) (seam j x) = 0
  tips : (Nat.card Edge : ℝ) * 2 ≤ ∑ e : Edge, ice.dist (tip e.1.1) (tip e.1.2)
  dbl {X : Type} [Finite X] (L : Layout (Pages S) X) (T) :
    ice.real (L.map (dilate 2)) T = 2 * ice.real L T

variable {S K X Y : Type} [Field K] [Finite X] [Finite Y]

def cross {T : X → K} (l : Split T) : Split (tmul T T) where
  I := l.I × l.I
  piece p := tmul (l.piece p.1) (l.piece p.2)
  total := by
    ext
    conv_rhs => rw [← l.total]
    simp [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]

lemma denom [NumberField K] (T : X → K) :
    ∃ d : K, d ≠ 0 ∧ ∀ x, IsIntegral ℤ ((d • T) x) := by
  obtain ⟨d,h,e⟩ := exists_integral_multiples ℤ ℚ (Set.finite_range T).toFinset
  exact ⟨d, by exact_mod_cast h, fun x => by simpa using e (T x) (by simp)⟩

lemma smul_plain (f : Obj K S → ℝ) (hf : ∀ {x y}, Obj.Res x y → f y ≤ f x)
    (L : Layout S X) {d : K} (hd : d ≠ 0) (T) :
    f (entry L (d • T)) = f (entry L T) := by
  have le (c : K) (U) : f (entry L (c • U)) ≤ f (entry L U) := by
    apply hf
    rw [entry_res, show c • U = fun x => U x * c from funext fun x => mul_comm ..]
    exact Layout.res_mul U (L.pure_const _)
  exact le_antisymm (le ..) (by simpa only [inv_smul_smul₀ hd] using le d⁻¹ (d • T))

variable [MetricSpace S] [Zero S] [SMul ℝ S]

namespace Almanac

variable (a : Almanac S K)

def changeBy (c : Obj K (Pages S)) (L : Layout (Pages S) X) (T U) :=
  a.rate (c * entry L U) - a.rate (c * entry L T)

lemma amplify {σ₀ : Arch K} {v : Flavor K} (hv : v ≠ .cold)
    {c L} {T : X → K} {τ z b : ℝ} (h : Offer T (a.changeBy c L T) τ z σ₀ v b) :
    Offer (tmul T T)
      (a.changeBy (Obj.map (dilate 2) c) (L.prod L) (tmul T T)) τ z σ₀ v (b + b) := by
  obtain ⟨l,g⟩ := h
  refine ⟨cross l, ?_⟩
  rintro ⟨i,j⟩ hn
  have hi : l.piece i ≠ 0 := fun e => hn (by ext; simp [cross, e])
  have hj : l.piece j ≠ 0 := fun e => hn (by ext; simp [cross, e])
  let t : Till K := ⟨σ₀,v,hv⟩
  unfold changeBy
  change _ - _ + τ * t.ν (tmul (l.piece i) (l.piece j)) + _ < _
  simp only [a.dbl, cross, entry_mul, t.ν_tmul hi hj, Nat.card_prod, Nat.cast_mul]
  have card : (Nat.card l.I : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos (α := l.I) |>.ne'
  rw [Real.log_mul card card, pow_two, mul_mul_mul_comm c c,
    mul_mul_mul_comm c c, ← pow_two, a.sq]
  dsimp only [Till.ν, t]
  unfold changeBy at g
  linarith only [g i hi, g j hj,
    a.mul (c * entry L (l.piece i)) (c * entry L (l.piece j))]

lemma strong (N : Layout (Pages S) Y) (L : Layout (Pages S) X)
    (s) (hs : s.Nonempty) (hL : L.supp ⊆ (s : Finset (Pages S)))
    {C : Y → K} {T : X → K}
    (hc : C ≠ 0) (ht : T ≠ 0) (ic : ∀ y, IsIntegral ℤ (C y)) (it : ∀ x, IsIntegral ℤ (T x)) :
    Balance T (a.changeBy (entry N C) L T) (postage rad s) := by
  intro τ hτ σ vs hs' cap offer
  let loss := ∑ v ∈ vs, τ * v.mass (v.emb σ ∘ C)
  have aux (n : ℕ) : 0 ≤ 2^n * (∑ v ∈ vs, cap v) + loss := by
    induction n generalizing X N cap with
    | zero =>
      rw [pow_zero,one_mul]
      unfold loss; rw [← Finset.sum_add_distrib]
      exact a.weak N L s hs hL hc ht ic it τ hτ σ vs hs' cap offer
    | succ n ih =>
      rw [pow_succ, mul_assoc, two_mul, ← Finset.sum_add_distrib]
      exact ih (N.map (dilate 2)) (L.prod L)
        ((L.supp_prod L).trans (Set.union_subset hL hL))
        (OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero ht ht) (fun _ => (it _).mul (it _)) _
        (fun v hv => a.amplify (ne_of_mem_of_not_mem hv hs'.2) (offer v hv))
  by_contra! bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (loss / -(∑ v ∈ vs, cap v)) one_lt_two
  rw [div_lt_iff₀ (neg_pos.mpr bad), mul_neg, lt_neg_iff_add_neg'] at hn
  exact hn.not_ge (aux n)

lemma context [NumberField K] {c} (hc : c ≠ 0) (L : Layout (Pages S) X)
    {s : Finset (Pages S)} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T} (ht : T ≠ 0) (it : ∀ x, IsIntegral ℤ (T x)) :
    Balance T (a.changeBy c L T) (postage rad s) := by
  obtain ⟨r,rfl⟩ := c.exists_rep
  obtain ⟨d,hd,id'⟩ := denom r.val
  have e (z) : a.rate (entry r.lay (d • r.val) * z) = a.rate (r.obj * z) :=
    smul_plain (fun y => a.rate (y*z)) (fun g => a.mono (g.mul (.refl z))) _ hd _
  have h := a.strong r.lay L s hs hL (smul_ne_zero hd (Raw.obj_ne.mp hc)) ht id' it
  unfold changeBy at h
  simp only [e] at h
  exact h

end Almanac

namespace Window

variable {a : Almanac S K} (w : Window a)

lemma nn (x) : 0 ≤ w.p x := by
  by_cases hx : x = 0
  · rw [hx,w.zero]
  refine ge_of_tendsto' (w.lim hx) fun c => sub_nonneg.mpr (a.mono ?_)
  simpa only [mul_one] using (Obj.Res.refl c).mul (Obj.Res.one hx)

lemma le_rate {x} (hx : x ≠ 0) : w.p x ≤ a.rate x :=
  le_of_tendsto' (w.lim hx) fun _ => sub_le_iff_le_add'.mpr (a.mul ..)

lemma mono {x y} (h : Obj.Res x y) : w.p y ≤ w.p x := by
  by_cases hy : y = 0
  · rw [hy,w.zero]; exact w.nn x
  exact le_of_tendsto_of_tendsto' (w.lim hy) (w.lim (h.ne hy)) fun c =>
    sub_le_sub (a.mono ((Obj.Res.refl c).mul h)) le_rfl

lemma dbl (x) : w.p (Obj.map (dilate 2) x) = 2 * w.p x := by
  by_cases hx : x = 0
  · simp [hx,w.zero]
  rw [two_mul, ← w.mul hx hx, ← sq]
  refine tendsto_nhds_unique_of_eventuallyEq (w.lim ((mapped_ne _).mpr hx))
    (w.lim (pow_ne_zero _ hx)) (.of_forall fun c => ?_)
  dsimp only
  rw [mul_comm c, a.dbl, mul_comm]

variable [NumberField K]

lemma bal {s : Finset (Pages S)} (hs : s.Nonempty)
    (L : Layout (Pages S) X) (hL : L.supp ⊆ s)
    {T} (ht : T ≠ 0) (it : ∀ x, IsIntegral ℤ (T x)) :
    Balance T (fun U => w.p (entry L U) - w.p (entry L T)) (postage rad s) := by
  refine balance_limit (f := w.u.toFilter) (d := fun c => a.changeBy c L T) ?_
    (w := fun _ => postage rad s) (fun _ _ => tendsto_const_nhds)
    (w.nz.mono (fun _ hc => a.context hc L hs hL ht it))
  intro U hU
  simpa only [Almanac.changeBy, sub_sub_sub_cancel_right] using
    (w.lim (entry_ne (L := L) |>.mpr hU)).sub (w.lim (entry_ne (L := L) |>.mpr ht))

lemma two {s : Finset (Pages S)} (hs : s.Nonempty)
    (L : Layout (Pages S) X) (hL : L.supp ⊆ s)
    {T U} (hne : T + U ≠ 0) :
    w.p (entry L (T + U)) ≤
      max (w.p (entry L T)) (w.p (entry L U)) + postage rad s 0 * Real.log 2 := by
  by_contra! bad
  rw [← sub_neg] at bad
  obtain ⟨b,hb,hb'⟩ := exists_between bad
  obtain ⟨d,hd,e⟩ := denom (T + U)
  obtain ⟨vs,team,-⟩ := team_sum (K := K) ∅
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (Arch K))
  refine (Finset.sum_neg (fun _ _ => hb') ⟨_,team.1 σ₀⟩).not_ge
    (w.bal hs L hL (smul_ne_zero hd hne) e 0 le_rfl σ₀ vs team (fun _ => b)
      (fun v _ => ?_))
  let l : Split (d • (T + U)) := {
    I := Bool
    piece := fun i => d • (if i then T else U)
    total := by simp [smul_add] }
  refine ⟨l,fun i _ => ?_⟩
  simp only [l, smul_plain w.p w.mono L hd, zero_mul, add_zero]
  rw [show (Nat.card Bool : ℝ) = 2 by simp, sub_add_eq_add_sub]
  refine lt_of_le_of_lt (sub_le_sub (add_le_add ?_ le_rfl) le_rfl) hb
  split
  · exact le_max_left ..
  · exact le_max_right ..

open scoped Classical

def val (L : Layout (Pages S) X) (T : X → K) : WithBot ℝ :=
  if T = 0 then ⊥ else ↑(w.p (entry L T))

def ice : Ice (Pages S) K where
  val := w.val
  val_eq_bot := by simp [val]
  val_tmul := by
    intro X Y _ _ L M T U
    by_cases ht : T = 0
    · simp [val,ht,show tmul (0 : X → K) U = 0 by ext; simp]
    by_cases hu : U = 0
    · simp [val,hu,show tmul T (0 : Y → K) = 0 by ext; simp]
    simp only [val, ite_eq_right ht, ite_eq_right hu, ite_eq_right (OAI.NumberTheory.ExtendedRiemannHypothesis.tmul_ne_zero ht hu),
      entry_mul,w.mul (entry_ne.mpr ht) (entry_ne.mpr hu), WithBot.coe_add]
  val_smul L c T := by
    by_cases hc : c = 0
    · simp [val,hc]
    by_cases ht : T = 0
    · simp [val,ht]
    simp [val,hc,ht,smul_plain w.p w.mono L hc, OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV_eq_one hc]
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    by_cases hu : U = 0
    · simp [hu,val]
    have r : Obj.Res (entry L T) (entry M U) :=
      entry_res.mpr ((Layout.res_iff ..).mpr ⟨f,hf,h⟩)
    have ht := entry_ne.mp (r.ne (entry_ne.mpr hu))
    simpa [val,hu,ht] using w.mono r
  binary s hs := by
    let c := postage rad s 0 * Real.log 2
    have nn : (0 : WithBot ℝ) ≤ ↑c := WithBot.coe_nonneg.mpr
      (mul_nonneg (postage_nn (fun _ => dist_nonneg) _ le_rfl)
        (Real.log_nonneg (by norm_num)))
    refine ⟨c, fun L hL T U => ?_⟩
    by_cases ht : T = 0
    · rw [ht,zero_add]
      exact le_add_of_le_of_nonneg (le_max_right ..) nn
    by_cases hu : U = 0
    · rw [hu,add_zero]
      exact le_add_of_le_of_nonneg (le_max_left ..) nn
    by_cases h : T + U = 0
    · simp [h,val]
    simp only [val, ite_eq_right ht, ite_eq_right hu, ite_eq_right h, ← WithBot.coe_max, ← WithBot.coe_add,
      WithBot.coe_le_coe]
    exact w.two hs L hL h

lemma real (L : Layout (Pages S) X) (T) :
    w.ice.real L T = w.p (entry L T) := by
  change (w.val L T).unbotD 0 = _
  unfold val
  split
  · rename_i e
    rw [show entry L T = 0 from Raw.obj_zero.mpr e, w.zero]
    rfl
  · rfl

lemma link (x y : Pages S) :
    w.p (line K x y) = w.ice.dist x y * Real.log 2 := by
  change w.p (entry (Layout.wire x y Bool) (wire Bool K)) = _
  rw [← w.real, QPrice.real, QPrice.val_wire]
  simp

end Window

public theorem Almanac.sand [NumberField K] (a : Almanac S K) : Nonempty (Sand S K) := by
  have hz : target K S ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => line_ne _ _)
  obtain ⟨w,hw⟩ := a.window hz
  have two : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⟨w.ice, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X _ s hs L hL T ht it
    simp only [w.real]
    exact w.bal hs L hL ht it
  · intro i x y
    rw [← mul_left_inj' two.ne', ← w.link]
    refine tendsto_nhds_unique_of_eventuallyEq (w.lim (line_ne _ _)) tendsto_const_nhds ?_
    filter_upwards [w.nz] with c hc
    rw [a.flat i x y hc]
    abel
  · intro i j x
    rw [← mul_left_inj' two.ne', ← w.link, zero_mul, ← a.stitch i j x]
    exact le_antisymm (w.le_rate (line_ne _ _)) ((a.stitch i j x).trans_le (w.nn _))
  · rw [← mul_le_mul_iff_left₀ two, Finset.sum_mul, mul_assoc]
    refine a.contact.trans_eq ?_
    rw [← hw,target,log_prod w.p w.mul _ (fun _ _ => line_ne _ _)]
    simp only [w.link]
  · intro X _ L T
    rw [w.real, w.real, entry_map, w.dbl]

end OAI.NumberTheory.BSD.RADCOM.TPM
