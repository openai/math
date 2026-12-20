module
public import OAI.NumberTheory.BSD.RADCOM.C14.Affordable
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Cut Arr Ob OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Back.Cut}
  {t u : ℝ} [BackAPI]

theorem cost_bound (x : W.Affordable A t X) : W.cost A X ≤ t * len X := by
  simpa only [cost_bot, Cut.len_bot, sub_zero] using x.diff x.bundle.regular_bot bot_le

omit [BackAPI] in
theorem affordable_free (x : W.Free A X) : W.Affordable A 0 X :=
  ⟨x.toRegular, fun y _ => by rw [x.cost, zero_mul, sub_nonpos]; exact y.cost_nonneg x.neutral⟩

theorem affordable_bot (a : W.Bundle A) (t : ℝ) : W.Affordable A t ⊥ :=
  ⟨a.regular_bot, fun _ h => by rw [le_bot_iff.mp h, sub_self, sub_self, mul_zero]⟩

theorem affordable_map (x : W.Affordable A t X) (b : W.Bundle B)
    {f : W.C.Back.Arr} (hf : f :ₒ A.back ⟶ B.back) :
    W.Affordable B t ((W.Harr f).map X) := by
  refine ⟨x.toRegular.map b hf, ?_⟩
  intro Y y le
  have i := x.diff (x.toRegular.inf (y.comap x.bundle hf)) inf_le_left
  have j := x.toRegular.map_submod y hf
  have h := (W.Harr f).gap_map (U := X) ((W.Harr_on hf).src.symm ▸ x.le) Y
  rw [gap_eq_sup, gap_eq, sup_of_le_left le] at h
  rw [sup_of_le_right le] at j
  rw [h]
  linarith only [i, j]

theorem cost_sup_le (x : W.Affordable A t X) (y : W.Regular A Y) :
    W.cost A (X ⊔ Y) ≤ t * (len (X ⊔ Y) - len Y) + W.cost A Y := by
  rw [← gap_eq_sup, gap_eq]
  linarith only [x.diff (x.toRegular.inf y) inf_le_left, x.toRegular.submod y]

theorem affordable_sup (x : W.Affordable A t X) (y : W.Affordable A t Y) :
    W.Affordable A t (X ⊔ Y) := by
  refine ⟨x.toRegular.sup y.toRegular, ?_⟩
  intro Z z h
  have i := cost_sup_le x (y.toRegular.sup z)
  rw [← sup_assoc, sup_of_le_left h] at i
  linarith only [i, cost_sup_le y z]

variable [W.Metric]

theorem affordable_limit (a : W.Bundle A) {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : ι → W.G.Back.Cut}
    (h : Tendsto U l (𝓝 X)) (u : ∀ i, W.Affordable A t (U i)) :
    W.Affordable A t X := by
  have k {Y} (y : W.Regular A Y) (le : Y ≤ X) :
      W.Regular A X ∧ W.cost A X - W.cost A Y ≤ t * (len X - len Y) := by
    rw [sub_le_iff_le_add]
    have hu := h.sup_nhds (tendsto_const_nhds (x := Y))
    rw [sup_of_le_left le] at hu
    exact a.closed_cost.mem_of_tendsto
      (hu.prodMk_nhds (((hu.len.sub_const _).const_mul _).add_const _))
      (.of_forall fun i => ⟨(u i).toRegular.sup y, cost_sup_le (u i) y⟩)
  exact ⟨(k a.regular_bot bot_le).1, fun y le => (k y le).2⟩

theorem affordable_join (s : Set W.G.Back.Cut) (a : W.Bundle A)
    (h : ∀ X ∈ s, W.Affordable A t X) :
    W.Affordable A t (sSup s) := by
  classical
  let U (v : Finset s) := v.sup Subtype.val
  have lub := isLUB_sSup_bdd (s := s) ⟨_, fun _ x => (h _ x).le⟩
  have lim : Tendsto U atTop (𝓝 (sSup s)) := by
    apply tendsto_atTop_isLUB (fun _ _ e => Finset.sup_mono e)
    refine ⟨?_, fun Z z => lub.2 fun X x => ?_⟩
    · rintro _ ⟨v,rfl⟩
      exact Finset.sup_le fun i _ => lub.1 i.2
    · simpa only [U, Finset.sup_singleton] using z (Set.mem_range_self ({⟨X,x⟩} : Finset s))
  apply affordable_limit a lim
  intro v
  unfold U
  induction v using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact affordable_bot a t
  | @insert i v _ ih => rw [Finset.sup_insert]; exact affordable_sup (h _ i.2) ih

theorem affordable_full_iff (a : W.Bundle A) :
    W.Affordable A t (W.H A).full ↔ (W.slope A).Upper t := by
  rw [a.upper_iff]
  constructor
  · intro h U u
    have i := h.diff u.regular_perp u.regular_perp.le
    rwa [a.cost_full, u.cost_perp, sub_sub_cancel, len_full, rk_H,
      len_perp u.le, r, sub_sub_cancel] at i
  · intro h
    refine ⟨a.regular_full, fun x _ => ?_⟩
    rw [a.cost_full, cost, sub_sub_cancel, len_full, rk_H, ← x.len_orth]
    exact h x.reg

variable [W.Strict]

omit [W.Metric] [W.Strict] in
theorem affordable_im (x : W.Affordable A t (W.H A).full) (b : W.Bundle B)
    {f : W.C.Back.Arr} (hf : f :ₒ A.back ⟶ B.back) :
    W.Affordable B t (W.Harr f).im := by
  rw [← map_full (W.Harr_on hf).src]
  exact affordable_map x b hf

theorem affordable_iff (x : W.Regular A X) :
    W.Affordable A t X ↔ (W.slope (W.bpre A X)).Upper t := by
  rw [← affordable_full_iff x.bpre]
  constructor
  · intro h
    refine ⟨x.bpre.regular_full, ?_⟩
    intro U u _
    let i := W.Harr (W.binc A X)
    have ji : i.Mono := W.mono_Harr (by wt)
    have v : i.map U ≤ X := (map_le_im ..).trans_eq x.im_Harr_binc
    have k := h.diff (u.map x.bundle (W.binc_on A X)) v
    rw [x.bpre.cost_full, x.d_bpre, len_full, rk_H, x.r_bpre]
    rwa [u.cost_map_of_mono (W.binc_on A X) (by wt),
      ji.len_map (by unfold i; wt)] at k
  · intro h
    rw [← x.im_Harr_binc]
    exact affordable_im h x.bundle (W.binc_on A X)

theorem affordable_mul [W.TensorCompat] (x : W.Affordable A t X) (y : W.Affordable B u Y) :
    W.Affordable (A*B) (t+u) (X*Y) := by
  rw [← x.toRegular.im_binc_mul y.toRegular]
  apply affordable_im (A := W.bpre A X * W.bpre B Y) _ (x.bundle.mul y.bundle) (by wt)
  rw [affordable_full_iff (x.bpre.mul y.bpre), W.slope_mul x.bpre y.bpre]
  exact ((affordable_iff x.toRegular).mp x).mul ((affordable_iff y.toRegular).mp y)

theorem affordableAPI : Affordable.API where
  rules := {
    cost_bound := cost_bound
    slope x := by rw [affordable_iff x, SLaw.upper_iff, x.bpre.slope_call]
    semi h := (affordable_full_iff h.bundle).mpr h.upper
    free := affordable_free
    map := fun x b => affordable_map x b
    mul := affordable_mul
    sup := affordable_sup
    join := affordable_join
  }
end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
