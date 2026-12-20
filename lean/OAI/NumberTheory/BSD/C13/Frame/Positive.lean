module

public import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order
public import OAI.NumberTheory.BSD.AG.Widths.Induction
import OAI.NumberTheory.BSD.AG.FMat.PDLift

/-!
# Small perturbations, block lifting and square induction for split scopes
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder
open Filter Topology

namespace OAI.NumberTheory.BSD.Split

open FMat

variable {J : Scope} (S : Split J) {T W V : Width}

include S in
lemma goodRow_of_color {c : Color} {x : MarkRow} (h : GoodRowIn J c x) :
    GoodRowIn J .E x := by
  rcases eq_or_ne c Color.E with rfl|ne
  · exact h
  have hz : x = 0 := by
    ext1 i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra nx
    have hi := h.2 (Finsupp.mem_support_iff.mpr nx)
    exact nx (h.1.cross (by rw [S.uniform.1 hi]; exact ne.symm))
  rw [hz]
  exact .zero

variable {S}

namespace inTail

lemma open_add (h : S.inTail T W) (g : GoodWidthIn J V) :
    ∀ᶠ t : ℚ in 𝓝 0, S.inTail T (W + t • V) := by
  filter_upwards [(g.mm S).pd_perturb h.pd] with t ht
  exact ⟨h.good.add (g.qsmul S.allDiv t), by rwa [map_add, map_smul, add_sub_right_comm]⟩

lemma open_sub (h : S.inTail T W) (g : GoodWidthIn J V) :
    ∀ᶠ t : ℚ in 𝓝 0, S.inTail T (W - t • V) := by
  simpa only [smul_neg, sub_eq_add_neg] using h.open_add g.neg

lemma open_lower (h : S.inTail T W) (g : GoodWidthIn J V) :
    ∀ᶠ t : ℚ in 𝓝 0, S.inTail (T + t • V) W := by
  filter_upwards [h.open_sub g] with t ht
  refine ⟨h.good, ?_⟩
  rw [map_add, ← sub_sub, sub_right_comm, ← map_sub]
  exact ht.pd

lemma lift (h : S.pos W) :
    ∀ᶠ n : ℕ in atTop, (W + n • projW S.u).PD J :=
  h.pd'.block_lift S.m_sub h.good.2 h.good.1.herm

lemma lift_sub (h : S.inTail V W) (g : GoodWidthIn J V) :
    ∀ᶠ n : ℕ in atTop, (W + n • projW S.u - V).PD J := by
  filter_upwards [(h.pos_sub g).lift] with n hn
  rwa [add_sub_right_comm]

lemma le_lift (h : S.inTail V W) (g : GoodWidthIn J V) :
    ∀ᶠ n : ℕ in atTop, V ≤ W + n • projW S.u := by
  filter_upwards [h.lift_sub g] with n hn
  exact sub_nonneg.mp hn.nonneg

/-- Once `n` is large, `W` strictly dominates a split lower bound.
See `GoodWidthIn.upper_sandwich` for the upper bound. -/
lemma lower_sandwich (h : S.pos W) :
    ∀ᶠ n : ℕ in atTop,
      (W - ((1/(n:ℚ)) • projW S.m - n • projW S.u)).PD J := by
  obtain ⟨k,hk⟩ := h.lift.exists
  have wm := S.pos_proj_m.good
  have us : (projW S.u).In J := In.proj.mono S.u_sub
  have ev : ∀ᶠ n : ℕ in atTop, (W + k • projW S.u - (1/(n:ℚ)) • projW S.m).PD J := by
    have tl : Tendsto (fun n : ℕ => 1/(n:ℚ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℚ)))
    simpa only [smul_neg, sub_eq_add_neg] using tl.eventually (wm.neg.pd_perturb hk)
  filter_upwards [ev, eventually_ge_atTop k] with n hn ge
  rw [sub_sub_eq_add_sub]
  exact hn.mono ((h.good.2.add (us.smul n)).sub (wm.2.smul _))
    (by gcongr; exact PD.proj.nonneg)

lemma lower_sandwich_tail (h : S.inTail T W) (g : GoodWidthIn J T) :
    ∀ᶠ n : ℕ in atTop,
      (W - (T + (1/(n:ℚ)) • projW S.m - n • projW S.u)).PD J := by
  filter_upwards [(h.pos_sub g).lower_sandwich] with n hn
  rwa [add_sub_assoc, ← sub_sub]

end inTail

variable (S)

lemma above_proj (g : GoodWidthIn J T) :
    ∀ᶠ n : ℕ in atTop, S.inTail T (n • projW J) := by
  filter_upwards [g.upper_sandwich] with n hn
  refine ⟨S.pos_proj.good.nsmul _, ?_⟩
  rw [← map_sub]
  exact hn.restrict S.m_sub

lemma above_proj_m (g : GoodWidthIn J T) :
    ∀ᶠ n : ℕ in atTop, S.inTail T (n • projW S.m) := by
  filter_upwards [S.above_proj g] with n hn
  simpa only [map_nsmul, mm_projW] using hn.mm

lemma exists_nonneg_mu (g : GoodWidthIn J W) :
    ∃ V, GoodWidthIn J V ∧ 0 ≤ V ∧ S.mu V = S.mu W := by
  obtain ⟨n,hn⟩ := g.neg.upper_sandwich.exists
  exact ⟨_, (S.pos_proj.good.nsmul n).sub g.neg, hn.nonneg,
    by rw [map_sub, map_neg, map_nsmul, S.mu_projW, smul_zero, zero_sub, neg_neg]⟩

variable {p : Width → Prop}

lemma induct_nonneg (g : GoodWidthIn J W) (nn : 0 ≤ W) (hb : V.PD S.m)
    (base : p 0)
    (step : ∀ X, GoodWidthIn J X → 0 ≤ X → ∀ D, EStep J D → (V - S.mm D).PD S.m →
      X + D ≤ W → p X → p (X+D)) :
    p W := by
  apply g.induct_nonneg_local nn S.allDiv base
  intro c x gx
  filter_upwards [self_mem_nhdsWithin,
    ((gx.outer.mm S).neg.pd_perturb hb).filter_mono nhdsWithin_le_nhds]
    with t ht hp X h n
  refine step X h n _ ⟨x,t,S.goodRow_of_color gx,ht,rfl⟩ ?_
  rw [map_smul, sub_eq_add_neg, ← smul_neg]
  exact hp

include S

lemma psd_induction (g : GoodWidthIn J W) (nn : 0 ≤ W)
    (base : p 0) (sq : ∀ X, EStep J X → p X)
    (add : ∀ X Y, GoodWidthIn J X → GoodWidthIn J Y → 0 ≤ X → 0 ≤ Y →
      p X → p Y → p (X+Y)) : p W := by
  apply S.induct_nonneg g nn PD.proj base
  intro X gx nx D hd _ _ px
  exact add X D gx hd.good nx hd.nonneg px (sq D hd)

lemma induction (g : GoodWidthIn J W)
    (base : p 0) (sq : ∀ X, EStep J X → p X)
    (add : ∀ X Y, GoodWidthIn J X → GoodWidthIn J Y → p X → p Y → p (X+Y))
    (neg : ∀ X, GoodWidthIn J X → p X → p (-X)) : p W := by
  have aux (X) (gx : GoodWidthIn J X) (nx : 0 ≤ X) : p X :=
    S.psd_induction gx nx base sq (fun x y gx gy _ _ => add x y gx gy)
  obtain ⟨n,hn⟩ := g.upper_sandwich.exists
  have gp := S.pos_proj.good.nsmul n
  have gm := gp.sub g
  simpa only [← sub_eq_add_neg, sub_sub_cancel] using
    add _ _ gp gm.neg (aux _ gp (nsmul_nonneg PD.proj.nonneg _))
      (neg _ gm (aux _ gm hn.nonneg))

/-- Off-diagonal blocks are sums of off-diagonal blocks of squares. -/
lemma induction_mu (g : GoodWidthIn J W)
    (base : p 0) (sq : ∀ X, EStep J X → p (S.mu X))
    (add : ∀ X Y, GoodWidthIn J X → GoodWidthIn J Y →
      p (S.mu X) → p (S.mu Y) → p (S.mu X + S.mu Y)) :
    p (S.mu W) := by
  obtain ⟨V,gv,nv,e⟩ := S.exists_nonneg_mu g
  rw [← e]
  apply S.psd_induction (p := fun X => p (S.mu X)) gv nv _ sq
  · intro X Y gx gy _ _
    rw [map_add]
    exact add X Y gx gy
  · rwa [map_zero]

variable {S}

lemma inTail.induction (h : S.inTail T W) (g : GoodWidthIn J V) (le : W ≤ V)
    (base : p W)
    (step : ∀ X, S.inTail T X → W ≤ X → ∀ D, EStep J D → S.inTail T (X-D) →
      X + D ≤ V → p X → p (X+D)) :
    p V := by
  have d : p (W+(V-W)) := by
    apply S.induct_nonneg (p := fun X => p (W+X)) (g.sub h.good) (sub_nonneg.mpr le) h.pd
    · simpa using base
    intro X gx nx D hd hd' l
    rw [← add_assoc]
    refine step _ (h.add gx nx) (le_add_of_nonneg_right nx) D hd ?_ ?_
    · rw [add_sub_right_comm]
      have tl : S.inTail T (W-D) :=
        ⟨h.good.sub hd.good, by rwa [map_sub, sub_right_comm]⟩
      exact tl.add gx nx
    · rw [add_assoc]
      exact (le_sub_iff_add_le').mp l
  simpa using d

end OAI.NumberTheory.BSD.Split
