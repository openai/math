module

public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
import OAI.NumberTheory.BSD.C02.Entropy.FullOps
import OAI.NumberTheory.HeckeWeil.AR.Escape

/-!
# Shapes for the active-slot argument

Varying-duration cut families with exact suffixes; closure under finite sum
and maps. Superadditivity of length gives global lower bounds from arbitrarily
short durations (when lower bounds are easier, e.g. by a digit annihilator
for short pieces). Exact lengths give squared norm formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.FullPages
open HeckeWeil.AR HeckeWeil.Ent
open scoped Topology

variable {s : HeckeWeil.Ent.Scale} {K : NF}
variable {v : K.Pl} {d : ℝ} {A B : Reg s}

/-- Pattern of a cut family as the duration varies from 0 to D.
All cuts live on a common page (d). -/
structure Shape (P : FullPages s K) (D : ℝ) (X : ℝ → (P.L v d).Cut A) : Prop where
  bound {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ D) :
    P.loc (X u) ≤ anchor u
  mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (huD : u ≤ D) :
    X t ≤ X u
  suffix_eq {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (huD : u ≤ D) :
    P.loc (X u) ⊔ anchor t = shift (P.loc (X (u - t))) t

variable {P : FullPages s K} {D : ℝ} {X : ℝ → (P.L v d).Cut A}

namespace Shape

theorem map (h : P.Shape D X) (f : Value B A) :
    P.Shape D (fun u ↦ ((P.L v d).map f).map (X u)) where
  bound {u} hu huD := by
    have g : P.loc (X u) ≤ P.loc (⊤ : (P.L v u).Cut A) :=
      by rw [loc_top, max_eq_left hu]; exact h.bound hu huD
    apply (P.loc_map_mono f g).trans
    simpa only [max_eq_left hu] using (P.cap_loc (((P.L v u).map f).map ⊤)).2
  mono ht htu huD :=
    ((P.L v d).map f).map_mono (h.mono ht htu huD)
  suffix_eq ht htu huD :=
    P.map_suffix f _ _ _ ht (h.suffix_eq ht htu huD)

theorem bot : P.Shape D (fun _ ↦ (⊥ : (P.L v d).Cut A)) where
  bound hu _ := by rw [loc_bot]; exact monotone_shift _ hu
  mono _ _ _ := le_rfl
  suffix_eq ht _ _ := by
    rw [loc_bot, sup_eq_right.mpr (anchor_mono ht), anchor_zero]; rfl

theorem sup {Y : ℝ → (P.L v d).Cut A}
    (hX : P.Shape D X) (hY : P.Shape D Y) :
    P.Shape D (fun u ↦ X u ⊔ Y u) where
  bound hu huD := by rw [loc_sup]; exact sup_le (hX.bound hu huD) (hY.bound hu huD)
  mono ht htu huD := _root_.sup_le_sup (hX.mono ht htu huD) (hY.mono ht htu huD)
  suffix_eq ht htu huD := by
    rw [loc_sup, loc_sup, shift_sup, ← hX.suffix_eq ht htu huD, ← hY.suffix_eq ht htu huD]
    ac_rfl

theorem finset_sup {ι : Type*} (s : Finset ι) {X : ι → ℝ → (P.L v d).Cut A}
    (h : ∀ i ∈ s, P.Shape D (X i)) :
    P.Shape D (fun u ↦ s.sup fun i ↦ X i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using bot
  | insert i s _ ih =>
    simp only [Finset.sup_insert]
    rw [Finset.forall_mem_insert] at h
    exact h.1.sup (ih h.2)

theorem gap_anchor (h : P.Shape D X) {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (huD : u ≤ D) :
    gap (P.loc (X u)) (anchor t) = len (X (u - t)) := by
  rw [gap_eq_sup, h.suffix_eq ht htu huD, len_shift, len_anchor, P.len_loc]
  ring

theorem superadd (h : P.Shape D X) {t u : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (huD : u ≤ D) :
    len (X t) + len (X (u - t)) ≤ len (X u) := by
  rw [← h.gap_anchor ht htu huD, ← P.len_loc, ← P.len_loc (X u), gap]
  have g := len_mono <| le_inf
    (P.loc_mono (h.mono ht htu huD)) (h.bound ht (htu.trans huD))
  linarith

theorem lower_nsmul (h : P.Shape D X) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : n * t ≤ D) :
    n * len (X t) ≤ len (X (n*t)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul] using len_nonneg (X 0)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, add_comm]
    have g := h.superadd ht (le_add_of_nonneg_left (by positivity)) hn
    rw [add_sub_cancel_right] at g
    exact le_trans (add_le_add_right (ih (by linarith)) _) g

open Filter in
theorem lower (h : P.Shape D X) (hD : 0 ≤ D) (r : ℝ)
    (hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ D → t * r ≤ len (X t)) :
    D * r ≤ len (X D) := by
  rcases hD.eq_or_lt with hD|hD
  · rw [← hD, zero_mul]; exact len_nonneg _
  have g : Tendsto (fun n : ℕ ↦ D / n) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Set.mem_Ioi.mpr (by positivity)
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (1 : ℕ)).and (g.eventually hsmall)).exists
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : n * (D / n) = D := by field_simp
  apply le_trans _ ((h.lower_nsmul n (by positivity) he.le).trans_eq (by rw [he]))
  nth_rw 1 [← he]
  rw [mul_assoc]
  gcongr
  exact hs (div_le_self hD.le hn1)

private theorem size_of_call {Y : Type*} [WBT Y] (x : Y) (hD : 0 ≤ D) (r : ℝ)
    (hx : 0 ≤ x) (hD' : x ≤ anchor D)
    (hc : ∀ t, 0 ≤ t → t ≤ D → call 0 x t = (D-t) * r) :
    size x ^ 2 = D ^ 2 * r := by
  have h : ∫ t in (0:ℝ)..D, (D-t)*r
      = -(excess (shift 0 D) x ^ 2) / 2 - -(excess (shift 0 0) x ^ 2) / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -(excess (shift 0 t) x ^ 2) / 2)
      ?_ ((by fun_prop : Continuous fun t ↦ (D-t)*r).intervalIntegrable _ _)
    rw [Set.uIcc_of_le hD]
    exact fun t ht ↦ (hc t ht.1 ht.2) ▸ deriv_excess 0 x t
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_id,
    excess_of_le (show x ≤ shift 0 D from hD'), shift_zero, excess, inf_eq_right.mpr hx,
    dist_comm, ← size] at h
  linarith

theorem size_sq (h : P.Shape D X) (hD : 0 ≤ D) (r : ℝ)
    (hr : ∀ t, 0 ≤ t → t ≤ D → len (X t) = t * r) :
    size (P.loc (X D)) ^ 2 = D ^ 2 * r := by
  refine size_of_call _ hD r (by simpa using (P.cap_loc (X D)).1) (h.bound hD le_rfl) ?_
  exact fun t ht htD ↦ (h.gap_anchor ht htD le_rfl).trans
    (hr _ (sub_nonneg.mpr htD) (sub_le_self _ ht))

end Shape
end OAI.NumberTheory.BSD.C02.FullPages
