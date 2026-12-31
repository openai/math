module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoMatcalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Further matrix norm tools

* `MatOp.one_of_left`: a left inverse is also a right inverse for
  a compact perturbation of the identity. Proof idea: for `A=1-UV`
  with finite-dimensional middle index, pass to `1-VU` and apply
  finite-dimensional linear algebra. General case by first dividing
  out a small perturbation (Neumann series).
* Operator interpolation (`MBd.interp`, `RMB.interp`, `RMB.interp_const`).
  The mixing parameter is ordinary; the asymptotic relation (big or little)
  is preserved. `interp_left`, `interp_right` can combine big and little.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

open Micro Ultra

variable {I J : Type}

theorem MMaps.ready {A : MatOp I J} (h : MMaps 1 1 A) :
    Ready (wtDom 1) (wtDom 1) A :=
  .of_mmaps (.of_forall h)

namespace MatOp
open scoped Matcalc

variable {A B : MatOp I I}

theorem one_of_left_finite [Finite I] (he : B ⊚ A = 1) : A ⊚ B = 1 := by
  have h (x) : B (A x) = x := by
    rw [← mul_ap_finSupp (by exact Set.toFinite _), he, one_ap]
  have hs := LinearMap.surjective_of_injective (Function.LeftInverse.injective h)
  apply run_inj
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  rw [mul_ap_finSupp (by exact Set.toFinite _), h, one_ap]

theorem one_of_left_rank [Finite J] {U : MatOp J I} {V : MatOp I J}
    (hu : MMaps 1 1 U) (hv : MMaps 1 1 V) (hb : MMaps 1 1 B)
    (he : B ⊚ A = 1) (ha : A = 1 - U ⊚ V) :
    A ⊚ B = 1 := by
  subst A
  have h : (1 - V ⊚ U) ⊚ (1 + V ⊚ B ⊚ U) = 1 := by
    apply one_of_left_finite
    matcalc [he] using [hu.ready, hv.ready, hb.ready]
  have g : (1 - U ⊚ V) ⊚ (1 + U ⊚ (1 + V ⊚ B ⊚ U) ⊚ V) = 1 := by
    matcalc [h] using [hu.ready, hv.ready, hb.ready]
  have : B = 1 + U ⊚ (1 + V ⊚ B ⊚ U) ⊚ V := by
    matcalc [he] subtracting [congrArg (fun T => B ⊚ T) g.symm]
      using [hu.ready, hv.ready, hb.ready]
  rw [this]
  exact g

theorem one_of_left_small_rank [Finite J] {U : MatOp J I} {V : MatOp I J}
    {E : MatOp I I} {c : ℝ}
    (hu : MMaps 1 1 U) (hv : MMaps 1 1 V) (hs : MBd 1 1 E c) (hc : c < 1)
    (hb : MMaps 1 1 B) (he : B ⊚ A = 1) (ha : A = 1 - E - U ⊚ V) :
    A ⊚ B = 1 := by
  have hm : MMaps 1 1 A := by rw [ha]; exact (.sub (.sub .one hs.maps) (hu.mul hv))
  have hn := (hs.neumann hc).maps
  have h : (A ⊚ E.neumann) ⊚ ((1 - E) ⊚ B) = 1 := by
    apply one_of_left_rank hu (hv.mul hn) ((MMaps.one.sub hs.maps).mul hb)
    · matcalc [he, hs.mul_neumann hc]
        using [hm.ready, hb.ready, hs.maps.ready, hn.ready]
    · rw [ha, sub_mul, hs.mul_neumann hc, hu.mul_assoc hv hn]
  rwa [hm.mul_assoc hn ((MMaps.one.sub hs.maps).mul hb),
    ← hn.mul_assoc (MMaps.one.sub hs.maps) hb, hs.neumann_mul hc, one_mul] at h

/-- A left inverse is a right inverse for a compact perturbation,
where compactness is witnessed by a strictly stronger weight. -/
theorem one_of_left {z : Wt I} (hb : MMaps 1 1 B) (he : B ⊚ A = 1)
    (hk : MMaps 1 z (1 - A)) (hz : CompactWt z 1) :
    A ⊚ B = 1 := by
  have hi : MMaps z 1 (1 : MatOp I I) := by
    rw [MMaps, run_one]; exact hz.maps
  have hk' := hi.mul hk
  rw [one_mul] at hk'
  obtain ⟨c, hk⟩ := hk
  have hc : 0 < c + 1 := add_pos_of_nonneg_of_pos hk.nonneg one_pos
  obtain ⟨t, ht⟩ := hz.bd_tail (inv_pos.mpr hc)
  let s := (t : Set I)
  have hp : MBd z 1 (proj sᶜ) (c + 1)⁻¹ := by rw [MBd, run_proj]; exact ht
  have hs := hp.mul hk
  have hsm : (c + 1)⁻¹ * c < 1 := by
    rw [inv_mul_eq_div, div_lt_one hc]
    exact lt_add_one _
  have hv : MMaps 1 1 (reindex (Subtype.val : s → I)) :=
    (MBd.reindex 1 Subtype.val_injective).maps
  have hu := hv.self.dag_one.maps
  apply one_of_left_small_rank hu (hv.mul hk') hs hsm hb he
  rw [← hu.mul_assoc hv hk', dag_mul_reindex Subtype.val_injective,
    Subtype.range_val, sub_sub, ← add_mul, add_comm, proj_add_compl,
    one_mul, sub_sub_cancel]

end MatOp

section Interpolation

variable {w w' : Wt I} {z z' : Wt J} {A : MatOp I J}

theorem MBd.interp {c c' θ : ℝ} (h : MBd w z A c) (g : MBd w' z' A c')
    (hθ : θ ∈ Set.Icc 0 1) :
    MBd (w.mix w' θ) (z.mix z' θ) A (c ^ (1 - θ) * c' ^ θ) :=
  h.bd.interp g hθ

theorem MMaps.interp {θ : ℝ} (h : MMaps w z A) (g : MMaps w' z' A)
    (hθ : θ ∈ Set.Icc 0 1) :
    MMaps (w.mix w' θ) (z.mix z' θ) A :=
  h.maps.interp g hθ

private theorem powers_zero (b : Budget) : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  have h : x ^ n ≲[b] 1 := by
    clear hn
    induction n with
    | zero => simp only [pow_zero]; exact .refl _
    | succ n ih => simpa only [pow_succ, mul_one] using ih.mul hx
  refine Budget.Bound.trans (b.of_bound ?_) h
  exact ⟨1, one_pos, hn.mono fun he => by
    change |x ^ d| ≤ 1 * |x ^ n|
    rw [he, one_mul]⟩

end Interpolation

namespace RMB
open scoped FilterAll

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop}
variable {x c c' : Hy ℝ} {θ : ℝ}

private theorem powLe (h : x ≲[b] c) (hθ : 0 ≤ θ) :
    x ^ θ ≲[b] |c| ^ θ :=
  (h.trans (b.of_bound (abs_same c).2)).rpow (powers_zero b)
    (.const θ) (.of_forall hθ) (.of_forall (abs_nonneg _))

variable [gr : GRel R b]
include gr

private theorem powRel (hx : Ev (0 ≤ x)) (h : R x c) (hθ : 0 < θ) :
    R (x ^ θ) (|c| ^ θ) := by
  rcases gr.either with rfl | rfl
  · exact powLe h hθ.le
  rcases GRel.post h (b.of_bound (abs_same c).2) with hz|lt
  · exact .inl (hz.mono fun he => by
      change x ^ θ = 0
      change x = 0 at he
      rw [he, Real.zero_rpow hθ.ne'])
  · exact .inr fun ge => lt ((Budget.bound_rpow_iff (powers_zero b) (.const θ)
      (.of_forall hθ) (.of_forall (abs_nonneg _)) hx).mp ge)

variable {K L : Hy Type} {w w' : [UIdx] → Wt K} {z z' : [UIdx] → Wt L}
variable {T : [UIdx] → MatOp K L}

theorem interp_left (h : RMB R w z T c) (g : OMB b w' z' T c')
    (hθ : θ ∈ Set.Ico 0 1) :
    RMB R (w.mix w' θ) (z.mix z' θ) T (|c| ^ (1 - θ) * |c'| ^ θ) :=
  let ⟨u, h, hc⟩ := h
  let ⟨v, g, hc'⟩ := g
  ⟨u ^ (1 - θ) * v ^ θ, filter_all _ => MBd.interp ¡h ¡g ⟨hθ.1, hθ.2.le⟩,
    GRel.mul_left (powRel (h.mono fun h => h.nonneg) hc (sub_pos.mpr hθ.2)) (powLe hc' hθ.1)⟩

theorem interp_right (h : OMB b w z T c) (g : RMB R w' z' T c')
    (hθ : θ ∈ Set.Ioc 0 1) :
    RMB R (w.mix w' θ) (z.mix z' θ) T (|c| ^ (1 - θ) * |c'| ^ θ) :=
  let ⟨u, h, hc⟩ := h
  let ⟨v, g, hc'⟩ := g
  ⟨u ^ (1 - θ) * v ^ θ, filter_all _ => MBd.interp ¡h ¡g ⟨hθ.1.le, hθ.2⟩,
    GRel.mul_right (powLe hc (sub_nonneg.mpr hθ.2)) (powRel (g.mono fun g => g.nonneg) hc' hθ.1)⟩

theorem interp (h : RMB R w z T c) (g : RMB R w' z' T c')
    (hθ : θ ∈ Set.Icc 0 1) :
    RMB R (w.mix w' θ) (z.mix z' θ) T (|c| ^ (1 - θ) * |c'| ^ θ) := by
  rcases hθ.2.lt_or_eq with lt | rfl
  · exact interp_left h g.bound ⟨hθ.1, lt⟩
  · exact interp_right h.bound g ⟨one_pos, le_rfl⟩

theorem interp_const (h : RMB R w z T c) (g : RMB R w' z' T c)
    (hθ : θ ∈ Set.Icc 0 1) :
    RMB R (w.mix w' θ) (z.mix z' θ) T c := by
  apply (interp h g hθ).trans_base
  simpa only [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hθ.2) hθ.1,
    sub_add_cancel, Real.rpow_one] using (abs_same c).1

end RMB

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
