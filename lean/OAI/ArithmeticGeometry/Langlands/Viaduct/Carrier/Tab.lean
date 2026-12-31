module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker.Drop
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Manifest.Surplus

/-!
# Representing demand by a scalar cut
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


namespace Locker
variable [R.Coherent] {S : Scalar R} {c : V.Cut} (d : Locker S c)

lemma test [R.NeutralTensor] (r : ℝ) :
    ∃ z : (V.tensor d.T).Cut, S.Has z ∧ z ⊓ north V d.s = ⊥ ∧ rk z = lever d.heel d.box r ∧
      ∀ x y : V.Cut, lever d.heel (d.flap x) r ≤
        rk (east d.T y ⊓ z) + gap x y * slack d.s := by
  obtain ⟨t,ht,sup,inf⟩ := d.comp
  have sup' : north V d.s ⊔ north V t = ⊤ := by rw [← north_sup, sup, north_top]
  have inf' : north V d.s ⊓ north V t = ⊥ := by rw [← north_inf, inf, north_bot]
  let p (y : (V.tensor d.T).Cut) := (y ⊔ north V d.s) ⊓ north V t
  have hp {y} (hy : d.heel ≤ y) (h : y ≤ d.box) :
      rk (p y) = rk y - rk d.heel := by
    have r1 := rk_sup_add_rk_inf y (north V d.s)
    rw [north_heel d hy h] at r1
    have r2 := rk_sup_add_rk_inf (north V d.s) (north V t)
    rw [sup', inf', rk_bot] at r2
    have r3 := rk_sup_add_rk_inf (y ⊔ north V d.s) (north V t)
    rw [sup_assoc, sup', sup_top_eq] at r3
    dsimp only [p]
    linarith

  obtain ⟨l,r'⟩ := demand_mem d.heel_le r
  have bs := S.clear d.all_neutral d.clear
  have vs := S.cyl d.main d.has
  have hm := S.opt d.heel_paid d.heel_le (S.inf bs vs) bs r
  refine ⟨_, S.inf (S.sup hm vs) (S.cyl d.main ht), ?_, hp l r', ?_⟩
  · rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf le_rfl inf_le_right).trans_eq inf')
  intro x y
  let q := demand d.heel (d.flap x) r
  have lo : d.heel ≤ q := (demand_mem (d.heel_flap x) r).1
  have hi : q ≤ d.flap x := (demand_mem (d.heel_flap x) r).2
  have lo' : d.heel ≤ q ⊓ crate y d.s :=
    le_inf lo (inf_le_right.trans le_sup_right)
  have hi' : q ⊓ crate y d.s ≤ d.box :=
    inf_le_left.trans (hi.trans (d.flap_le x))
  have h : p (q ⊓ crate y d.s) ≤ east d.T y := by
    have eq : crate y d.s ⊓ crate y t = crate y (d.s ⊓ t) :=
      (Sb.boxPlus_inf y d.s t).symm
    rw [inf, crate_bot] at eq
    rw [← eq]
    exact inf_le_inf (sup_le inf_le_right le_sup_right) le_sup_right

  have hq : q ⊓ crate y d.s ≤ demand d.heel d.box r :=
    inf_le_left.trans (demand_mono d.heel_paid (d.heel_flap x) (d.flap_le x) _)
  have he : p (q ⊓ crate y d.s) ≤ east d.T y ⊓ p (demand d.heel d.box r) :=
    le_inf h (inf_le_inf (sup_le_sup hq le_rfl) le_rfl)
  have hr := rk_mono he
  rw [hp lo' hi'] at hr
  change rk q - rk d.heel ≤ rk (east d.T y ⊓ p (demand d.heel d.box r)) + _
  have gh := gap_mono_left ((hi.trans inf_le_right) : q ≤ crate x d.s) (crate y d.s)
  rw [gap_crate, gap] at gh
  linarith

lemma aboard [R.NeutralTensor] {F : Manifest V} (hf : F.Permit S)
    (x : F.ι → V.Cut) :
    ∑ i,
        (tension d.heel (d.flap (x i)) 0 - tension d.heel (d.flap (x i)) d.L -
          d.L * slack d.s * gap (x i) (F.x i)) ≤
      F.t * fee d.heel + d.L * (F.profit F.win * slack d.s) := by
  let g (i : F.ι) := slack d.s * gap (x i) (F.x i)
  let f (i : F.ι) (u : ℝ) := tension d.heel (d.flap (x i)) u + u * g i
  have hu (i) : Force (f i) (fun u => lever d.heel (d.flap (x i)) u - g i) := by
    intro u v
    dsimp only [f]
    linarith [force_lever d.heel_paid (d.heel_flap (x i)) u v]
  have he (u : ℝ) : ∑ i, (lever d.heel (d.flap (x i)) u - g i) ≤
      F.t * lever d.heel d.box u + F.profit F.win * slack d.s := by
    obtain ⟨z,hz,dis,eq,h⟩ := d.test u
    rw [← eq]
    refine le_trans ?_ (Manifest.budget hf d.neutral hz (S.cyl d.main d.has) dis)
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [g]
    linarith [h (x i) (F.x i)]
  have hs := (Force.sum hu).compare
    ((force_lever d.heel_paid d.heel_le).smul F.tn) he d.Lpos.le

  rw [sub_zero, ← Finset.sum_sub_distrib, ← mul_sub] at hs
  refine le_trans ?_ (hs.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left d.drop_box F.tn) _))
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  dsimp only [f,g]
  ring

end Locker

variable [R.Coherent] [R.NeutralTensor] [R.IsDense]
  {S : Scalar R} {c : V.Cut} {p : V.Cut → ℝ} {F : Manifest V}

lemma Seal.bound (h : Seal S c p) (hf : F.Permit S) :
    ∑ i, p (F.x i) ≤ F.t * slack c + F.profit F.win := by
  have est (ε : ℝ) (hε : 0 < ε) :
      ∑ i, (p (F.x i) - 3 * ε) ≤ F.t * (slack c + ε) + F.profit F.win := by
    choose x paid dist using fun i => Metric.mem_closure_iff.mp (V.dense (F.x i)) ε hε
    obtain ⟨d,lo⟩ := h.pack (ι := Option F.ι) (Option.elim' ⊥ x)
      (by rintro (_ | i); exact .bot _; exact paid i) ε hε
    have s := mul_pos d.Lpos d.pos
    apply le_of_mul_le_mul_left _ s
    refine le_trans ?_ ((d.aboard hf x).trans ?_)

    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have a : fee (d.flap (x i)) ≤ _ * (slack c - p (x i) + ε) := lo (some i)
      have b : p (F.x i) - 3 * ε + gap (x i) (F.x i) ≤ p (x i) - ε := by
        have g := gap_le_rdist (x i) (F.x i)
        rw [← dist_eq_rdist, dist_comm] at g
        linarith [h.close (F.x i) (x i), dist i]
      linarith [mul_le_mul_of_nonneg_left b s.le, d.drop (show Paid (x i) from paid i)]
    · rw [mul_add, mul_left_comm _ F.t]
      apply add_le_add _ (by apply le_of_eq; ring)
      apply mul_le_mul_of_nonneg_left _ F.tn
      simpa [Locker.heel,h.bot] using lo none
  have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun ε : ℝ => ∑ i, (p (F.x i) - 3 * ε))
      (𝓝[>] 0) (𝓝 (∑ i, p (F.x i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa using (t.const_mul 3).const_sub (p (F.x i))
  exact le_of_tendsto_of_tendsto hu
    (by simpa using ((t.const_add (slack c)).const_mul F.t).add_const (F.profit F.win))
    (eventually_mem_nhdsWithin.mono est)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
