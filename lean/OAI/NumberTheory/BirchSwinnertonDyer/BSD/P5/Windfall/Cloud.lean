module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FinPin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Jump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Rotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Inspect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin

/-! # Unary detecting cloud -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory P2 P3 P4 BSD.Bound Log SharedCat

namespace Porch
variable {α : Type} {b : Budget α}
open Real


/-- A prime cloud covering width plus margin.
Mass at least the width plus the margin.
Use exactly the rounded-up number, starting beyond a fixed exceptional segment.
-/
theorem cloud {w : Ctrl b.u ℝ} (hw : 0 ≤ w) {c : α → ℝ} (hc : Lin b.u c)
    {K : ℝ} (hK : 0 < K) (m : ℕ) :
    ∃ f : Fringe b, ∃ p : PinPrime f.top.u, ∃ L : Cut (Ctrl f.top.u ℝ),
      w + hc.mult K ≤ mass f.total ∧
      f.piece = (p.pole L).val ∧
      (∀ i, L.val i = exp (c (f.drop i))) ∧
      (∀ i, m < (p.p i).val) ∧
      (Poly b.u (fun i => w i / exp (c i)) → Poly f.top.u (fun i => p.p i)) := by
  let a (i) := w i / exp (c i)
  have ga : ExpLin b.u a := (w.expLin.mul hc.neg.exp).congr fun _ => by
    rw [exp_neg]; exact (div_eq_mul_inv ..).symm

  let n i := ⌈a i + K⌉₊
  have pos (i) := add_pos_of_nonneg_of_pos (div_nonneg (hw i) (exp_pos (c i)).le) hK
  have bound (i) : |(n i : ℝ)| ≤ a i + K + 1 :=
    le_trans (abs_of_nonneg (by positivity)).le (Nat.ceil_lt_add_one (pos i).le).le
  let Q := PinBatch.consecutive (m := fun _ => m) (n := n) (.const ..)
    (((ga.add (.const _ K)).add (.const _ 1)).of_le' bound)
  let f : Fringe b := ⟨Q,fun i => Nat.ceil_pos.mpr (pos i),⟨_,hc.exp⟩,fun _ => (exp_pos _).le⟩
  let p : PinPrime f.top.u :=
    ⟨fun i => Q.prime _ i.2,(Q.exp_upper.comp f.drop).of_le' fun i => by
      rw [abs_of_nonneg (by positivity)]
      exact Q.prime_le ..⟩
  refine ⟨f,p,⟨_,map_nonneg f.dup f.depth_nonneg⟩,?_,?_,fun _ => rfl,?_,?_⟩
  · intro i
    change w i + K * exp (c i) ≤ (exp (c i) • Q.total i).width
    rw [Pole.width_smul,Q.total_width,mul_comm (exp _)]
    apply (div_le_iff₀ (exp_pos _)).mp
    rw [add_div,mul_div_cancel_right₀ _ (exp_pos _).ne']
    exact Nat.le_ceil _
  · exact Ctrl.ext (funext fun ⟨i,j⟩ => by
      rw [f.piece_apply, Fringe.patch, PinBatch.mask, Finset.sum_singleton]
      rfl)
  · rintro ⟨i,j⟩
    exact lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime (m+j.val))
  · intro ha
    have hn := ((ha.add (.const _ K)).add (.const _ 1)).of_le' bound
    have hu : Poly b.u Q.upper :=
      (((Poly.const b.u 4).mul (((Poly.const b.u m).add hn).add (.const _ 1))).pow 2).of_le'
        fun i => by
          change |(Nat.nth Nat.Prime (m+n i) : ℝ)| ≤ _
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast nth_prime_le _
    apply (hu.comp f.drop).of_le'
    intro i
    rw [abs_of_nonneg (by positivity)]
    exact Q.prime_le ..

end Porch


variable {α : Type} {b : Budget α} {C : Context} {P : Primary}
variable {c c' : α → ℝ} {B : α → AxBlock ℝ Unit}
variable (u : Bill C P b B () c) (v : Bill C P b B () c')
variable {d : OTb b.loose Unit} {s : Cut (Ctrl b.loose.u ℝ)}

open Real

theorem Bill.cloud_jump (h : c ≤ c')
    (cash : Bool) (room : ∀ i, Roomy C (B i) 5)
    (den : cash = true → Poly b.loose.u (u.ratio d))
    (hw : 0 ≤ d.width ()) (hc : Concentrated u.dress.Y d) :
    ((u.ward d).opt cash).PSM ((v.ward d).opt cash) ((Γmap (u.jump v)).app d) := by
  obtain ⟨m,k⟩ := ((Filter.mem_cofinite.mp P.eventually_goodAt).image Subtype.val).bddAbove
  obtain ⟨f,p,L,w,e,t,g,y⟩ := Porch.cloud hw u.hc (fee_pos C P) (max 2 m)
  refine u.inspect v h d f cash (((u.paid_jump v h).app d).opt cash) hc w ?_
  have q : (⟨f.piece,f.piece_nonneg⟩ : Cut _) = p.pole L := Subtype.ext e
  rw [q]
  refine (Wheel.rotation (u.pull f.drop) (v.pull f.drop) cash (fun _ => h _) (fun _ => room _)
    p (fun i => ne_of_gt (lt_of_le_of_lt (le_max_left _ _) (g i))) (fun i => ?_)
    (fun h => y (den h)) L (K := (log 2)⁻¹) (fun i => ?_) _).psm
  · by_contra n
    exact not_le_of_gt (g i) ((k ⟨p.p i,n,rfl⟩).trans (le_max_right ..))
  · rw [t,mul_comm _ (exp _),mul_assoc]
    exact le_mul_of_one_le_right (exp_pos _).le ((le_inv_mul_iff₀ (log_pos (by norm_num))).mpr
      (by rw [mul_one]; exact log_le_log (by norm_num) (by exact_mod_cast (p.p i).property.two_le)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
