module
public import OAI.NumberTheory.BSD.C02.Fiscal.Device
import OAI.NumberTheory.BSD.C02.Fiscal.Ribbon
import OAI.NumberTheory.BSD.C02.Compare.CombCard
import Mathlib.RingTheory.Valuation.Integral

/-!
# Matrix observation: nonarchimedean laws

Drop row scores at cost their amplitude. Apply an invertible row operation
over the integers of the ground field, leaving a Wire carrying the column
index (and scores), alongside a token recording the read symbol.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open Transcendence.Tensor ExtendedRiemannHypothesis Bose
open scoped Classical NNReal

variable {K L α : Type} [Field K] [Field L]
variable {W : Finset Site → ℝ} {v : AbsoluteValue L ℝ} (P : Price W v)

public lemma ultraval (hv : IsNonarchimedean v) (σ : K →+* L) {x : K}
    (hx : IsIntegral ℤ x) : v (σ x) ≤ 1 := by
  let u : Valuation L ℝ≥0 := {
    toFun := fun y => ⟨v y, v.nonneg _⟩
    map_mul' := fun _ _ => Subtype.ext (map_mul v ..)
    map_one' := Subtype.ext (map_one v)
    map_zero' := Subtype.ext (map_zero v)
    map_add_le_max' := fun x y => hv x y
  }
  have h : IsIntegral u.integer (σ x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) σ (Subsingleton.elim ..) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.property

lemma sheet_le {I J J' : Type} [Fintype J'] {p q : Site} {a : I → ℝ}
    {b : J → ℝ} {b' : J' → ℝ} {c c' : ℝ}
    {f : I → J → α → L} {f' : I → J' → α → L}
    (k : J → J' → L)
    (hf : ∀ i j x, f i j x = ∑ j', k j j' * f' i j' x)
    (hk : ∀ j j', v (k j j') ≤ 1)
    (hb : ∀ j j', b j + c ≤ b' j' + c') :
    Device.Le P ((sheet p q a b f).bonus c) ((sheet p q a b' f').bonus c') := by
  refine Device.le_sum ((Layout.atom q J').finite_supp) (fun x => (x.1.1,x.2))
    (fun x => k x.1.2 x.2) (fun _ _ _ h => ⟨h.1.1,h.2⟩) ?_
    (fun _ => Finset.univ) (by simp) ?_ ?_
  · exact Layout.At.pure (s := q) (fun _ _ h => congrArg₂ k (h.1.2 rfl) (h.2 rfl))
  · intro x
    funext y
    rw [Finset.sum_apply]
    exact hf ..
  · rintro ⟨⟨i,j⟩,j'⟩ _ _
    have := Real.log_nonpos (v.nonneg _) (hk j j')
    simp only
    linarith [hb j j']

section

variable {I X : Type} (p q : Site) (a : I → ℝ) (read : α → X)

/-- The stripped sheet. -/
abbrev stripped (L : Type) [Field L] : Device Site (α → L) :=
  sheet p q a (fun _ : I × X => 0)
    (fun i j x => if i = j.1 ∧ read x = j.2 then 1 else 0)

open ScoreSector

lemma bill_stripped [Fintype I] (r : Reader Site L (α → L)) :
    Device.bill P r (stripped p q a read L) =
     Device.bill P r (tokenDev L q read) +
       embedBot (soft (W {p,q}) (fun i => ↑(a i))) := by
  let D : Device Site L :=
    { X := I × I
      loc := Layout.wire p q I
      w := fun x => a x.1
      isScore := (Layout.isScore_atom p a).pull (Layout.local_fst _ _)
      val := wire I L }
  have hd : D.price P = _ := P.sector_wire p q a
  rw [← hd, Device.bill, Device.bill, ← Device.price_prod]
  let e : (r.X × (I × (I × X))) ≃ ((r.X × X) × (I × I)) :=
    ⟨fun (s,i,j,x) => ((s,x),i,j),
     fun ((s,x),i,j) => (s,i,j,x),fun _ => rfl, fun _ => rfl⟩
  refine Device.price_eq P e
    (fun _ _ _ h => ⟨⟨h.1,fun hq => by have := congrArg Prod.snd (h.2.2 hq); exact this⟩,
                       h.2.1,fun hq => by have := congrArg Prod.fst (h.2.2 hq); exact this⟩) ?_ ?_
  · rintro ⟨s,i,j,x⟩
    change (r.val s) (fun y => if i = j ∧ read y = x then 1 else 0)
      = (r.val s) (fun y => if read y = x then 1 else 0) * (if i = j then 1 else 0)
    by_cases h : i = j <;> simp [h, ← Pi.zero_def]
  · rintro ⟨s,i,j,x⟩
    change r.w s + (a i + 0) = r.w s + 0 + a i
    simp

end

section

variable {I : Type} [Fintype I] [Nonempty I]

lemma soft_scale (w : I → ℝ) (s A : ℝ) (hA : A ≠ 0) :
    soft (s*A) (fun i => (s * w i : ℝ)) =
      (↑(s * (A * Real.log (∑ i, Real.exp (w i / A)))) : WithBot ℝ) := by
  by_cases hs : s = 0
  · simp only [hs, zero_mul]
    rw [soft_const, zero_mul, WithBot.coe_zero, zero_add]
  rw [soft, ite_eq_right (mul_ne_zero hs hA)]
  simp_rw [scaleBot_coe, expBot_coe, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hs,
    inv_mul_eq_div]
  rw [logBot_of_ne_zero (by positivity), scaleBot_coe, mul_assoc]

end

namespace Cash

public lemma wire_bounds (w : Cash K) {t : ℕ+} (h : w.Regular t) :
    w.b ≤ w.wire t ∧ w.wire t ≤ 2 * w.a + w.b := by
  have hs := soft_scale (w.g t).score 1 w.A w.A_pos.ne'
  simp only [one_mul] at hs
  have hl := soft_mono w.A_pos.le
    (fun i => WithBot.coe_le_coe.mpr (abs_le.mp (h.1 i)).1)
  have hu := soft_mono w.A_pos.le
    (fun i => WithBot.coe_le_coe.mpr (abs_le.mp (h.1 i)).2)
  rw [hs, soft_const, (w.g t).card_col, ← WithBot.coe_add, WithBot.coe_le_coe] at hl hu
  unfold wire rent
  constructor <;> linarith

end Cash

namespace Invoice

variable (σ : K →+* L) (t : ℕ+) (z : Invoice (.cash K) α)

abbrev stripped (L : Type) [Field L] :=
  Mill.stripped z.col z.row (fun i => z.size * (Cash.g z.val t).score i) z.read L

lemma stripped_bonus (hz : 0 ≤ z.size)
    (hm : W {z.col,z.row} = rho z.col z.row) (c : ℝ) :
    Device.Same P ((z.stripped t L).bonus (z.size * (c - Cash.rent z.val t)))
      ((tokenDev L z.row z.read).bonus (z.size * (Cash.wire z.val t + c))) := by
  refine ⟨fun r => ?_⟩
  rw [Device.bill_bonus, Device.bill_bonus, bill_stripped, hm, z.rho_eq hz,
    soft_scale _ _ _ (Cash.A_pos _).ne', ScoreSector.embedBot_coe, add_assoc,
    ← EReal.coe_add, Cash.wire]
  congr 2
  ring

/-- The contextual covering inequality for a matrix observation.
Indeed row score amplitudes are all that is lost upon stripping. -/
public theorem cover (hz : 0 ≤ z.size)
    (hm : W {z.col,z.row} = rho z.col z.row)
    {r : ℝ} (hr : ∀ i, |(Cash.h z.val t).score i| ≤ r) :
    Device.Le P
      ((tokenDev L z.row z.read).bonus (z.size * (Cash.wire z.val t - r)))
      (z.device t σ) ∧
    Device.Le P (z.device t σ)
      ((tokenDev L z.row z.read).bonus (z.size * (Cash.wire z.val t + r))) := by
  constructor
  · refine (z.stripped_bonus P t hz hm (-r)).ge.trans ?_
    unfold device stripped Mill.stripped
    refine sheet_le P (fun j j' => σ (Cash.inverse z.val t j.2 j.1 j')) ?_ ?_ ?_
    · intro i j x
      simp_rw [mul_comm (σ (Cash.inverse ..)), ← map_mul, ← map_sum]
      rw [Cash.coeff_mul_inverse]
      split <;> simp
    · intro j j'
      exact ultraval P.ultra σ (Cash.inverse_integral ..)
    · intro j j'
      have := mul_le_mul_of_nonneg_left (abs_le.mp (hr j')).1 hz
      linarith
  · refine Device.Le.trans ?_ (z.stripped_bonus P t hz hm r).le
    unfold device stripped Mill.stripped
    refine sheet_le P (fun j j' => σ (Cash.coeff z.val t j'.2 j'.1 j)) ?_ ?_ ?_
    · intro i j x
      simp [Fintype.sum_prod_type, ite_and]
    · intro j j'
      exact ultraval P.ultra σ (Cash.coeff_integral ..)
    · intro j j'
      have := mul_le_mul_of_nonneg_left (abs_le.mp (hr j)).2 hz
      linarith

public theorem same_zero (hz : z.size = 0) :
    Device.Same P (z.device t σ) (tokenDev L (scene.core z.center) z.read) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun i => |(Cash.h z.val t).score i|)).bddAbove
  have hm : W {z.col,z.row} = rho z.col z.row := by
    rw [z.rho_eq hz.ge, hz]
    simp [col, row, hz, P.width_singleton]
  obtain ⟨lo,hi⟩ := z.cover P σ t hz.ge hm
    (r := r) (fun i => hr (Set.mem_range_self i))
  rw [hz, zero_mul, row, hz, whereAt_zero] at lo hi
  refine (hi.antisymm lo).trans ⟨fun _ => ?_⟩
  rw [Device.bill_bonus, EReal.coe_zero, add_zero]

public theorem cashBounds (hz : 0 ≤ z.size)
    (hm : W {z.col,z.row} = rho z.col z.row) (hr : Cash.Regular z.val t) :
    Device.Le P (tokenDev L z.row z.read) (z.device t σ) ∧
    Device.Le P (z.device t σ)
      ((tokenDev L z.row z.read).bonus (z.size * (2 * Cash.a z.val + 2 * Cash.b z.val))) := by
  obtain ⟨lo,hi⟩ := z.cover P σ t hz hm hr.2
  obtain ⟨hl,hu⟩ := Cash.wire_bounds _ hr
  constructor
  · refine Device.Le.trans ⟨fun _ => ?_⟩ lo
    rw [Device.bill_bonus]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (mul_nonneg hz (sub_nonneg.mpr hl)))
  · refine hi.trans ⟨fun _ => ?_⟩
    rw [Device.bill_bonus, Device.bill_bonus]
    exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (by linarith) hz))

end Invoice
end OAI.NumberTheory.BSD.C02.Mill
