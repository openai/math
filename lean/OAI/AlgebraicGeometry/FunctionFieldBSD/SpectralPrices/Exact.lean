module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing
public import Mathlib.Data.ZMod.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.SpectralPrices.NoPatch
import Mathlib.Order.Interval.Finset.Fin
import all OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
No exact crossing resolution (modulo m).

Adapted from `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch` (especially
`Decoder`, `Straighten`, `Finish`); we prove that a hypothesized
crossing rule allows patch expansion. This contradicts the diagonal.
Numerics in the exact case are easier than for the original approximate
dyadic variant.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

open Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal Crossing

/-- Hypothetical resolution of a crossing modulo m; no dyadic factors
(the exponent field of each term is ignored). -/
@[expose] public def Resolution (m : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop,
    ∃ (I : Type) (_ : Fintype I) (t : I → Term w),
      Fintype.card I ≤ 2^(w/D) ∧
      (∀ i, (t i).Small 1) ∧
      ∀ a b c d, (if a = c ∧ b = d then (1:ZMod m) else 0) =
        ∑ i, ((t i).contract a b c d : ZMod m)

open Patch Polygon

variable {N w s k C m : ℕ}

def Expanded (m : ℕ) (P : Polygon N w s) (d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    (∀ i, (t i).e = 0) ∧
    ∀ x, (P.eval x : ZMod m) = ∑ i, ((t i).eval (encode x) : ZMod m)

variable {P : Polygon N w s}

theorem digits [NeZero m] (x : ZMod m) :
    ∃ g : Fin m → ℤ, (∀ i, |g i| ≤ 1) ∧ x = ∑ i, (g i : ZMod m) := by
  let j : Fin m := ⟨x.val, x.val_lt⟩
  refine ⟨fun i => if i < j then 1 else 0, fun _ => by dsimp only; split <;> simp, ?_⟩
  push_cast
  rw [← Finset.sum_filter, show Finset.univ.filter (· < j) = Finset.Iio j by ext; simp]
  simp [j]

theorem of_thin [NeZero m] {d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hd : m ≤ 2^d) :
    Expanded m P d := by
  obtain ⟨a,M,hM,eq⟩ := h
  choose g hg eg using fun i => digits (P.eval (a i) : ZMod m)
  choose t ht st et using fun k =>
    hM.finish (fun i => g i k) (fun i => hg i k) 0
  refine ⟨_, inferInstance, t, by simpa, fun i v => (st i v).mono (by omega), ht, fun x => ?_⟩
  have sp (y : Bdy w s) : splice (List.ofFn id) y x = y := by
    funext; simp [splice]
  have eq' := eq x x
  simp only [sp] at eq'
  rw [eq']
  simp_rw [et]
  push_cast
  simp_rw [eg, Finset.sum_mul]
  exact Finset.sum_comm

theorem of_spot (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {d d₁ d₂ : ℕ} {I : Type} [Fintype I]
    (t : I → Term k) (ht : ∀ i, (t i).Small 1)
    (htest : ∀ a b c e, (if a = c ∧ b = e then (1:ZMod m) else 0) =
      ∑ i, ((t i).contract a b c e : ZMod m))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*1+4) → Q.energy + k ≤ P.energy → Expanded m Q d₂)
    (hr : Fintype.card I ≤ 2^d₁) (hd : d₁+d₂ ≤ d) :
    Expanded m P d := by
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  choose J fin u hc hu hz ha using fun i => ih _ (hQ i) (he i)
  refine ⟨Sigma J, inferInstance, fun p => u p.1 p.2, ?_,
    fun _ => hu _ _, fun _ => hz _ _, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · rw [spot.eval_test, Fintype.sum_sigma]
    simp only [← ha, eq, Spot.test, Spot.resolved]
    push_cast
    simp_rw [htest, Finset.mul_sum]
    exact Finset.sum_comm

private theorem depth_lemma [NeZero m] (cross : Resolution m) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        Expanded m P (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C D hD
    have hcross := cross (D*2) (by omega)
    have hchild := ih (C+4*1+4) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD,
      eventually_exp 0 m D hD] with w hw child ge grows digits
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact of_thin (hP.thin hkN hs hsN save plan) (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨I,_,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine of_spot (d₂ := w/(D*2)) S hP hk t ht test ?_ hr ?_
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega

theorem straighten [NeZero m] (cross : Resolution m) (N C : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → Expanded m P w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he


public theorem impossible (hm : 2 ≤ m) (cross : Resolution m) : False := by
  classical
  have : Working (.residue m hm) := ⟨⟩
  have : NeZero m := ⟨by omega⟩
  apply no_patch
  intro K
  refine ⟨1, by decide, fun L H _ _ => ?_⟩
  filter_upwards [straighten cross (4*K) K] with w straighten
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,hz,eq⟩ := straighten s hs hsK P hp
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => ?_, fun x => ⟨fun i => hz _,?_⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply Piece.Bounds.masked
    exact ⟨by rw [hz,neg_mul]; exact neg_nonpos.mpr (by positivity),
        by rw [hz]; positivity, (hu _).mono (Nat.mul_le_mul_right _ (by omega)), fun _ _ => hu _⟩
  · conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [ite_eq_left hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => ((u i).eval (encode y) : ZMod m))).symm
    · simp [hx]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Prices
