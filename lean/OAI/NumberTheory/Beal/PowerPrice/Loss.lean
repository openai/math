module

public import OAI.NumberTheory.Beal.PowerPrice.Zoom
public import OAI.NumberTheory.Beal.ScaledModel.Rate

import OAI.NumberTheory.Beal.Gauss.Calm
import OAI.NumberTheory.Beal.Gauss.LocalModel

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Degree OAI.NumberTheory.Transcendence.Arith Finset Asymptotic Filter Real

variable {S : Type} [Fintype S]

private lemma telescope {Ω Y : Type} {U : Ultrafilter Ω} [Zero Y]
    (P : (Ω → S → Y) → Asymptotic U) (f : Ω → S → Y) (g : S → Asymptotic U)
    (h : ∀ (s : S) (a b : Ω → S → Y), (∀ j, a j s = 0) → (∀ j, b j s = f j s) →
      (∀ j t, t ≠ s → b j t = a j t) → P a ≤ P b + g s) :
    P 0 - P f ≤ ∑ s, g s := by
  classical
  suffices ∀ T : Finset S, P 0 ≤ P (fun j => (T : Set S).indicator (f j)) + ∑ s ∈ T, g s by
    rw [sub_le_iff_le_add']
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp; exact le_rfl
  | insert s T hs ih =>
    rw [sum_insert hs, ← add_assoc]
    refine ih.trans (add_le_add (h _ _ _ ?_ ?_ ?_) le_rfl)
    · simp [hs]
    · simp
    · intro j t ht
      simp [Set.indicator, ht]

variable {A B : Type} [Field A] [Field B] {ι : S → Type} [∀ s, Fintype (ι s)]

namespace Rig

variable {X : Type} [Finite X] (R : Rig A X ι)
  (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B)
  (s : S) (a b : S → ℕ → ℝ)

private lemma absorb (f : X → B) :
    R.body p e z a + Body.tap _ (up 0) f = R.body p e z a := by
  rw [body, add_right_comm, up_zero, Body.tap, ← Body.view_sup, sup_eq_left.mpr]
  exact (show R.tap.Has 0 f from fun _ _ h => congrArg f (R.tap_zero h)).copy_le

variable [DecidableEq S]
private def rest : Body p.lab X :=
  Body.view _ R.tap + ∑ t ∈ univ.erase s, (R.leg p e z t (a t)).atSite (up (R.top t))

private lemma sep_rest : (R.rest p e z s a).Sep :=
  (Body.sep_view R.separates).add_right _

private lemma restore (h : ∀ t, t ≠ s → b t = a t)
    {H : ℝ} (ht : R.top s = H) {g : ℕ → ℝ} (hg : b s = g) :
    R.rest p e z s a + (Leg.series _ (R.signal e z s) g).atSite (up H) = R.body p e z b := by
  rw [rest, body, add_assoc, ← ht, ← hg,
    ← sum_erase_add _ (fun t => (R.leg p e z t (b t)).atSite _) (mem_univ s)]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  rw [h t (mem_erase.mp ht).1]

end Rig

variable [PenaltyTheory]

private lemma loss [CharZero B] {p : Nat.Primes} {Ω : Type} (U : Ultrafilter Ω)
    (L : Ω → LocalModel B p) (b : Ω → ℝ) (hb : ∀ j, 0 < b j) (hr : Rate U L b)
    {X : Ω → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (R : ∀ j, Rig A (X j) ι)
    (I : S → Sector) (ht : ∀ j, (R j).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ j, (R j).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (e : A →+* B) (z : Ω → ∀ s, ι s → B)
    (hz : ∀ j s i, (L j).av (z j s i) < exp (-(a s / b j)))
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    mk U (fun j => (R j).charge (L j).toPriceAt e (z j) 0)
     - mk U (fun j => (R j).charge (L j).toPriceAt e (z j) (charges m α (b j) ε)) ≤
       const U (ε * ∑ s, m s * lossRate α) := by
  classical
  rw [mul_sum, map_sum]
  refine telescope (fun f => mk U fun j => (R j).charge (L j).toPriceAt e (z j) (f j))
    (fun j => charges m α (b j) ε) _ ?_
  intro s f g hf hg hgf
  have htop' (j) : (R j).top s = H s := congrFun (htop j) s
  have h := PenaltyTheory.bound U L b hr (fun j => (R j).env)
    (fun j => (R j).rest (L j).toPriceAt e (z j) s (f j))
    (I s) (fun j => (R j).signal e (z j) s)
    0 (H s) (a s) (hH s) (ha s) (fun j => charges m α (b j) ε s)
    (fun x => ε * G (m s * exp (-2*α)) x)
    (by rw [sub_zero, hme]; exact (G_continuousAt _ (hm s)).const_mul ε)
    (Eventually.of_forall fun j =>
      ⟨Rig.sep_rest ..,
       (R j).signal_typed (ht j) _ _ _,
       (R j).av_signal_lt (L j).toPriceAt e (z j) s (exp_pos _) (hz j s),
       charges_zero .., charges_mono _ _ (hb j) hε.le _,
       fun n _ k => by
         unfold charges
         rw [← mul_expect]
         exact mul_le_mul_of_nonneg_left
           (expect_pen_le (mul_pos (hm s) (exp_pos _)) (hb j) k 0) hε.le⟩)
  rw [sub_zero, hme, G_limit (hm s)] at h
  refine Eq.trans_le ?_ (h.trans_eq (congrArg (· + _) ?_))
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (fun _ _ => rfl) (htop' j) (hf j)]
    rfl
  · apply congrArg
    funext j
    rw [(R j).restore _ _ _ s _ _ (hgf j) (htop' j) (hg j), (R j).absorb]
    rfl

variable {K : Type} [Field K] [NumberField K]
variable {e : K →+* A} {P : System e} (Z : Zoom P)
variable {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)

omit [PenaltyTheory] in
private lemma price_charge (v : FinPlace K) (h : P.Valid) (f : ℕ → S → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice (R (Z.b j)).trial
      (extend _ (wt Q (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (vars (X (Z.b j)) P.arena (wt Q (Z.b j))) (f (Z.b j)) := by
  simp_rw [← Rig.price_eq _ (P.generic_lab _) _ (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => (R n).trial) (fun n => extend _ (wt Q n) (f n)))

public theorem payable [CharZero A] [IsAlgClosed A] (v : FinPlace K) (h : P.Valid)
    (I : S → Sector) (ht : ∀ n, (R n).Typed I)
    {H : S → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : S → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (hQ : ∀ s i, a s < Q s i) :
    Payable Z R Q m := by
  intro α ε hε
  rw [show (fun j => (R (Z.b j)).drop P _ _) =
          (fun j => P.coldPrice _ (extend _ (wt Q (Z.b j)) 0) - P.coldPrice _ _)
        from rfl,
      mk_sub,
      price_charge Z R Q v h (fun _ => 0) (fun _ _ => rfl),
      price_charge Z R Q v h (fun n => charges m α n ε) (fun _ _ => charges_zero ..)]
  refine loss Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) I (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => vars (X (Z.b j)) P.arena (wt Q (Z.b j))) ?_ α hε
  intro j s i
  change (P.lab (Z.cold v j)).av _ < _
  erw [av_vars (P.generic_lab _), exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hQ ..) (Z.b_pos_real j)

end OAI.NumberTheory.Beal.PowerPrice
