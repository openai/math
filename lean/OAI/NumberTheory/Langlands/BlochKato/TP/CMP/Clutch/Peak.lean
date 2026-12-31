module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.SquareCost

/-!
# Peak estimate for any root width

Reduction to root-width -a by root tagging:
if moving down we pay tag cost; if up, the map is injective on
the group of interest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

open scoped ENNReal

lemma peak {i : ℕ} {L : Finset ℕ} {a γ : ℝ} {x : Axle K} {k : ℕ}
    (g : Wheel F P b ν)
    (s : Spoke P b i L x)
    (full : x.pay = x.used)
    (pair : PairCold P b i L a x.d.2)
    (leaf : ∀ j ∈ L \ x.pay, (P.bed b).w x.d j = -γ)
    (count : (L \ x.pay).card = k) (hk : 1 ≤ k)
    {T r : ℝ} (rate : x.rate P b ν (insert i L) = r) (hr : 0 ≤ r)
    (c : 0 ≤ T) (w : (P.bed b).w x.d i + a ≤ T)
    (g0 : 0 ≤ γ) (ga : γ ≤ a) :
    (x.slot F).betti k ≤
      ENNReal.ofReal (r * γ^(k-1) * a^2 * k + r * T * γ^k) := by
  have move (p : Pin) (ep : (P.bed b).w x.d i + Pin.width p = -a) :
      ((x.shift i p).slot F).betti k ≤ ENNReal.ofReal (r * γ^(k-1) * a^2 * k) := by
    obtain _|n := k
    · omega
    have u : Plateau P b ν i L a γ n (ENNReal.ofReal r) (x.shift i p) :=
      { s.shift_root p with
        full := full
        pair := by rw [Axle.snd_shift]; exact pair
        peak := by simpa using ep
        close := fun j hj => by rw [Axle.w_shift, leaf j hj, ite_eq_right (s.root_ne hj), add_zero]
        count := count
        budget := by rw [Axle.rate_shift, rate] }

    rw [Nat.succ_sub_one, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr, ENNReal.ofReal_pow g0,
      ENNReal.ofReal_natCast]
    push_cast
    exact u.cost g g0 ga
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  rcases le_total 0 ((P.bed b).w x.d i + a) with sign|sign
  · obtain ⟨p,hp,e⟩ := pin_of_width sign
    have tag := (s.tag g hp).2
    have prod : ∏ j ∈ L \ x.pay, (-(P.bed b).w x.d j) = γ^k := by
      rw [← count, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun j hj => by rw [leaf j hj, neg_neg])
    rw [count, rate, e, prod] at tag
    apply (Axle.lower s.legal s.root_pay hp g k).trans
    exact add_le_add (move (-p) (by rw [map_neg, e]; abel))
      (tag.trans_le (ENNReal.ofReal_le_ofReal (by gcongr)))
  · obtain ⟨p,hp,e⟩ := pin_of_width (neg_nonneg.mpr sign)
    have tag := ((s.shift_root p).tag g hp).1
    rw [Axle.pay_shift, count] at tag
    apply (Axle.higher s.legal s.root_pay hp g k).trans
    exact add_le_add (move p (by rw [e]; abel))
      (by rw [betti_zero (tag _ (by omega))]; exact zero_le)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
