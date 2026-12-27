module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Common SharedCat Filter

variable {E : Seam}

open Real in
theorem exists_forward (h : E.Compact) (lo c : ℝ) :
    ∃ d ≥ lo, Forward E d c := by
  obtain ⟨b,hb⟩ := E.bounded
  obtain ⟨L,hL⟩ := h
  obtain ⟨d,hlo,db,dc⟩ : ∃ d, lo ≤ d ∧ b ≤ d ∧ c + L ≤ d :=
    ⟨max (max lo b) (c+L), by simp⟩
  refine ⟨d,hlo,fun t ht => ⟨?_,?_⟩⟩
  · linarith [add_one_le_exp d, (abs_le.mp (hb t)).2]
  · linarith [(abs_le.mp (hL t ht.ne')).1]



open Real

private lemma log_prime_cofinite : Tendsto (fun q : Nat.Primes => log q) cofinite atTop := by
  have h : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

/-- Every compact seam allows transport paying a pole. -/
theorem exists_pays (V : Primary) (h : E.Compact) (w : Bool) :
    ∃ p, P4.Pays V E w p := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨b',height⟩ := (edgeOrient E w).bounded
  let b := max b' 0
  let s := max (L - -L) 0
  have hb : 0 ≤ b := le_max_right ..
  have hs : 0 ≤ s := le_max_right ..
  have span : HasSpan E s :=
    (HasSpan.of_Icc fun t ht => abs_le.mp (hL t ht.ne')).mono (le_max_left ..)
  have good : ∀ᶠ q in cofinite, V.obj.GoodAt q ∧ SingleWinding E q := by
    filter_upwards [V.eventually_goodAt,log_prime_cofinite.eventually (eventually_ge_atTop s)] with q g hq
    exact ⟨g,span.singleWinding hq⟩
  let S := {q | V.obj.GoodAt q ∧ SingleWinding E q}ᶜ
  have hS : S.Finite := good
  let P (q : Nat.Primes) := (b * (s + V.edgeC q * log q)) • Pole.atBase (.finite (ratPlace q))
  have hP (q) : 0 ≤ P q := by
    have hq : 0 ≤ log q := log_nonneg (by exact_mod_cast q.property.one_le)
    have hh : 0 ≤ V.edgeC q := (by norm_num : (0:ℝ) ≤ 2).trans (V.two_le_edgeC q)
    exact smul_nonneg (by positivity) (Pole.atBase_nonneg _)
  have sum_nn : 0 ≤ ∑ q ∈ hS.toFinset, P q := Finset.sum_nonneg fun _ _ => hP _
  have arch : 0 ≤ (b*s) • Pole.H := smul_nonneg (by positivity) Pole.H_nonneg
  refine ⟨(b*s) • Pole.H + ∑ q ∈ hS.toFinset, P q,s,b,add_nonneg arch sum_nn,?_,hs,hb,span,
    ?_,Or.inr (le_add_of_nonneg_right sum_nn),?_⟩
  · exact (Pole.isPin_H.smul _).add (.sum fun _ _ => (Pole.isPin_atBase _).smul _)
  · exact fun t => (abs_le.mp (height t)).2.trans (le_max_left ..)
  · intro q
    apply or_iff_not_imp_left.mpr
    intro nq
    refine le_trans ?_ (le_add_of_nonneg_left arch)
    change P q ≤ _
    exact Finset.single_le_sum (f := P) (fun _ _ => hP _) (hS.mem_toFinset.mpr nq)

open Seam in
theorem Leg.exists_thick (a b c d : ℝ) (m n : ℕ) :
    ∃ E : Cut Seam, E.val.Compact ∧ Leg.Thick E.val a b c d m n := by
  let L := c-b
  let R := d-a
  let k := ((m:ℝ)+n)*exp b
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨⟨k • plateau (L-1) L R (R+1),smul_nonneg hk (plateau_nonneg _ _ _ _)⟩,?_,?_⟩
  · exact (plateau_compact ..).smul _
  · intro s hs t ht
    change _ ≤ k * plateau _ _ _ _ t
    rw [plateau_one (by linarith) (by linarith) (show t.t ∈ Set.Icc L R from
      ⟨by unfold L; linarith [hs.2,ht.1],by unfold R; linarith [hs.1,ht.2]⟩), mul_one]
    exact mul_le_mul (by linarith) (exp_le_exp.mpr hs.2.le) (exp_pos _).le (by positivity)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
