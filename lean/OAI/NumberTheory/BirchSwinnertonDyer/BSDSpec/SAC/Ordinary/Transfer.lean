module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary

/-! General principles for comparing literal arithmetic models. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

namespace Ordinary

open Filter Topology
open scoped ENNReal

variable {I D : Type} {s : I → Slot} {G H : Bases s}
  {K F F' : FieldOfWork} {L L' : ℕ → Type} {p : Pole}
  {c : D → Condition s} {u : Ultrafilter ℕ}


lemma over_sub {p q : Pole} (hp : Over p K) (hq : Over q K) (t : ℝ) :
    Over (p - t • q) K := fun v w h =>
  congrArg₂ (fun a b => a - t * b) (hp v w h) (hq v w h)

def Good (u F G p) (c : D → Condition s) (a : Lists G L) :=
  BoundedAt u F G p a ∧
    ∀ i, ∃ b, rate u F G (a-b) = 0 ∧ BoundedAt u F G (c i).p.val b ∧
      weak u F G (c i).p.val (c i).e (c i).t b

lemma Good.mem [∀ n, Fintype (L n)] {a : Lists G L} (h : Good u F G p c a) :
    rate u F G a ∈ rates u F G p c :=
  ⟨L,inferInstance,a,rfl,h⟩

def markerOver (K : FieldOfWork) : Marker s → Prop
  | .inl d => Over d.val K
  | .inr ⟨_,x⟩ => rational K x

variable (u K F F') in
structure Transfer (φ : Lists G L →+ Lists H L') : Prop where
  neglig {a} : rate u F G a = 0 → rate u F' H (φ a) = 0

  bounded {p a} : Over p K → BoundedAt u F G p a → BoundedAt u F' H p (φ a)
  vanish {i x t a} : rational K x → Vanishes u G i x t a → Vanishes u H i x t (φ a)


variable {φ : Lists G L →+ Lists H L'}

lemma Transfer.level (h : Transfer K F F' u φ)
    (hp : Over p K) {e : Expr (Marker s)} (he : e.UsesOnly (markerOver K))
    {t a} (ha : weak u F G p e t a) :
    weak u F' H p e t (φ a) := by
  induction e generalizing t a with
  | atom m =>
    rcases m with d|⟨i,x⟩
    · obtain ⟨b,hn,hb⟩ := ha
      exact ⟨φ b, by rw [← map_sub]; exact h.neglig hn,
        h.bounded (over_sub hp he _) hb⟩
    · obtain ⟨b,hn,hb,hv⟩ := ha
      exact ⟨φ b, by rw [← map_sub]; exact h.neglig hn,
        h.bounded hp hb,h.vanish he hv⟩
  | const => exact Or.imp_right h.neglig ha
  | shift _ _ ih | scale _ _ _ ih => exact ih he ha
  | inf _ _ ih jh => exact ⟨ih he.1 ha.1, jh he.2 ha.2⟩
  | add _ _ ih jh =>
    intro r s hrs
    obtain ⟨b,c,hn,hb,hc,hb',hc'⟩ := ha r s hrs
    exact ⟨φ b,φ c, by rw [← map_add, ← map_sub]; exact h.neglig hn,
      h.bounded hp hb,h.bounded hp hc,ih he.1 hb', jh he.2 hc'⟩

lemma Transfer.good (h : Transfer K F F' u φ)
    (hp : Over p K) (hc : ∀ i, Ready K (c i)) {a} (ha : Good u F G p c a) :
    Good u F' H p c (φ a) := by
  refine ⟨h.bounded hp ha.1,fun i => ?_⟩
  obtain ⟨b,hn,hb,w⟩ := ha.2 i
  exact ⟨φ b, by rw [← map_sub]; exact h.neglig hn,
    h.bounded (hc i).1 hb,h.level (hc i).1 (hc i).2 w⟩


/-! ## Rate estimates -/

def count (a : Lists G L) (n : ℕ) := (Set.range (a n)).ncard

def bp (G : Bases s) (F : FieldOfWork) (n m : ℕ) :=
  ENNReal.ofReal (Real.log m / (n.factorial * (Nat.card (Frame s G n) : ℝ) * degree F))

lemma bp_mono (G : Bases s) (F n) : Monotone (bp G F n) := by
  intro m l h
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using Real.log_natCast_nonneg l
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

lemma tendsto_rate (u : Ultrafilter ℕ) (F : FieldOfWork) (a : Lists G L) :
    Tendsto (fun n => bp G F n (count a n)) u.toFilter (𝓝 (rate u F G a)) :=
  (u.map _).le_nhds_lim

variable {d : ℕ}
variable (G) in
lemma bp_pow (hd : 0 < d) (he : degree F' = degree F * d) (n m) :
    bp G F' n (m^d) = bp G F n m := by
  unfold bp
  rw [he,Nat.cast_mul,Nat.cast_pow,Real.log_pow,← mul_assoc _ (degree F : ℝ),
    mul_comm (d : ℝ) (Real.log m), mul_div_mul_right _ _ (by positivity)]

variable {a : Lists G L} {b : Lists G L'}

lemma le_pow (hd : 0 < d) (he : degree F' = degree F * d)
    (h : ∀ᶠ n in u.toFilter, count b n ≤ count a n ^ d) :
    rate u F' G b ≤ rate u F G a :=
  le_of_tendsto_of_tendsto (tendsto_rate ..) (tendsto_rate ..)
    (h.mono fun n hn => by dsimp only; rw [← bp_pow G hd he]; exact bp_mono _ _ _ hn)

lemma pow_le (hd : 0 < d) (he : degree F' = degree F * d)
    (h : ∀ᶠ n in u.toFilter, count a n ^ d ≤ count b n) :
    rate u F G a ≤ rate u F' G b :=
  le_of_tendsto_of_tendsto (tendsto_rate ..) (tendsto_rate ..)
    (h.mono fun n hn => by dsimp only; rw [← bp_pow G hd he]; exact bp_mono _ _ _ hn)

lemma rate_zero (hd : 0 < d) (he : degree F' = degree F * d)
    (ha : rate u F' G b = 0) (h : ∀ n, count a n ≤ count b n) :
    rate u F G a = 0 := by
  have t := ENNReal.Tendsto.const_mul (a := d) (tendsto_rate u F' b)
    (Or.inr (by simp))
  rw [ha,mul_zero] at t
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_rate ..) t ?_) bot_le
  intro n
  refine (bp_mono _ _ _ (h n)).trans ?_
  rw [← bp_pow G hd he]
  simp [bp, Real.log_pow, mul_div_assoc, ENNReal.ofReal_mul]

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
