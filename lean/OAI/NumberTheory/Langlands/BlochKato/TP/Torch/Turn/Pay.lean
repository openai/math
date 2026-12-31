module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Weight

/-!
# Paying for twists

Basic rope estimates. Bare-box inclusions, marking arithmetic,
scalar and marker shifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type} {t : Tw μ} {F : GField} {n : ℕ}

lemma rope_atom {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
    rope n (atom f r) = f ^ copies n r := by simp [rope,atom_eq hf hr]

lemma rope_add (n : ℕ) (t v : Tw μ) : rope n (t+v) = rope n t * rope n v := by simp [rope]

lemma GoodIndex.cons_iff (n : ℕ) (g : Factor μ) (t : Tw μ) :
    GoodIndex n (g ::ₘ t) ↔ (copies n g.r : ℝ) = n.factorial * (g.r : ℝ) ∧ GoodIndex n t := by
  simp [GoodIndex]

def Cleared (F : GField) (t : Tw μ) : Prop := ∀ g ∈ t, overAt F g.f

lemma cleared_cons (F : GField) (g : Factor μ) (t : Tw μ) :
    Cleared F (g ::ₘ t) ↔ overAt F g.f ∧ Cleared F t := by simp [Cleared]

lemma clears (t : Tw μ) : ∀ᶠ F in atTop, Cleared F t := by
  classical
  filter_upwards [(eventually_all_finset t.toFinset).mpr fun g _ => over_eventually_poly g.f] with F h g hg
  exact h g (by simpa using hg)

lemma rope_integral (n : ℕ) (t : Tw μ) : Integral (rope n t) := by
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero]; exact integral_one
  | cons g t ih => rw [rope_cons]; exact (g.good.1.pow _).mul ih

lemma rope_over (n : ℕ) (h : Cleared F t) : overAt F (rope n t) := by
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero]; exact overAt_one
  | cons g t ih =>
    rw [rope_cons]; rw [cleared_cons] at h
    exact (h.1.pow _).mul (ih h.2)

lemma rope_value (v : Poly μ → ℝ)
    (hv : ∀ {f g}, f ≠ 0 → g ≠ 0 → v (f*g) = v f + v g)
    (hn : GoodIndex n t) :
    v (rope n t) = n.factorial * bill v t := by
  have ho : v 1 = 0 := by
    have := hv one_ne_zero one_ne_zero
    rw [one_mul] at this; linarith only [this]
  have hp {f : Poly μ} (hf : f ≠ 0) (k : ℕ) : v (f^k) = k * v f := by
    induction k with
    | zero => simp [ho]
    | succ k ih => rw [pow_succ,hv (pow_ne_zero _ hf) hf, ih,Nat.cast_succ,add_mul,one_mul]
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero, ho,bill_zero,mul_zero]
  | cons g t ih =>
    rw [GoodIndex.cons_iff] at hn
    rw [rope_cons,hv (pow_ne_zero _ g.good.2) (rope_ne _ _),hp g.good.2,
      hn.1,ih hn.2,bill_cons,mul_add,mul_assoc]

lemma rope_width (hn : GoodIndex n t) (i : μ) :
    width (rope n t) i = n.factorial * rise t i :=
  rope_value (fun f => width f i) (fun hf hg => width_mul hf hg i) hn

lemma rope_mass (hn : GoodIndex n t) (σ : Emb) :
    mass (rope n t) σ ≤ Real.exp (n.factorial * bill h t) := by
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero,mass_one,bill_zero,mul_zero,Real.exp_zero]
  | cons g t ih =>
    rw [GoodIndex.cons_iff] at hn
    rw [rope_cons,bill_cons]
    apply mass_rate (mass_pow_exp (mass_exp ..) _) (ih hn.2)
    rw [hn.1,mul_assoc,mul_add]

lemma ticket_rope (ht : Cleared F t) (hn : GoodIndex n t) :
    Ticket n F (cost t) (rope n t) := by
  rw [cost_eq]
  exact ticketFee (rope_over _ ht) (rope_integral _ _) (fun i => (rope_width hn i).le) (rope_mass hn)

lemma copies_add {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, copies n (r+s) = copies n r + copies n s := by
  filter_upwards [copies_cast hr,copies_cast hs,copies_cast (add_nonneg hr hs)]
    with n hr hs h
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,h,hr,hs,Rat.cast_add,mul_add]

variable {u : Ultrafilter ℕ}

lemma atom_add (hu : (u : Filter ℕ) ≤ atTop) {f : Poly μ} {r s : ℚ}
    (hf : Good f) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    twist u (atom f (r+s)) = twist u (atom f r + atom f s) := by
  apply Germ.coe_eq.mpr
  filter_upwards [(copies_add hr hs).filter_mono hu] with n hn
  rw [rope_add,rope_atom hf hr,rope_atom hf hs,rope_atom hf (add_nonneg hr hs),hn,pow_add]

lemma atom_mul {f g : Poly μ} {r : ℚ}
    (hf : Good f) (hg : Good g) (hr : 0 ≤ r) :
    twist u (atom (f*g) r) = twist u (atom f r + atom g r) := by
  have h : Good (f*g) := ⟨hf.1.mul hg.1,mul_ne_zero hf.2 hg.2⟩
  refine Germ.coe_eq.mpr (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [rope_add,rope_atom hf hr,rope_atom hg hr,rope_atom h hr,mul_pow]

section
variable [Finite μ]

lemma pay {p q : Base μ} (hf : ∀ᶠ n in u, Ticket n F q (rope n t)) :
    parcel u p t F ≤ bare u (p+q) F := by
  rintro _ ⟨x,hx,rfl⟩
  exact ride (f := fun n => rope n t) hf hx

lemma paid (hu : (u : Filter ℕ) ≤ atTop) (p : Base μ) (t : Tw μ) :
    ∀ᶠ F in atTop, parcel u p t F ≤ bare u (p + cost t) F := by
  filter_upwards [clears t] with F ht
  apply pay
  exact ((eventually_goodIndex t).filter_mono hu).mono fun _ => ticket_rope ht

lemma to_deck {p : Base μ} {m a} (hu : (u : Filter ℕ) ≤ atTop)
    (hf : Fit m a p t) : ∀ᶠ F in atTop, parcel u p t F ≤ deck u F m a := by
  filter_upwards [paid hu p t] with F h
  rw [← bare_root]
  exact h.trans (bare_mono hf.cost)

end

lemma ticket_mono {q : Base μ} {e : μ →₀ ℕ} {a : K}
    (ha : a ∈ F.subfield) (hb : ∀ x, x.abv a ≤ cap n q.1 0 x)
    (he : ∀ i, n.factorial * lo q i ≤ (e i : ℝ) ∧ (e i : ℝ) ≤ n.factorial * hi q i) :
    Ticket n F q (monomial e a) := by
  classical
  refine ⟨overAt_monomial _ ha,boundAt_monomial hb e,?_⟩
  intro e' he'
  rw [mem_support_iff,coeff_monomial] at he'
  split at he'
  · subst e'; exact he
  · contradiction

variable [Finite μ]

lemma marker (hu : (u : Filter ℕ) ≤ atTop) (p : Base μ) (i : μ) {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ F in atTop, parcel u p (atom (X i) r) F ≤ bare u (p + point i r) F := by
  classical
  have hi' : Good (X i) := ⟨integral_X i,X_ne_zero i⟩
  refine Eventually.of_forall fun F => pay ?_
  filter_upwards [(copies_cast hr).filter_mono hu] with n hn
  rw [rope_atom hi' hr,X_pow_eq_monomial]
  refine ticket_mono F.subfield.one_mem (fun x => by rw [map_one]; exact cap_zero.ge) ?_
  intro j
  rcases eq_or_ne j i with rfl|hne
  · simp [lo,hi,point,hn]
  · simp [lo,hi,point,hne]

lemma scalar (hu : (u : Filter ℕ) ≤ atTop) (p : Base μ) {a : K} {r : ℚ}
    (ha : IsIntegral ℤ a) (hne : a ≠ 0) (hr : 0 ≤ r) :
    ∀ᶠ F in atTop, parcel u p (atom (C a) r) F ≤ bare u (p + spot ((r:ℝ) • Pin.log a)) F := by
  have hg : Good (C a : Poly μ) := ⟨integral_C ha,C_ne_zero.mpr hne⟩
  filter_upwards [over_eventually a] with F h
  apply pay
  filter_upwards [(copies_cast hr).filter_mono hu] with n hn
  rw [rope_atom hg hr, ← map_pow]
  refine ticket_mono (pow_mem h _) (fun x => ?_) (by simp [lo,hi,spot])
  simp only [map_pow,spot,cap,zero_mul,add_zero,Voice.smul_apply,Pin.log_apply]
  rw [← mul_assoc,← hn, Real.exp_nat_mul,Real.exp_log (x.abv.pos hne)]

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
