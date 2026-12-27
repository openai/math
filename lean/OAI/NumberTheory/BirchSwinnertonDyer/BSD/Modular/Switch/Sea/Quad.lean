module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# The Sea over ℚ(√5)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea

open Brief

structure Five (K : Type*) [Field K] [CharZero K] where
  e : K
  σ : K →+* K
  sq : e^2 = 5
  neg : σ e = -e
  twice (x : K) : σ (σ x) = x
  fixed (x : K) : σ x = x → ∃ a : ℚ, algebraMap ℚ K a = x

namespace Five

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable (F : Five K)

lemma pne : F.e ≠ 0 := by splash [F.e] using [F.sq]

def twist : Iso (E K false) (E K true) where
  f := RingHom.id _
  u := F.e
  ne := F.pne
  a := by
    rw [RingHom.id_apply]
    splash [F.e] using [F.sq]
  b := by
    rw [RingHom.id_apply]
    splash [F.e] using [F.sq]

lemma Emap (i : K →+* L) (μ : Bool) : (E K μ).map i = E L μ := by
  cases μ <;> ext <;> simp [E,dye,map_ofNat]

lemma fixed_pt {μ : Bool} {P : (E K μ).Pt}
    (x : F.σ P.X = P.X) (y : F.σ P.Y = P.Y) : (4:ℕ) • P = 0 := by
  by_cases h : P = 0
  · simp [h]
  obtain ⟨a,ea⟩ := F.fixed _ x
  obtain ⟨b,eb⟩ := F.fixed _ y
  have q : (E ℚ μ).Eqn a b := by
    rw [← eqn_map_iff _ (algebraMap ℚ K),Emap,ea,eb]
    exact Pt.eqn h
  have e : Pt.map (algebraMap ℚ K) (Emap _ _) q.pt = P := by
    rw [Pt.map_pt]
    exact Pt.ext (Eqn.pt_ne _) h ea eb
  rw [← e, ← map_nsmul, rational, map_zero]

abbrev flip : (E K false).Pt →+ (E K false).Pt :=
  Pt.map F.σ (Emap _ _)

lemma flip_X (P : (E K false).Pt) : (F.flip P).X = F.σ P.X := Pt.map_X ..

lemma flip_Y (P : (E K false).Pt) : (F.flip P).Y = F.σ P.Y := by
  simp [flip,Pt.map,Pt.mapIso]

lemma flip_flip (P : (E K false).Pt) : F.flip (F.flip P) = P := by
  by_cases h : P = 0
  · simp [h]
  exact Pt.ext (by simpa only [flip,Ne,Pt.map_eq_zero]) h
    (by rw [flip_X,flip_X,F.twice]) (by rw [flip_Y,flip_Y,F.twice])

variable {P : (E K false).Pt}

lemma fixed_twist (h : F.flip P = -P) : (4:ℕ) • P = 0 := by
  apply F.twist.injective
  rw [map_nsmul,map_zero]
  apply F.fixed_pt
  · rw [Iso.hom_X]
    change F.σ (F.e^2 * P.X) = _
    rw [map_mul,map_pow,F.neg,← flip_X,h,Pt.X_neg,neg_sq]
    rfl
  · rw [Iso.hom_Y]
    change F.σ (F.e^3 * P.Y) = _
    rw [map_mul,map_pow,F.neg,← flip_Y,h,Pt.Y_neg]
    change _ = F.e^3 * P.Y
    ring

include F in
lemma killed (P : (E K false).Pt) : (4:ℕ) • (P+P) = 0 := by
  have e : F.flip (P + F.flip P) = P + F.flip P := by
    rw [map_add,flip_flip,add_comm]
  have a : (4:ℕ) • (P + F.flip P) = 0 :=
    F.fixed_pt (by rw [← flip_X,e]) (by rw [← flip_Y,e])
  have b : (4:ℕ) • (P - F.flip P) = 0 :=
    F.fixed_twist (by rw [map_sub,flip_flip,neg_sub])
  rw [show P+P = (P+F.flip P)+(P-F.flip P) by abel, smul_add,a,b,add_zero]

include F

lemma positive (c : ℚ) (h : IsSquare (c : K)) : 0 ≤ c := by
  obtain ⟨x,e⟩ := h
  have eq : (F.σ x)^2 = x^2 := by
    rw [← map_pow,pow_two,← e,map_ratCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with t|t
  · obtain ⟨a,ea⟩ := F.fixed x t
    rw [eq_ratCast] at ea
    rw [← ea] at e
    have z : c = a*a := by exact_mod_cast e
    rw [z]; exact mul_self_nonneg _
  · obtain ⟨a,ea⟩ := F.fixed (x*F.e) (by rw [map_mul,t,F.neg,neg_mul_neg])
    rw [eq_ratCast] at ea
    have k : (a:K)^2 = (c:K)*5 := by rw [ea,mul_pow,F.sq,e,pow_two]
    have z : a^2 = c*5 := by exact_mod_cast k
    linarith [sq_nonneg a]

omit F in
lemma order_two (h : P ≠ 0) (t : P+P = 0) :
    A P = 0 ∨ A P = -16 ∨ A P = -25 := by
  splash [P.Y,A P] using [Pt.Y_zero_iff.mpr t, eqn h]

lemma avoid (h : P+P ≠ 0) (c : ℚ) (n : c < 0) : A (P+P) ≠ (c : K) := by
  intro e
  have y : P.Y ≠ 0 := mt Pt.Y_zero_iff.mp h
  apply not_le.mpr n
  apply F.positive
  rw [← e]
  refine ⟨((A P)^2-400)/(2*P.Y), ?_⟩
  splash [A (P+P),A P,P.Y] using [y,duplication y]

lemma order_four (h : P+P ≠ 0) (t : (P+P)+(P+P) = 0) :
    A P = 20 ∨ A P = -20 := by
  rcases order_two h t with e|e|e
  · splash [A (P+P),A P,P.Y] using [e,duplication (mt Pt.Y_zero_iff.mp h)]
  · exact (F.avoid h (-16) (by decide) (by rw [e]; norm_num)).elim
  · exact (F.avoid h (-25) (by decide) (by rw [e]; norm_num)).elim

def Split (r : K) := r^2 = 5 ∧ F.σ r = -r

lemma split : F.Split F.e := ⟨F.sq,F.neg⟩

lemma minus {r : K} (h : F.Split r) : F.Split (-r) :=
  ⟨by rw [neg_sq,h.1], by rw [map_neg,h.2]⟩

lemma order_eight (h : P+P ≠ 0) (n : (P+P)+(P+P) ≠ 0) :
    ∃ r, F.Split r ∧ (A P = -10 + 6*r ∨ A P = 50-30*r) := by
  have m := F.killed P
  rw [show (4:ℕ) = 2*2 from rfl, mul_smul,two_nsmul,two_nsmul] at m
  have a : A (P+P) = 20 := (F.order_four n m).resolve_right
    (by simpa using F.avoid h (-20) (by decide))
  have y := mt Pt.Y_zero_iff.mp h
  have e : (A P = -10 + 6*F.e ∨ A P = 50-30*F.e) ∨
      (A P = -10 + 6*(-F.e) ∨ A P = 50-30*(-F.e)) := by
    splash [A (P+P),P.Y,A P,F.e] using [F.sq,a,duplication y,eqn (y_ne y)]
  exact e.elim (fun g => ⟨_,F.split,g⟩) (fun g => ⟨_,F.minus F.split,g⟩)

/-- Finite affine x coordinates on Sea. -/
lemma classify {x y : K} (h : y^2 = x*(x+16)*(x+25)) :
    (x = 0 ∨ x = -16 ∨ x = -25) ∨ (x = 20 ∨ x = -20) ∨
    ∃ r, F.Split r ∧ (x = -10 + 6*r ∨ x = 50-30*r) := by
  have e : (E K false).Eqn (x+offset false) y := by
    simpa only [eqn_iff, show (dye false : K) = 1 from rfl, mul_one] using h
  let Q := e.pt
  rw [show x = A Q by simp [Q,A]]
  by_cases t : Q+Q = 0
  · exact .inl (order_two e.pt_ne t)
  by_cases n : (Q+Q)+(Q+Q) = 0
  · exact .inr (.inl (F.order_four t n))
  exact .inr (.inr (F.order_eight t n))

lemma norm_obstruction (a : K) (ha : IsSquare a) (b : K)
    (nb : b ≠ 0) (anti : F.σ b = -b) (eq : a * F.σ a = b^2) : False := by
  obtain ⟨z,rfl⟩ := ha
  have e : (z * F.σ z)^2 = b^2 := by rw [← eq,map_mul,mul_pow,pow_two,pow_two]
  have f : F.σ (z * F.σ z) = z * F.σ z := by rw [map_mul,F.twice,mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · rw [h,anti] at f
    splash [b] using [f,nb]
  · rw [h,map_neg,anti] at f
    splash [b] using [f,nb]

lemma coarse {x y t : K} (h : y^2 = x*(x+16)*(x+25)) (e : (t-4)^2 = x*t) :
    x = 0 ∨ x = -16 ∨ x = -25 ∨ x = 20 ∨ x = -20 := by
  have sq : IsSquare (x*(x+16)) := ⟨2*t-8-x, by splash [x,t] using [e]⟩
  rcases F.classify h with h1|h2|⟨r,hr,hx⟩
  · tauto
  · tauto
  rcases hx with rfl|rfl
  · exfalso
    apply F.norm_obstruction _ sq (48*r) (by splash [r] using [hr.1])
    · rw [map_mul,hr.2,map_ofNat,mul_neg]
    · simp only [map_mul,map_add,map_neg,map_ofNat,hr.2]
      splash [r] using [hr.1]
  · exfalso
    apply F.norm_obstruction _ sq (240*r) (by splash [r] using [hr.1])
    · rw [map_mul,hr.2,map_ofNat,mul_neg]
    · simp only [map_mul,map_add,map_sub,map_ofNat,hr.2]
      splash [r] using [hr.1]

end Five

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea
