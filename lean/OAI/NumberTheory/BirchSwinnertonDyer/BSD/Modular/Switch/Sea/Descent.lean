module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea.Triple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# Elementary 2-descent on Sea
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea

open Brief

variable {K : Type*} [Field K] [CharZero K]

def E (K : Type*) [Field K] [CharZero K] (μ : Bool) : Brief K where
  a := -481*(dye μ)^2/3
  b := -9758*(dye μ)^3/27
  hΔ := by
    splash [(dye μ : K)] using [dye_ne (K := K) μ]

def offset (μ : Bool) : K := 41*dye μ/3

variable {μ : Bool}

def A (P : (E K μ).Pt) := P.X - offset μ
def B (P : (E K μ).Pt) := A P + 16*dye μ
def C (P : (E K μ).Pt) := A P + 25*dye μ

lemma eqn_iff (a y : K) : (E K μ).Eqn (a+offset μ) y ↔
    y^2 = a*(a+16*dye μ)*(a+25*dye μ) := by
  constructor <;> splash [a,y,(dye μ : K)]

variable {P : (E K μ).Pt}

lemma eqn (h : P ≠ 0) : P.Y^2 = A P * B P * C P := by
  apply (eqn_iff ..).mp
  rw [A,sub_add_cancel]
  exact Pt.eqn h

lemma duplication (h : P.Y ≠ 0) :
    A (P+P) * (4 * P.Y^2) = ((A P)^2 - ((16*dye μ)*(25*dye μ)))^2 := by
  have hp : P ≠ 0 := by rintro rfl; simp at h
  splash [(P+P).X,P.Y,P.X,(dye μ : K)] using [h,(Pt.double h).2.1,eqn hp]

lemma roots (hp : P ≠ 0) (ha : IsSquare (A P)) (hb : IsSquare (B P))
    (hc : IsSquare (C P)) :
    ∃ a b c, a^2 = A P ∧ b^2 = B P ∧ c^2 = C P ∧ a*b*c = -P.Y := by
  rw [isSquare_iff_exists_sq] at ha hb hc
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨c,ec⟩ := hc
  have e : (a*b*c)^2 = P.Y^2 := by
    rw [mul_pow,mul_pow,← ea,← eb,← ec,eqn hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨a,b,-c,ea.symm,eb.symm,by rw [neg_sq,ec],by rw [mul_neg,h]⟩
  exact ⟨a,b,c,ea.symm,eb.symm,ec.symm,h⟩

lemma half (hp : P ≠ 0) (ha : IsSquare (A P)) (hb : IsSquare (B P))
    (hc : IsSquare (C P)) : ∃ Q, Q+Q = P := by
  obtain ⟨a,b,c,ea,eb,ec,e⟩ := roots hp ha hb hc
  let h := a*b+b*c+c*a
  let x := P.X+h
  let m := -(a+b+c)
  let y := -P.Y+m*h
  have ne : y ≠ 0 := by
    splash [P.Y,P.X,c,b,a,(dye μ : K)] using [ea,eb,ec,e,dye_ne (K := K) μ]
  have eq : (E K μ).Eqn x y := by
    splash [P.Y,P.X,c,b,a,(dye μ : K)] using [ea,eb,ec,e]
  have slope : eq.pt.tan = m := by
    rw [Pt.tan,Eqn.pt_X,Eqn.pt_Y]
    splash [P.Y,P.X,c,b,a,(dye μ : K)] using [ne,ea,eb,ec,e]
  have X : m^2 - 2*x = P.X := by
    splash [P.X,c,b,a,(dye μ : K)] using [ea,eb,ec]
  obtain ⟨n,X',Y⟩ := Pt.double (show eq.pt.Y ≠ 0 from ne)
  rw [slope,Eqn.pt_X,X] at X'
  refine ⟨eq.pt, Pt.ext n hp X' ?_⟩
  rw [Y,slope,X',Eqn.pt_X,Eqn.pt_Y]
  dsimp only [x,y]
  ring

lemma chord {D : Brief K} {p q : D.Pt} (hp : p ≠ 0) (hq : q ≠ 0) (n : p.X ≠ q.X)
    {r : K} (eq : D.Eqn r 0) :
    IsSquare ((p.X-r)*(q.X-r)*((p+q).X-r)) := by
  rw [(Pt.plus hp hq n).2.1]
  refine ⟨p.Y + p.sec q * (r-p.X), ?_⟩
  splash [D.b,D.a,p.Y,q.Y,p.X,q.X,r] using [n,eq,Pt.eqn hp,Pt.eqn hq]

def Live (P : (E K μ).Pt) := (4:ℕ) • P ≠ 0

lemma Live.ne (h : Live P) : P ≠ 0 := by
  rintro rfl
  exact h (by simp)

lemma dead (hy : P.Y = 0) : (4:ℕ) • P = 0 := by
  rw [show (4:ℕ) = 2*2 from rfl,mul_smul,two_nsmul P,Pt.Y_zero_iff.mp hy,smul_zero]

lemma Live.ny (h : Live P) : P.Y ≠ 0 := fun e => h (dead e)

lemma y_ne (hy : P.Y ≠ 0) : P ≠ 0 := by
  rintro rfl; simp at hy

lemma abc (hy : P.Y ≠ 0) : A P * B P * C P ≠ 0 := by
  rw [← eqn (y_ne hy)]
  exact pow_ne_zero _ hy

section

variable {R : (E ℚ μ).Pt}

def f (R : (E ℚ μ).Pt) := focus μ (A R) (B R)

lemma Live.nf (h : Live R) : f R ≠ 0 := by
  have ab := mul_ne_zero_iff.mp (left_ne_zero_of_mul (abc h.ny))
  cases μ
  · exact ab.1
  · exact ab.2

lemma focus_root (μ : Bool) :
    ∃ r, (E ℚ μ).Eqn r 0 ∧ ∀ R : (E ℚ μ).Pt, f R = R.X - r := by
  cases μ
  · exact ⟨offset false, by norm_num [Eqn,E,offset,dye], fun _ => rfl⟩
  · refine ⟨offset true-16*dye true, by norm_num [Eqn,E,offset,dye], fun R => ?_⟩
    change (_ - _) + _ = _
    ring

local notation "V" => padicValRat 5

lemma shift (h : Live R) {T : (E ℚ μ).Pt} (ht : T ≠ 0) (t : (4:ℕ) • T = 0)
    (pos : 0 < f R * f T) :
    ∃ S, Live S ∧ (4:ℕ) • S = (4:ℕ) • R ∧ 0 < f S ∧
      (Even (V (f S)) ↔ (Even (V (f R)) ↔ Even (V (f T)))) := by
  have e : (4:ℕ) • (R+T) = (4:ℕ) • R := by rw [smul_add,t,add_zero]
  have l : Live (R+T) := by rwa [Live, e]
  have sq : IsSquare (f R * f T * f (R+T)) := by
    obtain ⟨r,eq,c⟩ := focus_root μ
    rw [c,c T,c]
    refine chord h.ne ht ?_ eq
    rw [Ne,Pt.X_eq h.ne ht]
    rintro (rfl|rfl)
    · exact h t
    · exact h (by rw [smul_neg,t,neg_zero])
  have n := pos.ne'
  refine ⟨R+T,l,e,?_,?_⟩
  · exact pos_of_mul_pos_right (sq.nonneg.lt_of_ne (mul_ne_zero n l.nf).symm) pos.le
  · have par := even_v 5 sq
    rw [padicValRat.mul n l.nf,padicValRat.mul h.nf (right_ne_zero_of_mul n),
      Int.even_add, Int.even_add] at par
    exact par.symm

lemma shift_positive (h : Live R) :
    ∃ S, Live S ∧ (4:ℕ) • S = (4:ℕ) • R ∧ 0 < f S := by
  rcases lt_or_gt_of_ne h.nf with n|p
  · have e : (E ℚ μ).Eqn (offset μ - 25*dye μ) 0 := by splash [(dye μ : ℚ)]
    have m : f e.pt < 0 := by
      cases μ <;> norm_num [f,focus,B,A,offset,dye]
    obtain ⟨S,l,u,z,-⟩ := shift h e.pt_ne (dead e.pt_Y) (mul_pos_of_neg_of_neg n m)
    exact ⟨S,l,u,z⟩
  · exact ⟨R,h,rfl,p⟩

lemma shifting_torsion (μ : Bool) :
    ∃ T : (E ℚ μ).Pt, T ≠ 0 ∧ (4:ℕ) • T = 0 ∧ 0 < f T ∧ V (f T) = 1 := by
  cases μ
  · have e : (E ℚ false).Eqn (offset false + 20) 180 := by norm_num [Eqn,E,offset,dye]
    have y : e.pt.Y ≠ 0 := by norm_num
    have z : f e.pt = (2^2)*5 := by norm_num [f,focus,A,offset,dye]
    refine ⟨e.pt,e.pt_ne,?_,by rw [z]; norm_num,?_⟩
    · rw [show (4:ℕ) = 2*2 from rfl,mul_smul,two_nsmul,two_nsmul, ← Pt.Y_zero_iff]
      rw [(Pt.double y).2.2,(Pt.double y).2.1]
      norm_num [Pt.tan,E,offset,dye]
    · rw [z,padicValRat.mul (by norm_num) (by decide), v_sq,
        show V 5 = 1 from v_self 5, show V 2 = 0 from v_prime 5 2]
      rfl
  · have e : (E ℚ true).Eqn (offset true) 0 := by norm_num [Eqn,E,offset,dye]
    have z : f e.pt = 16 * dye true := by simp [f,focus,B,A]
    exact ⟨e.pt,e.pt_ne,dead e.pt_Y, by rw [z]; norm_num [dye], by rw [z]; exact val16 5 true⟩

lemma normalize (h : Live R) :
    ∃ S, Live S ∧ (4:ℕ) • S = (4:ℕ) • R ∧ 0 < f S ∧ Even (V (f S)) := by
  obtain ⟨U,l,e,p⟩ := shift_positive h
  by_cases n : Even (V (f U))
  · exact ⟨_,l,e,p,n⟩
  obtain ⟨T,ht,t,m,v⟩ := shifting_torsion μ
  obtain ⟨S,k,a,b,c⟩ := shift l ht t (mul_pos p m)
  exact ⟨S,k,a.trans e,b,c.mpr (iff_of_false n (by rw [v]; decide))⟩

lemma triple (h : Live R) (pos : 0 < f R) (even : Even (V (f R))) :
    Triple μ (A R) (B R) (C R) := by
  have b : 0 < B R := by
    cases μ
    · exact add_pos pos (mul_pos (by decide) (dye_pos _))
    · exact pos
  have c : 0 < C R := by unfold B at b; unfold C; linarith [dye_pos μ]
  have p : 0 < A R * B R * C R := by rw [← eqn h.ne]; exact sq_pos_of_ne_zero h.ny
  exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_left p c.le) b.le, b,c,
    by simp [B], by simp [C], by rw [← eqn h.ne]; exact .sq _, even⟩

lemma step (h : Live R) :
    ∃ Q, ((4:ℕ) • Q).Y ≠ 0 ∧ (4:ℕ) • Q + (4:ℕ) • Q = (4:ℕ) • R := by
  obtain ⟨S,l,e,p,n⟩ := normalize h
  have t := triple l p n
  obtain ⟨Q,a⟩ := half l.ne t.sqa t.sqb t.sqc
  rw [← a,smul_add] at e
  exact ⟨Q, by rwa [Ne, Pt.Y_zero_iff,e], e⟩

def rank (R : (E ℚ μ).Pt) := potential (padicValRat 2 (A R))

lemma rank_lt (h : R.Y ≠ 0) (h2 : (R+R).Y ≠ 0) : rank R < rank (R+R) := by
  have n := left_ne_zero_of_mul (left_ne_zero_of_mul (abc h2))
  apply potential_step μ (abc h) n
  have e := duplication h
  rw [eqn (y_ne h)] at e
  exact e

lemma no_descent (n : ℕ) (h : ((4:ℕ) • R).Y ≠ 0) (e : rank ((4:ℕ) • R) = n) :
    False := by
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    obtain ⟨Q,l,m⟩ := step (y_ne h)
    rw [← m] at e h
    exact ih _ ((rank_lt l h).trans_eq e) l rfl

lemma rational (R : (E ℚ μ).Pt) : (4:ℕ) • R = 0 := by
  by_contra h
  obtain ⟨Q,l,-⟩ := step h
  exact no_descent _ l rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea
