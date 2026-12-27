module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Place bounds in one field. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Real
namespace BSD.P2.Collision

variable {F : Level}


def val (F : Level) : F →+* Qbar := algebraMap F Qbar

@[simp] lemma val_apply (x : F) : val F x = x := rfl

def gauge (F : Level) (v : Place F) : Gauge F where
  H := Pole.H.down F v
  av := (F.above v).abs.comp (val F).injective
  cases := by rw [Pole.down_eq,Pole.H_inl]; split <;> simp
  ultra h := by
    rw [Pole.down_eq,Pole.H_inl] at h
    split at h
    · exact (one_ne_zero h).elim
    intro x y
    exact AbsPlace.nonarch ‹_› _ _

lemma gauge_av (v : Place F) (x : F) :
    (gauge F v).av x = (F.above v).abs x := rfl

lemma gauge_norm (v : Place F) (x : F) :
    (gauge F v).av x = ‖algebraMap F v.Completion x‖ := by
  rw [gauge_av,AbsPlace.abs_coe,Level.res_above]

@[simp] lemma gauge_res (v : AbsPlace) (x : F) :
    (gauge F (v.res F)).av x = v.abs x := by rw [gauge_norm,AbsPlace.abs_coe]

@[simp] lemma gauge_finite (v : FPlace F) :
    (gauge F (.finite v)).H = 0 := by
  rw [gauge]
  dsimp only
  rw [Pole.down_eq,Pole.H_inl,_root_.ite_eq_right (AbsPlace.not_isArch_of_res (Level.res_above _))]

@[simp] lemma gauge_infinite (v : IPlace F) :
    (gauge F (.infinite v)).H = 1 := by
  rw [gauge]
  dsimp only
  rw [Pole.down_eq,Pole.H_inl,_root_.ite_eq_left (AbsPlace.isArch_of_res (Level.res_above _))]

lemma down_H (v : Place F) : Pole.H.down F v = (gauge F v).H := rfl

structure Price (F : Level) (K n : ℕ) (p : Pole) (s : ℝ) (x : F[X]) : Prop where
  deg : x.natDegree ≤ n
  paid (v : Place F) (i : ℕ) : (gauge F v).av (x.coeff i) ≤
    exp (K * p.down F v + s * (gauge F v).H)

variable {K n : ℕ} {p q : Pole} {s t : ℝ} {x y : F[X]}

lemma Price.mono (hx : Price F K n p s x) (h : p ≤ q) (h' : s ≤ t) :
    Price F K n q t x := by
  refine ⟨hx.deg,fun v i => (hx.paid v i).trans ?_⟩
  have := (gauge F v).H_nn
  rw [Pole.down_eq,Pole.down_eq]
  gcongr

lemma Price.paid' (hx : Price F K n p 0 x) (v : Place F) (i : ℕ) :
    (gauge F v).av (x.coeff i) ≤ exp (K * p.down F v) := by simpa using hx.paid v i

lemma Gauge.av_nat_price {R : Type*} [Field R] (v : Gauge R) (i : ℕ) :
    v.av i ≤ exp (i*v.H) := by
  rcases v.cases with h|h
  · rw [h,mul_zero,exp_zero]
    exact (v.ultra h).apply_natCast_le_one (map_zero_le v.av 1) (map_one v.av)
  · rw [h,mul_one]
    exact (v.av_nat i).trans (le_trans (by linarith) (add_one_le_exp (i:ℝ)))

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
