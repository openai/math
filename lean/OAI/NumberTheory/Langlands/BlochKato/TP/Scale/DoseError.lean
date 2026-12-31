module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-! # Dosing the zoom -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

namespace Scale.Zoom

open Amp

variable {E : Point} (U : Zoom E) {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
variable (A : ∀ n, ACloud E (X n))

variable {x : U.Obj X} {a : HR} {z : HZ}

private lemma abs_q {b} (h : QP b) : QP |b| := by simpa [QP] using h

lemma numeric_error (ha : QP a) (hz : QP (z.intReal - Q.intReal * a)) :
    ∃ c, 0 ≤ c ∧ QP c ∧ |z.intReal| ≤ c * Q.intReal := by
  refine ⟨_, add_nonneg (abs_nonneg _) (abs_nonneg _), (abs_q hz).add (abs_q ha), ?_⟩
  rw [add_mul]
  have h := abs_add_le (z.intReal - Q.intReal*a) (Q.intReal*a)
  rw [sub_add_cancel] at h
  refine h.trans ?_
  refine add_le_add (le_mul_of_one_le_right (abs_nonneg _) den_Q.one_le) ?_
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans den_Q.one_le),mul_comm]

lemma qp_dose_ice (ha : QP a) {r} (hx : x ∈ U.ice A r) :
    U.dose A a x ∈ U.ice A r :=
  U.ice_mul_le A (abs_nonneg _) (abs_q ha) _ (U.dose_ice A a hx)

lemma dose_error (ha : QP a) (hz : QP (z.intReal - Q.intReal * a)) (hx : x ∈ U.ice A room)
    {y} (hy : y - U.hz X drone x ∈ U.ice A 1) :
    U.hz X z y - U.hz X (Q*drone) (U.dose A a x) ∈ U.ice A Q.intReal := by
  have tx := U.ice_tame A _ hx
  have err := U.dose_ice A z.intReal hy
  obtain ⟨c,hc,qc,h⟩ := numeric_error ha hz
  rw [mul_one,U.dose_hz A z (U.ice_tame A _ hy),map_sub] at err
  have err := U.ice_mul_le A hc qc _ (U.ice_mono A h err)
  let e := z.intReal - Q.intReal * a
  have eq : U.hz X z (U.hz X drone x) =
      U.dose A (e * pitch) x + U.hz X (Q*drone) (U.dose A a x) := by
    change (U.hz X z * U.hz X drone) x = _
    rw [← map_mul, ← U.dose_hz A _ tx, ← U.dose_hz A _ (U.dose_tame A a tx),
      ← U.mul_dose A _ _ tx, ← U.add_dose A _ _ tx,intReal_mul,intReal_mul]
    dsimp [pitch, e]
    congr 1
    ring
  rw [eq,sub_add_eq_sub_sub_swap] at err
  have le : |e * pitch| * room ≤ Q.intReal := by
    rw [abs_mul,abs_of_pos pitch_pos,mul_assoc,pitch_mul_room]
    exact ((Q_space (abs_q hz)).lt (zero_le_one.trans den_Q.one_le)).le
  simpa using (U.ice A _).add_mem err (U.ice_mono A le (U.dose_ice A _ hx))

end Scale.Zoom

namespace Scale.Window

lemma dose_change {R V Y : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup Y]
    [Module R Y] {B : Ball R V} {W : Window B Y}
    {a : HR} {z : HZ} (ha : QP a) (hz : QP (z.intReal - Q.intReal * a))
    {x y : V} {p d} (hx : W.Rep 1 x p) (hy : W.Rep 1 y p)
    (hd : W.Rep Q (B.hz z x) d) :
    W.Rep Q (B.hz z y) d := by
  refine hd.change ?_
  obtain ⟨c,_,qc,h⟩ := Zoom.numeric_error ha hz
  have m := (hy.eq_iff hx Den.one).mp rfl
  rw [intReal_one] at m
  rw [← map_sub]
  exact B.small le_rfl den_Q.one_le qc (by rwa [mul_one]) m

end Scale.Window
end OAI.NumberTheory.Langlands.BlochKato.TP
