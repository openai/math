module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Age grading

A grade is an interval between two prefix kernels. Its top is the
earlier prefix kernel (`base`); we measure sizes by colength relative
to that kernel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
open Set Sheet Filter OAI.NumberTheory.HeckeWeil.AR

/-- Age interval within B. -/
structure Grade (B : Box) where
  u : ℝ
  v : ℝ
  lo : 0 ≤ u
  uv : u ≤ v
  hi : v ≤ B.h

variable {W : Coh} {E : Curve} (K : Kite W E) {B : Box}

namespace Grade

variable (g : Grade B)

theorem u_mem : g.u ∈ Icc 0 B.h := ⟨g.lo, g.uv.trans g.hi⟩

theorem v_mem : g.v ∈ Icc 0 B.h := ⟨g.lo.trans g.uv, g.hi⟩

end Grade

section Grade
variable (g : Grade B)

/-- Top of grade. -/
abbrev base := K.age g.u

/-- Grade projection. -/
def gr (X : W.G.Cut) := K.base g ⊓ (K.age g.v ⊔ X)

/-- Relative colength on grade. -/
def vol (X : W.G.Cut) := len (K.base g) - len X

abbrev mass := K.vol g (K.age g.v)

/-- Packet projected to grade. Depth input normalized. -/
def gp (a : ℝ) (P : E.Point KB) (d : ℝ) :=
  K.gr g (K.atDepth a P d)

theorem gr_le (X) : K.gr g X ≤ K.base g := inf_le_left

theorem gp_le (a P d) : K.gp g a P d ≤ K.base g := K.gr_le ..

theorem gr_mono : Monotone (K.gr g) := fun _ _ h =>
  inf_le_inf le_rfl (sup_le_sup le_rfl h)

theorem vol_val (X Y) :
    K.vol g (X ⊓ Y) + K.vol g (X ⊔ Y) = K.vol g X + K.vol g Y := by
  unfold vol; linear_combination -len_val X Y

theorem vol_anti : Antitone (K.vol g) := fun _ _ h =>
  sub_le_sub_left (len_mono h) _

theorem mass_eq : K.mass g = K.cod (K.age g.v) - K.cod (K.age g.u) := by
  unfold mass vol base cod Ob.codim; ring

end Grade

theorem rank_nonneg : 0 ≤ K.rank := K.gen.rk_nonneg

theorem cod_bot : K.cod ⊥ = K.rank := by simp [cod, Ob.codim]

theorem cod_full : K.cod K.gen.full = 0 := sub_self _

theorem cod_anti : Antitone K.cod := fun _ _ h => sub_le_sub_left (len_mono h) _

theorem cost_full : K.cost K.gen.full = 0 := by simp [cost, gen, Coh.qdeg]


theorem cost_submod {X Y} (hx : W.Reg K.amb X) (hy : W.Reg K.amb Y) :
    K.cost (X ⊓ Y) + K.cost (X ⊔ Y) ≤ K.cost X + K.cost Y := by
  unfold cost Coh.qdeg
  linear_combination W.supermod hx hy

namespace Laws

variable {K} [W.Zonal] {Ps : GoodSet} {a : ℝ} (h : K.Laws Ps B a)
include h
variable {P Q R : E.Point KB}

theorem cod_pkt (hp : P ∈ E.labels) (d : ℝ) :
    K.cod (K.pkt P d) = K.rank * unitCut (d/a) := by
  simpa only [h.age_end, bot_sup_eq, K.cod_bot] using
    h.size hp d B.h ⟨B.h_nonneg, le_rfl⟩

theorem full (hp : P ∈ E.labels) {d : ℝ} (hd : d ≤ 0) :
    K.pkt P d = K.gen.full := by
  have hc := h.cod_pkt hp d
  rw [unitCut, max_eq_right
    (div_nonpos_of_nonpos_of_nonneg hd h.apos.le), min_eq_right zero_le_one, mul_zero] at hc
  exact eq_of_len_eq (h.reg hp d).le (sub_eq_zero.mp hc).symm

theorem bottom (hp : P ∈ E.labels) {d : ℝ} (hd : a ≤ d) : K.pkt P d = ⊥ := by
  have hc := h.cod_pkt hp d
  rw [unitCut, min_eq_left
    (((one_le_div h.apos).mpr hd).trans (le_max_left ..)), mul_one] at hc
  refine (eq_of_len_eq bot_le ?_).symm
  exact sub_right_inj.mp (K.cod_bot.trans hc.symm)

theorem reg_at (hp : P ∈ E.labels) (y) : W.Reg K.amb (K.atDepth a P y) :=
  h.reg hp _

theorem anti_at (hp : P ∈ E.labels) : Antitone (K.atDepth a P) :=
  fun _ _ hle => h.anti hp (mul_le_mul_of_nonneg_left hle h.apos.le)

theorem cod_at (hp : P ∈ E.labels) (y) :
    K.cod (K.atDepth a P y) = K.rank * unitCut y := by
  rw [atDepth, h.cod_pkt hp, mul_div_cancel_left₀ _ h.apos.ne']

variable (g : Grade B)

theorem reg_base : W.Reg K.amb (K.base g) := h.reg_age g.u_mem

theorem lower_le : K.age g.v ≤ K.base g :=
  h.anti_age g.u_mem g.v_mem g.uv

theorem lower_gr (X) : K.age g.v ≤ K.gr g X :=
  le_inf (h.lower_le g) le_sup_left

theorem mass_nonneg : 0 ≤ K.mass g :=
  sub_nonneg.mpr (len_mono (h.lower_le g))

theorem reg_gr {X} (hx : W.Reg K.amb X) : W.Reg K.amb (K.gr g X) :=
  (h.reg_base g).inf ((h.reg_age g.v_mem).sup hx)

theorem reg_gp (hp : P ∈ E.labels) (y) : W.Reg K.amb (K.gp g a P y) :=
  h.reg_gr g (h.reg_at hp y)

theorem gp_anti (hp : P ∈ E.labels) : Antitone (K.gp g a P) :=
  fun _ _ hle => K.gr_mono g (h.anti_at hp hle)

theorem vol_gr (X) :
    K.vol g (K.gr g X) = K.cod (K.age g.v ⊔ X) - K.cod (K.age g.u ⊔ X) := by
  have hc := len_val (K.base g) (K.age g.v ⊔ X)
  rw [← sup_assoc, sup_of_le_left (h.lower_le g)] at hc
  unfold vol gr cod Ob.codim
  linear_combination -hc

theorem vol_gp (hp : P ∈ E.labels) (y) :
    K.vol g (K.gp g a P y) = K.mass g * unitCut y := by
  rw [gp, h.vol_gr, atDepth, h.size hp _ _ g.v_mem, h.size hp _ _ g.u_mem,
    mul_div_cancel_left₀ _ h.apos.ne', ← sub_mul, ← K.mass_eq]

theorem cost_gr {X} (hx : W.Reg K.amb X) :
    K.cost (K.gr g X) ≤
      K.cost (K.base g) + K.cost (K.age g.v ⊔ X) - K.cost (K.age g.u ⊔ X) := by
  have hc := K.cost_submod (h.reg_base g) ((h.reg_age g.v_mem).sup hx)
  rw [← sup_assoc, sup_of_le_left (h.lower_le g)] at hc
  exact le_sub_iff_add_le.mpr hc

theorem triple_gp
    (hp : P ∈ E.labels) (hq : Q ∈ E.labels) (hr : R ∈ E.labels)
    (hpq : P ≠ Q) (hpr : P ≠ R) (hqr : Q ≠ R)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1) :
    K.gp g a P x ⊔ K.gp g a Q y = K.base g ∧
    K.gp g a P x ⊓ K.gp g a Q y ⊓ K.gp g a R z = K.age g.v := by
  let G : Grade B := ⟨g.u, B.h, g.lo, g.u_mem.2, le_rfl⟩
  have drop (P x) : K.gp G a P x ≤ K.atDepth a P x := by
    rw [gp, gr, show K.age G.v = _ from h.age_end, bot_sup_eq]
    exact inf_le_right
  have hbot : K.gp G a P x ⊓ K.gp G a Q y ⊓ K.gp G a R z = ⊥ := by
    have := h.apos
    refine eq_bot_iff.mpr
      ((inf_le_inf (inf_le_inf (drop P x) (drop Q y)) (drop R z)).trans
        (h.triple hp hq hr hpq hpr hqr _ _ _ (by positivity)
          (by positivity) (by positivity) ?_).le)
    rw [← mul_add, ← mul_add, hs, mul_one]
  let X (e : Grade B) := K.gp e a P x
  let Y (e : Grade B) := K.gp e a Q y
  let Z (e : Grade B) := K.gp e a R z
  let F e := X e ⊓ Y e ⊓ Z e
  let I e := X e ⊔ Y e
  let J e := X e ⊓ Y e ⊔ Z e
  have eq e : K.vol e (F e) + (K.vol e (I e) + K.vol e (J e)) = K.mass e := by
    dsimp only [F,I,J,X,Y,Z]
    rw [add_comm (K.vol e (_ ⊔ _)), ← add_assoc, K.vol_val,
      add_right_comm, K.vol_val, h.vol_gp _ hp, h.vol_gp _ hq, h.vol_gp _ hr,
      unitCut_of_mem ⟨hx, by linarith⟩, unitCut_of_mem ⟨hy, by linarith⟩,
      unitCut_of_mem ⟨hz, by linarith⟩, ← mul_add, ← mul_add, hs, mul_one]
  have zero : K.vol G (I G) + K.vol G (J G) = 0 := by
    have := eq G
    rw [show F G = K.age G.v from hbot.trans h.age_end.symm] at this
    exact (add_eq_left.mp this)

  have up (P x) : K.gp G a P x ≤ K.gp g a P x :=
    le_inf (K.gp_le ..) ((drop P x).trans le_sup_right)
  have small : K.vol g (I g) + K.vol g (J g) ≤ 0 :=
    (add_le_add (K.vol_anti g (sup_le_sup (up P x) (up Q y)))
      (K.vol_anti g (sup_le_sup (inf_le_inf (up P x) (up Q y)) (up R z)))).trans zero.le
  have i : I g ≤ K.base g := sup_le (K.gp_le ..) (K.gp_le ..)
  have j : J g ≤ K.base g := sup_le (inf_le_left.trans (K.gp_le ..)) (K.gp_le ..)
  constructor
  · have vi : K.vol g (I g) ≤ 0 :=
      (le_add_of_nonneg_right (sub_nonneg.mpr (len_mono j))).trans small
    exact eq_of_len i (sub_nonpos.mp vi)
  · have l : K.age g.v ≤ F g :=
      le_inf (le_inf (h.lower_gr ..) (h.lower_gr ..)) (h.lower_gr ..)
    have big : K.mass g ≤ K.vol g (F g) := by
      rw [← eq]
      exact add_le_of_nonpos_right small
    exact (eq_of_len l (sub_le_sub_iff_left _ |>.mp big)).symm

end Laws
end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
