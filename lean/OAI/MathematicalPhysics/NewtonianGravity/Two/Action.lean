module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.TerminalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

/-!
# Action and speed on escape ports

Binary action at speed `w` is a physical Kepler action when the limiting
binary energy `h - w²/2` is negative (we express as `0 < w^2 - 2 * h`).
Speed at action `L > 0` is physical when the squared speed is nonnegative.
We do not require negative total energy here.
-/

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple NC
variable (s : Split) {m : M} (hm : m.Pos) {h w w' L L' : ℝ}

lemma escapeSpeed_nonneg (m : M) (h L) : 0 ≤ escapeSpeed s m h L :=
  Real.sqrt_nonneg _

lemma escapeSpeed_pos_iff : 0 < escapeSpeed s m h L ↔ 0 < (s.k m / L)^2 + 2 * h :=
  Real.sqrt_pos

lemma escapeSpeed_sq (hL : 0 ≤ (s.k m / L)^2 + 2 * h) :
    (escapeSpeed s m h L)^2 = (s.k m / L)^2 + 2 * h :=
  Real.sq_sqrt hL

include hm

lemma binaryAction_nonneg (h w) : 0 ≤ binaryAction s m h w :=
  div_nonneg (s.k_pos hm).le (Real.sqrt_nonneg _)

lemma binaryAction_pos (hw : 0 < w^2 - 2 * h) : 0 < binaryAction s m h w :=
  div_pos (s.k_pos hm) (Real.sqrt_pos.mpr hw)

lemma k_div_binaryAction (h w) :
    s.k m / binaryAction s m h w = √(w^2 - 2 * h) :=
  div_div_cancel₀ (s.k_pos hm).ne'

lemma sq_k_div_binaryAction (hw : 0 ≤ w^2 - 2 * h) :
    (s.k m / binaryAction s m h w)^2 = w^2 - 2 * h := by
  rw [k_div_binaryAction s hm, Real.sq_sqrt hw]

lemma escapeSpeed_binaryAction (hw : 0 ≤ w) (hw' : 0 < w^2 - 2 * h) :
    escapeSpeed s m h (binaryAction s m h w) = w := by
  rw [escapeSpeed, sq_k_div_binaryAction s hm hw'.le, sub_add_cancel, Real.sqrt_sq hw]

lemma escapeSpeed_bound (hp : 0 < L) (hL : 0 ≤ (s.k m / L)^2 + 2 * h) :
    0 < (escapeSpeed s m h L)^2 - 2 * h := by
  rw [escapeSpeed_sq s hL, add_sub_cancel_right]
  exact pow_pos (div_pos (s.k_pos hm) hp) _

lemma binaryAction_escapeSpeed (hp : 0 < L) (hL : 0 ≤ (s.k m / L)^2 + 2 * h) :
    binaryAction s m h (escapeSpeed s m h L) = L := by
  rw [binaryAction, escapeSpeed_sq s hL, add_sub_cancel_right,
    Real.sqrt_sq (div_pos (s.k_pos hm) hp).le, div_div_cancel₀ (s.k_pos hm).ne']

lemma binaryAction_lt_iff (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (h₁ : 0 < w^2 - 2 * h) (h₂ : 0 < w'^2 - 2 * h) :
    binaryAction s m h w < binaryAction s m h w' ↔ w' < w := by
  rw [binaryAction, binaryAction,
    div_lt_div_iff_of_pos_left (s.k_pos hm) (Real.sqrt_pos.mpr h₁) (Real.sqrt_pos.mpr h₂),
    Real.sqrt_lt_sqrt_iff h₂.le, sub_lt_sub_iff_right, sq_lt_sq₀ hw' hw]

lemma escapeSpeed_lt_iff (hp : 0 < L) (hp' : 0 < L') (hL : 0 ≤ (s.k m / L)^2 + 2 * h) :
    escapeSpeed s m h L < escapeSpeed s m h L' ↔ L' < L := by
  rw [escapeSpeed, escapeSpeed, Real.sqrt_lt_sqrt_iff hL, add_lt_add_iff_right,
    sq_lt_sq₀ (div_pos (s.k_pos hm) hp).le (div_pos (s.k_pos hm) hp').le,
    div_lt_div_iff_of_pos_left (s.k_pos hm) hp hp']

lemma escapeSpeed_pos_iff_lt (hp : 0 < L) (hh : h < 0) :
    0 < escapeSpeed s m h L ↔ L < binaryAction s m h 0 := by
  have hw : 0 < (0 : ℝ)^2 - 2 * h := by
    rw [sub_pos, sq, zero_mul]
    exact mul_neg_of_pos_of_neg zero_lt_two hh
  have hs : 0 ≤ (s.k m / binaryAction s m h 0)^2 + 2 * h := by
    rw [sq_k_div_binaryAction s hm hw.le, sub_add_cancel]
    exact sq_nonneg _
  simpa only [escapeSpeed_binaryAction s hm le_rfl hw] using
    escapeSpeed_lt_iff s hm (binaryAction_pos s hm hw) hp hs

lemma ncAt_binaryAction (hw : 0 < w^2 - 2 * h) :
    NCAt (fun x : M × ℝ × ℝ => binaryAction s x.1 x.2.1 x.2.2) (m, h, w) := by
  have hk : NCAt (fun x : M × ℝ × ℝ => s.k x.1) (m, h, w) :=
    (s.ncAt_k hm).fun_comp NCAt.id.fst
  unfold binaryAction
  have hn := hw.ne'
  have hs := (Real.sqrt_pos.mpr hw).ne'
  nc

lemma ncAt_escapeSpeed (hp : 0 < L) (hw : 0 < escapeSpeed s m h L) :
    NCAt (fun x : M × ℝ × ℝ => escapeSpeed s x.1 x.2.1 x.2.2) (m, h, L) := by
  have hk : NCAt (fun x : M × ℝ × ℝ => s.k x.1) (m, h, L) :=
    (s.ncAt_k hm).fun_comp NCAt.id.fst
  unfold escapeSpeed
  have hL := hp.ne'
  have hn := ((escapeSpeed_pos_iff _).mp hw).ne'
  nc

namespace Harbor

variable {H : Harbor} {d : ℕ} {u : ℝ × Port d}

omit hm in
lemma IsWave.action_escapeSpeed (wave : H.IsWave) (safe : H.safe d m h u) :
    binaryAction H.split m h (escapeSpeed H.split m h u.2.2.1) = u.2.2.1 :=
  binaryAction_escapeSpeed _ (H.slice safe .future).pos (wave.action_pos safe)
    ((escapeSpeed_pos_iff _).mp (wave.speed_pos safe)).le

end Harbor

end OAI.MathematicalPhysics.NewtonianGravity.Two
