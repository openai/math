module

public import OAI.NumberTheory.BSD.C11.B.Ripple
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.C11.B.BoundedEnergy
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Horizontal versus vertical energy

Whole horizontal laws control vertical energy. `ripple` follows.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Atlas
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C10
open scoped Matrix.Norms.Frobenius

variable {G : Stage} [G.Tensor] [G.TensorVol] {X : G.Obj} {ι : Type}

public lemma vol_word (hv : X.vol = 1) (w : Word X ι) : w.obj.vol = 1 := by
  rw [w.repr.vol_eq, vol_tensor]
  simp [hv]

variable [G.Full] {A : Atlas X ι} {a : ℝ}

lemma Base.surface (h : A.Base) (hw : A.Width a) (hv : X.vol = 1)
    (w : Word X ι) (x : QCol w.axis) :
    (A.law w x).mass = 1 ∧ (A.law w x).mean = 0 ∧ (A.law w x).Sq ∧
    (A.law w x).second ≤ a^2 * ‖x‖^4 ∧
    ((A.col w).base.probe x).energy ≤ (A.law w x).second / 2 := by
  obtain ⟨M,_,i,d,k,r⟩ := h.model w x
  have q := h.boxField hw w (.one _)
  have vol : total M = 1 := k.total_eq.trans (vol_word hv _)
  have b := q.bounded k
  have f := b.finite
  have law_eq : A.law w x = d.law := by
    have bot : i ⊥ = ⊥ := len_eq_zero.mp (by rw [k.len_eq,len_bot])
    rw [law, r _ _ (A.col w).base.reg_bot (A.col w).base.reg_top bot_le, bot, k.embed.top]
    rfl
  rw [law_eq, f.mass_law, f.mean_law, f.second_law, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨vol, k.d_top q.toBoxBase, f.sq_law, ?_, ?_⟩
  · have z := b.energy_le
    rw [vol, mul_one, mul_pow, ← pow_mul] at z
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp z
  · have hc : ((A.col w).base.probe x).call ≤ d.call := fun s =>
      Degree.call_le _ fun U hU => by
        rw [← (k.agree U hU).2, ← k.len_eq U]
        exact d.le_call (k.agree U hU).1 s
    refine f.energy_le_of_call_le hc fun s => ?_
    rw [Degree.put_eq, Degree.put_eq, ← (k.agree _ (A.col w).base.reg_top).2,
      k.embed.top, k.total_eq]
    gcongr
    exact hc s

public lemma Base.ripple (h : A.Base) (hw : A.Width a) (hv : X.vol = 1) :
    A.Ripple a where
  toBase := h
  positive := hw.pos
  prob w x := (h.surface hw hv w x).1
  center w x := (h.surface hw hv w x).2.1
  sq w x := (h.surface hw hv w x).2.2.1
  bound w x := (h.surface hw hv w x).2.2.2.1

public lemma Base.energy_small [Fintype ι] [DecidableEq ι]
    (h : A.Base) (hw : A.Width a) (hv : X.vol = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ x, (A.law (.one ..) x).second ≤ 2 * ε * ‖x‖^4)
    (w : Word X ι) (x : QCol w.axis) :
    ((A.col w).base.probe x).energy ≤ ε * ‖x‖^4 := by
  apply le_trans (h.surface hw hv w x).2.2.2.2
  rw [div_le_iff₀' (by norm_num), ← mul_assoc]
  exact (h.ripple hw hv).second_bound (by positivity) hh w x

end OAI.NumberTheory.BSD.C11.Atlas
