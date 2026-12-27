module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Swell.Broadcast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Coin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane

/-!
# Scheduling the finite mill
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory SharedCat Log P2 P3 Columns
open Bead (Scroll)

variable {C : Context} (x : C.model.axes)

abbrev drum : Scroll C :=
  ⟨ℕ,pace,fun _ => x,Budget.light_basic _⟩

abbrev beat (q : Nat.Primes) (i : ℕ) : (drum x).W.Probe :=
  .mk i q (2 ^ i)

/-- Tame approximations over the drum. -/
def Tempo (m : Msg) (l : Cut ℝ) (d : ℕ) (q : Nat.Primes) :=
  ∃ g, (sender (drum x)).Lift (addressee (drum x) m l) g ∧
    ∃ (H : ℕ), H ≠ 0 ∧ ∃ s, Mint C.R s ∧ (∀ i, q.val.Coprime (s i)) ∧
      ∀ i, g (beat x q i) = (s i * H) • voice (drum x) m l d (beat x q i)

abbrev flat := dir (drum x) 0


open Real
variable (m : Msg)

lemma schedule (K : ℝ) :
    ∃ a : Swell (drum x) m, ∀ i : ℕ, K * exp (i * log 2) ≤ a.r i := by
  let k := C.model.cost (.plus m.A)
  let b := max C.R.b (max (k + 1) K)
  have t := pace.v_lin.mul_const (log 2)
  have nn (i : ℕ) : 0 ≤ (i:ℝ) * log 2 := by positivity
  have pos (i : ℕ) : 1 ≤ exp (i * log 2) := one_le_exp_iff.mpr (nn i)
  refine ⟨⟨⟨fun i => b * exp (i * log 2),(Bound.ExpLin.const _ b).mul t.exp⟩, fun i => (i:ℝ) * log 2,
    nn,t,fun i => ?_,fun i => ?_, ?_⟩,fun i =>
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) (exp_pos _).le⟩
  · exact (le_max_left ..).trans (le_mul_of_one_le_right (le_max_of_le_left C.R.b_pos.le) (pos i))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (exp_pos _).le)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (pos i)
  · refine (Bound.Poly.const _ (b+b)).congr fun i => ?_
    change _ = (b * _ + b * _) / _
    rw [← add_mul,mul_div_cancel_right₀ _ (exp_pos _).ne']

variable {x m} {l : Cut ℝ} {d : ℕ} {q : Nat.Primes}
variable (b : m.Mill C.R (flat x) l.val d q)


private lemma sized :
    ∃ a : Swell (drum x) m,
      ∀ i : ℕ, b.pulse.c * (1 + ((2 ^ i : ℕ) : ℝ) * log q.val) ≤ a.r i := by
  obtain ⟨a,h⟩ := schedule x m (b.pulse.c * (1 + log q.val))
  refine ⟨a,fun i => le_trans ?_ (h i)⟩
  rw [mul_assoc, add_mul, one_mul, mul_comm (log q.val)]
  apply mul_le_mul_of_nonneg_left _ b.pulse.pos.le
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2),Nat.cast_pow,Nat.cast_ofNat]
  exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl


private def stationFeed (a : Swell (drum x) m) : Swell.Feed a l where
  o (i : ℕ) := b.pulse.stream (a.r i) q (2 ^ i) (m.traceVec (b.H * d) q _)
  ok _ :=
    ((C.R.tidy_sWire pace (fun _ => flat x)).pane_read a.D.widthOK (.const ..)
      (fun i => (a.filed l (beat x q i)).fits)).comp
        (b.pulse.good pace _ _ _ _ _ _ (pace.scaledModerate_of_expLin
          (a.r - -a.r).expLin))

include b in
theorem tempo (h : m.Loaded l 0 d) : Tempo x m l d q := by
  obtain ⟨a,c⟩ := sized b
  obtain ⟨g,hg,sg⟩ := a.broadcast l (stationFeed b a) h b.H
  refine ⟨g,hg,b.H,b.pos.ne',_, Mint.pow _ m.p.prop.ne_zero
    ((drum x).light.poly_iff.mpr ((a.lin_rounds l).poly)),
    fun _ => (Nat.coprime_primes q.prop m.p.prop |>.mpr
      (fun e => b.ne (Subtype.ext e))).pow_right _, fun i => ?_⟩
  rw [sg,mul_smul,a.toll_val]
  · rw [← Nat.cast_pow,natCast_zsmul]; rfl
  · exact ⟨b.ne,b.pulse.feeds _ _ _ _ b.ne (c i) (b.ok _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
