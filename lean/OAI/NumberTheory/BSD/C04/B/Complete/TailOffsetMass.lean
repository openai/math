module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailMass
public import OAI.NumberTheory.BSD.C04.B.Complete.TailOffset

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

theorem bij_sq {C : Stage} {X Y Z W : C.Obj}
    {f : X ⟶ₒ Y} {g : Z ⟶ₒ W} {i : X ⟶ₒ Z} {j : Y ⟶ₒ W}
    (sq : j.comp f = g.comp i) (hi : Bijective i) (hj : Bijective j) :
    Bijective f ↔ Bijective g := by
  constructor
  · intro hf
    apply (hi.of_comp_iff g).mp
    change Bijective (g.comp i)
    rw [← sq]
    exact hj.comp hf
  · intro hg
    have h : Bijective (j.comp f) := by rw [sq]; exact hg.comp hi
    exact Bijective.of_comp_left h hj.1

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}
variable {p : pr} {n m : ℕ} {i : Bool}

theorem exists_side (p : pr) : ∃ i, H.P i ≠ p := by
  rcases eq_or_ne H.p p with rfl|h
  · exact ⟨true,H.ne.symm⟩
  · exact ⟨false,h⟩

private theorem coeff_bij (h : H.high B ≤ w + n) (i) : Bijective (H.coeff B w n i).fiber :=
  H.rad_bij h _ _

theorem obj_rank (h : H.high B ≤ w + n) : (H.obj B w n).rank = H.rho * B.m :=
  (Pair.size _ (H.coeff_bij h true)).1.trans (H.rank_U ((H.high_m B).trans h))

/-- Local comparison via the projection at the other radix. -/
theorem π_red (hi : H.P i ≠ p) (h : H.high B ≤ w + n)
    (hp : B.h * logp p ≤ w + n) (t) : Bijective (H.r p t (H.π B w n i)) :=
  Pair.red_bij _ H p t (H.coeff_bij h true) i (H.other hi hp _ t)

theorem start_red (hp : B.h * logp p ≤ w) (h : H.high B ≤ w + n) (t) :
    Bijective (H.r p t (H.start B w n)) := by
  obtain ⟨i, hi⟩ := H.exists_side p
  have e : Bijective ((H.r p t (H.π B w n i)).comp (H.r p t (H.start B w n))) := by
    rw [← H.r_comp, π_start]
    exact H.other hi hp _ t
  exact Bijective.of_comp_left e (H.π_red hi h (hp.trans (add_nat ..)) t).1

theorem up_red (h : H.high B ≤ w + n) (hp : B.h * logp p ≤ w + n)
    (hn : n ≤ m) (t) : Bijective (H.r p t (H.up B w hn)) := by
  obtain ⟨i, hi⟩ := H.exists_side p
  have le := add_nat_mono w hn
  exact (bij_sq (H.r_sq p t (H.π_up B w hn i))
    (H.π_red hi h hp t) (H.π_red hi (h.trans le) (hp.trans le) t)).mpr (H.other hi hp le t)

theorem up_bij (h : H.high B ≤ w + n) (hn : n ≤ m) :
    Bijective (H.up B w hn).fiber :=
  H.bij_fiber H.p _ (H.up_red h ((H.high_p B).trans h) hn 1)

theorem tendsto_width (w : ℝ) : Tendsto (fun n : ℕ => w + n) atTop atTop :=
  tendsto_atTop_add_const_left _ w tendsto_natCast_atTop_atTop

theorem late (B : Box) (w : ℝ) : ∀ᶠ n : ℕ in atTop, H.high B ≤ w + n :=
  (tendsto_width w).eventually (eventually_ge_atTop _)

variable [SharpAPI]

private theorem upper (h : H.high B ≤ w + n) :
    H.rate B * n ≤ (H.U B (w + n)).mass - (H.obj B w n).mass := by
  have hp := (H.high_p B).trans h
  have bij : Bijective (H.π B w n false).fiber :=
    H.bij_fiber H.q _ (H.π_red (i := false) H.ne h ((H.high_q B).trans h) 1)
  have e : w + n + n - (w + n) = n := by ring
  refine (congrArg (H.rate B * ·) e).symm.trans_le (H.rate_le hp h (add_nat (w+n) n) ?_)
  intro t
  exact (H.drop_sq H.p t (H.rel B w n)
    (H.π_red (i := true) H.ne.symm h hp t)
    (H.other H.ne.symm hp _ t)).symm.trans_le ((H.π B w n false).drop_le _ bij t)

theorem mass_lim (B : Box) (w : ℝ) :
    Tendsto (fun n => (H.obj B w n).mass) atTop (𝓝 (H.target B w)) := by
  let e (x : ℝ) := H.corrected B x - H.intercept B
  have lim : Tendsto e atTop (𝓝 0) := by
    simpa only [sub_self] using (H.tendsto_corrected B).sub_const (H.intercept B)
  have l₁ : Tendsto (fun n : ℕ => e (w+n)) atTop (𝓝 0) := lim.comp (tendsto_width w)
  have l₂ : Tendsto (fun n : ℕ => e (w+n+n)) atTop (𝓝 0) :=
    lim.comp (tendsto_atTop_mono (fun n => add_nat (w+n) n) (tendsto_width w))
  have hi := l₁.const_add (H.target B w)
  have lo := (hi.add l₁).sub l₂
  rw [add_zero] at hi
  rw [add_zero, add_zero, sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [H.late B w] with n hn
    have h : (H.U B (w+n)).mass + (H.U B (w+n)).mass - (H.U B (w+n+n)).mass ≤
        (H.obj B w n).mass :=
      (Pair.size _ (H.coeff_bij hn true)).2
    dsimp only [e]
    linarith only [h, H.mass_adjust B (w+n), H.mass_adjust B (w+n+n),
      H.target_sub B w (w+n), H.target_sub B w (w+n+n)]
  · filter_upwards [H.late B w] with n hn
    dsimp only [e]
    linarith only [H.upper hn, H.mass_adjust B (w+n), H.target_sub B w (w+n)]

end OAI.NumberTheory.BSD.C04.TailData
