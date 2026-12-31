module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Epoch clock and reference times

Clock arithmetic for `delay` and macro-delay of a batch (`cv_delay_B`);
calculus of `RefTime.has` and agreement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Filter Topology

section

variable [Epoch]

theorem mark_strictMono : StrictMono mark :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) Δ_pos

theorem mark_round (t : ℝ) : t ≤ mark ⌈t / Δ⌉ ∧ mark ⌈t / Δ⌉ < t + Δ := by
  refine ⟨(div_le_iff₀ Δ_pos).mp (Int.le_ceil _), ?_⟩
  rw [mark, ← lt_div_iff₀ Δ_pos, add_div, div_self Δ_pos.ne']
  exact Int.ceil_lt_add_one _

namespace delay

/-- Macrotime of one tick. Positive but infinitesimal. -/
@[expose] def quantum [Cur] : ℝ := Δ / Real.log K.val

theorem pos [Cur] : 0 < quantum := div_pos Δ_pos (Real.log_pos K.one_lt)

theorem cv : Cv quantum 0 := tendsto_const_nhds.div_atTop K.log_tendsto

theorem eq_mul [Cur] (i : ℤ) : delay i = i * quantum := mul_div_assoc ..

theorem strictMono [Cur] : StrictMono delay :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (Real.log_pos K.one_lt)).mpr (mark_strictMono h)

theorem zero [Cur] : delay 0 = 0 := by simp [delay]

theorem add [Cur] (i j : ℤ) : delay (i+j) = delay i + delay j := by
  simp [delay, add_div]

theorem sub [Cur] (i j : ℤ) : delay (i-j) = delay i - delay j := by
  simp [delay, sub_div]

theorem mul [Cur] (i j : ℤ) : delay (i*j) = i * delay j := by
  simp [eq_mul, mul_assoc]

theorem rounded [Cur] (b : ℝ) :
    b ≤ delay ⌈b * Real.log K.val / Δ⌉ ∧ delay ⌈b * Real.log K.val / Δ⌉ < b + quantum := by
  have hp := Real.log_pos K.one_lt
  rw [delay, le_div_iff₀ hp, div_lt_iff₀ hp, add_mul, quantum, div_mul_cancel₀ _ hp.ne']
  exact mark_round _

theorem cv_round (b : ℝ) : Cv (delay ⌈b * Real.log K.val / Δ⌉) b := by
  have h : Cv (b + quantum) b := by
    simpa only [add_zero] using (cv_const (a := b)).add cv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le cv_const h
    (fun _ => (rounded b).1) (fun _ => (rounded b).2.le)

end delay

theorem DB_pos : 0 < DB := by
  apply mul_pos (Epoch.tiny_pos _)
  exact add_pos (div_pos one_pos zero_lt_two) (div_pos one_pos κ_pos)

theorem B_eq [Cur] : B = ⌈DB * Real.log K.val / Δ⌉ := by
  apply max_eq_right
  change (0 : ℤ) + 1 ≤ _
  rw [Int.add_one_le_iff, Int.ceil_pos]
  exact div_pos (mul_pos DB_pos (Real.log_pos K.one_lt)) Δ_pos

theorem T_bounds [Cur] :
    DB * Real.log K.val ≤ T ∧ T < DB * Real.log K.val + Δ := by
  rw [T, B_eq]
  exact mark_round _

theorem cv_delay_B : Cv (delay B) DB := by
  simpa only [B_eq] using delay.cv_round DB

theorem T_mag : K.Mag 0 T := by
  have h : K.Mag 0 (T / Real.log K.val) := .of_tendsto cv_delay_B DB_pos.ne'
  have h' := h.mul K.log_mag
  rw [zero_add] at h'
  exact h'.congr (Ev.all (div_mul_cancel₀ _ (Real.log_pos K.one_lt).ne'))

theorem B_mag : K.Mag 0 (Int.cast (R := ℝ) B) := by
  have h := T_mag.div (K.const_mag Δ_pos.ne')
  rw [sub_zero] at h
  exact h.congr (Ev.all (mul_div_cancel_right₀ _ Δ_pos.ne'))

theorem mark_batch [Cur] (j : ℤ) : mark (j * B) = (j : ℝ) * T := by
  rw [mark, Int.cast_mul, mul_assoc]
  rfl

end

namespace RefTime

variable {τ : RefTime} {t u : ℋ ℝ}

theorem here_has (t : ℋ ℝ) : here.has t := fun h => by cases h

theorem test_has : test.has t ↔ K.Past t :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- The second time is no later, macroscopically. -/
theorem has.of_delay (ht : τ.has t)
    (h : ∀ ε : ℝ, 0 < ε → Ev (u - t ≤ ε * Real.log K.val)) : τ.has u := by
  intro hp
  obtain ⟨c, hc, ht⟩ := ht hp
  obtain ⟨c', hlt, hc'⟩ := exists_between hc
  refine ⟨c', hc', ?_⟩
  evt [ht, h _ (sub_pos.mpr hlt)] with ht hu
  rw [sub_mul] at hu
  exact (sub_le_sub_iff_right t).mp (hu.trans (sub_le_sub_left ht _))

theorem has.mono (ht : τ.has t) (h : Ev (u ≤ t)) : τ.has u :=
  ht.of_delay fun _ hε => h.mono fun hu =>
    (sub_nonpos.mpr hu).trans (mul_pos hε (Real.log_pos K.one_lt)).le

theorem has.congr (ht : τ.has t) (h : Ev (t = u)) : τ.has u :=
  ht.mono (h.mono fun e => e.ge)

theorem has.of_cv {d : ℝ} (ht : τ.has t)
    (h : Cv ((u - t) / Real.log K.val) d) (hd : d ≤ 0) : τ.has u := by
  refine ht.of_delay fun ε hε => ?_
  have hev : Ev ((u - t) / Real.log K.val ≤ ε) := h.ev (ge_mem_nhds (hd.trans_lt hε))
  evt [hev]
  exact (div_le_iff₀ (Real.log_pos K.one_lt)).mp hev

theorem has.of_le (ht : τ.has t) (b : ℝ) (h : Ev (u ≤ t + b)) : τ.has u := by
  apply has.mono _ h
  apply ht.of_cv _ le_rfl
  simp only [add_sub_cancel_left]
  exact tendsto_const_nhds.div_atTop K.log_tendsto

variable [Epoch]

theorem here_batch : here.Batch :=
  Ev.all (dvd_zero _)

theorem test_batch : test.Batch :=
  Ev.all (dvd_zero _)

theorem here_offset [Cur] : here.offset = 0 := by
  change X.cons (mark 0) _ = _
  rw [mark_zero, X.cons_zero_zero]

theorem test_offset [Cur] : test.offset = 0 := here_offset

theorem has.epoch {i j : ℋ ℤ} (hi : τ.has (mark i)) (hle : Ev (j ≤ i)) :
    τ.has (mark j) :=
  hi.mono (hle.mono fun h => mark_strictMono.monotone h)

theorem has.epoch_add {i : ℋ ℤ} (hi : τ.has (mark i)) (j : ℤ) :
    τ.has (mark (i + j)) :=
  hi.of_le (mark j) (Ev.all (mark_add ..).le)

variable {F : Type} [NormedAddCommGroup F]
variable {d d' : View K (X 4)} {f f' g g' : ℋ (X 4 → F)}

theorem Agrees.mono (hf : τ.Agrees d f f') (h : ∀ x : ℋ (X 4), d'.has x → d.has x) :
    τ.Agrees d' f f' :=
  fun x hx => hf x (h x hx)

theorem Agrees.zero : τ.Agrees d (0 : ℋ (X 4 → F)) 0 :=
  fun _ _ _ => Scale.Negl.zero.congr (Ev.all (sub_self _).symm)

theorem Agrees.add (hf : τ.Agrees d f f') (hg : τ.Agrees d g g') :
    τ.Agrees d (f + g) (f' + g') :=
  fun x hx ht => ((hf x hx ht).add (hg x hx ht)).congr
    (Ev.all (add_sub_add_comm ..).symm)

theorem Agrees.sub (hf : τ.Agrees d f f') (hg : τ.Agrees d g g') :
    τ.Agrees d (f - g) (f' - g') :=
  fun x hx ht => ((hf x hx ht).sub (hg x hx ht)).congr
    (Ev.all (sub_sub_sub_comm ..))

theorem Agrees.smul [NormedSpace ℝ F] (hf : τ.Agrees d f f') (ht : K.Modt t) :
    τ.Agrees d (t • f) (t • f') := by
  obtain ⟨a, ht⟩ := ht
  intro x hx hx' b
  have h := ht.smul (hf x hx hx' (b - a))
  rw [add_sub_cancel] at h
  exact h.congr (Ev.all (smul_sub ..))

theorem here_agrees : here.Agrees d f g ↔
    ∀ x : ℋ (X 4), d.has x → K.Negl (f x - g x) := by
  simp only [Agrees, here_offset, add_zero, here_has, true_implies]

theorem test_agrees : test.Agrees d f g ↔
    ∀ x : ℋ (X 4), d.has x → K.Past (x 0) → K.Negl (f x - g x) := by
  simp only [Agrees, test_offset, add_zero, test_has]

end RefTime

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
