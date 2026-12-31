module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock.Binary

/-! # Additive time and dyadic divisibility -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire

open Filter Topology

variable {I : Type} {c : Clock I} {X Y : PureWire c}

/-- A wire of strictly positive duration is physically a square. -/
theorem exists_same_square (h : 0 < X.duration) :
    ∃ Y : PureWire c, (Y.tensor Y).Same X := by
  let e i := X.energy i / 2
  have hd : Tendsto (fun i ↦ e i / (c.n i : ℝ)^2) c.U.f (𝓝 (X.duration / 2)) :=
    (X.tendsto_duration.div_const 2).congr fun i ↦ div_right_comm ..
  have he : Tendsto e c.U.f atTop :=
    (hd.pos_mul_atTop (half_pos h) c.top_sq).congr fun i ↦
      div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_pos.mpr (c.pos i)).ne')
  obtain ⟨Y,hy,-,hm⟩ := exists_mass he hd (Real.sqrt_nonneg X.mass)
  exact ⟨Y, .of_forall (fun i ↦ by simp [hy,e]),
    by rw [mass_tensor, hm, Real.mul_self_sqrt X.mass_nonneg]⟩

/-- A nonnegative additive functional on positive-mass wires. -/
structure IsTime (f : PureWire c → ℝ) : Prop where
  nonneg (X : PureWire c) (h : 0 < X.mass) : 0 ≤ f X
  same {X Y : PureWire c} (e : X.Same Y) (h : 0 < X.mass) : f X = f Y
  tensor {X Y : PureWire c} (h : 0 < X.mass) (k : 0 < Y.mass) : f (X.tensor Y) = f X + f Y

namespace IsTime

open scoped NNRat

variable {f : PureWire c → ℝ}

theorem mono (hf : IsTime f) (h : 0 < X.mass) (k : 0 < Y.mass)
    (e : X.duration < Y.duration) : f X ≤ f Y := by
  obtain ⟨Z, hz⟩ := exists_complement e h
  have k' : 0 < (X.tensor Z).mass := hz.mass.symm ▸ k
  have pz := pos_of_mul_pos_right (mass_tensor X Z ▸ k') h.le
  rw [← hf.same hz k', hf.tensor h pz]
  exact le_add_of_nonneg_right (hf.nonneg _ pz)

theorem binary (hf : IsTime f) (t : ℚ≥0) :
    f (c.binary t) = t * f c.bit := by
  have hadd (s t : ℚ≥0) : f (c.binary (s+t)) = f (c.binary s) + f (c.binary t) :=
    (hf.same (c.same_binary_add s t).symm (by simp)).trans (hf.tensor (by simp) (by simp))
  have h0 : f (c.binary 0) = 0 := by
    have := hadd 0 0; rw [add_zero] at this; exact (add_eq_left.mp this.symm)
  let g : ℚ≥0 →+ ℝ := ⟨⟨fun q ↦ f (c.binary q), h0⟩, hadd⟩
  have := map_nnrat_smul g t 1
  rw [smul_eq_mul, mul_one, NNRat.smul_def] at this
  rw [← c.binary_one]
  exact this

private theorem dense {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ q : ℚ≥0, a < q ∧ (q : ℝ) < b := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  refine ⟨⟨q, by exact_mod_cast ha.trans hq.le⟩, ?_⟩
  rw [NNRat.cast_mk]
  exact ⟨hq, hq'⟩

/-- A time is proportional to duration. -/
theorem eq_duration (hf : IsTime f) (h : 0 < X.mass) :
    f X = X.duration / Real.log 2 * f c.bit := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp := div_nonneg X.duration_nonneg hlog.le
  have hi {q : ℚ≥0} (e : X.duration / Real.log 2 < q) : f X ≤ q * f c.bit := by
    rw [← hf.binary]
    apply hf.mono h (by simp)
    rw [Clock.duration_binary]
    exact (div_lt_iff₀ hlog).mp e
  have hx := hf.nonneg X h
  rcases (hf.nonneg c.bit (by simp)).eq_or_lt with he | he
  · obtain ⟨q, hq, -⟩ := dense hp (lt_add_one _)
    simpa [← he] using le_antisymm (hi hq) (by simpa [← he] using hx)
  apply le_antisymm
  · by_contra! e
    obtain ⟨q, hq, hq'⟩ := dense hp ((lt_div_iff₀ he).mpr e)
    exact not_lt_of_ge (hi hq) ((lt_div_iff₀ he).mp hq')
  · by_contra! e
    obtain ⟨q, hq, hq'⟩ := dense (div_nonneg hx he.le) ((div_lt_iff₀ he).mpr e)
    apply (not_le.mpr ((div_lt_iff₀ he).mp hq))
    rw [← hf.binary]
    apply hf.mono (by simp) h
    rw [Clock.duration_binary]
    exact (lt_div_iff₀ hlog).mp hq'

end IsTime

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire
