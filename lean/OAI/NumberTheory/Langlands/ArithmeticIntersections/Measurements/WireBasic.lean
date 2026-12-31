module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock

/-!
# Pure wire operations

Mass and duration laws; complements; rational binary wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter Topology

variable {I : Type}

namespace Clock

variable (c : Clock I)

theorem top_real : Tendsto (fun i ↦ (c.n i : ℝ)) c.U.f atTop :=
  tendsto_natCast_atTop_atTop.comp c.top

theorem top_sq : Tendsto (fun i ↦ (c.n i : ℝ)^2) c.U.f atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp c.top_real

end Clock

variable {c : Clock I}

namespace PureWire

variable (X Y : PureWire c)

structure Same : Prop where
  matches' : X.Matches Y
  mass : X.mass = Y.mass

theorem massAt_nonneg (i : I) : 0 ≤ X.massAt i := by
  unfold massAt; positivity

private theorem ul_tendsto {f : I → ℝ} {a b : ℝ}
    (h : ∀ᶠ i in c.U.f, f i ∈ Set.Icc a b) : Tendsto f c.U.f (𝓝 (limUnder c.U.f f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds (c.U.ultra.map f)
    (le_principal_iff.mpr h)
  exact ⟨x, hx⟩

theorem tendsto_mass : Tendsto X.massAt c.U.f (𝓝 X.mass) := by
  obtain ⟨M, h⟩ := X.bounded_mass
  apply ul_tendsto (a := 0) (b := M)
  exact h.mono fun i hi ↦ ⟨X.massAt_nonneg i, hi⟩

theorem mass_nonneg : 0 ≤ X.mass :=
  ge_of_tendsto' X.tendsto_mass X.massAt_nonneg

theorem tendsto_duration :
    Tendsto (fun i ↦ X.energy i / (c.n i : ℝ)^2) c.U.f (𝓝 X.duration) := by
  obtain ⟨M, h⟩ := X.bounded_energy
  apply ul_tendsto (a := -1) (b := M)
  filter_upwards [h, c.top_sq.eventually (eventually_ge_atTop M)] with i hi gi
  have p : 0 < (c.n i : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (c.pos i)) _
  exact ⟨(le_div_iff₀ p).mpr (by rw [neg_one_mul]; exact (neg_le_neg gi).trans hi.1),
    (div_le_iff₀ p).mpr hi.2⟩

theorem duration_nonneg : 0 ≤ X.duration := by
  obtain ⟨M, h⟩ := X.bounded_energy
  refine le_of_tendsto_of_tendsto (c.top_sq.const_div_atTop (-M)) X.tendsto_duration ?_
  filter_upwards [h] with i hi
  exact div_le_div_of_nonneg_right hi.1 (sq_nonneg _)

@[simp] theorem energy_tensor (i : I) : (X.tensor Y).energy i = X.energy i + Y.energy i := rfl

@[simp] theorem size_tensor (i : I) : (X.tensor Y).size i = X.size i * Y.size i :=
  Nat.card_prod _ _

@[simp] theorem massAt_tensor (i : I) : (X.tensor Y).massAt i = X.massAt i * Y.massAt i := by
  simp only [massAt, size_tensor, energy_tensor, Nat.cast_mul, neg_add, Real.exp_add]
  rw [mul_mul_mul_comm]

@[simp] theorem mass_tensor : (X.tensor Y).mass = X.mass * Y.mass := by
  apply tendsto_nhds_unique (X.tensor Y).tendsto_mass
  exact (X.tendsto_mass.mul Y.tendsto_mass).congr (fun i ↦ (massAt_tensor ..).symm)

@[simp] theorem duration_tensor : (X.tensor Y).duration = X.duration + Y.duration := by
  apply tendsto_nhds_unique (X.tensor Y).tendsto_duration
  simpa only [energy_tensor, add_div] using X.tendsto_duration.add Y.tendsto_duration

@[refl] theorem Matches.refl : X.Matches X := .rfl

@[refl] theorem Same.refl : X.Same X := ⟨.refl _, rfl⟩

variable {X Y} {Z : PureWire c}

@[symm] theorem Matches.symm (h : X.Matches Y) : Y.Matches X := EventuallyEq.symm h

theorem Matches.trans (h : X.Matches Y) (k : Y.Matches Z) : X.Matches Z :=
  EventuallyEq.trans h k

theorem Matches.duration (h : X.Matches Y) : X.duration = Y.duration := by
  apply tendsto_nhds_unique X.tendsto_duration
  apply Y.tendsto_duration.congr'
  filter_upwards [h] with i hi
  rw [hi]

@[symm] theorem Same.symm (h : X.Same Y) : Y.Same X := ⟨h.matches'.symm, h.mass.symm⟩

theorem Same.trans (h : X.Same Y) (k : Y.Same Z) : X.Same Z :=
  ⟨h.matches'.trans k.matches', h.mass.trans k.mass⟩

theorem Same.duration (h : X.Same Y) : X.duration = Y.duration :=
  h.matches'.duration

variable {X' Y' : PureWire c}

theorem Matches.tensor (h : X.Matches X') (k : Y.Matches Y') :
    (X.tensor Y).Matches (X'.tensor Y') :=
  EventuallyEq.add h k

theorem Same.tensor (h : X.Same X') (k : Y.Same Y') :
    (X.tensor Y).Same (X'.tensor Y') :=
  ⟨h.matches'.tensor k.matches', by simp [h.mass, k.mass]⟩

theorem Same.cancel_left (h : X.Same X') (k : 0 < X.mass)
    (e : (X.tensor Y).Same (X'.tensor Y')) : Y.Same Y' := by
  constructor
  · unfold Matches
    filter_upwards [e.matches', h.matches'] with i hi ei
    simpa only [energy_tensor, ei, add_right_inj] using hi
  · exact mul_left_cancel₀ k.ne' (by simpa [← h.mass] using e.mass)


/-- At growing energy we can fill any mass. -/
theorem exists_mass {e : I → ℝ} {d m : ℝ} (he : Tendsto e c.U.f atTop)
    (hd : Tendsto (fun i ↦ e i / (c.n i : ℝ)^2) c.U.f (𝓝 d)) (hm : 0 ≤ m) :
    ∃ X : PureWire c, X.energy = e ∧ X.duration = d ∧ X.mass = m := by
  let p i := Real.exp (-e i)
  have ppos i : 0 < p i := Real.exp_pos _
  have hp : Tendsto p c.U.f (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp he
  let k i := ⌊m / p i⌋₊
  have kub i : (k i : ℝ) * p i ≤ m :=
    (le_div_iff₀ (ppos i)).mp (Nat.floor_le (div_nonneg hm (ppos i).le))
  let X : PureWire c :=
    { idx := fun i ↦ Fin (k i)
      energy := e
      bounded_energy := by
        obtain ⟨M, hM⟩ := exists_gt d
        use M
        filter_upwards [he.eventually (eventually_ge_atTop (-M)),
          hd.eventually (gt_mem_nhds hM)] with i h₁ h₂
        have pos : 0 < (c.n i : ℝ)^2 := pow_pos (Nat.cast_pos.mpr (c.pos i)) _
        exact ⟨h₁, ((div_lt_iff₀ pos).mp h₂).le⟩
      bounded_mass := ⟨m, .of_forall (fun i ↦ by rw [Nat.card_fin]; exact kub i)⟩ }
  refine ⟨X, rfl, tendsto_nhds_unique X.tendsto_duration hd, ?_⟩
  apply tendsto_nhds_unique X.tendsto_mass
  unfold massAt
  simp only [size, X, Nat.card_fin]
  have hlo : Tendsto (fun i ↦ m - p i) c.U.f (𝓝 m) := by simpa using hp.const_sub m
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds _ kub
  intro i
  change m - p i ≤ (k i : ℝ) * p i
  have := (div_lt_iff₀ (ppos i)).mp (Nat.lt_floor_add_one (m / p i))
  rw [add_mul, one_mul] at this
  exact sub_le_iff_le_add.mpr this.le

/-- A shorter wire fits as a tensor factor, up to equal energy and mass. -/
theorem exists_complement (h : X.duration < Y.duration) (k : 0 < X.mass) :
    ∃ Z : PureWire c, (X.tensor Z).Same Y := by
  let e i := Y.energy i - X.energy i
  have hd : Tendsto (fun i ↦ e i / (c.n i : ℝ)^2) c.U.f (𝓝 (Y.duration - X.duration)) := by
    simpa only [e, sub_div] using Y.tendsto_duration.sub X.tendsto_duration
  have he : Tendsto e c.U.f atTop :=
    (hd.pos_mul_atTop (sub_pos.mpr h) c.top_sq).congr fun i ↦
      div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_pos.mpr (c.pos i)).ne')
  obtain ⟨Z,hz,-,hm⟩ := exists_mass he hd (div_nonneg Y.mass_nonneg k.le)
  exact ⟨Z, .of_forall (fun i ↦ by simp [hz,e]),
    by rw [mass_tensor, hm, mul_div_cancel₀ _ k.ne']⟩

/-- Zero duration amplifier at the sub-quadratic energy n. -/
theorem exists_short (c : Clock I) {m : ℝ} (hm : 0 ≤ m) :
    ∃ X : PureWire c, X.energy = (fun i ↦ (c.n i : ℝ)) ∧ X.duration = 0 ∧ X.mass = m := by
  refine exists_mass c.top_real ?_ hm
  apply (c.top_real.const_div_atTop 1).congr
  intro i
  simp [sq]

end PureWire

namespace Clock

variable (c : Clock I)

@[simp] theorem mass_unit : c.unit.mass = 1 := by
  apply tendsto_nhds_unique c.unit.tendsto_mass
  unfold PureWire.massAt
  simp [unit, PureWire.size]

@[simp] theorem duration_unit : c.unit.duration = 0 := by
  apply tendsto_nhds_unique c.unit.tendsto_duration
  simp only [unit, zero_div]
  exact tendsto_const_nhds

@[simp] theorem mass_ofBits (k : I → ℕ) (h) : (c.ofBits k h).mass = 1 := by
  apply tendsto_nhds_unique (c.ofBits k h).tendsto_mass
  exact tendsto_const_nhds.congr fun i ↦ (bitMass _).symm

@[simp] theorem mass_bit : c.bit.mass = 1 := mass_ofBits ..

end Clock

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
