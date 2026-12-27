module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Place

/-!
# Inclusion of ordinary poles in refined poles

The p-places component becomes a duration by pulling back along the
place of a phase. As this preserves the measure, we get a positive
linear lattice inclusion preserving mass. The controlled family
geometry is: away-part controlled as ordinary (including level), and
the sup norm of the duration exponentially controlled.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter
open scoped ENNReal

namespace BSD.P3.RefinedPole
open P2

variable (p : Nat.Primes) (A B : Pole)

private theorem memLp :
    MemLp (fun q : Phase p => A (.inl q.place.1)) ∞ := by
  obtain ⟨C, -, h⟩ := A.exists_bound
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) C
    (Eventually.of_forall (fun _ => h _))
  fun_prop

private def read : Duration p := (memLp p A).toLp _

private theorem read_ae : read p A =ᵐ[volume] (fun q => A (.inl q.place.1)) :=
  MemLp.coeFn_toLp _

/-- Ordinary p-component as a duration. -/
def duration : Pole →+o Duration p where
  toFun := read p
  map_zero' := Lp.ext (by
    filter_upwards [read_ae p 0] with q h
    exact h.trans (Duration.zero_apply q).symm)
  map_add' A B := Lp.ext (by
    filter_upwards [read_ae p A, read_ae p B, read_ae p (A + B),
      Lp.coeFn_add (read p A) (read p B)] with q ha hb h e
    rw [e, Pi.add_apply, ha, hb]; exact h)
  monotone' := by
    intro A B h
    rw [Duration.le_iff]
    filter_upwards [read_ae p A, read_ae p B] with q ha hb
    exact ha.trans_le ((h _).trans_eq hb.symm)

theorem duration_ae :
    duration p A =ᵐ[volume] (fun q => A (.inl q.place.1)) := read_ae ..

theorem mass_duration :
    mass (duration p A) = (localPart p A).width := by
  classical
  rw [Duration.mass_eq, integral_congr_ae (duration_ae p A)]
  set S : Set AbsPlace := {w | w.base = .finite p}
  have hS : MeasurableSet S :=
    (measurableSet_singleton _).preimage AbsPlace.continuous_base.measurable
  have hp := Phase.measurePreserving_absPlace (p := p)
  rw [← integral_map (f := fun w => A (.inl w)) hp.measurable.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop)), hp.map_eq,
      ← integral_indicator hS, Pole.width_eq_add]
  have h1 : (fun w => localPart p A (.inl w)) =
      S.indicator (fun w => A (.inl w)) := by
    ext w; simp [localPart_apply, Set.indicator, S]
  have h2 : (fun z => localPart p A (.inr z)) = fun _ => 0 := by
    ext z; simp [localPart_apply]
  rw [h1, h2, integral_zero, add_zero]

instance : HasOrdinary (RefinedPole p) where
  ordinary := {
    toFun := fun A => ⟨awayPart p A, duration p A, fun x hx => by rw [awayPart_apply, _root_.ite_eq_left hx]⟩
    map_zero' := RefinedPole.ext (map_zero _) (map_zero _)
    map_add' _ _ := RefinedPole.ext (map_add _ _ _) (map_add _ _ _)
    monotone' := fun _ _ h => ⟨map_rel (awayPart p) h, map_rel (duration p) h⟩ }

@[simp] theorem away_ordinary : (ordinary (RefinedPole p) A).away = awayPart p A := rfl
@[simp] theorem here_ordinary : (ordinary (RefinedPole p) A).here = duration p A := rfl

@[simp] theorem awayPart_inf :
    awayPart p (A ⊓ B) = awayPart p A ⊓ awayPart p B := by
  ext; simp only [Pole.inf_apply, awayPart_apply]; split <;> simp

theorem awayPart_smul (r : ℝ) :
    awayPart p (r • A) = r • awayPart p A := by
  ext; simp only [Pole.smul_apply, awayPart_apply]; split <;> simp

@[simp] theorem duration_inf :
    duration p (A ⊓ B) = duration p A ⊓ duration p B := by
  apply Lp.ext
  filter_upwards [duration_ae p (A ⊓ B), duration_ae p A, duration_ae p B,
    Lp.coeFn_inf (duration p A) (duration p B)] with q h ha hb e
  rw [e, Pi.inf_apply, ha, hb]; exact h

theorem duration_smul (r : ℝ) :
    duration p (r • A) = r • duration p A := by
  apply Lp.ext
  filter_upwards [duration_ae p (r • A), duration_ae p A,
    Lp.coeFn_smul r (duration p A)] with q h ha e
  rw [e, Pi.smul_apply, ha]; exact h

theorem ordinary_smul (r : ℝ) :
    ordinary (RefinedPole p) (r • A) = r • ordinary (RefinedPole p) A :=
  RefinedPole.ext (awayPart_smul ..) (duration_smul ..)

@[simp] theorem duration_localPart : duration p (localPart p A) = duration p A := by
  apply Lp.ext
  filter_upwards [duration_ae p (localPart p A), duration_ae p A] with q h ha
  rw [h, ha, localPart_apply, _root_.ite_eq_left ((Label.inl_mem_baseSet ..).mpr q.place.property)]

@[simp] theorem duration_awayPart : duration p (awayPart p A) = 0 := by
  rw [← duration_localPart, localPart_awayPart, map_zero]

theorem norm_duration_le (C : ℝ)
    (h : ∀ x : PhasePlace p, |A (.inl x.1)| ≤ C) : ‖duration p A‖ ≤ C := by
  rw [Duration.norm_le_iff, Duration.le_iff]
  filter_upwards [duration_ae p A, Lp.coeFn_abs (duration p A)] with q ha e
  rw [e, ha, Duration.const_apply]; exact h _

theorem duration_of_anchor {a : Pole} (h : a.IsAnchor) : duration p a = 0 := by
  apply Lp.ext
  filter_upwards [duration_ae p a] with q e
  rw [Duration.zero_apply, e, h]

theorem awayPart_of_anchor {a : Pole} (h : a.IsAnchor) : awayPart p a = a := by
  ext (x | z)
  · simp [awayPart_apply, h x]
  · simp [awayPart_apply]

theorem ordinary_localPart :
    ordinary (RefinedPole p) (localPart p A) = ofDuration (duration p A) :=
  RefinedPole.ext (awayPart_localPart _) (duration_localPart ..)

theorem duration_uniform (r : ℝ) :
    duration p (r • Pole.atBase (.finite p)) = Duration.const p r := by
  apply Lp.ext
  filter_upwards [duration_ae p (r • Pole.atBase (.finite p))] with q h
  rw [h, Pole.smul_apply, Pole.atBase_inl, _root_.ite_eq_left q.place.property, mul_one, Duration.const_apply]

theorem ordinary_uniform (r : ℝ) :
    ordinary (RefinedPole p) (r • Pole.atBase (.finite p)) =
      ofDuration (Duration.const p r) := by
  apply RefinedPole.ext
  · simp [awayPart_smul]
  · exact duration_uniform p r

variable {p} (P Q : RefinedPole p)

@[simp] theorem duration_away : duration p P.away = 0 := by
  rw [← duration_localPart, localPart_away, map_zero]

theorem decomp :
    ordinary (RefinedPole p) P.away + ofDuration P.here = P := by
  apply RefinedPole.ext <;> simp

theorem apart_abs : apart P Q ↔ |P| ⊓ |Q| = 0 := by
  simp [apart_iff, Pole.apart_abs, Duration.apart_iff_abs, RefinedPole.ext_iff]

theorem mass_smul (r : ℝ) : mass (r • P) = r * mass P := by
  simp [mass_eq, mul_add]

theorem strictMono_mass : StrictMono (mass (P := RefinedPole p)) := by
  intro P Q h
  simp only [mass_eq, Pole.mass_eq_width]
  by_cases e : P.away = Q.away
  · have h0 : P.here ≠ Q.here := fun e' => h.ne (RefinedPole.ext e e')
    exact add_lt_add_of_le_of_lt (le_of_eq (by rw [e]))
      (Duration.strictMono_mass (lt_of_le_of_ne h.le.2 h0))
  · exact add_lt_add_of_lt_of_le
      (Pole.strictMono_width (lt_of_le_of_ne h.le.1 e))
      (map_rel mass h.le.2)

section Controls
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I : Type} {u : I → ℝ} {f : I → RefinedPole p}

instance : Controls (RefinedPole p) where
  controlled u f := Controlled u (fun i => (f i).away) ∧ ExpLin u (fun i => ‖(f i).here‖)
  const _ _ := ⟨Controlled.const .., ExpLin.const ..⟩
  add hf hg := ⟨hf.1.add hg.1,
    (hf.2.add hg.2).of_le' (fun i => by rw [abs_norm]; exact norm_add_le _ _)⟩
  neg hf := ⟨hf.1.neg, hf.2.congr (fun _ => (norm_neg _).symm)⟩
  ite t _ hf hg := ⟨(hf.1.ite hg.1 t).congr (fun _ => by dsimp only; split <;> rfl),
    (ExpLin.ite t hf.2 hg.2).congr (fun _ => by dsimp only; split <;> rfl)⟩
  reindex r hr hf := ⟨hf.1.reindex r hr, (hf.2.comp r).mono hr⟩

theorem controlled_iff :
    Controlled u f ↔
      Controlled u (fun i => (f i).away) ∧ ExpLin u (fun i => ‖(f i).here‖) :=
  Iff.rfl

instance : ControlsLattice (RefinedPole p) where
  sup hf hg := ⟨ControlsLattice.sup hf.1 hg.1,
    (hf.2.add hg.2).of_le' (fun _ => by rw [abs_norm]; exact norm_sup_le_add _ _)⟩
  inf hf hg := ⟨ControlsLattice.inf hf.1 hg.1,
    (hf.2.add hg.2).of_le' (fun _ => by rw [abs_norm]; exact norm_inf_le_add _ _)⟩

instance : ControlsSMul (RefinedPole p) where
  smul_control hc hf := ⟨hf.1.pole_smul hc,
    (hc.abs.mul hf.2).congr (fun _ => by simp [norm_smul])⟩

instance : ControlsMass (RefinedPole p) where
  mass_control hf :=
    hf.1.pole_mass.add (hf.2.of_le' (fun _ => Duration.abs_mass_le_norm _))

variable (p)

theorem controlled_localPart {a} (ha : Controlled u a) :
    Controlled u (fun i => localPart p (a i)) :=
  ha.pole_mul (Controlled.const ..)

theorem controlled_awayPart {a} (ha : Controlled u a) :
    Controlled u (fun i => awayPart p (a i)) :=
  ha.sub (controlled_localPart p ha)

variable {p}

/-- An ordinary upper bound, retaining the same away part. -/
def ceil : Pole := P.away + ‖P.here‖ • Pole.atBase (.finite p)

@[simp] theorem awayPart_ceil : awayPart p P.ceil = P.away := by
  simp [ceil, awayPart_smul]

@[simp] theorem duration_ceil : duration p P.ceil = Duration.const p ‖P.here‖ := by
  simp [ceil, duration_uniform]

theorem ceil_nonneg (h : 0 ≤ P) : 0 ≤ P.ceil :=
  add_nonneg h.1 (smul_nonneg (norm_nonneg _) (Pole.atBase_nonneg _))

theorem le_ceil : P ≤ ordinary (RefinedPole p) P.ceil := by
  simp only [le_iff, away_ordinary, here_ordinary, awayPart_ceil, duration_ceil]
  exact ⟨le_rfl, (le_abs_self _).trans (Duration.abs_le_const_norm _)⟩

theorem controlled_ceil (hf : Controlled u f) :
    Controlled u (fun i => (f i).ceil) :=
  hf.1.add ((Controlled.const ..).pole_smul hf.2)

private theorem apartOrd {a b} (h : apart a b) :
    apart (ordinary (RefinedPole p) a) (ordinary (RefinedPole p) b) := by
  rw [apart_iff, here_ordinary, here_ordinary, Duration.apart_iff]
  constructor
  · intro x
    rw [away_ordinary, away_ordinary, awayPart_apply, awayPart_apply]
    split
    · exact Or.inl rfl
    · exact h x
  · filter_upwards [duration_ae p a, duration_ae p b] with q ha hb
    rw [ha, hb]; exact h _

theorem apart_of_abs_le {a b} (h : |P| ≤ ordinary (RefinedPole p) a)
    (hab : apart a b) : apart P (ordinary (RefinedPole p) b) := by
  rw [apart_abs]
  refine le_antisymm ?_ (le_inf (abs_nonneg _) (abs_nonneg _))
  exact (inf_le_inf_right _ (h.trans (le_abs_self _))).trans_eq ((apart_abs ..).mp (apartOrd hab))

theorem envelope (g : Ctrl u (RefinedPole p)) :
    ∃ b : Ctrl u Pole, 0 ≤ b ∧ (∀ i, |g i| ≤ ordinary (RefinedPole p) (b i)) ∧
      ∀ i a, apart (b i) a → apart (g i) (ordinary (RefinedPole p) a) := by
  let b : Ctrl u Pole := ⟨_, controlled_ceil (f := |g|) |g|.controlled⟩
  have h i : |g i| ≤ ordinary (RefinedPole p) (b i) := (|g i|).le_ceil
  exact ⟨b, fun i => ceil_nonneg _ (abs_nonneg _), h, fun i _ => apart_of_abs_le _ (h i)⟩

variable (p)

instance : RefinesPole (RefinedPole p) where
  mass_ordinary a := by
    rw [mass_eq, here_ordinary, away_ordinary, mass_duration, Pole.mass_eq_width,
      ← Pole.width_add, awayPart_add_localPart]
  inf _ _ := RefinedPole.ext (awayPart_inf ..) (duration_inf ..)
  apart_ordinary := apartOrd
  controlled ha := by
    refine ⟨controlled_awayPart p ha, ?_⟩
    obtain ⟨c, hc, hc'⟩ := ha.pole_bound
    exact hc.of_le' (fun i => by
      rw [abs_norm]; exact norm_duration_le p _ _ (fun _ => (hc' i).depth _))
  envelope := envelope

end Controls
end BSD.P3.RefinedPole

end OAI.NumberTheory.BirchSwinnertonDyer
