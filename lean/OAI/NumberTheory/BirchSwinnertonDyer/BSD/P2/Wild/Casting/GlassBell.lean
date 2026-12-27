module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Glass

/-!
# Tests at finite primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

def beat (w : FPlace F) (n : ℕ) := tick (w.below ℚ) n

lemma beat_eq (w : FPlace F) (n) : beat w n = n * Real.log w.p := by
  simp [beat,tick]

lemma beat_pos (w : FPlace F) {n} (hn : 0 < n) : 0 < beat w n := tick_pos _ hn

lemma beat_mem (w : FPlace F) {n} (hn : 0 < n) :
    beat w n ∈ window ((Place.finite w).below ℚ) := mem_bells _ hn

lemma box_gamma (w : FPlace F) {n} (hn : 0 < n) :
    gamma F (.finite w) (box F {beat w n}) = ENNReal.ofReal (Real.log w.p) := by
  simpa [box,beat_eq] using gamma_finite_time_singleton_pos w (Int.natCast_pos.mpr hn)

variable {w : FPlace F}
variable {n : ℕ}

lemma box_comp (S : C.Scene ω) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    min (C.xi F ω (box F {t})) (C.xi F ω (box F {u})) ≤ C.xi F ω (box F {t+u}) := by
  have eq : box F {t} * box F {u} ⊆ box F {t+u} := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact congrArg₂ _ (show x.t = t from hx) (show y.t = u from hy)
  have i : Good (box F {t}) := box_good isCompact_singleton ht.ne
  have j : Good (box F {u}) := box_good isCompact_singleton hu.ne
  have dis : Disjoint (box F {t}) (box F {t} * box F {u}) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (lt_add_of_pos_right t hu).ne ((show x.t = t from hx).symm.trans (eq hy))
  have k := (box_good isCompact_singleton (add_pos ht hu).ne).mono (i.1.mul j.1) eq
  have h := S.composes F _ _ 1 i j k dis one_pos (fun x hx =>
    Real.one_le_exp ((show x.t = t from hx).symm ▸ ht.le))
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.trans (measure_mono eq)

lemma grow (S : C.Scene ω) (hn : 0 < n) :
    C.xi F ω (box F {beat w 1}) ≤ C.xi F ω (box F {beat w n}) := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [show beat w (n+1) = beat w n + beat w 1 by simp [beat_eq,add_mul]]
    exact (le_min ih le_rfl).trans (box_comp S (beat_pos w hn) (beat_pos w one_pos))

namespace Glass
variable (g : Glass (.finite w))
include g

lemma beat_paid (hn : 0 < n) :
    Paid C.P (fun ω => C.xi F ω (box F {beat w n})) (ENNReal.ofReal (Real.log w.p)) := by
  rw [← box_gamma w hn, ← g.total.apply (box_mono (singleton_subset_iff.mpr (beat_mem w hn)))]
  exact C.paid_xi (box_meas (measurableSet_singleton _))

lemma coefficient (h : C.Law) :
    ∃ c, UnitPaid C.P c ∧ ∀ n : ℕ, 0 < n →
      ∀ᵐ ω ∂C.P, C.xi F ω (box F {beat w n}) =
        ENNReal.ofReal (c ω) * ENNReal.ofReal (Real.log w.p) := by
  let I := box F {beat w 1}
  let b := ENNReal.ofReal (Real.log w.p)
  have bp : b ≠ 0 := (ENNReal.ofReal_pos.mpr (log_pos w)).ne'
  have bf : b ≠ ∞ := ENNReal.ofReal_ne_top
  have i : Good I := box_good isCompact_singleton (beat_pos w one_pos).ne
  let c ω := (C.xi F ω I * b⁻¹).toReal
  have eq ω : ENNReal.ofReal (c ω) = C.xi F ω I * b⁻¹ :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (C.xi_finite ω i).ne (ENNReal.inv_ne_top.mpr bp))
  have paid : Paid C.P (fun ω => C.xi F ω I) b := g.beat_paid one_pos
  refine ⟨c, ⟨fun _ => ENNReal.toReal_nonneg,
    (((C.xi F).measurable_coe i.1.measurableSet).mul_const _).ennreal_toReal, ?_⟩,
    fun n hn => ?_⟩
  · simp_rw [eq]
    simpa only [ENNReal.mul_inv_cancel bp bf] using paid.mul b⁻¹
  · filter_upwards [paid.saturate (g.beat_paid hn) bf (h.scene.mono fun _ S => grow S hn)]
      with ω e
    rw [eq, mul_assoc, ENNReal.inv_mul_cancel bp bf, mul_one]
    exact e.symm

omit g in
private lemma packed {μ : Measure F.Time} {I : Set F.Time} (x : F.Time) (i : MeasurableSet I)
    (null : μ (I \ {x}) = 0) :
    μ.restrict I = μ I • Measure.dirac x := by
  have h : ∀ᵐ y ∂μ.restrict I, y = x :=
    (ae_restrict_iff' i).mpr (by rw [ae_iff]; convert null using 1; congr 1; grind)
  calc
    _ = (μ.restrict I).map (fun y => y) := Measure.map_id.symm
    _ = (μ.restrict I).map (fun _ => x) := Measure.map_congr h
    _ = _ := by rw [Measure.map_const,Measure.restrict_apply_univ]

lemma at_beat (hn : 0 < n) :
    ∀ᵐ ω ∂C.P, ∀ r : ℝ≥0∞,
      C.xi F ω (box F {beat w n}) = r * ENNReal.ofReal (Real.log w.p) →
      Agree (C.xi F ω) (r • gamma F (.finite w)) (box F {beat w n}) := by
  let I := box F {beat w n}
  let x := atom w n (w.frobOver ℚ ^ (n:ℤ))
  have i : MeasurableSet I := box_meas (measurableSet_singleton _)
  have null : gamma F (.finite w) (I \ {x}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ae_gamma_unram w (g.at_prime w rfl).1))
    rintro _ hy ⟨j,-,rfl⟩
    have e : (atom w j _).t = beat w n := hy.1
    rw [atom_t,beat_eq,mul_left_inj' (log_pos w).ne'] at e
    have : j = n := by exact_mod_cast e
    subst j
    exact hy.2 rfl
  have e := g.total.apply (sdiff_subset (t := {x}) |>.trans
    (box_mono (singleton_subset_iff.mpr (beat_mem w hn))))
  have p := C.paid_xi (i.diff (measurableSet_singleton x))
  filter_upwards [(lintegral_eq_zero_iff' p.meas).mp (p.mean.trans (e.trans null))]
    with ω hz r eq
  rw [Agree, packed x i hz, Measure.restrict_smul, packed x i null, smul_smul]
  congr 1
  exact eq.trans (congrArg (r * ·) (box_gamma w hn).symm)

lemma clears_finite (h : C.Law) : C.Clears (.finite w) := by
  obtain ⟨c,hc,s⟩ := g.coefficient h
  use c,hc
  let N := {n : ℕ // 0 < n}
  filter_upwards [ae_all_iff.mpr fun n : N => (g.at_beat n.2).and (s n n.2)]
    with ω hω
  apply (Agree.iUnion (fun n => (hω n).1 _ (hω n).2)).mono
  rintro x ⟨n,hn,t⟩
  exact mem_iUnion.mpr ⟨⟨n,hn⟩,t.symm⟩

lemma detect_finite : Detect (.finite w) := by
  refine ⟨{beat w 1},isCompact_singleton,singleton_subset_iff.mpr (beat_mem w one_pos),?_⟩
  rw [inter_comm, ← Measure.restrict_apply' (box_meas (measurableSet_singleton _))]
  have e : box F {beat w 1} = {x : F.Time | x.t = Real.log w.p} := by simp [box,beat_eq]
  rw [e,gamma_unram_log w (g.at_prime w rfl).1]
  simp [(g.at_prime w rfl).2,(ENNReal.ofReal_pos.mpr (log_pos w)).ne']

end Glass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
