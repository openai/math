module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Power

/-!
# Recovery at time zero
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

namespace Law
variable (c : C.Law)
include c

lemma bound (h : F ≤ L) (v : FPlace F) (J : Set L.Time)
    (good : Good J) (zero : ∀ x ∈ J, x.t = 0) (gp : Grouped h J) :
    let w := Place.finite v
    ∀ᵐ ω ∂C.P, (C.Lit ω w ∨ ω ∈ C.residual) →
      C.xi L ω J ≤ gammaTotal L J *
        (ENNReal.ofReal (C.e F w ω) / ENNReal.ofReal (F.mass w)) := by
  intro w
  have hp := c.pressure_zero h v J (C.event F w ∪ C.residual) good zero gp
    ((C.measurable_event ..).union (C.measurable_residual)) (by
      filter_upwards [c.nonzero w,c.trueAxis] with ω eq hz k
      apply onLine_of_nonzero
      rcases k with k|k
      · exact eq k
      obtain ⟨_,a⟩ := hz
      exact Agree.of_null (a.dark_nz k F) (by simp [dark k]))
  filter_upwards [hp] with ω p k
  replace p := ENNReal.ofReal_le_ofReal (p k)
  rw [div_mul_eq_mul_div, mul_div_assoc, ENNReal.ofReal_mul measureReal_nonneg,
    ENNReal.ofReal_div_of_pos (F.mass_pos _),
    ofReal_measureReal (C.xi_finite _ good).ne,
    ofReal_measureReal (gammaTotal_lt_top L good.1 good.2).ne] at p
  exact p

variable {z : F.Time}

lemma residual_zero (zt : z.t = 0) : ∀ᵐ ω ∂C.P, ω ∈ C.residual → C.xi F ω {z} = 0 := by
  by_cases e : z = 1
  · exact .of_forall fun _ _ => e ▸ C.xi_one ..
  obtain ⟨v⟩ : Nonempty (FPlace F) := inferInstance
  have g : Grouped (F := F) le_rfl {z} := by
    rintro k eq x (rfl : x = z)
    simp at eq
    simp [eq]
  filter_upwards [c.bound le_rfl v {z} ⟨isCompact_singleton,Ne.symm e⟩ (by simpa) g] with ω b h
  simpa [dark h] using b (.inr h)

omit c in
lemma free_zero (zt : z.t = 0) (ne : z ≠ 1) : Free z := by
  refine ⟨ne,F,le_rfl,?_⟩
  have : trail z le_rfl {1} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,e⟩
    have : x = z := by simpa using e
    subst x
    exact ne (TimeType.ext zt hx)
  simp [this]

omit c in
lemma grouped (z : F.Time) (h : F ≤ L) (w : Place F) :
    Grouped h (trail z h (key h w)) := by
  rintro k hk x ⟨⟨u,b,fix⟩,e⟩
  obtain rfl : Level.restrTime h x = z := e
  refine ⟨⟨k • u,by rw [Level.below_smul, hk, b, one_smul],?_⟩,TimeType.ext rfl ?_⟩
  · simp [mul_smul,fix]
  · simp [hk]

omit c in
lemma transfer (ne : z ≠ 1) (h : F ≤ L) (w : Place F) (k : C.Lit ω w) (s : C.Scene ω) :
    C.xi L ω (trail z h (key h w)) = C.xi F ω {z} := by
  obtain ⟨u,l,b⟩ := k.lift h
  rw [← s.project h _ (measurableSet_singleton _) ne.symm]
  apply measure_congr
  filter_upwards [s.support L u l] with x hx
  exact propext (and_iff_right (show x.g ∈ key h w from ⟨u,b,hx⟩))

lemma upper (zt : z.t = 0) (ne : z ≠ 1) (v : FPlace F) :
    let w := Place.finite v
    ∀ᵐ ω ∂C.P, C.Lit ω w →
      C.xi F ω {z} ≤ ENNReal.ofReal (C.e F w ω) * gamma F w {z} := by
  intro w
  have f := (free_zero zt ne).follow w
  filter_upwards [ae_all_iff.mpr fun i : Ici F =>
    c.bound i.property v _ (trail_good ne i.property (key i.property w))
      (fun _ hy => (trail_t _ hy).trans zt) (grouped _ _ _), c.scene] with ω b s k
  set a := ENNReal.ofReal (F.mass w)
  have ap : a ≠ 0 := (ENNReal.ofReal_pos.mpr (F.mass_pos _)).ne'
  rw [show ENNReal.ofReal (C.e F w ω) * gamma F w {z} =
    a * gamma F w {z} * (ENNReal.ofReal (C.e F w ω) / a) by
      rw [mul_comm a, mul_assoc, ENNReal.mul_div_cancel ap ENNReal.ofReal_ne_top, mul_comm]]
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const f (.inr
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top ap))) (.of_forall fun i => ?_)
  rw [← transfer ne i.property w k s]
  exact b i (.inl k)

lemma zero (zt : z.t = 0) (w : Place F) :
    ∀ᵐ ω ∂C.P, C.Lit ω w →
      C.xi F ω {z} = ENNReal.ofReal (C.e F w ω) * gamma F w {z} := by
  by_cases e : z = 1
  · simp [e,C.xi_one]
  have p := c.disintegrate (free_zero zt e) (c.residual_zero zt) w
  cases w with
  | infinite v =>
    simp at p ⊢
    filter_upwards [(lintegral_eq_zero_iff' p.meas).mp p.mean] with ω z k
    exact (indicator_of_mem k _).symm.trans z
  | finite v =>
    have h := p.saturate ((C.paid_e F _).mul _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (gamma_lt_top _ _ isCompact_singleton (Ne.symm e)).ne) (by
        filter_upwards [c.upper zt e v] with ω b
        by_cases k : ω ∈ C.event F (.finite v)
        · rw [indicator_of_mem k]; exact b k
        · simp [k])
    filter_upwards [h] with ω q k
    exact (indicator_of_mem k _).symm.trans q

omit c in
lemma assemble {μ ν : Measure F.Time} (h : Agree μ ν (box F {0}ᶜ))
    (eq : ∀ g : F.G, μ {⟨0,g⟩} = ν {⟨0,g⟩}) : μ = ν := by
  ext I
  refine (h.union (Agree.iUnion (fun g => Agree.singleton (eq g)))).apply ?_
  intro x _
  by_cases e : x.t = 0
  · exact .inr (mem_iUnion.mpr ⟨x.g,TimeType.ext e rfl⟩)
  · exact .inl e

public theorem literal_impl : C.Literal := by
  intro F
  filter_upwards [ae_all_iff.mpr (fun w : Place F => c.nonzero w),
    ae_all_iff.mpr (fun g : F.G => ae_all_iff.mpr
      (c.zero (z := ⟨0,g⟩) rfl)), c.trueAxis,
    ae_all_iff.mpr (fun g : F.G => c.residual_zero (z := ⟨0,g⟩) rfl)] with ω nz z h r
  rcases C.case ω F with b|⟨w,k⟩
  · obtain ⟨_,a⟩ := h
    simp only [dark b, ENNReal.ofReal_zero, zero_smul, Measure.sum_zero]
    exact assemble (Agree.of_null (a.dark_nz b F) (by simp)) (fun g => r g b)
  · rw [assemble (nz _ k) (fun g => z g w k)]
    ext
    rw [Measure.sum_apply_of_countable, tsum_eq_single w]
    exact fun v ne => by simp [k.other ne]

end Law
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
