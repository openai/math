module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Elementary properties of first-trace data

Symmetry and transitivity of matching, field bounds, arithmetic and integral bounds,
stability under direct sum and tensor product. These results are purely about traces
and do not require continuity, finite ramification or semisimplicity.

`TraceGrowth X β m` captures the conditions on traces (directly as elements of
`QpBar p`) with a fixed denominator `m`, apart from the field of traces.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p p' p'' : ℕ}
  [Fact p.Prime] [Fact p'.Prime] [Fact p''.Prime]
variable {X X' : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y Y' : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
  {Z : FRep (QpBar p'') (AbsGal F)} {ι'' : AlgClosure ℚ →+* QpBar p''}
  {E E' : IntermediateField ℚ (AlgClosure ℚ)}
  {β β' : ℝ} {m n : ℕ}

theorem SameTrace.symm (h : X.SameTrace ι Y ι') : Y.SameTrace ι' X ι :=
  h.mono fun _ ⟨t, hx, hy⟩ => ⟨t, hy, hx⟩

theorem SameTrace.trans (h : X.SameTrace ι Y ι') (k : Y.SameTrace ι' Z ι'') :
    X.SameTrace ι Z ι'' := by
  filter_upwards [h, k] with v ⟨t, hx, hy⟩ ⟨u, hy', hz⟩
  obtain rfl := ι'.injective (hy.symm.trans hy')
  exact ⟨t, hx, hz⟩

theorem TraceField.sameTrace (h : X.TraceField ι E) : X.SameTrace ι X ι :=
  h.mono fun _ ⟨t, _, ht⟩ => ⟨t, ht, ht⟩

theorem TraceField.sameTrace_of_agree (h : X.TraceField ι E)
    {j : AlgClosure ℚ →+* QpBar p} (hj : ∀ t ∈ E, j t = ι t) :
    X.SameTrace ι X j :=
  h.mono fun _ ⟨t, hE, ht⟩ => ⟨t, ht, ht.trans (hj t hE).symm⟩

theorem TraceField.transfer (hx : X.TraceField ι E) (h : X.SameTrace ι Y ι') :
    Y.TraceField ι' E := by
  filter_upwards [hx, h] with v ⟨t, ht, hx⟩ ⟨u, hx', hy⟩
  obtain rfl := ι.injective (hx.symm.trans hx')
  exact ⟨t, ht, hy⟩

theorem TraceField.extend (h : X.TraceField ι E) (le : E ≤ E') : X.TraceField ι E' :=
  Eventually.mono h fun _ ⟨t, ht, h⟩ => ⟨t, le ht, h⟩

theorem SameTrace.congr (h : X.SameTrace ι Y ι') (e : X.Iso X') (e' : Y.Iso Y') :
    X'.SameTrace ι Y' ι' := by
  unfold SameTrace aFrobTrace
  rw [← e.char, ← e'.char]
  exact h

theorem TraceField.iso (h : X.TraceField ι E) (e : X.Iso X') : X'.TraceField ι E := by
  unfold TraceField aFrobTrace
  rw [← e.char]
  exact h

theorem TraceField.prod (h : X.TraceField ι E) (h' : X'.TraceField ι E) :
    (X.prod X').TraceField ι E := by
  filter_upwards [h, h'] with v ⟨t, ht, hx⟩ ⟨u, hu, hx'⟩
  exact ⟨t + u, E.add_mem ht hu, by
    rw [map_add, ← hx, ← hx', aFrobTrace, char_prod]; rfl⟩

theorem SameTrace.prod (h : X.SameTrace ι Y ι') (h' : X'.SameTrace ι Y' ι') :
    (X.prod X').SameTrace ι (Y.prod Y') ι' := by
  filter_upwards [h, h'] with v ⟨t, hx, hy⟩ ⟨u, hx', hy'⟩
  refine ⟨t + u, ?_, ?_⟩
  · rw [map_add, ← hx, ← hx', aFrobTrace, char_prod]; rfl
  · rw [map_add, ← hy, ← hy', aFrobTrace, char_prod]; rfl

theorem TraceField.tensor (h : X.TraceField ι E) (h' : X'.TraceField ι E) :
    (X.tensor X').TraceField ι E := by
  filter_upwards [h, h'] with v ⟨t, ht, hx⟩ ⟨u, hu, hx'⟩
  exact ⟨t * u, E.mul_mem ht hu, by
    rw [map_mul, ← hx, ← hx', aFrobTrace, char_tensor]; rfl⟩

theorem SameTrace.tensor (h : X.SameTrace ι Y ι') (h' : X'.SameTrace ι Y' ι') :
    (X.tensor X').SameTrace ι (Y.tensor Y') ι' := by
  filter_upwards [h, h'] with v ⟨t, hx, hy⟩ ⟨u, hx', hy'⟩
  refine ⟨t * u, ?_, ?_⟩
  · rw [map_mul, ← hx, ← hx', aFrobTrace, char_tensor]; rfl
  · rw [map_mul, ← hy, ← hy', aFrobTrace, char_tensor]; rfl

variable (X) in
/-- Growth and integrality, with denominator m (typically positive). -/
def TraceGrowth (β : ℝ) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in degreeOne F,
    IsIntegral ℤ (m * X.aFrobTrace v) ∧
    AllNormLe (X.aFrobTrace v) (C * (v.q : ℝ) ^ β)

theorem TraceGrowth.mono (h : X.TraceGrowth β m) (le : β ≤ β') :
    X.TraceGrowth β' m := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with v ⟨hi, hb⟩
  have hq : (1 : ℝ) ≤ v.q := by exact_mod_cast v.one_lt_q.le
  exact ⟨hi, hb.mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq le) hC)⟩

theorem TraceGrowth.of_dvd (h : X.TraceGrowth β m) (hdiv : m ∣ n) :
    X.TraceGrowth β n := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨k, rfl⟩ := hdiv
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with v ⟨hi, hb⟩
  rw [mul_comm m k, Nat.cast_mul, mul_assoc]
  exact ⟨(isIntegral_natCast k).mul hi, hb⟩

theorem TraceGrowth.prod (h : X.TraceGrowth β m) (h' : X'.TraceGrowth β m) :
    (X.prod X').TraceGrowth β m := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [h, h'] with v ⟨hi, hb⟩ ⟨hi', hb'⟩
  rw [aFrobTrace, char_prod, Pi.add_apply, mul_add, add_mul]
  exact ⟨hi.add hi', hb.add hb'⟩

theorem TraceGrowth.tensor (h : X.TraceGrowth β m) (h' : X'.TraceGrowth β' n) :
    (X.tensor X').TraceGrowth (β + β') (m * n) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  filter_upwards [h, h'] with v ⟨hi, hb⟩ ⟨hi', hb'⟩
  have hq : (0 : ℝ) < v.q := by exact_mod_cast zero_lt_one.trans v.one_lt_q
  rw [aFrobTrace, char_tensor, Pi.mul_apply, Nat.cast_mul, mul_mul_mul_comm,
    Real.rpow_add hq, mul_mul_mul_comm C D]
  exact ⟨hi.mul hi', hb.mul hb'⟩

private theorem integral_map (t : AlgClosure ℚ) :
    IsIntegral ℤ (m * ι t) ↔ IsIntegral ℤ (m * t) := by
  rw [← map_natCast ι m, ← map_mul]
  exact isIntegral_algHom_iff ι.toIntAlgHom ι.injective

theorem TraceGrowth.transfer (hx : X.TraceGrowth β m) (h : X.SameTrace ι Y ι') :
    Y.TraceGrowth β m := by
  obtain ⟨C, hC, hx⟩ := hx
  refine ⟨C, hC, ?_⟩
  filter_upwards [hx, h] with v hx ⟨t, e, e'⟩
  rw [e, integral_map, allNormLe_map_iff] at hx
  rwa [e', integral_map, allNormLe_map_iff]

private theorem aux :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in degreeOne F,
      ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) ↔
    X.TraceField ι E ∧ X.TraceGrowth β m := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨h.mono (fun v ⟨t, ht, he, _⟩ => ⟨t, ht, he⟩), C, hC, ?_⟩
    filter_upwards [h] with v ⟨t, _, he, ht⟩
    rwa [he, integral_map, allNormLe_map_iff]
  · rintro ⟨h, C, hC, h'⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, h'] with v ⟨t, ht, he⟩ h'
    rw [he, integral_map, allNormLe_map_iff] at h'
    exact ⟨t, ht, he, h'⟩

theorem arithmeticBound_iff :
    X.ArithmeticBound ι E β ↔
      FiniteDimensional ℚ E ∧ 0 ≤ β ∧ X.TraceField ι E ∧ ∃ m, 0 < m ∧ X.TraceGrowth β m := by
  constructor
  · rintro ⟨hf, hb, m, hm, h⟩
    exact ⟨hf, hb, (aux.mp h).1, m, hm, (aux.mp h).2⟩
  · rintro ⟨hf, hb, h, m, hm, hg⟩
    exact ⟨hf, hb, m, hm, aux.mpr ⟨h, hg⟩⟩

theorem integralBound_iff :
    X.IntegralBound ι E β ↔
      FiniteDimensional ℚ E ∧ 0 ≤ β ∧ X.TraceField ι E ∧ X.TraceGrowth β 1 := by
  rw [← aux]
  simp only [Nat.cast_one, one_mul]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem IntegralBound.arithmeticBound (h : X.IntegralBound ι E β) : X.ArithmeticBound ι E β :=
  ⟨h.finite, h.nonneg, 1, Nat.one_pos, by simpa using h.bound⟩

namespace ArithmeticBound

variable (h : X.ArithmeticBound ι E β)
include h

theorem traceField : X.TraceField ι E :=
  (arithmeticBound_iff.mp h).2.2.1

theorem growth : ∃ m, 0 < m ∧ X.TraceGrowth β m :=
  (arithmeticBound_iff.mp h).2.2.2

theorem mono (le : β ≤ β') : X.ArithmeticBound ι E β' := by
  obtain ⟨m, hm, hg⟩ := h.growth
  exact arithmeticBound_iff.mpr ⟨h.finite, h.nonneg.trans le, h.traceField, m, hm, hg.mono le⟩

theorem of_traceField [FiniteDimensional ℚ E'] {j : AlgClosure ℚ →+* QpBar p}
    (hj : X.TraceField j E') : X.ArithmeticBound j E' β :=
  arithmeticBound_iff.mpr ⟨inferInstance, h.nonneg, hj, h.growth⟩

theorem extend [FiniteDimensional ℚ E'] (he : E ≤ E') : X.ArithmeticBound ι E' β :=
  h.of_traceField (h.traceField.extend he)

theorem transfer (k : X.SameTrace ι Y ι') : Y.ArithmeticBound ι' E β := by
  obtain ⟨m, hm, hg⟩ := h.growth
  exact arithmeticBound_iff.mpr
    ⟨h.finite, h.nonneg, h.traceField.transfer k, m, hm, hg.transfer k⟩

theorem iso (e : X.Iso X') : X'.ArithmeticBound ι E β :=
  h.transfer (h.traceField.sameTrace.congr (.refl X) e)

theorem prod (h' : X'.ArithmeticBound ι E β) : (X.prod X').ArithmeticBound ι E β := by
  obtain ⟨m, hm, hg⟩ := h.growth
  obtain ⟨n, hn, hg'⟩ := h'.growth
  exact arithmeticBound_iff.mpr ⟨h.finite, h.nonneg, h.traceField.prod h'.traceField,
    m * n, Nat.mul_pos hm hn,
    (hg.of_dvd (dvd_mul_right ..)).prod (hg'.of_dvd (dvd_mul_left ..))⟩

theorem tensor (h' : X'.ArithmeticBound ι E β') :
    (X.tensor X').ArithmeticBound ι E (β + β') := by
  obtain ⟨m, hm, hg⟩ := h.growth
  obtain ⟨n, hn, hg'⟩ := h'.growth
  exact arithmeticBound_iff.mpr ⟨h.finite, add_nonneg h.nonneg h'.nonneg,
    h.traceField.tensor h'.traceField, m * n, Nat.mul_pos hm hn, hg.tensor hg'⟩

end ArithmeticBound

namespace IntegralBound

variable (h : X.IntegralBound ι E β)
include h

theorem traceField : X.TraceField ι E :=
  (integralBound_iff.mp h).2.2.1

theorem growth : X.TraceGrowth β 1 :=
  (integralBound_iff.mp h).2.2.2

theorem mono (le : β ≤ β') : X.IntegralBound ι E β' :=
  integralBound_iff.mpr ⟨h.finite, h.nonneg.trans le, h.traceField, h.growth.mono le⟩

theorem of_traceField [FiniteDimensional ℚ E'] {j : AlgClosure ℚ →+* QpBar p}
    (hj : X.TraceField j E') : X.IntegralBound j E' β :=
  integralBound_iff.mpr ⟨inferInstance, h.nonneg, hj, h.growth⟩

theorem extend [FiniteDimensional ℚ E'] (he : E ≤ E') : X.IntegralBound ι E' β :=
  h.of_traceField (h.traceField.extend he)

theorem transfer (k : X.SameTrace ι Y ι') : Y.IntegralBound ι' E β :=
  integralBound_iff.mpr
    ⟨h.finite, h.nonneg, h.traceField.transfer k, h.growth.transfer k⟩

theorem iso (e : X.Iso X') : X'.IntegralBound ι E β :=
  h.transfer (h.traceField.sameTrace.congr (.refl X) e)

theorem prod (h' : X'.IntegralBound ι E β) : (X.prod X').IntegralBound ι E β :=
  integralBound_iff.mpr ⟨h.finite, h.nonneg, h.traceField.prod h'.traceField,
    h.growth.prod h'.growth⟩

theorem tensor (h' : X'.IntegralBound ι E β') :
    (X.tensor X').IntegralBound ι E (β + β') :=
  integralBound_iff.mpr ⟨h.finite, add_nonneg h.nonneg h'.nonneg,
    h.traceField.tensor h'.traceField, h.growth.tensor h'.growth⟩

end IntegralBound

theorem SameTrace.prod_cancel_right (h : (X.prod X').SameTrace ι (Y.prod Y') ι')
    (h' : X'.SameTrace ι Y' ι') : X.SameTrace ι Y ι' := by
  filter_upwards [h, h'] with v ⟨t, hx, hy⟩ ⟨u, hx', hy'⟩
  refine ⟨t - u, ?_, ?_⟩
  · simp [← hx, ← hx', aFrobTrace]
  · simp [← hy, ← hy', aFrobTrace]

variable (F ι ι')

theorem sameTrace_zero : SameTrace (F := F) 0 ι 0 ι' :=
  Eventually.of_forall fun _ => ⟨0, by simp [aFrobTrace]⟩

theorem sameTrace_one : SameTrace (F := F) 1 ι 1 ι' :=
  Eventually.of_forall fun _ => ⟨1, by simp [aFrobTrace]⟩

variable (E) [FiniteDimensional ℚ E]

theorem integralBound_zero : IntegralBound (F := F) 0 ι E 0 :=
  ⟨inferInstance, le_rfl, 0, le_rfl, Eventually.of_forall fun _ =>
    ⟨0, E.zero_mem, by simp [aFrobTrace], isIntegral_zero, by
      rw [zero_mul]; exact hasAllNorm_zero.le⟩⟩

theorem integralBound_one : IntegralBound (F := F) 1 ι E 0 :=
  ⟨inferInstance, le_rfl, 1, zero_le_one, Eventually.of_forall fun _ =>
    ⟨1, E.one_mem, by simp [aFrobTrace], isIntegral_one, by
      rw [one_mul, Real.rpow_zero]; exact hasAllNorm_one.le⟩⟩

end OAI.NumberTheory.Langlands.FRep
