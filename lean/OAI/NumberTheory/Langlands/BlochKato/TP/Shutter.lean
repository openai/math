module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.Envelope

/-!
# Spraying on calibrated windows

Use a fixed height duration over the length-L window of
a subgroup stabilizing x, buying the y-pin. For each x → y fiber
and positive anchor on this fiber, the entire positive support on the
fiber is constrained to one coset and a length B band. Thus the entire
emerged output on the fiber is in the same coset and a length B+L window.
Consequently the x-pin cost on each fiber is bounded by the mass of
such a window times the fiber height bound.

This also handles breves (B=0), using output and input windows
of precisely the same size.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup Set _root_.MeasureTheory

namespace Shutter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- The length `l` window of `H` has positive mass `u`,
regardless of offset. Here we measure on `D(x)`, i.e. the full
stabilizer, so `H` need not be contained in it. -/
structure Flash (x : PlacePt K) (H : ClosedSubgroup (TimeGroup K)) (l u : ℝ) : Prop where
  pos : 0 < u
  window (b : ℝ) : (beta x.D).real {z | (z : TimeGroup K) ∈ H ∧ tau x.D z ∈ Ico b (b+l)} = u

structure Spot (x : PlacePt K) (H : ClosedSubgroup (TimeGroup K)) (F : Profile K) (B : ℝ) :
    Prop where
  coset (a b : TimeGroup K) : 0 < F a → 0 < F b → a • x = b • x → a⁻¹ * b ∈ H
  length (a : TimeGroup K) : 0 < F a →
    ∃ r, ∀ b : TimeGroup K, 0 < F b → a • x = b • x → b.1.toAdd ∈ Icc r (r+B)

variable {x : PlacePt K} {H : ClosedSubgroup (TimeGroup K)} {F : Profile K} {B l u : ℝ}

def windowSet (x : PlacePt K) (H : ClosedSubgroup (TimeGroup K)) (l b : ℝ) : Set x.D :=
  {z | (z : TimeGroup K) ∈ H ∧ tau x.D z ∈ Ico b (b+l)}

lemma window_meas (b) : MeasurableSet (windowSet x H l b) :=
  (H.isClosed'.measurableSet.preimage measurable_subtype_coe).inter
    (measurableSet_Ico.preimage (continuous_tau _).measurable)

lemma Flash.buy (h : Flash x H l u) (q : ℝ) (hq : 0 ≤ q) :
    ∃ U : Profile K, U.fiber x x = u * q ∧ ∀ z, 0 < U z →
      z • x = x ∧ z ∈ H ∧ z.1.toAdd ∈ Ico 0 l ∧ U z = q := by
  let s : Set (TimeGroup K) := {z | z ∈ x.D ∧ z ∈ H ∧ z.1.toAdd ∈ Ico 0 (0+l)}
  have hp : IsProperMap (fun z : TimeGroup K ↦ z.1.toAdd) :=
    isProperMap_fst_of_compactSpace
  have ms : MeasurableSet s := x.D.isClosed'.measurableSet.inter
    (H.isClosed'.measurableSet.inter (measurableSet_Ico.preimage hp.continuous.measurable))
  have cs : IsCompact (closure s) :=
    (hp.isCompact_preimage isCompact_Icc).closure_of_subset fun _ hz ↦
      Ico_subset_Icc_self hz.2.2
  let U := Profile.strip ms cs (NNReal.mk q hq)
  refine ⟨U, ?_, fun z hz ↦ ?_⟩
  · have e : (fun z : x.D ↦ U z) = (windowSet x H l 0).indicator (fun _ ↦ q) := by
      funext z
      have hmem : (z : TimeGroup K) ∈ s ↔ z ∈ windowSet x H l 0 :=
        ⟨fun h ↦ h.2, fun h ↦ ⟨z.property,h⟩⟩
      unfold U
      rw [Profile.coe_strip]
      by_cases hm : z ∈ windowSet x H l 0
      · rw [indicator_of_mem (hmem.mpr hm), indicator_of_mem hm]; rfl
      · rw [indicator_of_notMem (hmem.not.mpr hm), indicator_of_notMem hm]
    rw [Profile.fiber_self]
    change (∫ z : x.D, U z ∂beta x.D) = _
    rw [e, integral_indicator (window_meas _), setIntegral_const]
    exact congrArg (· * q) (h.window 0)
  · have hm : z ∈ s := by by_contra hn; simp [U,hn] at hz
    exact ⟨hm.1,hm.2.1,by simpa using hm.2.2,by simp [U,hm]⟩

lemma Flash.charge (h : Flash x H l u) (E : Profile K) (g : TimeGroup K)
    (b c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ z : x.D, 0 < E (g*z) → z ∈ windowSet x H l b ∧ E (g*z) ≤ c) :
    E.fiber x (g • x) ≤ u * c := by
  have hw : (beta x.D).real (windowSet x H l b) = u := h.window b
  have fin : beta x.D (windowSet x H l b) ≠ ⊤ := by
    intro he
    rw [measureReal_def, he, ENNReal.toReal_top] at hw
    exact h.pos.ne hw
  rw [Profile.fiber_smul]
  change (∫ z : x.D, E (g*z) ∂beta x.D) ≤ _
  calc
    _ ≤ ∫ z, (windowSet x H l b).indicator (fun _ ↦ c) z ∂beta x.D := by
      refine integral_mono (E.integrable_coset ..)
        ((integrable_indicator_iff (window_meas _)).mpr (integrableOn_const fin)) ?_
      intro z
      rcases le_or_gt (E (g*z)) 0 with hz | hz
      · exact hz.trans (indicator_nonneg (fun _ _ ↦ hc) _)
      · exact (hb _ hz).2.trans_eq (indicator_of_mem (hb _ hz).1 (fun _ ↦ c)).symm
    _ = _ := by rw [integral_indicator (window_meas _), setIntegral_const, hw, smul_eq_mul]

/-- Two exposures suffice: input length l and output length m. -/
theorem spray {d m v : ℝ} {X : Pin} (cf : Continuous F) (hd : 0 ≤ d) (hx : 0 ≤ X)
    (hs : Spot x H F B) (hi : Flash x H l u) (ho : Flash x H m v)
    (hle : B + l ≤ m)
    (hp : Pays x F d X v (v/u)) : SprayPass x F d X := by
  intro s t he
  obtain ⟨U,hU,hu⟩ := hi.buy (t*d/u) (by have := hi.pos; positivity)
  have cF : Continuous (s • F : Profile K) := continuous_const.mul cf
  obtain ⟨E,hE⟩ := emerges cF U
  have ht (g : TimeGroup K) : E g ≤ X (g • x).pinPoint / v := by
    refine hE.least g _ (div_nonneg (hx _) ho.pos.le) ?_
    rintro a z rfl ha hz
    obtain ⟨ez,_,_,hu⟩ := hu z hz
    rw [mul_smul, ez, hu, Profile.smul_apply, le_div_iff₀' ho.pos]
    calc
      _ = s * (v * F a) + t * (v / u * d / scale a) := by ring
      _ ≤ _ := (blend he _ _).trans (hp _ (pos_of_mul_pos_right ha s.coe_nonneg))
  refine ⟨U,E,hE.cover, by rw [hU, mul_div_cancel₀ _ hi.pos.ne'], fun y ↦ ?_⟩
  by_cases hy : E.fiber x y = 0
  · exact hy.trans_le (hx _)
  obtain ⟨g,hg,eg⟩ := E.fiber_support x hy
  obtain ⟨a,z,rfl,ha,hz⟩ := hE.exists_pair (lt_of_le_of_ne' (E.nonneg g) hg)
  have ha : 0 < F a := pos_of_mul_pos_right ha s.coe_nonneg
  dsimp only at eg
  rw [mul_smul, (hu z hz).1] at eg
  subst y
  obtain ⟨r,hr⟩ := hs.length _ ha
  set C := X (a • x).pinPoint
  apply (ho.charge E a (r - a.1.toAdd) (C / v)
    (div_nonneg (hx _) ho.pos.le) _).trans_eq (mul_div_cancel₀ _ ho.pos.ne')
  intro d hd
  have ed : (a * d) • x = a • x :=
    (mul_smul ..).trans (congrArg (a • ·) d.2)
  have fg := ht (a*d)
  rw [ed] at fg
  refine ⟨?_,fg⟩
  obtain ⟨b,t,e,hb,ht⟩ := hE.exists_pair hd
  obtain ⟨et,ht,⟨t0,tl⟩,_⟩ := hu _ ht
  have hb : 0 < F b := pos_of_mul_pos_right hb s.coe_nonneg
  rw [← e, mul_smul, et] at ed
  have e' : a⁻¹ * b * t = d := by rw [mul_assoc,e,inv_mul_cancel_left]
  obtain ⟨br,bl⟩ := hr b hb ed.symm
  change (d : TimeGroup K) ∈ H ∧ (d : TimeGroup K).1.toAdd ∈ _
  rw [← e']
  refine ⟨H.mul_mem (hs.coset _ _ ha hb ed.symm) ht, ?_⟩
  simp; constructor <;> linarith

/-- A metronome: tick at length k; window masses length divided by d. -/
structure Wheel (x : PlacePt K) (H : ClosedSubgroup (TimeGroup K)) (k d : ℝ) : Prop where
  tick : 0 < k
  degree : 0 < d
  flash (l : ℝ) : 0 < l → (∃ n : ℕ, l = n * k) → Flash x H l (l/d)

namespace Wheel

variable {k d r : ℝ} {X : Pin}

omit [SecondCountableTopology K] in
lemma find (h : Wheel x H k d) {M : ℝ} (hm : 0 ≤ M) :
    ∃ l, M < l ∧ l ≤ M + k ∧ Flash x H l (l/d) := by
  let n := ⌊M/k⌋₊
  have ht := h.tick
  have e : M < (n+1 : ℕ) * k := by
    push_cast
    exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  refine ⟨_, e, ?_, h.flash _ (hm.trans_lt e) ⟨_,rfl⟩⟩
  have le : (n : ℝ) * k ≤ M := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  push_cast; linarith

lemma brief (h : Wheel x H k d)
    (cf : Continuous F) (hr : 0 ≤ r) (hx : 0 ≤ X) (hs : Spot x H F 0)
    (hp : Pays x F r X (k/d) 1) : SprayPass x F r X := by
  have hf := h.flash _ h.tick ⟨1,by simp⟩
  exact spray cf hr hx hs hf hf (by simp) (by rwa [div_self hf.pos.ne'])

lemma arc (h : Wheel x H k d) {p : ℝ} (hp : 0 ≤ p) (hk : k = 1 ∨ k ≤ p)
    (cf : Continuous F) (hr : 0 ≤ r) (hx : 0 ≤ X) (hs : Spot x H F B) (hb : 0 ≤ B)
    (pay : Pays x F r X ((B + 2*(p+1))/d) (B + 2*(p+1))) : SprayPass x F r X := by
  obtain ⟨l,h1,hl,hi⟩ : ∃ l, 1 ≤ l ∧ l ≤ p+1 ∧ Flash x H l (l/d) := by
    rcases hk with rfl | hk
    · exact ⟨_, le_rfl, by linarith, h.flash _ h.tick ⟨1,by simp⟩⟩
    obtain ⟨_,h1,hl,hi⟩ := h.find zero_le_one
    exact ⟨_,h1.le,by linarith,hi⟩
  have l0 : 0 ≤ l := by linarith
  obtain ⟨m,h2,hm,ho⟩ := h.find (add_nonneg hb l0)
  refine spray cf hr hx hs hi ho h2.le (pay.mono hr ?_ ?_)
  · exact div_le_div_of_nonneg_right (by rcases hk with h|h <;> linarith) h.degree.le
  rw [div_div_div_cancel_right₀ h.degree.ne', div_le_iff₀ (by linarith : 0 < l)]
  apply le_trans _ (le_mul_of_one_le_right (by linarith) h1)
  rcases hk with hk|hk <;> linarith

lemma long (h : Wheel x H k 1)
    (cf : Continuous F) (hr : 0 ≤ r) (hx : 0 ≤ X) (hs : Spot x H F B) (hb : 0 ≤ B)
    {η p : ℝ} (hk : k ≤ p+1) (h0 : 0 < η) (h1 : η < 1)
    (pay : Pays x F r X ((B + 3*(p+1))/η) ((1-η)⁻¹)) : SprayPass x F r X := by
  have hh := sub_pos.mpr h1
  have k0 := h.tick
  have M : 0 ≤ (1-η) * (B+k) / η := by positivity
  obtain ⟨l,h1l,h2l,hi⟩ := h.find M
  have l0 := M.trans_lt h1l
  obtain ⟨m,h1m,h2m,ho⟩ := h.find (add_nonneg hb l0.le)
  rw [div_one] at hi ho
  refine spray cf hr hx hs hi ho h1m.le (pay.mono hr ?_ ?_)
  · rw [← sub_le_iff_le_add, le_div_iff₀ h0] at h2l
    rw [le_div_iff₀ h0]
    linarith [mul_le_mul_of_nonneg_right h2m h0.le, mul_nonneg k0.le hh.le]
  · rw [div_lt_iff₀ h0] at h1l
    rw [div_le_iff₀ l0, inv_mul_eq_div, le_div_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_right h2m hh.le]

end Wheel

end Shutter
end OAI.NumberTheory.Langlands.BlochKato.TP
