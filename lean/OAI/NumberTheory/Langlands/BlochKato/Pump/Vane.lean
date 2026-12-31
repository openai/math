module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Vent
import Mathlib.Tactic.LinearCombination

/-!
# Metered wind

Interpret a belt's slot tests at a difference of two model heights.
This involves

* a gauge response (height difference),
* clamping at the scalar depth to remove nulls,
* correct mass using `Radar.Core` change laws,
* reproduction of the wind difference via the meter signal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

open Analysis.Langlands

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

/-- A difference of upgrades at d (upper, lower). -/
structure Gust (d : B.D) (M N : F.Model) : Prop where
  hi : D.Filled d M
  lo : D.Filled d N
  le : N ≤ M
  mt : M.Tame
  nt : N.Tame

def gust (M N : F.Model) (g : Gauge F) := D.lift M g - D.lift N g

def puff (w : Matches B) (M N : F.Model) (k : Sky G) :=
  D.wind w k M - D.wind w k N

def Damp (w : Matches B) (f : Sky G → ℝ) : Prop :=
  ∀ p ∈ w.primes, AEMeasurable (fun z => f ⟨p, z⟩) (w.climate p)

variable [F.Sound] [VentAPI]
  {D} {w : Matches B} {k : Sky G}
  {d : B.D} {M N : F.Model} {i : Bool}

lemma Gust.puff (m : D.Gust d M N) (v : D.Vent w k d) :
    0 ≤ D.puff w M N k ∧ D.puff w M N k ≤ w.foot d k :=
  ⟨sub_nonneg.mpr (v.mono m.lo m.hi m.le),
    (sub_le_self _ (v.nonneg m.lo)).trans (v.le m.hi)⟩

lemma Gust.near (m : D.Gust d M N) : Near d N M := by
  refine .of_bound D.upos.le (m.le.trans (D.le_tw m.hi.nonneg M)) (m.hi.hi.trans ?_)
  rw [← tw_free]
  exact (D.tw d).monotone m.lo.lo

lemma Gust.gust (m : D.Gust d M N) {g : Gauge F} (a : g.Reads) :
    0 ≤ D.gust M N g ∧ D.gust M N g ≤ g.val d :=
  ⟨sub_nonneg.mpr (D.lift_mono a m.le),
    (sub_le_self _ (m.lo.lift_le a).1).trans (m.hi.lift_le a).2⟩

lemma Gust.zero (m : D.Gust d M N) {g : Gauge F} (a : g.Reads) (z : g.val d = 0) :
    D.gust M N g = 0 :=
  le_antisymm ((m.gust a).2.trans_eq z) (m.gust a).1

lemma Gust.draft (m : D.Gust d M N) (v : D.Vent w k d) :
    D.puff w M N k = D.draft w k (D.gust M N) :=
  (draft_sub _ (v.thin m.hi) (v.thin m.lo)).symm

private lemma gust_grey {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Gauge F} {j} (a : D.radar.GaugeLaws j μ g)
    (m : D.Gust d M N) (entries : Ω → ℝ)
    {f : Ω → ℝ} (hf : 0 ≤ f) (fm : Measurable f)
    (val : ∀ᵐ z ∂μ, (g z).val d = f z)
    (mass : M.axis i ⊤ = N.axis i ⊤ +
      ↑(∫ z, entries z * ((g z).J ⊤ M - (g z).J ⊤ N) ∂μ)) :
    ∃ e : Ω → ℝ, AEMeasurable e μ ∧ 0 ≤ e ∧ (∀ z, e z ≤ f z) ∧
      D.mass M i - D.mass N i = (∫ z, entries z * e z ∂μ) ∧
      (∀ z, (g z).val d = f z → D.gust M N (g z) = e z) := by
  let e z := min (D.gust M N (g z)) (f z)
  have eq (z) (h : (g z).val d = f z) : D.gust M N (g z) = e z :=
    (min_eq_left ((m.gust (a.reads z)).2.trans_eq h)).symm
  refine ⟨e, ((aemeasurable_const.mul (a.meas M)).sub
    (aemeasurable_const.mul (a.meas N))).min fm.aemeasurable,
    fun z => le_min (m.gust (a.reads z)).1 (hf z),
    fun _ => min_le_right .., ?_, eq⟩
  rw [←Degree.coe_total, ←Degree.coe_total, F.ax.axis_total,
      F.ax.axis_total, ←EReal.coe_add, EReal.coe_eq_coe_iff] at mass

  rw [Deck.mass, Deck.mass, ← mul_sub, mass, add_sub_cancel_left, ← integral_const_mul]
  refine integral_congr_ae (val.mono fun z h => ?_)
  dsimp only
  rw [←eq z h, gust, D.lift_J (a.reads z), D.lift_J (a.reads z)]
  ring

private lemma relative (f : Age G) (m : D.Gust (B.rel f) M N) (v : D.Vent w k (B.rel f))
    (e : TimeGroup G → ℝ)
    (val : ∀ z, (D.radar.rel z).val (B.rel f) = f z →
      D.gust M N (D.radar.rel z) = e z) :
    D.puff w M N k = B.rayPull k.z w.s 0 0 e := by
  rw [m.draft v]
  exact B.rayPull_congr _ _
    (m.zero (v.axis ..) (by simp [v.h]))
    (m.zero (v.axis ..) (by simp [v.v]))
    (fun _ => val _ (by simp [v.r]))

private lemma axial (p) (f : Mask (B.m p)) (m : D.Gust (B.axis i (B.prime p f)) M N)
    (v : D.Vent w k (B.axis i (B.prime p f)))
    (e : Phase G p → ℝ)
    (val : ∀ z, (D.radar.axis i p z).val (B.axis i (B.prime p f)) = f z →
      D.gust M N (D.radar.axis i p z) = e z) :
    D.puff w M N k = if h : p = k.p then
        let z : PhasePair G p := h.symm ▸ k.z
        if i then w.s * e z.2 else e z.1 else 0 := by
  have hz n : D.gust M N (D.radar.rel (phaseLeg (B.phi k.p) n k.z)) = 0 :=
    m.zero (v.rel _) (by simp [v.r])
  rw [m.draft v]
  simp only [draft, Surface.rayPull, Function.comp_apply, hz, mul_zero, finsum_zero, add_zero]
  split

  · subst p
    cases i
    · rw [val _ (by simp [v.h]), m.zero (v.axis ..) (by simp [v.v]), mul_zero, add_zero]; rfl
    · rw [val _ (by simp [v.v]), m.zero (v.axis ..) (by simp [v.h]), zero_add]; rfl
  · rename_i h
    rw [m.zero (v.axis ..) (by cases i <;> simp [v.h, B.depth_prime_ne (Ne.symm h)]),
        m.zero (v.axis ..) (by cases i <;> simp [v.v, B.depth_prime_ne (Ne.symm h)]),
        mul_zero, add_zero]

variable [SecondCountableTopology G]

lemma Valid.meter (h : D.Valid) (V : w.Good)
    {P} (meter : Meter B i w.s P d) (hd : (B.age d).Compact) (m : D.Gust d M N) :
    ∃ g, P (D.mass M i - D.mass N i) g ∧ Damp w g ∧ D.puff w M N =ᶠ[w.weather] g := by
  cases meter with
  | @rel f hf _ test =>
    obtain ⟨e, me, ne, le, mass, val⟩ := gust_grey h.rel_laws m (fun z => if i then Age.u z else 1)
      (Age.le_iff.mp hf) f.measurable (by simpa using h.rel_val (B.rel f))
      (h.rel_change m.nt m.mt hf m.near i F.rr.regular_top)
    rw [mass]
    refine ⟨_, test _ me ne le, ?_, (h.vent V hd).mono fun _ v => relative _ m v _ val⟩
    have fc : f.Compact := by simpa using hd
    obtain ⟨t, fc⟩ := fc
    intro p _
    refine (B.aemeasurable_rayPull _ aemeasurable_const aemeasurable_const me (a := -t) (b := t) ?_).restrict
    intro x hx
    exact le_antisymm ((le x).trans_eq (fc x hx)) (ne x)
  | @axis p hp f hf test =>
    obtain ⟨e, me, ne, le, mass, val⟩ := gust_grey (h.axis_laws i hp) m (fun _ => 1)
      (f := ⇑f) hf (f.measurable.mono (B.m_le p) le_rfl)
      (by simpa using h.axis_val i hp (B.axis i (B.prime p f)))
      (i := i) (by simpa using h.axis_change hp hf m.near F.rr.regular_top)
    simp only [one_mul] at mass
    rw [mass]

    refine ⟨_, test _ me ne le, ?_, (h.vent V hd).mono fun _ v => axial _ _ m v _ val⟩
    intro q _
    by_cases hm : p = q
    · subst q
      simp only [dite_true]
      cases i
      · exact (me.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).restrict
      · exact aemeasurable_const.mul
          (me.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).restrict
    · simp only [hm, dite_false]
      exact aemeasurable_const

variable {b a : Band B} {s : Scale} {L : Belt b a}

omit [F.Sound] [VentAPI] [SecondCountableTopology G] in
lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Pump.Belt.Valid.prod_pos (V : L.Valid s) : 0 < b.T * a.T :=
  mul_pos V.left.pos V.right.pos

/-- Meter a pair of upgrades against any compact selector. -/
lemma Valid.meter_air (h : D.Valid) (V : L.Valid s)
    {e : B.D} (he : (B.age e).Compact)
    {P : ℝ → ℝ → Prop} (meter : Meter B i L.s (fun t g => P t (L.bill e g)) d)
    (hd : (B.age d).Compact) (m : D.Gust d M N) :
    L.Fair (fun k => L.foot e k / L.s * D.puff L.toMatches M N k) ∧
    P (D.mass M i - D.mass N i) (b.T * a.T *
      L.air (fun k => L.foot e k / L.s * D.puff L.toMatches M N k)) := by
  obtain ⟨g, hg, damp, eq⟩ := h.meter V.ok meter hd m
  have cg : L.Clear (fun k => L.foot e k / L.s * g k) := by
    intro p hp
    obtain ⟨r, hr⟩ := B.bounded_foot (p := p) V.ok.pos.le he
    obtain ⟨s, hs⟩ := B.bounded_foot (p := p) V.ok.pos.le hd
    let : IsFiniteMeasure (L.climate p) := by unfold Matches.climate; infer_instance

    refine (integrable_const (r / L.s * s)).mono'
      (((B.aemeasurable_foot _ he).restrict.div_const L.s).mul (damp p hp)).aestronglyMeasurable ?_
    filter_upwards [L.often_iff.mp (h.vent V.ok hd) p hp, L.often_iff.mp eq p hp] with z v eq
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos V.ok.pos,
      ←eq, abs_of_nonneg (m.puff v).1]
    have hr' := (abs_nonneg _).trans (hr z)
    exact mul_le_mul (div_le_div_of_nonneg_right (hr z) V.ok.pos.le)
      ((m.puff v).2.trans ((le_abs_self _).trans (hs z))) (m.puff v).1 (div_nonneg hr' V.ok.pos.le)
  have eq' : (fun k => L.foot e k / L.s * D.puff L.toMatches M N k) =ᶠ[L.weather]
      (fun k => L.foot e k / L.s * g k) := eq.mono fun _ a => congrArg (_ * ·) a
  refine ⟨cg.fair.congr eq'.symm, ?_⟩
  rw [L.air_congr eq', L.air_total cg, abs_of_pos V.prod_pos, mul_div_cancel₀ _ V.prod_pos.ne']
  exact hg

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
