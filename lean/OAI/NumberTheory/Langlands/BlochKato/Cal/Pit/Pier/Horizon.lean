module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Layout
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Transmission at the horizon

At either far end, recentering is Haar preserving. Any target
label in the mask kernel has neighborhoods of positive probability
uniformly on the arcs, which beats the screen cutoff.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Grant _root_.MeasureTheory TimeGroup Set Topology

variable {μ : Mission} {k : ℕ}

lemma Arc.Framed.density_lower {b : Arc μ k} (h : b.Framed)
    {s} (m : MeasurableSet s) (i : s ⊆ b.zone) :
    (kappa _).real s * b.T ≤ b.measure.real s := by
  have : IsFiniteMeasure ((kappa _).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
          lt_of_le_of_lt (measure_mono i) (by rw [← Measure.restrict_apply_univ]; exact measure_lt_top ..)⟩
  calc
    _ = ∫ _ in s, b.T ∂kappa _ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in s, stroke b.i b.whole z ∂kappa _ :=
      setIntegral_mono_on (integrable_const _) (stroke_int ..).integrableOn m (fun z e => by
        rw [h.tracks,indicator_of_mem (i e)]
        exact b.mass_le (i e).1 _)
    _ = b.measure.real s := by
      have q := integral_iris b.i (h.nn univ) (s.indicator fun _ => 1)
      rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one] at q
      rw [← integral_indicator m, q]
      exact integral_congr_ae (.of_forall fun z => by by_cases a : z ∈ s <;> simp [a])

namespace Horizon

open Langlands

abbrev Field (μ : Mission) := TimeGroup μ.C.base.G

variable (μ : Mission) (i : Bool)

abbrev path := (horizon μ).path μ i ordinary
abbrev ray (k) := (path μ i).run k
abbrev sign := (path μ i).bias

def zeroShift (k : ℕ) : Field μ :=
  (Multiplicative.ofAdd (sign μ i * radius μ k), 1)

lemma zero_shift (k) :
    (ray μ i k).x = (zeroShift μ i k).1.toAdd := by
  change outward i (Peak.far.center μ k) = (Peak.far.turn i : ℝ) * radius μ k
  rw [Peak.far_center]
  cases i <;> simp [outward,Peak.turn,Peak.far]

def tune (z : Step μ k) : Field μ := (μ.C.blur k z)⁻¹ * zeroShift μ i k

lemma tune_fst (z : Step μ k) :
    (tune μ i z).1.toAdd = -(pitch μ z) + (ray μ i k).x := by
  rw [zero_shift]
  rfl

lemma tune_snd (z : Step μ k) :
    (tune μ i z).2 = (μ.C.blur k z).2⁻¹ := mul_one _

lemma preserves (k) : MeasurePreserving (tune μ i (k := k)) (kappa _) (kappa _) :=
  (measurePreserving_mul_right _ _).comp
    ((Measure.measurePreserving_inv _).comp (kappa_preserving _ (μ.C.tr_surjective _)))

abbrev pitchUse := (narrow μ).w

def reserve : Set (Field μ) :=
  {z | z.1.toAdd ∈ Ioo (-pitchUse μ) (pitchUse μ) ∧ μ.C.paint z.2 = 1}

abbrev aim (l : Label μ) : Field μ := (1,l.val)

lemma reserve_open : IsOpen (reserve μ) :=
  (isOpen_Ioo.preimage continuous_fst.toAdd).inter
    ((isOpen_discrete {1}).preimage (μ.C.paint.continuous.comp continuous_snd))

lemma reserve_aim (l) : aim μ l ∈ reserve μ :=
  ⟨⟨neg_lt_zero.mpr (narrow μ).pos, (narrow μ).pos⟩, l.property⟩

lemma in_zone (z : Step μ k) (h : tune μ i z ∈ reserve μ) :
    z ∈ (ray μ i k).zone := by
  obtain ⟨d,e⟩ := h
  rw [tune_snd,map_inv,inv_eq_one] at e
  rw [tune_fst] at d
  refine ⟨?_,e⟩
  change (ray μ i k).x - pitchUse μ < pitch μ z ∧
    pitch μ z ≤ (ray μ i k).x + pitchUse μ
  constructor <;> linarith [d.1,d.2]

lemma event (l) {s : Set (Field μ)} (o : IsOpen s) (a : aim μ l ∈ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, (ray μ i k).Framed →
      ∃ e : Set (Step μ k),
        c * (ray μ i k).T ≤ (ray μ i k).measure.real e ∧
        ∀ z ∈ e, z ∈ (ray μ i k).zone ∧ tune μ i z ∈ s := by
  let v := s ∩ reserve μ
  have ov : IsOpen v := o.inter (reserve_open μ)
  let e (k) := (tune μ i (k := k)) ⁻¹' v
  have m k : MeasurableSet (e k) := (preserves μ i k).measurable ov.measurableSet
  have sub k : e k ⊆ (ray μ i k).zone := fun _ h => in_zone _ _ _ h.2
  have mass k : kappa _ (e k) = kappa _ v :=
    (preserves μ i k).measure_preimage ov.measurableSet.nullMeasurableSet
  refine ⟨(kappa _).real v, ENNReal.toReal_pos
    (ov.measure_pos _ ⟨_,a,reserve_aim _ _⟩).ne' ?_,
    fun k h => ⟨e k, ?_,fun _ d => ⟨sub k d,d.1⟩⟩⟩
  · rw [← mass 0]
    refine (lt_of_le_of_lt (measure_mono (sub 0)) ?_).ne
    rw [← Measure.restrict_apply_univ]; exact measure_lt_top ..
  · rw [Measure.real,← mass k]
    exact h.density_lower (m k) (sub k)

lemma screens :
    home.M 0.84 (fun k => (Fintype.card (Screen μ k) : ℝ)) := by
  have a := (home.m_width (by norm_num : (0:ℝ)<0.84)).add (.const 1)
  have w := (((Run.M.const 10).mul ((Run.M.const 2).mul a)).mul .self).pow
    (Fintype.card (Reel.SceneIx μ.P.n))
  refine w.lower (.of_forall fun k => ⟨by positivity, ?_⟩)
  rw [Fintype.card_fin]
  exact (focus μ k).count

lemma huge : home.N 0.84 (fun k => (ray μ i k).T⁻¹) := by
  refine (((grain_M ordinary).weaken (by norm_num : (0.407:ℝ) ≤ 0.84)).mn
    ((Peak.far_immense μ).nm (.const (breadth μ (narrow μ))⁻¹))).congr ?_
  refine .of_forall fun k => ?_
  beta_reduce
  rw [(horizon μ).ridge_T μ i ordinary]
  change _ = (grain ordinary k * (Real.exp (Peak.far.center μ k) *
    breadth μ (narrow μ)))⁻¹
  rw [Peak.far_center,mul_inv,mul_inv]

lemma room {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k in home.f, cutoff (ray μ i k) < c * (ray μ i k).T := by
  have cost : home.M 0.84 stretchCost :=
    Run.M.self.weaken (by norm_num : (0.404:ℝ) ≤ 0.84)
  have h := (((screens μ).mul cost).mn (huge μ i)).limit.add saving
  rw [zero_add] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with k e
  rw [← div_lt_iff₀ ((ray μ i k).mass_pos _),cutoff,add_div,
    mul_div_cancel_right₀ _ ((ray μ i k).mass_pos _).ne',div_eq_mul_inv]
  exact e

lemma select (l) (P : ∀ k, Step μ k → Prop)
    (h : ∀ᶠ k in home.f, ∀ s, cutoff (ray μ i k) < (ray μ i k).measure.real s →
      ∃ z ∈ s, P k z) :
    ∃ z : ∀ k, Step μ k,
      (∀ᶠ k in home.f, z k ∈ (ray μ i k).zone ∧ P k (z k)) ∧
      Tendsto (fun k => tune μ i (z k)) home.f (𝓝 (aim μ l)) := by
  obtain ⟨u,a,b⟩ := (nhds_basis_opens (aim μ l)).exists_antitone_subbasis
  let Q k n z := (z ∈ (ray μ i k).zone ∧ P k z) ∧ tune μ i z ∈ u n
  have : home.U.CI := (inferInstance : UFrame.omega.CI)
  have sat : ∀ n, ∀ᶠ k in home.f, ∃ z, ∀ j < n, Q k j z := by
    intro n
    obtain ⟨_,p,e⟩ := event μ i l (a n).2 (a n).1
    filter_upwards [h,(horizon μ).outer μ i ordinary,room μ i p] with k h f d
    obtain ⟨_,q,v⟩ := e k f.frame
    obtain ⟨z,m,t⟩ := h _ (d.trans_le q)
    exact ⟨z,fun _ l => ⟨⟨(v z m).1,t⟩, b.antitone l.le (v z m).2⟩⟩
  obtain ⟨z,m⟩ := home.U.saturation_nat sat
  refine ⟨z,(m 0).mono fun _ e => e.1,fun s h => ?_⟩
  obtain ⟨n,d⟩ := b.mem_iff.mp h
  exact (m n).mono fun _ e => d e.2

lemma heard {z : ∀ k, Step μ k} {l}
    (m : ∀ᶠ k in home.f, z k ∈ (ray μ i k).zone)
    (t : Tendsto (fun k => tune μ i (z k)) home.f (𝓝 (aim μ l))) :
    Heard home (fun k => tap μ (sign μ i) (snap μ (z k))) 0 l.val := by
  have d : Heard home (fun k => (read μ (sign μ i) (z k)).2) 0 l.val :=
    Heard.listen ((continuous_fst.toAdd.tendsto _).comp t)
      (((continuous_snd.tendsto _).comp t).congr (fun _ => tune_snd μ i _))
      (m.mono fun _ h => h.2)
  exact d.rub (g := fun k => spot μ (sign μ i) (shoot μ (z k)))
    ((((path μ i).visible).and m).mono fun _ ⟨h,m⟩ => spot_rub (h _ m))

lemma transmits (K : Keyboard μ) : Transmits ((horizon μ).hoop K i ordinary) := by
  intro A T x y f hx hy fee l
  let g := path μ i
  have a := stake_tiny K g x y f fee
  obtain ⟨z,m,h⟩ := select μ i l
    (fun k z => Fund K g x y f k (stake K g x y f k) (snap μ z)) (by
      filter_upwards [fit hx hy,(horizon μ).outer μ i ordinary,zoom_use] with k u d p s e
      exact pick_screen K g x y f (d.frame.dusk_open p) u e)
  exact ⟨_,_,heard μ i (m.mono fun _ e => e.1) h,
    resonate K g x y f a (stake_pos K g x y f) (m.mono fun _ e => e.2)⟩

end Horizon

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
