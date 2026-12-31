module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.DialDate
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pressure.PinPressure
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.Profile.Translate

/-! A sliding family: thin, displaced, projected tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open Langlands

open Langlands.ArithmeticIntersections Langlands.FundamentalCurve Tower Level _root_.Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Langlands.Ac _root_.Topology

variable {p : Pin} {i : Option Nat.Primes}

variable {B : Base} {T : Tower B} {L M : T.Level} {F : GField}
    {I : Type} {μ : Filter I} {f : I → Profile L.K}

/-- Narrow tests on the time × Artin projection. -/
def Slide (μ : Filter I) (f : I → Profile L.K) (h : artin T F ≤ L) (t : ℝ) (σ : F.G) : Prop :=
  ∀ U ∈ 𝓝 t, ∀ c > 0, ∀ᶠ i in μ, ∀ a, 0 < f i a →
    a.1.toAdd ∈ U ∧ L.toArtin h a.2 = σ ∧ f i a ≤ c

variable {t : ℝ} {σ : F.G} {h : artin T F ≤ L}

lemma Slide.pull (s : Slide μ f h t σ) (le : L ≤ M) :
    Slide μ (fun i => (f i).pull (projOfLE le)) (h.trans le) t σ := by
  intro U u c b
  filter_upwards [s U u c b] with i k a p
  obtain ⟨x,y,z⟩ := k (map (projOfLE le) a) p
  exact ⟨x,(toArtin_projOfLE h le _).symm.trans y,z⟩

lemma Slide.mono {ν : Filter I} (s : Slide μ f h t σ) (le : ν ≤ μ) :
    Slide ν f h t σ := fun _ u _ b => (s _ u _ b).filter_mono le


lemma slide_right (h : artin T F ≤ L) (z : L.Z) :
    Slide (Profile.thin L.K) (fun f => f.right z) h z.1.toAdd (L.toArtin h z.2) := by
  intro U u c b
  have e : ∀ᶠ a : L.Z in 𝓝 z, a.1.toAdd ∈ U ∧ L.toArtin h a.2 = L.toArtin h z.2 :=
    (continuous_fst.toAdd.continuousAt.eventually_mem u).and
      (((L.toArtin h).continuous.comp continuous_snd).continuousAt.eventually
        (show ∀ᶠ x in 𝓝 (L.toArtin h z.2), x = L.toArtin h z.2 by simp [nhds_discrete]))
  have t : Tendsto (fun a => a * z) (𝓝 1) (𝓝 z) := by
    simpa using (show Continuous (fun a => a*z) by fun_prop).tendsto (1 : L.Z)
  filter_upwards [Profile.eventually_thin_mem (t.eventually e) b] with f hf a p
  obtain ⟨m,k⟩ := Profile.thin_one.mp hf
  have u := m (show a * z⁻¹ ∈ Function.support f from p.ne')
  change _ ∧ _ at u
  rw [inv_mul_cancel_right] at u
  exact ⟨u.1,u.2,k _⟩

lemma slide (h : artin T F ≤ L) :
    Slide (Profile.thin L.K) (fun x => x) h 0 1 := by simpa using slide_right h 1


variable [SecondCountableTopology T.K]

omit [SecondCountableTopology T.K] in
lemma Slide.small (s : Slide μ f h t σ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ i in μ, (f i).mass ≤ w := by
  have u := Ioc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)
  filter_upwards [s _ u _ (half_pos hw)] with i k
  have le : f i ≤ Profile.slab (t-1) (t+1) (w/2) := by
    intro a
    by_cases p : 0 < f i a
    · rw [Profile.slab,Profile.bar_mem MeasurableSet.univ _ ⟨(k a p).1,trivial⟩]
      exact (k a p).2.2.trans (le_max_left ..)
    · exact (le_of_not_gt p).trans (Profile.nonneg _ _)
  apply (Profile.mass_le_mass le).trans
  rw [Profile.mass_slab,max_eq_left (by linarith),max_eq_left (half_pos hw).le]
  linarith

variable [HaveSpectrum] [HaveStabCompat]
  [B.Valid] [B.R.NeutralTensor] [T.Valid]

lemma Slide.press (s : Slide μ f h t σ) (hp : 0 ≤ p) (v : Place F) {d : ℝ}
    (hd : 0 ≤ d) (lt : d < Real.exp t * p.down F (σ • v)) :
    ∀ᶠ i in μ, ∀ x : L.CompactPt, x.sector h = v → Pressure x (dial h p) (f i) d := by
  let a := p.down F (σ • v)
  change d < Real.exp t * a at lt
  have pos := hd.trans_lt lt
  obtain ⟨q,u,r⟩ := exists_between ((div_lt_one pos).mpr lt)
  have b := (div_nonneg hd pos.le).trans_lt u
  have k : d / (q * Real.exp t) < a := by
    rw [div_lt_iff₀ pos] at u
    rw [div_lt_iff₀ (by positivity)]
    linarith only [u]
  obtain ⟨C,H⟩ := Contact.exists_spanSafe (compactRat (hue F v)).period_nonneg 2 b r
  obtain ⟨c,hc,z⟩ := exists_between (div_pos (sub_pos.mpr k) H.pos)
  have lo : C*c + d / (q * Real.exp t) < a := by
    rw [lt_div_iff₀ H.pos] at z
    linarith only [z]
  have cont : Continuous (fun t => C*c + d / (q * Real.exp t)) := by fun_prop (disch := (intro; positivity))
  have t' : t ∈ Set.Ioo (t-1) (t-1+2) := ⟨by linarith,by linarith⟩
  have ev := inter_mem (mem_map.mp ((cont.tendsto t) (gt_mem_nhds lo))) (Icc_mem_nhds t'.1 t'.2)
  filter_upwards [s _ ev _ hc] with i one x hx
  obtain ⟨_,bd⟩ := dial_bound h p
  rw [← hx,hue_sector] at H
  apply Pressure.of_spanSafe (dial_cont h p).measurable (dial_nn h hp) bd H hd (u := t-1)
  intro y hy
  obtain ⟨⟨m,n⟩,e,b⟩ := one y hy
  refine ⟨n,?_⟩
  rw [dial,CompactPt.sector_smul,e,hx]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left b H.pos.le) le_rfl)
  exact le_of_lt m

lemma Slide.press_all (s : Slide μ f h 0 1) (hp : 0 ≤ p) {a : ℝ} (ha : 0 < a) (lt : a < 1) :
    ∀ᶠ i in μ, ∀ x, 0 < dial h p x → Pressure x (dial h p) (f i) (a * dial h p x) := by
  have ev : ∀ᶠ i in μ, ∀ v ∈ (p.down F).support, ∀ x : L.CompactPt, x.sector h = v →
      Pressure x (dial h p) (f i) (a * p.down F v) := by
    apply (eventually_all_finset _).mpr
    intro v m
    have b : 0 < p.down F v := lt_of_le_of_ne (hp _) (Finsupp.mem_support_iff.mp m).symm
    apply s.press hp v (mul_pos ha b).le
    simpa using mul_lt_mul_of_pos_right lt b
  filter_upwards [ev] with i e x b
  exact e _ (Finsupp.mem_support_iff.mpr b.ne') x rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
