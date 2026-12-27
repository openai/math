module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Cutting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.EarlyReady.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Trawl
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Page
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Power
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Excursion.Excursion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Rankin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hadamard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Supported
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Unit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar Windows
open Filter MeasureTheory
open scoped Topology

open Common Recovery.Contour in
lemma ready_elliptic [EC.HalfPlane] {A : Points ℚ} (h : A.IsAV) (hd : A.dim = 1)
    {m : ℂ → ℝ} (hm : Marks A.euler m) : EarlyReady A m 1 A := by
  obtain ⟨hp,hl⟩ := Era.data h hd
  have sharp := Era.Edge.sharp h (h.edgeLog hd)
  obtain ⟨E,rfl⟩ := exists_curve h hd
  have left : ∀ z, m z ≠ 0 → z.re ≤ 0 := by
    intro z hz
    by_contra! hr
    obtain ⟨k,e,me⟩ := order_right h (completion_page E) hm hr.le
    have a := E.page_G_entire z
    rw [a.meromorphicOrderAt_eq, a.analyticOrderAt_eq_zero.mpr (E.page_G_right hr)] at e
    have : (0 : ℤ) = k := WithTop.coe_inj.mp e
    simp [me, ← this] at hz
  refine ⟨h, h.isEuler, hm, left, ?_, hp, hl, sharp,
    .one (trawl h hd hm left), h, h.isEuler, fun _ _ => rfl⟩
  have c := page_line h (completion_page E) hm 0
  rw [Complex.ofReal_zero,mul_zero,page_m_zero,E.page_r,(P6.Interpolation.bsd_two E).1] at c
  exact c

open Window

namespace EarlyReady

variable {K : Type} [Field K] [NumberField K] {A : Points K} {m : ℂ → ℝ}
variable {δ : ℝ} {X : Points ℚ} (h : EarlyReady A m δ X)

include h

lemma reading : Reading A m :=
  ⟨h.ratio_pos, h.log_ratio, h.reads⟩

lemma statistics : Statistics A m :=
  Window.statistics h.phases h.reads (fun _ => h.reading.reads_window)

lemma cutting (b : ℝ) :
    let F := fun y => step X y - A.rank * y + b
    Cut.Banker h.shoal F → Cutting m F :=
  fun k => Window.cutting h.carrierX h.shoal h.taut.hi _ _ 0 (by simpa using! k.render)

lemma plain (r : Reflects A) : Plain m (gammaDegree A) :=
  fun _ => mark_off h.good r h.marks h.left

lemma axis (r : Reflects A) (b : ℝ) :
    let F := fun y => step X y - A.rank * y + b
    Cut.Banker h.shoal F → Cutting (bows m) F :=
  fun k => cutting_axis h.carrierX h.shoal h.taut.hi _ _ _ (h.plain r) k.render

lemma reflected (r : Reflects A) : Reflected A m := by
  have p := h.plain r
  have off : Cut.Off m (gammaDegree A) := fun z hz => p z hz.ne
  have dg (hd : 0 < A.dim) : (0 : ℝ) < gammaDegree A := by
    unfold gammaDegree
    exact_mod_cast mul_pos Module.finrank_pos hd
  obtain ⟨b,k,e⟩ := h.banker
  obtain ⟨cu,cr⟩ := (h.axis r b k).criteria h.shoal e h.reading
  refine ⟨p, ?_, ?_, ?_, cu, cr⟩
  · intro N Λ c z
    exact ⟨order_line h.good c h.marks, order_off h.good c h.marks h.left⟩
  · intro hd
    refine Excursion.excursions k (dg hd) h.taut ?_
      (Cut.off_ocean h.shoal off) e
    intro z hr hz
    obtain ⟨_,_,c⟩ := r
    obtain ⟨j, -, hj⟩ := order_line h.good c h.marks hr
    rw [hj] at hz ⊢
    have jne : j ≠ 0 := by exact_mod_cast hz
    exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr jne))
  · intro hd
    obtain ⟨s,t⟩ := h.support _ (dg hd) off
    refine ⟨s, fun u hu x y hxy => ?_⟩
    refine lt_of_lt_of_le (t u hu (x-A.rank*u) (y-A.rank*u) (by linarith)) (measure_mono ?_)
    intro ω hω
    obtain ⟨hx,hy⟩ := hω
    exact ⟨by unfold windowLaw; linarith, by unfold windowLaw; linarith⟩

lemma observation (t : Cut.Tail (error A)) : Observation A where
  finite := finite K
  counts v := h.good.normalized_pos v one_pos
  scale_pos := h.scale_pos
  tail := t
  window_eq _ _ := h.reading.window_eq
  window_asymptotic _ := h.reading.window_asymptotic
  smooth := h.reading.smooth
  short := h.reading.short t h.scale_pos
  marks := h.markings
  spectrum _ hn := h.markings.unique h.marks hn ▸
    ⟨h.shoal.finite, h.shoal.symm, h.left, h.center⟩
  statistics _ hn := h.markings.unique h.marks hn ▸ h.statistics
  unique_completion _ _ _ _ := BSD.Sonar.unique_completion h.good
  reflected r _ hn := h.markings.unique h.marks hn ▸ h.reflected r

omit h in
lemma joint {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Field (L i)] [∀ i, NumberField (L i)]
    (B : ∀ i, Points (L i)) (D : ι → Points ℚ)
    (hb : ∀ i n, Marks (B i).euler n → EarlyReady (B i) n δ (D i)) :
    Joint B := by
  intro n hn s u hs hu
  exact (reads_pi (fun i =>
    ((hb i _ (hn i)).reads.prodMk
      ((hb i _ (hn i)).reading.reads_window (hu i))).shift (hs i))).samples

end EarlyReady

lemma window_marks {K : Type} [Field K] [NumberField K] {A : Points K} (h : A.IsAV) :
    ∃ m, Marks A.euler m :=
  (exists_marks h h.isEuler).exists

lemma identify_axis {m n : ℂ → ℝ}
    (h : ∀ t : ℝ, t ≠ 0 → m (t * Complex.I) = n (t * Complex.I)) (z : ℂ)
    (hr : z.re = 0) (hne : z ≠ 0) : m z = n z := by
  have him : z.im ≠ 0 := fun e => hne (Complex.ext hr e)
  simpa only [show z.im * Complex.I = z by apply Complex.ext <;> simp [hr]] using h z.im him

theorem ellipticWindows [Common.EC.HalfPlane] : Windows.Elliptic where
  probability := inferInstance
  elliptic A h hd := by
    obtain ⟨_,hm⟩ := window_marks h
    have r := ready_elliptic h hd hm
    exact ⟨r.observation r.tail_one, (Trace.Moment.elliptic _ h hd).2,
      completion_elliptic h hd, fun _ => mark_nonneg_elliptic h hd⟩
  elliptic_joint A h hd := EarlyReady.joint A A (fun i _ => ready_elliptic (h i) (hd i))
  variance_determines A B ha hb da db _ va vb := by
    obtain ⟨m,hm⟩ := window_marks ha
    obtain ⟨n,hn⟩ := window_marks hb
    have h := ready_elliptic ha da hm
    have g := ready_elliptic hb db hn
    refine echo_Q ha hb (reflects_elliptic ha da) (reflects_elliptic hb db) hm hn
      h.left g.left (identify_axis ?_)
    intro t ht
    have p := from_variance h.statistics g.statistics va vb t ht
    rwa [abs_of_nonneg (mark_nonneg_elliptic ha da hm _),
      abs_of_nonneg (mark_nonneg_elliptic hb db hn _)] at p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
