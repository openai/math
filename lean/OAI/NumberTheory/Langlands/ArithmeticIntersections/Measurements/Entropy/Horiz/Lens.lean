module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.PanesLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Shell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Brackets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ordinary.Tents
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request.Fair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Horizontal spectra and request interpretation

Branch divisibility on the horizontal band. Interpreting W local tests
as observations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open ArithmeticGeometry.Langlands

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false


open MeasureTheory
open scoped RealInnerProductSpace ENNReal

section Observations

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Finite X]

def see (a : Apt N) (r : Reading p X) (f : Plane → ℝ) (u : ℝ) :
    Exposure.Request p N X Unit Unit :=
  ⟨a,u,fun _ => 0,fun _ => r,fun _ q => ENNReal.ofReal (f q)⟩

variable (a : Apt N) {r : Reading p X} {f : Plane → ℝ}
  (hr : r.Valid) (hf : Cheap f)
variable (u : ℝ)
include hr hf

theorem fair : (see a r f u).Fair := by
  refine ⟨⟨⟨(),rfl⟩,fun _ => hr,fun _ => ExtendedTest.ofReal_lsc.mpr hf.depth⟩,
    fun _ => lt_of_le_of_lt (lintegral_mono (fun _ => tsub_le_self)) ?_⟩
  change (∫⁻ q, ENNReal.ofReal (f q) ∂Λ Plane) < ⊤
  exact lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_posPart _))
    hf.cheap.lintegral_lt_top


theorem sightline [VerticalSystem] [Nontrivial N] [TestAPI] (c : LocalScene p N) :
    (see a r f u).exactObs c = c.test a u r f := by
  rcases isEmpty_or_nonempty X with h|h
  · exact Subsingleton.elim ..
  simp only [Exposure.Request.exactObs, Exposure.Request.recs, see, iSup_unique]
  rw [LocalScene.etest_ofReal _ _ _ hr hf.depth]
  apply sup_eq_right.mpr
  simpa [Apt.atTime] using c.record_le_test a u r f

end Observations

variable {N X L : Type} [Finite L] [Nontrivial N]
  [VerticalSystem]
  {r : Request} {E : Finset Nat.Primes} {V : Venue}

section
variable [TestAPI]

/-- Horizontal request test is the W observation
(at given p and sample) pulled by its letter. -/
theorem see_test (B : PF.Samples N) (a : Apt N) (hr : r.Valid E)
    (x : Signal r L) (t p i) :
    let R := see a (Reading.arith (r.P.emb B p i) r.q x.y) (r.level t) 0
    R.Fair ∧ x.test B a t p i = ((R.exactObs (B.loc p i)).pull x.π).val := by
  have hy : (Reading.arith (r.P.emb B p i) r.q x.y).Valid := Reading.valid_branch ..
  exact ⟨fair _ hy (hr.cheap _) _, by rw [sightline _ hy (hr.cheap _)]; rfl⟩


omit [TestAPI] [Finite L] in
lemma cheap_tent (s : Ordinary.Tent V L) (t) :
    Cheap (fun q => t⁺ * s.band.tent s.pole q) := by
  convert! s.kite.cheap t le_rfl () using 1
  ext; simp [Kite.form, Ordinary.Tent.kite]

/-- Ordinary tent at any vertical shift
is the W observation pulled by its anchor. -/
theorem see_tent (s : Ordinary.Tent V L) (t u p i) :
    let R := see s.ap (Reading.arith (s.P.emb V.cross p i) 1 s.value)
      (fun q => t⁺ * s.band.tent s.pole q) u
    R.Fair ∧ (s.raw t).vert u p i = (R.exactObs (V.cross.loc p i)).pull s.anchor := by
  have hf := cheap_tent s t
  have hy : (Reading.arith (s.P.emb V.cross p i) 1 s.value).Valid := Reading.valid_branch ..
  refine ⟨fair _ hy hf _, ?_⟩
  rw [Pad.vert, Ordinary.Tent.raw, Scene.vertState_pull,
    LocalScene.vert_test _ hy hf.depth, zero_add, sightline _ hy hf]


theorem see_chisel (P : Palette) (m : ℕ) [Finite X] (x : L → X)
    (y : X → 𝓞 P.F) {f} (hf : Cheap f) (u p i) :
    let R := see V.ap (Reading.arith (P.emb V.cross p i) m y) f u
    R.Fair ∧ chisel (V := V) P m x y f u p i = (R.exactObs (V.cross.loc p i)).pull x := by
  have hy : (Reading.arith (P.emb V.cross p i) m y).Valid := Reading.valid_branch ..
  exact ⟨fair _ hy hf _, by rw [sightline _ hy hf]; rfl⟩

end

open Glass DigitRing

variable [ProfileAPI] [BoxBranchAPI] (hr : r.Valid E)

def axialBand (i : r.idx) :=
  Zoom.band (r.bin i).s.axis ⟨_,(hr.band i).start.ne'⟩
    ⟨_,((hr.band i).start.trans (hr.band i).band).ne'⟩

omit [Finite L] [Nontrivial N] [VerticalSystem] in
/-- From axial-band to horizontal-band divisibility.
Works for any Spectrum with the type/tag promises.
`y`: can be e.g. the color-applied map on signal values. -/
theorem cut_band {p : ℕ} [Fact p.Prime] {holds : Book N → Set L → Prop}
    (i : r.idx) (S : Spectrum p holds) (a : Apt N)
    [Finite X] {x : L → X} (y : X → 𝓞 r.P.F)
    (σ : r.P.F →+* Cp p) (e : Film.Frame (𝓞 r.P.F))
    (hx : Bits holds (0,0) x)
    (typed : ∀ k (t : ℝ), 0 ≤ t →
      Bits holds (a.atTime 0 (t • ((r.bin i).c.edge k).vec (r.bin i).s)) x)
    (tag : blend _ (AinfOrder.branch p σ 0) ^ r.q ∣
      (cuts S 0 a e).proj (axialBand hr i) (paint S 0 x y)) :
    blend _ (AinfOrder.branch p σ 0) ^ r.q ∣
      (cuts S 0 a e).proj
        (Zoom.band 1 ⟨r.a,hr.a_pos.ne'⟩ ⟨r.b,(hr.a_pos.trans hr.lt).ne'⟩)
        (paint S 0 x y) := by
  rw [← varnish.iff_dvd e, paint_tag] at tag ⊢
  simp only [Zoom.mem_band,Request.one_re]
  intro q hq
  rcases em (∃ k : Pole, 0 < ⟪((r.bin i).c.edge k).vec (r.bin i).s, q⟫) with h | h
  · obtain ⟨k,hk⟩ := h
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_
    refine le_trans ?_ (S.profile_site hx
      (typed k _ (div_nonneg d.coe_nonneg hk.le)) (Reading.valid_branch ..) q)
    rw [real_inner_smul_left,div_mul_cancel₀ _ hk.ne',ENNReal.ofReal_coe_nnreal]
  push Not at h
  have l := h .minus
  have u := h .plus
  rw [Edge.inner_vec] at l u
  simp [Cone.edge] at l u
  have hl := zero_lt_one.trans_le (hr.valid i).one_le
  have hu := hl.trans (r.bin i).c.lt
  apply tag
  rw [axialBand,Zoom.mem_band,Pole.inner_axis]
  exact ⟨(div_lt_iff₀' hu).mpr (hq.1.trans_le u),
    (lt_div_iff₀' hl).mpr (l.trans_lt hq.2)⟩


variable [Nonempty L] {i : r.idx} {s : Raster V L} {y : L → 𝓞 r.P.F}
  (b : (task r i).Writes s y) (w : View V)
include b

/-- **Branch divisibility on the horizontal band**.
Projection of the lane with branch colored as in the
background and tag criteria. -/
theorem band_dvd (e : Film.Frame (𝓞 r.P.F)) :
    blend _ (AinfOrder.branch w.p (w.emb r.P) 0) ^ r.q ∣
      (cuts (w.spectrum s) 0 V.ap e).proj
        (Zoom.band 1 ⟨r.a,hr.a_pos.ne'⟩ ⟨r.b,(hr.a_pos.trans hr.lt).ne'⟩)
        (paint (w.spectrum s) 0 (Set.rangeFactorization y) Subtype.val) := by
  refine cut_band hr i _ _ _ _ _ (b.tag w).home.range.held ?_ ?_
  · intro k t ht; rw [atZero]; exact (b.typed w k t ht).range.held
  exact (View.tag_iff _ _ _ (hr.band i).start
    ((hr.band i).start.trans (hr.band i).band) _ (b.tag w).home e).mp (b.tag w)

theorem band_base (e : Film.Frame (𝓞 r.P.F)) :
    blend _ (AinfOrder.branch w.p (w.baseEmb r.P) 0) ^ r.q ∣
      (cuts (w.spectrum s) 0 V.ap e).proj
        (Zoom.band 1 ⟨r.a,hr.a_pos.ne'⟩ ⟨r.b,(hr.a_pos.trans hr.lt).ne'⟩)
        (paint (w.spectrum s) 0 (Set.rangeFactorization y)
          (RingOfIntegers.mapRingHom r.P.color.toRingEquiv.toRingHom ∘ Subtype.val)) := by
  have h : w.emb r.P = (w.baseEmb r.P).comp r.P.color.toRingEquiv.toRingHom := by
    obtain ⟨σ,h,k⟩ := ((w.emb_eventually r.P).and
      (w.emb_eventually {r.P with color := .refl})).exists
    unfold View.baseEmb
    rw [← h,← k]
    rfl
  rw [← transport, ← h]
  exact band_dvd hr b w e

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
