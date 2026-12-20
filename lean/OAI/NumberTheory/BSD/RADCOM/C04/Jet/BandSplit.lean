module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Projection
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Splitting pages by band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

/-- A split point interior to the frequency band. -/
structure Notch (B : Box) where
  x : ℝ
  lo : B.lo < x
  hi : x < B.hi

namespace Notch

variable {B : Box} (m n : Notch B)

def lband : Band :=
  ⟨B.lo, m.x, m.lo, (sub_le_sub_right m.hi.le _).trans B.small⟩

def rband : Band :=
  ⟨m.x, B.hi, m.hi, (sub_le_sub_left m.lo.le _).trans B.small⟩

lemma l_le_band : m.lband ≤ B.band := ⟨le_rfl, m.hi.le⟩

lemma r_le_band : m.rband ≤ B.band := ⟨m.lo.le, le_rfl⟩

lemma subdivide :
    B.band.Subdivision (fun b : Bool => if b then m.lband else m.rband) := by
  constructor
  · intro b c ne
    cases b <;> cases c
    · contradiction
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
    · contradiction
  · rw [iUnion, iSup_bool_eq]
    exact Ioc_union_Ioc_eq_Ioc m.lo.le m.hi.le

lemma l_le : B.withBand m.lband ≤ B := B.withBand_le m.l_le_band
lemma r_le : B.withBand m.rband ≤ B := B.withBand_le m.r_le_band

lemma mass :
    (B.withBand m.lband).mass + (B.withBand m.rband).mass = B.mass := by
  simp only [Box.mass, Band.ell, Box.h_withBand, Box.band_withBand, lband, rband]
  ring

variable {ι : Type} [Fintype ι]

lemma measure_left (a : ι → ℝ) (U : Event ι) :
    (Age.law B a).real (Prod.snd ⁻¹' U ∩ {r | r.x ≤ m.x}) =
      m.lband.ell * (fiber B.h a).real U := by
  rw [show (Prod.snd ⁻¹' U ∩ {r : Age ι | r.x ≤ m.x}) = Iic m.x ×ˢ U by
    ext; simp [Age.x, and_comm]]
  rw [Measure.real, Age.law, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
    Band.oc, inter_comm, Ioc_inter_Iic, min_eq_right m.hi.le, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr m.lo.le)]
  rfl

variable {T : First} {E : Curve} [DecidableEq ι] {p : Page T E ι} {w : ℝ}
    {P : Labels T E ι} {U : Event ι}
    (h : p.Geometry) (hw : B.mass ≤ w) (C : Set T.Color)
include h hw

lemma split (hP : Named T P) (hU : IsLowerSet U) :
    Split (p.packet w (B.withBand m.lband) C)
      (p.packet w (B.withBand m.rband) C) (p.event w B C P U) := by
  rw [Split, h.event_restrict hw m.l_le Subset.rfl hP hU,
    h.event_restrict hw m.r_le Subset.rfl hP hU]
  simpa [iSup_bool_eq] using (h.event_subdivide hw m.subdivide C hP hU).ge

lemma len_left (hP : Named T P) (hU : IsLowerSet U) :
    len (p.event w B C P U ⊓ p.packet w (B.withBand m.lband) C) =
      p.scale C * (Age.law B p.span).real (Prod.snd ⁻¹' U ∩ {r | r.x ≤ m.x}) := by
  rw [h.event_restrict hw m.l_le Subset.rfl hP hU,
    h.len_event ((Box.mass_le_mass m.l_le).trans hw) C hP hU,
    m.measure_left, mul_assoc]
  rfl

lemma total :
    p.packet w (B.withBand m.lband) C ⊔ p.packet w (B.withBand m.rband) C =
      p.packet w B C := by
  refine le_antisymm (sup_le (h.packet_mono hw m.l_le Subset.rfl)
    (h.packet_mono hw m.r_le Subset.rfl)) ?_
  rw [← h.event_univ hw C 0]
  exact (m.split h hw C named_zero isLowerSet_univ).le

def duo (m : Notch B) (h : p.Geometry) (hw : B.mass ≤ w) (C) : Duo (p.packet w B C) where
  l := p.packet w (B.withBand m.lband) C
  r := p.packet w (B.withBand m.rband) C
  total := m.total h hw C
  disj := by
    have hv := len_val (p.packet w (B.withBand m.lband) C) (p.packet w (B.withBand m.rband) C)
    rw [m.total h hw C, h.len_packet hw,
      h.len_packet ((Box.mass_le_mass m.l_le).trans hw),
      h.len_packet ((Box.mass_le_mass m.r_le).trans hw),
      ← mul_add, m.mass, add_eq_right] at hv
    exact disjoint_iff.mpr (len_eq_zero.mp hv)

lemma mono_left (he : m.x ≤ n.x) : (m.duo h hw C).l ≤ (n.duo h hw C).l :=
  h.packet_mono ((Box.mass_le_mass n.l_le).trans hw) ⟨⟨le_rfl, he⟩, le_rfl⟩ Subset.rfl

lemma fits : (m.duo h hw C).Fits (n.duo h hw C) := by
  wlog he : m.x ≤ n.x generalizing m n
  · exact (this n m (le_of_not_ge he)).symm
  apply Duo.fits_of_nested (m.mono_left n h hw C he)
  exact h.packet_mono ((Box.mass_le_mass m.r_le).trans hw) ⟨⟨he, le_rfl⟩, le_rfl⟩ Subset.rfl

end Notch

end OAI.NumberTheory.BSD.RADCOM.Jet
