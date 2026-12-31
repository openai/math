module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
public import OAI.NumberTheory.Langlands.MPZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.StabilizeBasic

/-!
# Reading raw slots through stabilization and zoom

Levels 0 and 1 are rescaled to width one (zoom by factor half),
producing a forum of the format needed downstream.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

omit [LinearOrder ι] in section

open _root_.MeasureTheory

theorem moment_zoom (f : Profile G) (z : TimeGroup G) :
    (f.zoom z).moment = f.moment := by
  unfold Profile.moment
  rw [← integral_mul_left_eq_self _ z]
  congr 1
  ext x
  rw [Profile.zoom_apply_mul, ← scale, scale_mul,
      mul_comm (scale z), mul_assoc, mul_div_cancel₀ _ (scale_ne_zero z)]
  rfl

private theorem single_mass_zoom (f : Profile G) (z : TimeGroup G) :
    (f.zoom z).mass = f.mass / scale z := by
  unfold Profile.mass
  rw [← integral_mul_left_eq_self _ z]
  simp only [Profile.zoom_apply_mul, integral_div]

set_option backward.isDefEq.respectTransparency.types false in
theorem mass_zoom (f : MP G ι) (z : TimeGroup G) :
    (f.zoom z).mass = f.mass / scale z := by
  simp only [Finsupp.mass, Finsupp.sum, MP.support_zoom, MP.zoom_apply, single_mass_zoom,
    Finset.sum_div]

theorem strip_zoom (c : Cell G) (a : ℝ) (z : TimeGroup G) :
    (c.strip a).zoom z = (c.left z).strip (a / scale z) := by
  ext x
  rw [Profile.zoom_apply, Cell.strip_apply, Cell.strip_apply, Cell.set_left]
  by_cases h : z⁻¹ * x ∈ c.set
  · rw [indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h),
        ← max_div_div_right (scale_pos z).le, zero_div]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt mem_preimage.mp h), zero_div]

end

theorem size_high (p : Pack) (hp : 2 ≤ p.level) : p.size = stationSize p.level := by
  unfold Pack.size Pack.width stationSize
  rw [max_eq_right hp]
  cases h : p.level
  · omega
  · rfl

theorem size_le (p : Pack) : p.size ≤ stationSize p.level := by
  unfold Pack.size Pack.width stationSize
  cases p.level
  · exact_mod_cast (show 1 ≤ 2 by decide)
  · exact Nat.cast_le.mpr (le_max_right ..)

section
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Width change via zoom. Depends on p only through level. -/
def packLens (G : Type) [Group G] (p : Pack) : TimeGroup G :=
  (Multiplicative.ofAdd (Real.log (p.size / stationSize p.level)), 1)

theorem scale_lens (p : Pack) : scale (packLens G p) * stationSize p.level = p.size := by
  change Real.exp (Real.log _) * _ = _
  rw [Real.exp_log (div_pos p.size_pos (stationSize_pos _)),
    div_mul_cancel₀ _ (stationSize_pos _).ne']

theorem lens_high (p : Pack) (hp : 2 ≤ p.level) : packLens G p = 1 := by
  rw [packLens, size_high p hp, div_self (stationSize_pos _).ne', Real.log_one]
  rfl

end

variable (A : Station G ι K) (T : K.Stabilization)

def read (p : Pack) (f : MP G ι) : T.space.pred Mat.one :=
  A.placed T p (f.zoom (packLens G p))

theorem read_high (p : Pack) (hp : 2 ≤ p.level) (f : MP G ι) :
    A.read T p f = A.placed T p f := by
  rw [read, lens_high p hp, MP.zoom_one]

private theorem sp_put (W : K.Window) {X : Word} (e : X.Placement)
    {a} {p q : (K.sys X).pred a} (h : (W X).sp p ≤ (W X).sp q) :
    (T.window W).sp (T.put e p) ≤ (T.window W).sp (T.put e q) := by
  obtain ⟨F,_,c⟩ := T.window_compat W e
  rw [← c, ← c, ← sup_eq_right, ← F.app_sup, sup_eq_right.mpr h]

def SupLaw : Prop :=
  ∀ n f g, A.slot n (f ⊔ g) = A.slot n f ⊔ A.slot n g

@[implicit_reducible]
def preForum (s : A.SupLaw) : PreForum G ι T.space where
  slot := A.read T
  slot_sup p f g := by rw [read, read, read, MP.zoom_sup, placed, s, RawPP.Hom.app_sup]; rfl
  slot_smul g p f := by erw [read, read, placed, placed, T.smul_put]; rfl
  gauge i := T.gauge (A.gauge i)
  good p a c := A.good p.level (a / scale (packLens G p)) (c.left (packLens G p)) ∧
    A.good p.level 1 (c.left (packLens G p))
  fine p a := by
    rw [Cell.fine_iff]
    intro x
    exact (Cell.tendsto_left (packLens G p) x).eventually
      (((A.fine p.level (a / scale (packLens G p))).eventually _).and ((A.fine p.level 1).eventually _))
  fresh p f _ _ h := by
    rw [read, MP.zoom_single]
    exact le_antisymm ((T.upper ..).trans (A.fresh _ _ h).le) bot_le
  horizon j i c d := T.window (A.horizon j i c d)
  scale h c _ hd := by rw [T.scale_window, A.scale h c hd]
  rect h c _ hd := T.rect (A.rect h c hd)
  depth h c _ _ ha hb := T.depth (A.depth h c ha hb)
  pays j _ _ i c d hi hd hc := T.pays (A.pays j i c d hi hd hc)
  early h p t u _ ht hu gt gu c _ hd hm := by
    simp only [read, placed, MP.zoom_single, ← Strip.profile_zoom]
    refine sp_put T _ _ (A.early h _ _ _ ?_ ?_ gt.1 gu.1 c hd (hm.zoom _))
    · exact div_le_div_of_nonneg_right ht (scale_pos _).le
    · exact div_le_div_of_nonneg_right hu (scale_pos _).le
  late h p t u _ ht hu gt gu c _ hd hm := by
    simp only [read, placed, MP.zoom_single, ← Strip.profile_zoom]
    refine sp_put T _ _ (A.late h _ _ _ ?_ ?_ gt.1 gu.1 c hd (hm.zoom _))
    · exact div_le_div_of_nonneg_right ht (scale_pos _).le
    · exact div_le_div_of_nonneg_right hu (scale_pos _).le

theorem weak_preForum (s : A.SupLaw) : (A.preForum T s).Weak := by
  intro p c hc ε hε
  let z := packLens G p
  have hz := scale_pos z
  have t : Tendsto (fun a => a / scale z) (𝓝[>] 0) (𝓝[>] 0) := by
    intro U hU
    obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr
      ⟨_, mul_pos hδ hz, fun _ ha => h ⟨div_pos ha.1 hz, (div_lt_iff₀ hz).mpr ha.2⟩⟩
  filter_upwards [t.eventually (A.weak p.level (c.left z) hc.2 _ (mul_pos hz hε))] with a ha
  intro j
  obtain ⟨x,d,h⟩ := ha j
  have e : a / scale z * (scale z * ε) = a * ε := by
    rw [← mul_assoc, div_mul_cancel₀ _ hz.ne']
  rw [← strip_zoom, e] at d h
  rw [moment_zoom] at h
  refine ⟨T.put (X := stationWord p.level) p.wire.place x, ?_, (T.upper ..).trans h⟩
  change p.size * dist (A.read T p _) _ ≤ _
  erw [read, MP.zoom_single, placed, T.dist_put]
  exact (mul_le_mul_of_nonneg_right (size_le p) dist_nonneg).trans d

omit [LinearOrder ι] in
theorem rescale (p : Pack) (f : MP G ι) :
    scale (packLens G p) * (f.zoom (packLens G p)).mass = f.mass := by
  rw [mass_zoom, mul_div_cancel₀ _ (scale_ne_zero _)]

theorem len_read_iff (p : Pack) (f : MP G ι) :
    p.size * T.space.len (A.read T p f) = min p.size f.mass ↔
    stationSize p.level *
        (K.sys (stationWord p.level)).len (A.slot p.level (f.zoom (packLens G p))) =
      min (stationSize p.level) (f.zoom (packLens G p)).mass := by
  erw [read, placed, T.len_put]
  conv_rhs =>
    rw [← mul_right_inj' (scale_ne_zero (packLens G p)), ← mul_assoc,
        mul_min_of_nonneg _ _ (scale_pos _).le, scale_lens, rescale]

@[implicit_reducible]
def forum (m : A.MDS) : Forum G ι T.space where
  toPreForum := A.preForum T m.sup
  len p f := (A.len_read_iff T p f).mpr (m.len ..)

theorem weak_forum (m : A.MDS) : (A.forum T m).Weak :=
  A.weak_preForum T m.sup

theorem slot_forum_high (m : A.MDS) (p : Pack) (hp : 2 ≤ p.level) (f : MP G ι) :
    (A.forum T m).slot p f = A.placed T p f :=
  A.read_high T p hp f

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
