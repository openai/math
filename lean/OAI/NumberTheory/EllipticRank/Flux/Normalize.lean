module
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Flux.Master
public import OAI.NumberTheory.EllipticRank.Flux.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Quote
variable (F : Frame) {a b c : Shape F.g}

abbrev keys (y : Bundle F.C b) := y.l.slot ∘ (Fintype.equivFin y.l.I).symm
abbrev list (y : Bundle F.C b) := SlotList.ofFamily (keys F y)
abbrev pack (y : Bundle F.C b) := (list F y).wrap F.C

abbrev fog (y : Bundle F.C b) := (list F y).bundle F.C

def packIso (y : Bundle F.C b) : b.Iso (fog F y) :=
  y.coords.trans <| LinearEquiv.piCongrLeft' F.g.𝕜
    (fun i => (F.C.shape (y.l.slot i)).Sig) (Fintype.equivFin y.l.I)

theorem projects (y : Bundle F.C b) : Projects y (pack F y) (packIso F y).toLinearMap :=
  ⟨(Fintype.equivFin y.l.I).symm.toEmbedding, fun _ => rfl,fun _ _ => rfl⟩

variable (y : Bundle F.C b) (test : F.roll.Ω → (a.prod b).Hom c)

/-- Test on normalized input and output shapes and packed fog (ore). -/
def packed (i : F.roll.Ω) : (a.code.shape.prod (fog F y)).Hom c.code.shape :=
  c.codeIso.toLinearMap.comp ((test i).comp
    ((a.codeIso.prodCongr (packIso F y)).symm.toLinearMap))

/-- Quote by choosing Posted for normalized inputs. -/
def bid : ℝ := Classical.epsilon (Posted F (pack F y) (packed F y test))

theorem posted_bid {book} (rich : Inv.Palette.Rich F.extra book)
    (ha : a.vol ≤ F.s.G) (hb : b.vol ≤ F.s.G) (hc : c.vol ≤ F.s.G)
    (hs : (y.l.size : ℝ) ≤ F.s.G) (he : ∀ i, book (y.l.slot i)) :
    Posted F (pack F y) (packed F y test) (bid F y test) := by
  apply Classical.epsilon_spec
  apply posted_of_richAt
  exact rich a.code (fun _ => c.code) _ (keys F y) (by simpa)
    ((Shape.vol_eq_of_iso (packIso F y)).symm.le.trans hb)
    (fun _ => by simpa) (by exact_mod_cast hs) (fun i => he _) _

end Quote

namespace Quote
variable {a b c : z.Reg}

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod Input.pair Input.pairShape Input.reg

abbrev codeReg (a : z.Reg) : z.Reg :=
  ⟨★[a := a.val](a.code.shape), by
    have : z.vol (★[a := a.val](a.code.shape)) = z.sz a := by standardize; simp
    trop⟩

@[internal] def encode (a : z.Reg) : z.knobs.Arr a (codeReg a) :=
  ★[a := a.val](a.codeIso.toLinearMap)

@[internal] def decode (a : z.Reg) : z.knobs.Arr (codeReg a) a :=
  ★[a := a.val](a.codeIso.symm.toLinearMap)

theorem decode_encode (a : z.Reg) : (decode a).comp (encode a) = Knobs.id _ := by
  standardize; ext; simp

theorem encode_decode (a : z.Reg) : (encode a).comp (decode a) = Knobs.id _ := by
  standardize; ext; simp

variable (y : z.Ore b) (test : z.Ω ⟶ᵢ z.Map (z.pair a b) c)

abbrev fogReg : z.Reg :=
  ⟨★[F := z.f](fog F y), by
    have : z.vol (★[F := z.f](fog F y)) = z.sz b := by
      fqstd; exact Shape.vol_eq_of_iso (packIso F y).symm
    trop⟩

@[internal] def fogEncode : z.knobs.Arr b (fogReg y) :=
  ★[F := z.f]((packIso F y).toLinearMap)

@[internal] def packet : z.Ore (fogReg y) :=
  ★[F := z.f](pack F y)

theorem fine_packet (hy : z.Fine y) : z.Fine (packet y) := by
  have : z.countOre (packet y) = z.countOre y := by
    standardize
    simp [pack,SlotList.wrap,SlotList.size,SlotList.ofFamily]
  trop

@[internal] def hpacked : z.Ω ⟶ᵢ z.Map (z.pair (codeReg a) (fogReg y)) (codeReg c) :=
  ★[F := z.f](packed F y test)

attribute [local reducible] encode fogEncode hpacked in
theorem natural (i : z.Ω) :
    (encode c).comp (test i) =
      Knobs.Arr.comp (K := z.knobs) (hpacked y test i) ((encode a).prod (fogEncode y)) := by
  fqstd
  apply LinearMap.ext
  rintro ⟨x,y⟩
  simp [packed]

/-- Internal quote via `bid`. -/
@[internal] def tender : ℝˢ := ★[F := z.f](bid F y test)

@[legal] theorem legal_tender : Legal (@tender z) := by legal

@[internal] def Eligible (r : Pool z) := ★[book := r.book](∀ i, book (y.l.slot i))

theorem hposted_tender (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    hposted (packet y) (hpacked y test) (tender y test) := by
  have va : z.sz a ≤ z.Gbig := by trop
  have vb : z.sz b ≤ z.Gbig := by trop
  have vc : z.sz c ≤ z.Gbig := by trop
  have hs : z.countOre y ≤ z.Gbig := by trop
  have rich := r.rich
  standardize with va vb vc hs rich he
  exact posted_bid _ _ _ rich va vb vc hs he

variable (m : Mill z) [z.G.Small z.Ω]

omit [z.G.Small z.Ω] in
private theorem image_encode_dim (U : m.C.Zone a) :
    (U.image (encode a)).dim = U.dim :=
  dim_isWeight.image_retract U _ _ (decode_encode a)

theorem score_packed (hy : z.Fine y) (U : m.C.Zone a) (r : z.G.R) :
    score m (packet y) (hpacked y test) (U.image (encode a)) r =
    score m y test U r := by
  have hp : (m.ingot y).image (fogEncode y) = m.ingot (packet y) :=
    m.proj_ingot hy _ (by standardize; exact projects ..)
  unfold score
  rw [image_encode_dim,m.ht_isWeight.image_retract U (encode a) _ (decode_encode a)]
  unfold Input.gaugeAsk
  simp only [←hp, ←Zone.image_prod, ←Zone.image_comp,←natural]
  simp only [Zone.image_comp,image_encode_dim]

/-- Cash quote on all fine eligible inputs: score unchanged under
  normalization, so the quote on normalized input works on original input. -/
theorem sandwich_tender (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    Sandwich m y test (tender y test) := by
  have t := sandwich m (fine_packet y hy) (hposted_tender y test r hy he)
  obtain ⟨W,hW⟩ := t.upper
  refine ⟨t.mod,fun U => ?_, W.image (decode a), ?_⟩
  · rw [← score_packed y test m hy]
    apply t.lower
  · rw [← score_packed y test m hy, ←Zone.image_comp, encode_decode,Zone.image_id]
    exact hW
