module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y Z X' Y' Z' : P.RAb}

/-- Correction from pairing chosen origins to the product's chosen origin
(product's chosen minus paired). -/
def prodDefect (X Y : P.RAb) : ℝ :=
  defect (pair (𝟙 X) (0 : X ⟶ Y)) (snd X Y)

/-- Product measure on two Haar lines, in our chosen coordinates. -/
def prodOrigin (X Y : P.RAb) (x y : ℝ) : ℝ := x + y - prodDefect X Y

theorem ses_inl (X Y : P.RAb) : IsSES (pair (𝟙 X) 0) (snd X Y) := by
  let s := ShortComplex.mk (pair (𝟙 X) 0) (snd X Y) (pair_snd _ _)
  exact (ShortComplex.Splitting.mk (S := s) (fst X Y) (pair 0 (𝟙 Y))
    (pair_fst _ _) (pair_snd _ _)
    (prod_ext (by simp [s]) (by simp [s]))).shortExact.ses

theorem mono_prodMap (f : X ⟶ Y) (f' : X' ⟶ Y') [Mono f] [Mono f'] :
    Mono (prodMap f f') := by
  rw [mono_iff]
  intro U x y h
  beta_reduce at h
  rw [prodMap_apply, prodMap_apply, Prod.mk.injEq] at h
  exact Prod.ext ((mono_iff f).mp inferInstance U h.1) ((mono_iff f').mp inferInstance U h.2)

theorem epi_prodMap (f : X ⟶ Y) (f' : X' ⟶ Y') [Epi f] [Epi f'] :
    Epi (prodMap f f') := by
  have e : (⊤ : (X.prod X').Part).image (prodMap f f') = ⊤ := by
    rw [← Part.top_prod_top, Part.image_prodMap,Part.image_top,Part.image_top,Part.top_prod_top]
  rw [epi_iff]
  intro U y
  have h := (Part.image_apply _ _ y).mp (by rw [e]; trivial)
  simpa using h

theorem isIso_prodMap (f : X ⟶ Y) (f' : X' ⟶ Y') [IsIso f] [IsIso f'] :
    IsIso (prodMap f f') := by
  have := mono_prodMap f f'
  have := epi_prodMap f f'
  exact isIso_of_mono_of_epi _

theorem exactPair_prodMap {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : ExactPair f g) (s' : ExactPair f' g') :
    ExactPair (prodMap f f') (prodMap g g') := by
  refine ⟨prod_ext (by simp [prodMap, s.zero]) (by simp [prodMap, s'.zero]), ?_⟩
  have eq : (⊤ : X.Part).image f = (⊥ : Z.Part).preimage g :=
    (exact_iff_part _).mp s.exact
  have eq' : (⊤ : X'.Part).image f' = (⊥ : Z'.Part).preimage g' :=
    (exact_iff_part _).mp s'.exact
  rw [exact_iff_part]
  change Part.image _ (prodMap _ _) = Part.preimage _ (prodMap _ _)
  rw [← Part.top_prod_top, ← Part.bot_prod_bot, Part.image_prodMap,
    Part.preimage_prodMap, eq, eq']

theorem ses_prodMap {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : IsSES f g) (s' : IsSES f' g') :
    IsSES (prodMap f f') (prodMap g g') := by
  have := s.mono
  have := s.epi
  have := s'.mono
  have := s'.epi
  exact ⟨exactPair_prodMap s.toExactPair s'.toExactPair, mono_prodMap .., epi_prodMap ..⟩

private theorem square₁ (f : X ⟶ Y) (f' : X' ⟶ Y') :
    pair (𝟙 X) 0 ≫ prodMap f f' = f ≫ pair (𝟙 Y) 0 :=
  prod_ext (by simp [prodMap]) (by simp [prodMap])

private theorem square₂ (f : X ⟶ Y) (f' : X' ⟶ Y') :
    snd X X' ≫ f' = prodMap f f' ≫ snd Y Y' :=
  (pair_snd _ _).symm

theorem image_inl (A : X.Part) :
    A.image (pair (𝟙 X) (0 : X ⟶ Y)) = A.prod ⊥ := by
  refine le_antisymm (Part.image_le_iff.mpr fun _ _ h => ⟨h,rfl⟩) ?_
  rintro U ⟨x,y⟩ ⟨hx,hy⟩
  rw [show y = 0 from hy]
  exact Part.mem_image _ hx

theorem image_inr (B : Y.Part) :
    B.image (pair (0 : Y ⟶ X) (𝟙 Y)) = (⊥ : X.Part).prod B := by
  refine le_antisymm (Part.image_le_iff.mpr fun _ _ h => ⟨rfl,h⟩) ?_
  rintro U ⟨x,y⟩ ⟨hx,hy⟩
  rw [show x = 0 from hx]
  exact Part.mem_image _ hy

variable [P.Saturated]

namespace LC

theorem ses_prod (hX : LC X) (hY : LC Y) :
    LC.SES (pair (𝟙 X) 0) (snd X Y) :=
  (hX.prod hY).ses hY (ses_inl X Y)

theorem vol_prod (hX : LC X) (hY : LC Y) (A : X.Part) (B : Y.Part) :
    vol (A.prod B) = vol A + vol B + prodDefect X Y := by
  have e := (hX.ses_prod hY).vol_rect (fst X Y) (pair 0 (𝟙 Y))
    (by simp) (by simp) (by simp) A B
  rw [image_inl,image_inr,Part.prod_add_prod,Part.add_bot,Part.bot_add] at e
  rw [e,prodDefect,add_comm (vol B)]

theorem finiteVol_prod (hX : LC X) (hY : LC Y) (A : X.Part) (B : Y.Part) :
    FiniteVol (A.prod B) ↔ FiniteVol A ∧ FiniteVol B := by
  change EFin _ ↔ EFin _ ∧ EFin _
  rw [hX.vol_prod hY]
  simp

theorem volAt_prod (hX : LC X) (hY : LC Y) (x y : ℝ) (A : X.Part) (B : Y.Part) :
    volAt (prodOrigin X Y x y) (A.prod B) = volAt x A + volAt y B := by
  unfold volAt prodOrigin
  rw [hX.vol_prod hY,add_assoc,← EReal.coe_add,add_sub_cancel,EReal.coe_add]
  ac_rfl

theorem logDet_prodMap (hX : LC X) (hX' : LC X')
    (f : X ⟶ Y) (f' : X' ⟶ Y') [IsIso f] [IsIso f'] :
    logDet (prodMap f f') =
      logDet f + logDet f' + prodDefect Y Y' - prodDefect X X' := by
  have := isIso_prodMap f f'
  have h := (hX.ses_prod hX').defect_naturality
    ((hX.iso (asIso f)).ses_prod (hX'.iso (asIso f')))
    _ _ _ (square₁ f f').symm (square₂ f f').symm
  unfold prodDefect
  linarith

variable {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
  (s : LC.SES f g) (s' : LC.SES f' g')
include s s'

theorem ses_of_prodMap : LC.SES (prodMap f f') (prodMap g g') :=
  (s.mid.prod s'.mid).ses (s.right.prod s'.right)
    (ses_prodMap s.shortExact.ses s'.shortExact.ses)

theorem defect_prodMap :
    defect (prodMap f f') (prodMap g g') =
      defect f g + defect f' g' + prodDefect Y Y' - prodDefect X X' - prodDefect Z Z' := by
  have e := (haarDet P).grid s (ses_of_prodMap s s') s'
    (s.left.ses_prod s'.left) (s.mid.ses_prod s'.mid) (s.right.ses_prod s'.right)
    (square₁ ..) (square₁ ..) (square₂ ..) (square₂ ..)
  simp only [haarDet_ses] at e
  unfold prodDefect
  linarith

end LC

namespace Ban

variable {V W : Ban 𝕜 P}

/-- Product balls give the product origin. -/
theorem ballOrigin_prod (hV : V.Finite) (hW : W.Finite) :
    (V.prod W).ballOrigin = prodOrigin V.obj W.obj V.ballOrigin W.ballOrigin := by
  have h : (V.prod W).Finite := finite_iff_lc.mpr (hV.lc.prod hW.lc)
  apply (h.finiteVol zero_lt_one).volAt_inj.mp
  rw [h.ball_norm]
  change 0 = volAt _ ((V.ball 1).prod (W.ball 1))
  rw [hV.lc.volAt_prod hW.lc,hV.ball_norm,hW.ball_norm,zero_add]

end Ban

namespace Ban

section Complex

variable {V W Z : Ban ℝ P}

/-- The map on Haar lines for complexification. -/
def complexOrigin (V : Ban ℝ P) (x : ℝ) : ℝ :=
  prodOrigin V.obj V.obj x x

omit [P.Saturated] in
theorem complexOrigin_eq (V : Ban ℝ P) (x : ℝ) :
    V.complexOrigin x = 2 * x - prodDefect V.obj V.obj := by
  rw [complexOrigin,prodOrigin,two_mul]

omit [P.Saturated] in
theorem complexOrigin_add (V : Ban ℝ P) (x y : ℝ) :
    V.complexOrigin (x+y) = V.complexOrigin x + 2 * y := by
  rw [complexOrigin_eq,complexOrigin_eq]
  ring

theorem complexOrigin_volume (hV : V.Finite) (x : ℝ) (A B : V.obj.Part) :
    volAt (V.complexOrigin x) (X := V.complex.obj) (A.prod B) = volAt x A + volAt x B :=
  hV.lc.volAt_prod hV.lc _ _ _ _

theorem logDet_complex (hV : V.Finite) (f : V ⟶ W) [IsIso f] :
    logDet f.complex.hom = 2 * logDet f.hom +
      prodDefect W.obj W.obj - prodDefect V.obj V.obj := by
  rw [two_mul]
  exact hV.lc.logDet_prodMap hV.lc _ _

/-- Doubling of translations commutes with transport (iso
transport sends coordinate `x` to `x - logDet`). -/
theorem complexOrigin_iso (hV : V.Finite) (f : V ⟶ W) [IsIso f] (x : ℝ) :
    W.complexOrigin (x - logDet f.hom) =
      V.complexOrigin x - logDet f.complex.hom := by
  rw [complexOrigin_eq,complexOrigin_eq,logDet_complex hV]
  ring

theorem logDet_complex_endo (hV : V.Finite) (f : V ⟶ V) [IsIso f] :
    logDet f.complex.hom = 2 * logDet f.hom := by
  rw [logDet_complex hV,add_sub_cancel_right]

variable {f : V ⟶ W} {g : W ⟶ Z} (s : LC.SES f.hom g.hom)
include s

theorem lc_ses_complex : LC.SES f.complex.hom g.complex.hom :=
  LC.ses_of_prodMap s s

theorem defect_complex :
    defect f.complex.hom g.complex.hom =
      2 * defect f.hom g.hom + prodDefect W.obj W.obj -
        prodDefect V.obj V.obj - prodDefect Z.obj Z.obj := by
  rw [two_mul]
  exact LC.defect_prodMap s s

/-- Doubling of translations commutes with combination in a SES
(combining `x` with `z` gives `x+z-defect`). -/
theorem complexOrigin_ses (x z : ℝ) :
    W.complexOrigin (x + z - defect f.hom g.hom) =
      V.complexOrigin x + Z.complexOrigin z - defect f.complex.hom g.complex.hom := by
  rw [complexOrigin_eq,complexOrigin_eq,complexOrigin_eq,defect_complex s]
  ring

end Complex
end Ban

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
