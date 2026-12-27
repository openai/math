module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HodgeMark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PsiAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P3.Vol P4 WX Bead

variable {C : Context} {W : WX C}

@[expose] public section

/-- Narrow the bead to one or leave it double. -/
def narrow (B : Bead C) {d : ℕ} (hd : d = 1 ∨ d = 2) : (B.S 2).real ⟶ (B.S d).real :=
  if h : d = 1 then h.symm ▸ B.shortS.real else (hd.resolve_left h).symm ▸ (𝟙 (B.S 2).real)

end

variable (u : Antenna W)
variable {X Y : Primary} (a : u.High X) (b : u.High Y) {N : W.α → ℝ}

/-! ## Listening via a common receipt gauge -/

open WX.Radio

private abbrev hue (t : ℕ) (φ : LocallyConstant ArchSector ℤ) :
    W.RayHom (u.input t 1) (u.input t 1) :=
  (W.beadStep u.light u.x).pullReal (ripple C u.s t φ).sound

private lemma shine_hue (k : W.Radiant N) (t) (φ) :
    Shine N (u.floor.mic t 1) (u.floor.mic t 1) (W.zone N (u.strip t) u.x φ) (u.hue t φ) :=
  Shine.rise ((ripple C u.s t φ).shine k u.x) (u.floor.holds t 1) (u.floor.holds t 1)

private abbrev stencil (N ps φ) :=
  (W.shPrec N).map (W.evalG0 (Glass.rat _) ps (u.ink φ))

private lemma shine_stencil (N φ) :
    Shine N (u.topGem 1) (u.topGem 1) (u.stencil N u.ps φ) (mill (u.screen φ)) := by
  rw [stencil, ← tool0]
  exact shine_mount N (u.stamp φ) ((u.gauge 1).rel_send _ _)

variable {t : ℕ}

private lemma stencil_edge
    {ps} (e : (Gate.arch u.x u.sun).cuts W.dial = ps)
    (cut : W.Chisel N ps (u.strip t)) (φ) :
    u.stencil N ps φ ≫ cut.edge W.valid_paper =
      cut.edge W.valid_paper ≫ W.zone N (u.strip t) u.x φ := by
  subst ps
  exact ((W.good_zone u.x φ).edge_from ⟨_, cut⟩).symm

private lemma sector {v} (h : u.Voucher N t v) (k : W.Radiant N) (φ) :
    W.portray N (mill (u.screen φ) ≫ v) = W.portray N (v ≫ u.hue t φ) :=
  ((u.shine_stencil N φ).follows h.shine).equation
    (h.shine.follows (u.shine_hue k t φ))
    (u.stencil_edge u.cuts h.cut φ)

private abbrev tinted (x φ) :=
  mill ((u.tx X).emit a x) ≫ mill (u.screen φ)

private abbrev hazy (t x φ) :=
  (u.tx X).beam a x t ≫ u.hue t φ

private lemma portrait {v} (h : u.Voucher N t v) (k : W.Radiant N) (x φ) :
    W.portray N (u.tinted a x φ ≫ v) = W.portray N (u.hazy a t x φ) := by
  rw [tinted, Category.assoc, portray_comp, u.sector h k, ← portray_comp, ← Category.assoc]
  rw [portray_comp, (u.tx X).hear a k h, ← portray_comp]

/-! ## Shortening -/

private abbrev shear : W.RayHom (u.input 2 1) (u.input 1 1) :=
  (W.beadStep u.light u.x).pullReal (WX.ray C u.s ((family C u.s).short 1))

private def crop {d : ℕ} (hd : d = 1 ∨ d = 2) : W.RayHom (u.input 2 1) (u.input d 1) :=
  if h : d = 1 then h.symm ▸ u.shear
  else (hd.resolve_left h).symm ▸ (𝟙 (W.toReal.obj (u.input 2 1)))

private lemma narrower {v}
    (h : u.Voucher N 2 v) (k : W.Radiant N) {d : ℕ} (hd : d = 1 ∨ d = 2) :
    u.Voucher N d (v ≫ u.crop hd) := by
  rcases hd with (rfl | rfl)
  · have j := k.chisel_strip u.x u.s
    refine ⟨h.cut.trans j, ?_⟩
    rw [Chisel.edge_trans h.cut j]
    have p := Shine.rise (k.streams_prickle u.x u.s 1) (u.floor.holds 2 1) (u.floor.holds 1 1)
    exact h.shine.follows p
  · change u.Voucher N 2 (v ≫ 𝟙 _)
    rwa [Category.comp_id]

/-! ## Realization -/

private lemma raw_hue (t φ i) :
    (u.hue t φ).raw i = (u.B i).scope φ t :=
  ((u.B i).scope_access φ t).symm

private lemma raw_crop {d : ℕ} (hd : d = 1 ∨ d = 2) (i) :
    (u.crop hd).raw i = narrow (u.B i) hd := by
  rcases hd with (rfl | rfl) <;> rfl

private lemma mixed (k : W.Radiant N) {v} (h : u.Voucher N 2 v) (x φ)
    {d : ℕ} (hd : d = 1 ∨ d = 2) :
    Predicts W N (echo (v ≫ u.crop hd))
      (fun i => (ear C).map (u.pulse a x i).real ≫ (ear C).map ((u.screen φ).raw i).real)
      (fun i => (ear C).map (((u.B i).bill X 2 (u.a i)).toReal ≫ (u.B i).psi X x 2 ≫
        (u.B i).scope φ 2 ≫ narrow (u.B i) hd)) := by
  have xread :
      W.portray N (u.tinted a x φ ≫ v ≫ u.crop hd) =
        W.portray N (u.hazy a 2 x φ ≫ u.crop hd) := by
    rw [← Category.assoc, portray_comp, u.portrait a h k, ← portray_comp]
  refine (predicts (u.concrete a) (W.beadVP_concrete ..) xread).congr (fun i => ?_) (fun i => ?_)
  · rw [tinted, echo_comp]
    refine congrArg₂ (· ≫ ·) (congrArg _ ?_) rfl
    exact congrArg Proj.Hom.real ((u.tx X).emit_raw a x i)
  · refine congrArg (ear C).map ?_
    exact ((Category.assoc ..).trans (congrArg₂ (· ≫ ·) ((u.tx X).raw_beam a x 2 i)
      (congrArg₂ (· ≫ ·) (u.raw_hue 2 φ i) (u.raw_crop hd i)))).trans (Category.assoc ..)

/-! ## Fading -/

/-- Two-page archimedean taper comparison.

Two high pages transmit into the same pin band via a choice of Betti
coordinate on each (`pulse`). Suppose for tame families mapping
into the pages the readings on this band agree, after weighting on
sectors on the first side (`screen`).

Then peeling to the bead and taking its Betti coordinate gives
agreement up to a priced error: on the first side apply again the
sector weight and then shorten if needed. Use a common precision N
paid for by the prefix length; the error is weighted at −N.
All of this is tested in Ban.

In particular one can take A equal to the first page and let the
second family e come from lifts compatible with prefix readings. -/
public theorem fade
    (k : W.Radiant N) (long : ∀ i, u.s.beamCost C * N i ≤ u.k i)
    {d : ℕ} (hd : d = 1 ∨ d = 2)
    (x : X.obj.ι) (y : Y.obj.ι) (φ : LocallyConstant ArchSector ℤ)
    {A : W.α → Ban ℝ C.R.sat}
    (f : ∀ i, A i ⟶ (ear C).obj ((u.page a).raw i).real)
    (e : ∀ i, A i ⟶ (ear C).obj ((u.page b).raw i).real)
    (pf : Cost W 0 f) (pe : Cost W 0 e)
    (comm : ∀ i, e i ≫ (ear C).map (u.pulse b y i).real =
      f i ≫ (ear C).map (u.pulse a x i).real ≫
        (ear C).map ((u.screen φ).raw i).real) :
    Cost W (-N) (fun i =>
      e i ≫ (ear C).map (((u.B i).bill Y d (u.a i)).toReal ≫ (u.B i).psi Y y d) -
      f i ≫ (ear C).map (((u.B i).bill X 2 (u.a i)).toReal ≫ (u.B i).psi X x 2 ≫
        (u.B i).scope φ 2 ≫ narrow (u.B i) hd)) := by
  obtain ⟨v, h⟩ := u.available k long 2
  exact (((u.tx Y).predicts b y k (u.narrower h k hd)).along pe).compare
    ((u.mixed a k h x φ hd).along pf) comm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna
