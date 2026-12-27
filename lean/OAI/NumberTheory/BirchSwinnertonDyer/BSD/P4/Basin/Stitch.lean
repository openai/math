module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Coastline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Seam


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)


/-! ### Local notation and coordinates -/

abbrev yarn (s : B.Rim) : Shore B.R := ((B.coast y).obj s).toShore

abbrev strandJ := flash (Air.lee J)

abbrev yarnAQ := B.ash J ⋙ IP.const

abbrev yarnA := heart B.R ⋙ B.strandJ J

abbrev portBand (s : B.Rim) (v : p.cfg.V) : Wide.Band C :=
  ((B.raw J y).bl v).obj (B.play p s)

abbrev portProj (s : B.Rim) (v : p.cfg.V) :
    (B.rimL J y).obj s ⟶ (B.portBand J y s v).laur :=
  ((B.raw J y).lparts _).π v

abbrev bankBand (s : B.Rim) (q : p.S) : Wide.Band C :=
  (B.yarn y s).reel (Air.lee J) q.1


abbrev bankProj (s : B.Rim) (q : p.S) :
    (B.rimN J y).obj s ⟶ (B.bankBand J y s q).laur :=
  biproduct.π _ q

abbrev pierPlace (p : Site) (q : p.S) : p.cfg.V := Common.SPlace.rat q.1 q.2

abbrev paid (p : Site) (s : B.Rim) (c : ℝ) (a : PVec p.cfg) : Prop :=
  (B.back.rate p).High (B.play p s) c a

lemma yarn_support (a : PVec p.cfg) : Support p.S (prolong a) := by
  intro q h
  exact prolong_off a h

lemma yarn_high {s c a} (h : B.paid p s c a) : ((B.yarn y s).X c).High (prolong a) :=
  B.back.wideHigh y (s := B.play p s) (a := a) (c := c) h

abbrev yarnE (s : B.Rim) (c) (a : PVec p.cfg) :=
  ((B.yarn y s).X c).E (prolong a)

abbrev yarnHatch {s c a} (h : B.paid p s c a) :
    (B.yarnA J).obj (B.yarnE y s c a) ≅
      IP.const.obj ((B.ashRaw J y).high (B.play p s) c a) :=
  (B.yarnAQ J).mapIso (B.back.hatch y (B.rim_here s) h)

/-- A generator into raw meromorphic sections at stars. -/
abbrev rimEnter {s c a} (h : B.paid p s c a) :
    (B.yarnA J).obj (B.yarnE y s c a) ⟶ (B.rimG J y).obj s :=
  (B.yarnHatch J y h).hom ≫ (B.raw J y).highG (B.play p s) c a


abbrev rimEmbed {s c a} (h : B.paid p s c a) :
    (B.yarnA J).obj (B.yarnE y s c a) ⟶ (B.rimX J y).obj s :=
  (B.strandJ J).map ((B.yarn y s).embed c (prolong a) (B.yarn_high y h) (.refl _)) ≫
    (B.yarn y s).ι _ c (yarn_support a)

/-! ### Candidate for a horizontal mark compatibility check -/

abbrev baseArch (s : B.Rim) := ((B.yarn y s).X 0).band arch

abbrev porchArch (s : B.Rim) (k l) :
    (B.yarnA J).obj ((B.baseArch y s).B k l) ⟶
      IP.const.obj ((B.portBand J y s p.arch).B k l) :=
  (B.yarnAQ J).map (X := B.back.bQ Y (B.play p s) 0 p.arch k l)
    (Y := (B.back.perform y).band (B.play p s) p.arch k l)
    (B.back.porch y (s := B.play p s) (B.rim_here s) 0 p.arch k l).hom

abbrev porchBank (s : B.Rim) (q : p.S) (k l) :
    IP.const.obj ((B.bankBand J y s q).B k l) ⟶
      IP.const.obj ((B.portBand J y s (pierPlace p q)).B k l) :=
  by exact (B.yarnAQ J).map (B.back.porch y (s := B.play p s) (B.rim_here s) 0 (pierPlace p q) k l).hom

variable (s : B.Rim)

/-- A column into one Laurent place is given by the pieces
from depth zero (on integer or real prefixes, here real). -/
def ZeroColumn {D : IP C} (A : Wide.Band C) (f : D ⟶ A.laur)
    (read : ∀ l, D ⟶ IP.const.obj (A.B 0 l)) : Prop :=
  ∃ t : D ⟶ A.tail 0, t ≫ A.tailι 0 = f ∧ ∀ l, t ≫ A.tailπ 0 l = read l


section
variable {U : Log.Raw B.R.A}

/-- Test on a Betti marker (in regime L) at the given rim star,
relative to a cutoff-zero physical archimedean column. -/
def Anchors (b : (heart B.R).obj U ⟶ (B.yarn y s).B)
    (a : (B.baseArch y s).Local U) : Prop :=
  b.mat = ((B.yarn y s).basis.coords.col (a.map ((B.yarn y s).port.beta 0))).mat

/-- Test that the finite component of a bundled marker and all local
components of a proposed raw marker match the given archimedean column
and match one another via the cutoff-zero porch. -/
structure Strung (a : (B.baseArch y s).Local U) (ha : a.Depth 0)
    (n : (B.yarnA J).obj U ⟶ (B.rimN J y).obj s)
    (z : (B.yarnA J).obj U ⟶ (B.rimL J y).obj s) : Prop where
  arch : ZeroColumn _ (z ≫ B.portProj J y s p.arch)
    (fun l => (B.yarnA J).map (a.app ha l) ≫ B.porchArch J y s 0 l)
  finite (q : p.S) : ∃ read,
    ZeroColumn _ (n ≫ B.bankProj J y s q) read ∧
    ZeroColumn _ (z ≫ B.portProj J y s (pierPlace p q))
      (fun l => read l ≫ B.porchBank J y s q 0 l)

end


/-! ### Seam records -/

/-- The two exact squares needed for splicing (plus marker accessors),
starwise. -/
structure Stitch where
  S : B.Rim ⥤ IP C
  K : B.Rim ⥤ IP C
  ks : K ⟶ S
  sb : S ⟶ B.rimB J y
  sl : S ⟶ B.rimL J y
  nl : B.rimN J y ⟶ B.rimL J y
  ln : B.rimL J y ⟶ B.rimN J y
  gx : B.rimG J y ⟶ B.rimX J y
  gs : B.rimG J y ⟶ S
  regular_s : Regular (S ⋙ Pro.const) B.stars
  regular_k : Regular (K ⋙ Pro.const) B.stars
  regular_b : Regular (B.rimB J y ⋙ Pro.const) B.stars
  quiet (F : FaceLimit (K ⋙ Pro.const)) {I : Finset ℝ} (hi : ↑I ⊆ B.model.axes)
    (n : ℤ) (hn : n < I.card) : IsZero (((faceCochain 0 I).obj F.diagram).homology n)
  mono_sb : Mono sb
  nl_ln : nl ≫ ln = 𝟙 _
  sections : Seam gx gs (B.rimI J y) (-sb)
  bands : Seam ks 0 sl nl
  gl_eq : B.rimGL J y = gs ≫ sl + gx ≫ B.rimJ J y ≫ nl
  enter_gx {s c a} (h : B.paid p s c a) : B.rimEnter J y h ≫ gx.app s = B.rimEmbed J y h
  mark (s : B.Rim) {U} (b : (heart B.R).obj U ⟶ (B.yarn y s).B)
    (a : (B.baseArch y s).Local U) (ha : a.Depth 0) (h : B.Anchors y s b a) :
    ∃ lift : (B.yarnA J).obj U ⟶ S.obj s, lift ≫ sb.app s = (B.strandJ J).map b ∧
      ∀ n z, B.Strung J y s a ha n z →
        lift ≫ sl.app s + n ≫ nl.app s = z

attribute [instance] Stitch.mono_sb
attribute [reassoc] Stitch.nl_ln Stitch.enter_gx

variable {B J y z} in
/-- Compatibility of stitches across a coefficient change. -/
structure Stitch.Map (sy : B.Stitch J y) (sz : B.Stitch J z) (f : Y ⟶ Z) where
  S : sy.S ⟶ sz.S
  sb : S ≫ sz.sb = sy.sb ≫ B.rimBMap J y z f
  sl : S ≫ sz.sl = sy.sl ≫ B.rimLMap J y z f
  nl : B.rimNMap J y z f ≫ sz.nl = sy.nl ≫ B.rimLMap J y z f
  ln : B.rimLMap J y z f ≫ sz.ln = sy.ln ≫ B.rimNMap J y z f
  gx : B.rimGMap J y z f ≫ sz.gx = sy.gx ≫ B.rimXMap J y z f
  gs : B.rimGMap J y z f ≫ sz.gs = sy.gs ≫ S

structure Stitching (p : Site) where
  line {Y : Primary} (y : p.Admits Y) : B.Stitch J y
  map {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z) : (line y).Map (line z) f

  B_SES {Y Z U : Primary} (y : p.Admits Y) (z : p.Admits Z) (u : p.Admits U)
      {f : Y ⟶ Z} {g : Z ⟶ U} (h : Coeff.Designated f.hom g.hom) :
      IsSES (B.rimBMap J y z f) (B.rimBMap J z u g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
