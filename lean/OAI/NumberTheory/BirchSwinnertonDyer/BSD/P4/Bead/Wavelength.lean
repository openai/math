module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Telegraph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RowsSamples

/-!
# Unary arch expansions

For a bead at nominal poles. Bridge between coordinates of High
sections (radio messages) and coordinates in the arithmetic
(and realized mixed) matrix category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P3.Vol P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth DSeq Shore Read WX.Radio

variable {C : Context} (B : Bead C)

abbrev ocean := B.grants.valid.atl
abbrev scalarLA : Shore.L C.R := B.ocean.LA arch
abbrev band := B.scalarWire.band arch
abbrev bars : B.band.Coords := B.ocean.coords.band arch

abbrev ciel : Cloud C.R := (cirrus C.R).obj B.scalarLA

abbrev tail := B.ciel.seq.tail 0

abbrev sound (τ) := (ear C).obj (B.S τ).real

/-! ## Messages

An expansion column and a leg reading. The untruncated Betti
column is arithmetic and has a literal model, and we can read a
message out on a band.
-/

structure Gram where
  dom : Raw C.R.A
  ship : (heart C.R).obj dom ⟶ B.scalarLA
  col : core dom ⟶ B.band.LA
  agrees : ship.mat = col.mat
  pulse {s : ℝ} (k : ℤ) (h : s ≤ 0) : dom ⟶ B.band.B s k
  proj (k : ℤ) : col ≫ B.bars.proj 0 k = coreMap (pulse k (by simp))
  reply (τ : ℕ) : dom.real ⟶ (B.S τ).real

namespace Gram
variable {B} (g : B.Gram)

abbrev floor := (realA C.R).obj g.dom

abbrev sky : (core g.floor).mixed ⟶ B.ciel := (cirrus C.R).map g.ship

abbrev ground : core g.floor ⟶ B.ciel.seq := g.col.map (realA C.R)

lemma sky_mat : g.sky.mat = g.ground.mat :=
  congrArg (Mat.map (realA C.R)) g.agrees

abbrev tailCol : core g.floor ⟶ B.tail :=
  g.ground ≫ B.ciel.seq.proj (B.ciel.seq.ge 0)

abbrev tailSky : (core g.floor).mixed ⟶ B.tail.mixed :=
  g.sky ≫ B.ciel.tailProj 0

lemma tailSky_mat : g.tailSky.mat = g.tailCol.mat := by
  rw [tailSky, MatSystem.mat_comp, sky_mat]
  rfl

abbrev lines : Col g.floor B.tail := fun j => g.tailCol j ()

abbrev message (k : ℤ) := (realA C.R).map (g.pulse k le_rfl)

abbrev receive (τ) : g.floor ⟶ B.sound τ := (ear C).map (g.reply τ)

variable {Z : Ban ℝ C.R.sat}

private lemma reaches (e : Z ⟶ g.floor) (k : ℤ) :
    coreMap e ≫ g.ground ≫ B.ciel.seq.mask (B.ciel.seq.mid 0 k) ≫
      (B.bars.proj 0 k).map (realA C.R) =
    coreMap (e ≫ (realA C.R).map (g.pulse (s := ((0:ℤ):ℝ)) k (by simp))) := by
  have p := congrArg (DSeq.Hom.map (realA C.R)) (B.bars.mask_proj 0 k)
  rw [DSeq.Hom.map_comp, DSeq.Hom.map_mask] at p
  erw [p, ground, ← DSeq.Hom.map_comp, proj, DSeq.Hom.map_coreMap, coreMap_comp]

lemma matched {g g' : B.Gram} {e : Z ⟶ g.floor} {e' : Z ⟶ g'.floor}
    {n : ℤ} (h : Through n (pre e g.lines) (pre e' g'.lines)) :
    e ≫ g.message (max n 0) = e' ≫ g'.message (max n 0) := by
  let k := max n 0
  let M := B.ciel.seq.mask (B.ciel.seq.mid 0 k)
  have hpre : (coreMap e ≫ g.ground) ≫ M = (coreMap e' ≫ g'.ground) ≫ M := by
    apply DSeq.hom_ext'
    rintro y ⟨⟩
    by_cases a : B.ciel.seq.mid 0 k y
    · rw [comp_mask_apply _ _ _ _ a, comp_mask_apply _ _ _ _ a,
        coreMap_comp_apply, coreMap_comp_apply]
      have lt : B.ciel.seq.d y < n :=
        (lt_max_iff.mp a.2).resolve_right a.1.not_gt
      simpa only [Read.pre, lines, tailCol, comp_proj_apply] using! h ⟨y, a.1⟩ lt
    · rw [comp_mask_apply_zero _ _ _ _ a, comp_mask_apply_zero _ _ _ _ a]
  have p := hpre =≫ (B.bars.proj 0 k).map (realA C.R)
  simp only [M, Category.assoc, reaches] at p
  have r := ent_congr p () ()
  -- Align band origins
  suffices w : ∀ h : ((0:ℤ):ℝ) ≤ 0,
      e ≫ (realA C.R).map (g.pulse k h) = e' ≫ (realA C.R).map (g'.pulse k h) by
    rw [Int.cast_zero] at w
    exact w le_rfl
  exact fun _ => r

end Gram

/-! ## Wide scalar and primary sections -/

structure Page (X : Wide (Place ℚ) (Raw C.R.A)) where
  a : Shore.Caps
  high : X.High a
  nonneg : 0 ≤ a
  sky : a arch = 0

namespace Page
variable {C : Context} {X : Wide (Place ℚ) (Raw C.R.A)} (p : Page X)

lemma start {s : ℝ} (h : s ≤ 0) : s ≤ -p.a arch := by rw [p.sky, neg_zero]; exact h
lemma north : ((0:ℤ):ℝ) ≤ -p.a arch := p.start (by simp)

end Page

abbrev PageS := Page B.scalarWire
abbrev PageY (Y c) := Page (B.wireY Y c)

abbrev scalarGram (p : B.PageS) : B.Gram where
  dom := _
  ship := B.ocean.expand arch p.high
  col := B.ocean.coords.expand arch p.high
  agrees := rfl
  pulse k h := B.scalarWire.read arch k p.high (p.start h)
  proj := B.ocean.coords.expand_proj _ _ p.north
  reply τ := (B.readLegS τ p.a).toReal

variable (Y : Primary) (j : Y.obj.ι)

abbrev bay := B.reliable.shore Y

lemma validBetti : (B.aerial.betti Y.obj).Valid C :=
  B.reliable.tag _

abbrev bettiRow :=
  (Ribbon.bettiRow C B.aerial Y.obj j).localMap arch

abbrev coordinate : (B.bay Y).B ⟶ B.scalarLA :=
  ((B.validBetti Y).atl.ofSmooth B.ocean (Ribbon.bettiRow C B.aerial Y.obj j)
    (.of_one ((Ribbon.Ctrl.const _ B.reliable).bettiRow_tame _ _)
      (Ribbon.bettiRow_fits B.reliable Y.obj j))).localMap arch

abbrev literal :=
  (B.bettiRow Y j).laurent (B.bay Y).basis.coords B.bars

lemma mat_coordinate :
    (B.coordinate Y j).mat = (B.literal Y j).mat := rfl

variable {c : ℝ}

abbrev letterGram (e : B.hi ≤ c) (p : B.PageY Y c) : B.Gram where
  dom := _
  ship := ((B.bay Y).sea c).expand arch p.high ≫ (B.bay Y).beta c ≫ B.coordinate Y j
  col := ((B.bay Y).sea c).coords.expand arch p.high ≫
    (Ribbon.betaRow C B.aerial Y c j).laurent (((B.bay Y).sea c).coords.band arch) B.bars
  agrees := congrArg DSeq.Hom.mat
    (congrArg (((B.bay Y).sea c).coords.expand arch p.high ≫ ·)
      (Band.Hom.laurent_comp ((B.bay Y).port.beta c) _
        (B.bay Y).basis.coords (B.bettiRow Y j) B.bars))
  pulse k h :=
    let fit := Ribbon.betaRow_fits B.reliable Y c j
    (B.wireY Y c).read arch k p.high (p.start h) ≫
      (Ribbon.betaRow C B.aerial Y c j).app (fit.refl _) (fit.refl _)
  proj k := by
    let fit := Ribbon.betaRow_fits B.reliable Y c j
    rw [Category.assoc, Band.Hom.col_laurent_proj _ _ _ (fit.refl _) (fit.refl _)
      (((B.bay Y).sea c).coords.expand_allows arch p.high p.north),
      Coords.expand_proj_assoc _ _ _ p.north, coreMap_comp]
    rfl
  reply τ := B.beamY Y j τ e p.a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
