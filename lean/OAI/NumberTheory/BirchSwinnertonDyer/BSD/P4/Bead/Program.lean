module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Reception
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Interpolate


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P3.Vol P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth DSeq Shore Read WX.Radio

variable {C : Context} (B : Bead C)

/-! ## The scalar book -/

abbrev shelf : Shelf B.ciel.seq :=
  ⟨B.PageS, fun p => (B.scalarGram p).floor, fun p => (B.scalarGram p).ground,
    fun p => ell (height Place.sizeR p.a)⟩

abbrev logbook := (B.shelf.tail 0).book

abbrev songPass (τ : ℕ) : Reading B.logbook (B.sound τ) :=
  fun p => (B.scalarGram p).receive τ

lemma tameBars {I : Type} (u : I → ℝ) :
    Band.Coords.Tame C.tame u (fun _ => B.bars) :=
  (B.ocean.tame_coords.test (fun _ => ()) (.const ..)).band (.const ..)

lemma control : Shelf.Control (0 : Unit → ℝ) (fun _ => B.shelf) where
  obj := (B.tameBars _).LA.map C.R.W.preservesArchA.toPreserves
  col r h p m :=
    ((B.ocean.tame_coords.test r h).expand (.const ..) m
      (fun i => (p i).high)).map C.R.W.preservesArchA.toPreserves

abbrev quay (l) := XTide.Jetty.wide (other_ne arch) 0 l B.scalarWire.ceil

lemma quayBase (l) : B.scalarWire.High (B.quay l).base :=
  XTide.Jetty.wide_deg ..

abbrev sheet (l : ℤ) : B.PageS :=
  let j := B.quay l
  have h : j.pole arch = 0 := by simpa using j.start.symm
  ⟨j.pole, j.high (B.quayBase _), fun x => by
    by_cases e : x = arch
    · subst x; exact h.ge
    exact (le_trans (anchor.away e).ge ((raiseTo_bump ..).le x)).trans (j.bump.le x), h⟩

abbrev dispatch (l) :=
  (B.quay l).launch B.ocean.frame B.bars (𝟙 _) (B.quayBase _)

lemma dispatch_ball (l) (x) (hx : B.band.LA.mid 0 l x) (y) (hy : B.band.LA.lt l y) :
    (B.dispatch l ≫ (B.scalarGram (B.sheet l)).col) y x = (𝟙 B.band.LA) y x :=
  (B.quay l).launch_ball _ (B.quayBase _) _ _ _
    (B.ocean.coords.expand_allows _ _ (B.sheet l).north)
    (by erw [Category.comp_id]; exact (B.scalarGram (B.sheet l)).proj l) x hx y hy

lemma fills : Shelf.Fills (0 : Unit → ℝ) (fun _ => B.shelf)
    (fun _ => B.ciel.seq.ge 0) (fun _ _ => True) := by
  intro I u _ _ n hn
  let l i : ℤ := n i + 1
  have hl : Moderate u fun i => l i := by
    have hn' : Moderate u fun i => (n i : ℤ) := by simpa
    exact hn'.int_add (.const ..)
  have p : XTide.Jetty.Price Place.sizeR u fun i => B.quay (l i) :=
    XTide.Jetty.price _ (.const ..) hl (.const ..)
  have m : DSeq.Tame C.tame u (fun i => B.dispatch (l i)) :=
    p.launch ((B.ocean.tame.reindex (fun _ => ())).mono (.const ..))
      (B.tameBars _) (by
        simp only [IsIso.inv_id]
        exact .id ((B.tameBars _).proj p.left hl).target.of_core)
      (fun _ => B.quayBase _)
  refine ⟨fun i => B.sheet (l i), _, p.pole, fun _ => trivial,
    m.map C.R.W.preservesArchA.toPreserves, fun i x hx y hy => ?_⟩
  have hz : B.band.LA.d x.val < l i :=
    by
      have : (B.band.LA.d x.val).natAbs ≤ n i := x.property
      unfold l; omega
  have g := congrArg (realA C.R).map (B.dispatch_ball (l i) _ ⟨hx, hz⟩ _ hy)
  rw [← DSeq.Hom.map_apply, ← DSeq.Hom.map_apply, DSeq.Hom.map_comp, DSeq.Hom.map_id] at g
  exact g

lemma rich : Rich (weightSys _) (0 : Unit → ℝ) (fun _ => B.logbook) :=
  B.control.tail.rich B.fills.tail

/-! ## Interpolation -/

lemma rate : Rate (0 : Unit → ℝ) 0 (fun _ => B.songFee) :=
  ⟨.const .., .const .., fun _ => B.songFee_pos⟩

variable (τ : ℕ)

lemma coherent : Coherent (weightSys _) (0 : Unit → ℝ) 0 (fun _ => B.songFee)
    (fun _ => B.logbook) (fun _ => B.songPass τ) := by
  intro I u _ _ n mn s t a b _ e e' h h' m
  exact (scalarBroadcast a).compare (scalarBroadcast b) τ h h' mn m

private abbrev rawRow := (B.rich.fit B.rate (Coherent.gradated (@coherent _ B τ))).choose

private lemma fits : Fits (weightSys _) (0 : Unit → ℝ) 0 (fun _ => B.songFee)
    (fun _ => B.logbook) (fun _ _ => B.songPass τ) (B.rawRow τ) :=
  (B.rich.fit B.rate (Coherent.gradated (@coherent _ B τ))).choose_spec

/-- The scalar evaluation row on the nominal arch tail. -/
public def row : B.tail.mixed ⟶ (core (B.sound τ)).mixed :=
  let l : Depth.Label := ⟨0, 0, B.songFee, le_rfl, B.songFee_pos⟩
  have w := (pwt_row (d:=fun _ => 0) (r:=B.rawRow τ)
    B.rich.format (.const _ l)
    (by simpa [l, Depth.Label.s] using! Fits.rowWt (@fits _ B τ) B.rich)).toMixed fun _ _ => le_rfl
  ⟨Mat.of (fun _ => B.rawRow τ ()), ⟨l, w⟩⟩

public lemma rowWt : RowWt (weightSys _) (0 : Unit → ℝ) (fun _ => 0) (fun _ => B.songFee)
    (fun _ => (B.row τ).mat ()) :=
  Fits.rowWt (@fits _ B τ) B.rich

lemma lines (g : B.Gram) :
    (fun i => g.tailSky i ()) = g.lines :=
  congrArg (fun f => fun i => f i ()) g.tailSky_mat

lemma receive (g : B.Gram)
    (h : ∀ {I : Type} (u : I → ℝ), Broadcast u (fun _ => g)) :
    (g.tailSky ≫ B.row τ) () () = g.receive τ := by
  refine (g.tailSky.hasSum (B.row τ) () ()).unique ?_
  change Pairing (fun i => g.tailSky i ()) _ _
  rw [B.lines]
  have hx : ColWt (weightSys _) (0 : Unit → ℝ) (fun _ => g.lines) := by
    rw [← B.lines g]
    exact (Flow.const _ _).col
  refine Fits.pairing (@fits _ B τ) B.rich B.rate () _ _
    (m := 0) (fun i hi => (i.property.not_gt hi).elim) hx ?_
  intro I u n mn p mp f mf e
  have c := (scalarBroadcast mp).compare (h u) τ mf WSys.Good.id
    (n := fun i => (n i : ℤ)) (by simpa) (fun i j hj => (e i j hj).trans (Category.id_comp _).symm)
  simpa only [Int.cast_natCast, Category.id_comp] using! c

public lemma readS (p : B.PageS) :
    ((B.scalarGram p).tailSky ≫ B.row τ) () () =
      (ear C).map (B.readLegS τ p.a).toReal :=
  B.receive τ _ (fun _ => scalarBroadcast (.const ..))

public lemma readY (Y : Primary) (j : Y.obj.ι) {c} (e : B.hi ≤ c)
    (p : B.PageY Y c) :
    ((B.letterGram Y j e p).tailSky ≫ B.row τ) () () =
      (ear C).map (B.beamY Y j τ e p.a) :=
  B.receive τ _ (letterBroadcast Y j e p)

/-- Uniqueness by scalar expansions. -/
public lemma scalar_ext {X : Cloud C.R} {f g : B.tail.mixed ⟶ X}
    (h : ∀ p : B.PageS, (B.scalarGram p).tailSky ≫ f = (B.scalarGram p).tailSky ≫ g) :
    f = g :=
  (B.rich.detects ()).mixed_ext fun p =>
    ⟨0, (B.scalarGram p).tailSky, congrFun (B.lines _), h p⟩

public lemma hasPage : Nonempty B.PageS := ⟨B.sheet 0⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
