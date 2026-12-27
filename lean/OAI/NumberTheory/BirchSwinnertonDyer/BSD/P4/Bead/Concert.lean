module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrokeInk


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P3.Vol P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth DSeq Shore Read WX.Radio

variable {C : Context} (B : Bead C)

variable (τ : ℕ)

/-- Scalar evaluation. Projecting to the tail on input. -/
def play : B.ciel ⟶ (core (B.sound τ)).mixed :=
  B.ciel.tailProj 0 ≫ B.row τ

section
variable (Y : Primary)

abbrev room := (core ((ear C).obj (B.D Y τ).real)).mixed

abbrev part (j : Y.obj.ι) : (B.bay Y).skyB ⟶ B.ciel :=
  (cirrus C.R).map (B.coordinate Y j)

def hear (j : Y.obj.ι) :=
  B.part Y j ≫ B.play τ

def sit (j : Y.obj.ι) : (core (B.sound τ)).mixed ⟶ B.room τ Y :=
  have d := shows_psiInv C B.toSpec Y j τ
  have g := (d.reindex (fun _ : Unit => B.x)).good
  have h : P3.Vol.Tame ((ear C).map (B.psiInv Y j τ)) :=
    Ban.scaledWeight_evalRaw g.col g.row g.tame
  (MActs.coreMap h).arrow

def playY : (B.bay Y).skyB ⟶ B.room τ Y :=
  ∑ j, B.hear τ Y j ≫ B.sit τ Y j

lemma reads {U : Raw C.R.A}
    (f : (cirrus C.R).obj ((heart C.R).obj U) ⟶ (B.bay Y).skyB)
    (g : U.real ⟶ (B.D Y τ).real)
    (h : ∀ j, (f ≫ B.hear τ Y j) () () = (ear C).map (g ≫ B.psi Y j τ)) :
    (f ≫ B.playY τ Y) () () = (ear C).map g := by
  simp only [playY, Preadditive.comp_sum, MatSystem.mat_sum, Mat.sum_apply]
  conv => rhs; rw [← Category.comp_id g, ← sum_psi_psiInv, Preadditive.comp_sum,
    Functor.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [← Category.assoc, MixedCat.comp_core_apply, h, ← Category.assoc g]
  exact ((ear C).map_comp ..).symm

lemma play_page (c) (e : B.hi ≤ c) (p : B.PageY Y c) :
    ((B.bay Y).opn p.high ≫ B.playY τ Y) () () =
      (ear C).map (B.readLegY Y τ e p.a).toReal := by
  refine B.reads τ Y _ _ fun j => ?_
  have a : (B.bay Y).opn p.high ≫ B.part Y j =
      (cirrus C.R).map (B.letterGram Y j e p).ship := by
    rw [opn, flare, skyBeta, part, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  rw [hear, ← Category.assoc, a, play, ← Category.assoc]
  exact B.readY τ Y j e p

end

/-! ## Scalar and Betti lamps -/

open P3.Raw (Sheet)
local notation "S₀" => Sheet.base C

abbrev lamp := B.hasPage.some

abbrev lit := (S₀).lampDress.res ((B.scrollWire 1).dressE B.lamp.a)

/-- Scalar expansion. -/
def flamenco : (S₀).candle ⟶ B.scalarLA :=
  (heart C.R).map B.lit ≫ (B.scalarGram B.lamp).ship

lemma flamenco_mat : B.flamenco.mat =
    (B.bars.col (((S₀).spark (B.spool 1)).view arch)).mat := by
  erw [← Global.app_atBand B.lamp.high (((S₀).spark_bound _).mono B.lamp.nonneg),
    Coords.col_atBand, Sheet.spark_app B.grants _ B.lamp.nonneg]
  rfl

lemma lamp_eval :
    ((cirrus C.R).map B.flamenco ≫ B.play τ) () () = (ear C).map (B.welcome τ).real := by
  have p := B.lamp_readLegS τ B.lamp.nonneg B.lamp.high
  have h : B.lit.real ≫ (B.readLegS τ B.lamp.a).toReal = (B.welcome τ).real :=
    ((Raw.baseChange C.R.W.archAQ).map_comp ..).symm.trans
      (congrArg (Raw.baseChange C.R.W.archAQ).map p)
  erw [flamenco, Functor.map_comp, Category.assoc, play, ← h, Functor.map_comp]
  let g := B.scalarGram B.lamp
  have t : ((cirrus C.R).map g.ship ≫ B.ciel.tailProj 0 ≫ B.row τ) () () =
      (ear C).map (B.readLegS τ B.lamp.a).toReal := by
    rw [← Category.assoc]
    exact B.readS τ B.lamp
  erw [← t]
  exact MixedCat.comp_core_apply (A := g.floor) _ _ _ _

variable {Y : Primary} (m : Marking Y)

abbrev songInk := m.inkB (S₀) B.reliable

lemma ink_coordinate (j) :
    B.songInk m ≫ B.coordinate m.E j = m.lift j • B.flamenco := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp, songInk, Marking.inkB_mat, mat_coordinate, MatSystem.mat_zsmul,
    flamenco_mat, literal, col_mat_map, bettiRow, m.ink_bettiRow _ B.reliable, map_zsmul]
  rfl

lemma reads_ink (g : (S₀).lamp.real ⟶ (B.D m.E τ).real)
    (h : ∀ j, g ≫ B.psi m.E j τ = m.lift j • (B.welcome τ).real) :
    ((cirrus C.R).map (B.songInk m) ≫ B.playY τ m.E) () () = (ear C).map g := by
  refine B.reads τ m.E _ _ fun j => ?_
  rw [hear, part, ← Category.assoc, ← Functor.map_comp, ink_coordinate,
    Functor.map_zsmul, Preadditive.zsmul_comp, MatSystem.mat_zsmul, Mat.zsmul_apply,
    lamp_eval, h, Functor.map_zsmul]

lemma ink_above : MixedCat.Above 0 ((cirrus C.R).map (B.songInk m)) := by
  have h : (B.songInk m).mat.Allows 0 0 := by
    rw [songInk, m.inkB_mat]
    exact (B.bay m.E).basis.coords.col_allows.mpr (by
      simpa using! m.ink_depth _ B.reliable)
  exact fun _ _ => cirrus_forward _ h le_rfl

/-! ## Factorization to step -/

variable (Y)

abbrev stageD := B.room Y.height Y

abbrev deck := (low C.R).obj ((Raw.baseChange C.R.W.aqΛ).obj
  ((Rect.Backdrop.nominal C).step Y B.scene B.slab))

abbrev trap : B.stageD Y ⟶ B.deck Y :=
  (low C.R).map ((Raw.baseChange C.R.W.aqΛ).map (B.stage Y))

def playStep : (B.bay Y).skyB ⟶ B.deck Y :=
  B.playY Y.height Y ≫ B.trap Y

variable {U : Raw C.R.A}

lemma down
    (f : (cirrus C.R).obj ((heart C.R).obj U) ⟶ (B.bay Y).skyB)
    (g : U.real ⟶ (B.D Y Y.height).real)
    (h : (f ≫ B.playY Y.height Y) () () = (ear C).map g) :
    (f ≫ B.playStep Y) () () = (ear C).map (g ≫ (B.stage Y).toReal) := by
  erw [Functor.map_comp, playStep, ←Category.assoc, MixedCat.comp_core_apply, h]
  rfl

lemma activation (P : Pool C) (fresh : (B.x : ℝ) ∉ P.active) :
    ((cirrus C.R).map (B.songInk m) ≫ B.playStep m.E) () () =
      (ear C).map (P.wickCol m ≫ (P.mapJ m.ι).real ≫
        (Rect.ignite P m.E B.x B.slab).toReal) := by
  obtain ⟨g, h, k⟩ := B.stage_wickCol P fresh m
  rw [← k]
  exact B.down m.E _ g (B.reads_ink _ m _ h)

/-! ## Density via Samples; identification as the extended residue row -/

def Records (r : (B.bay Y).skyB ⟶ B.deck Y) : Prop :=
  ∀ (c : ℝ) (_ : B.hi ≤ c) (p : B.PageY Y c),
    ((B.bay Y).opn p.high ≫ r) () () =
      (ear C).map ((Rect.Backdrop.nominal C).see Y B.scene B.slab c p.high).toReal

open Filter Topology
variable {y : (B.bay Y).port.B.Local U} {hy : y.Depth ((0:ℤ):ℝ)}
    (s : (B.bay Y).Samples B.hi y hy)

abbrev slot (n) : B.PageY Y (s.q n) :=
  ⟨s.a n, s.high n, s.nonneg n, by simpa using (s.origin n).symm⟩

abbrev song (n) := (ear C).map ((s.e n).real ≫ (B.readLegY Y τ (s.le n) (s.a n)).toReal)

variable {f : (heart C.R).obj U ⟶ (B.bay Y).B}
  (hf : f.mat = ((B.bay Y).basis.coords.col y).mat)

lemma emit_eq {X : Cloud C.R}
    (r : (B.bay Y).skyB ⟶ X) (n) (i) :
    (s.emit n ≫ r) i () = (ear C).map (s.e n).real ≫ ((B.bay Y).opn (s.high n) ≫ r) i () := by
  rw [Samples.emit, Category.assoc]
  exact MixedCat.comp_core_apply (A := (realA C.R).obj _) _ _ _ _

include hf in
lemma sample_limit :
    Tendsto (B.song τ Y s) atTop (𝓝 (((cirrus C.R).map f ≫ B.playY τ Y) () ())) := by
  refine (s.tendsto_emit hf (B.playY τ Y) ()).congr fun n => ?_
  erw [B.emit_eq, B.play_page τ Y _ (s.le n) (B.slot Y s n),
    song, Functor.map_comp]

private lemma after_leg {U T : Raw C.R.A} (x : U ⟶ T)
    (y : T.rational ⟶ (B.D Y Y.height).rational) :
    (ear C).map x.real ≫ (ear C).map (y ≫ B.stage Y).toReal =
      (ear C).map (x.real ≫ y.toReal) ≫ B.trap Y () () := by
  have e : (y ≫ B.stage Y).toReal = y.toReal ≫ (B.stage Y).toReal :=
    (Raw.baseChange C.R.W.archAQ).map_comp ..
  erw [← Functor.map_comp, e, ← Category.assoc]
  exact (ear C).map_comp _ (B.stage Y).toReal

lemma song_stage {r} (h : B.Records Y r) (n) :
    (s.emit n ≫ r) () () = B.song Y.height Y s n ≫ B.trap Y () () := by
  let p := B.slot Y s n
  have e := B.readLegY_stage Y (s.le n) p.nonneg p.high
  erw [B.emit_eq, h _ (s.le n) p, ← e]
  exact B.after_leg Y (s.e n) (B.readLegY Y Y.height (s.le n) p.a)

include hy hf in
lemma factor_column {r} (h : B.Records Y r) :
    (cirrus C.R).map f ≫ r = (cirrus C.R).map f ≫ B.playStep Y := by
  obtain ⟨s⟩ := (B.bay Y).samples B.hi y hy f hf
  apply MatSystem.hom_ext
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  erw [playStep, ← Category.assoc, MixedCat.comp_core_apply]
  refine tendsto_nhds_unique ((s.tendsto_emit hf r ()).congr (B.song_stage Y s h)) ?_
  exact tendsto_cost_comp (B.sample_limit Y.height Y s hf) tendsto_const_nhds

/-- Full row factorization on the nominal tail. -/
lemma factor {r} (h : B.Records Y r) :
    (B.bay Y).skyB.late 0 ≫ r = (B.bay Y).skyB.late 0 ≫ B.playStep Y := by
  refine cirrus_ιCore_ext fun i => ?_
  let M := (B.bay Y).B
  let p := M.ge 0
  let c := M.seq.ιCore i ≫ M.seq.mask p
  have a : c.Allows 0 0 := by
    rw [col_allows_iff]
    dsimp only [c]
    rw [Category.assoc, mask_comp_of_le _ _ _ (fun _ => id)]
  let j := (B.bay Y).basis.coords
  obtain ⟨y, k⟩ := j.col.surjective c
  have hy : y.Depth ((0:ℤ):ℝ) := j.col_allows.mp (by rw [k]; exact a)
  have hf : (M.ιCore i ≫ M.mask p).mat = (j.col y).mat := by
    rw [k]
    rfl
  have t := B.factor_column Y (hy := hy) hf h
  rw [Functor.map_comp, cirrus_mask, Category.assoc, Category.assoc] at t
  exact t

lemma mark {r} (h : B.Records m.E r) (P : Pool C) (fresh : (B.x : ℝ) ∉ P.active) :
    ((cirrus C.R).map (B.songInk m) ≫ r) () () =
      (ear C).map (P.wickCol m ≫ (P.mapJ m.ι).real ≫
        (Rect.ignite P m.E B.x B.slab).toReal) := by
  rw [← (B.ink_above m).post_late, Category.assoc, B.factor _ h,
    (B.ink_above m).post_late_assoc]
  exact B.activation Y m P fresh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
