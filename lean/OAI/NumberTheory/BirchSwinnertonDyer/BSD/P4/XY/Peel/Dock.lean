module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel.Thaw


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 Log Bead Scroll SharedCat

variable {C : Context} {S : Scroll C}

/-- Width enlargement from nominal, invertible on AQ leg bands. -/
structure Reach (a : S.W.T) : Prop where
  le : S.datum ≤ a
  iso (s : Spec) (w : Wrd Unit) :
    IsIso ((S.bandΓ s w 1).go le)

variable {P Q : Width} {a : S.W.T}

lemma Reach.fixed (hp : nominal C ≤ P) : Reach (S.twist P) :=
  ⟨S.datum_le hp, fun s w => S.band_datum_iso s w 1 hp⟩

/-- Further, enlargement from P, invertible on integral arch panes. -/
structure Dock (P : Width) (a : S.W.T) : Prop extends Reach a where
  base : nominal C ≤ P
  higher : S.twist P ≤ a
  layers (n : S.Run) (w : Wrd Unit) :
    IsIso ((Γ (n.paneTray w).slot).go higher)

namespace Dock

lemma fixed (hp : nominal C ≤ P) : Dock P (S.twist P) :=
  ⟨.fixed hp,hp,le_rfl,fun _ _ => by rw [CategoryTheory.Functor.go_refl]; infer_instance⟩

variable (k : Dock P a)
variable {w : Wrd Unit} {X : S.W.vp}

def up {n : S.Run} (r : RepBy (n.layer w (S.twist P)) X) : RepBy (n.layer w a) X :=
  letI := k.layers n w
  r.pre (asIso ((Γ _).go k.higher)).symm

lemma up_rel {n : S.Run} (r : RepBy (n.layer w (S.twist P)) X) :
    r.Rel (k.up r) ((Γ _).go k.higher) (𝟙 _) :=
  RepBy.Rel.symm (i := Iso.refl _) (r.rel_pre _)

variable {h : ℝ} (e : P infinity = h) (n : S.Run)

abbrev view : RepBy (n.layer 1 a) (n.paneVP h) :=
  k.up (n.paneRep e)

end Dock

/-- Page gauge. -/
abbrev Frame (V : Primary) (q : ℝ) (a : S.W.T) (X : S.W.vp) :=
  RepBy ((Γ (S.room (plus V q))).obj a) X

/-- Detection by this pane duration, before Betti conversion. -/
abbrev Sees (V : Primary) (q : ℝ) (n : S.Run) (a : S.W.T) :=
  Mono ((Γmap (n.paneTray (plus V q)).π).app a)

namespace Dock
variable {V : Primary} {q h : ℝ} {X : S.W.vp}
variable (k : Dock P a) (e : P infinity = h) (r : Frame V q a X) (n : S.Run)

/-- Pane reading, in a frame. -/
def read (i : V.obj.ι) : X ⟶ n.paneVP h :=
  r.send (k.view e n) ((Γmap (n.iris V q i)).app a)

lemma factorization (see : Sees V q n a) :
    ∃ Y : S.W.vp, Y.IsConcrete ∧
      ∃ row : V.obj.ι → (Y ⟶ n.paneVP h), n.Counts V q e row ∧
        ∃ b : X ⟶ Y, IsSplitMono b ∧ ∀ i, k.read e r n i = b ≫ row i := by
  obtain ⟨Y,y,⟨t⟩⟩ := Forge.has_concrete_rep (n.layer_represented (plus V q) (S.twist P))
  let b := r.send (k.up t) ((Γmap (n.paneTray (plus V q)).π).app a)
  refine ⟨Y,y,(fun i => t.send (n.paneRep e) (n.layerRow V q _ i)),
    ⟨t,fun _ => t.rel_send ..⟩,b,(r.rel_send _ _).mono.mp see,fun i => ?_⟩
  rw [read, Run.iris, Γmap_comp, NatTrans.comp_app, RepBy.send_comp _ (k.up t)]
  refine congrArg (b ≫ ·) ?_
  have u := congrArg (t.send (k.view e n)) ((Γmap (n.row V q i)).go_naturality k.higher)
  rw [RepBy.send_comp _ (k.up t), (k.up_rel t).send, Category.id_comp,
    RepBy.send_comp _ (n.paneRep e), (k.up_rel (n.paneRep e)).send, Category.comp_id] at u
  exact u

end Dock

/-! ## Retraction at cost linear in detecting duration times polylog -/

private lemma sum_inv {C : Type*} [Category* C] [Preadditive C] {Y Z P Q : C}
    {ι : Type} [Fintype ι] (e : ι → (Y ⟶ P)) (crop : P ⟶ Q) (b : Y ⟶ Z) (q : Z ⟶ Y)
    (r : ι → (Z ⟶ Q)) (t : ι → (Q ⟶ Z))
    (h : ∀ i, e i ≫ crop = b ≫ r i) (s : ∑ i, r i ≫ t i = 𝟙 _) (l : b ≫ q = 𝟙 _) :
    ∑ i, e i ≫ crop ≫ t i ≫ q = 𝟙 _ := by
  simp_rw [← Category.assoc _ crop, h, Category.assoc, ← Preadditive.comp_sum]
  conv_lhs => rhs; enter [2, _]; rw [← Category.assoc]
  rw [← Preadditive.sum_comp, s, Category.id_comp, l]

section Season
variable {B : Bead C} {V : Primary} {q h : ℝ} {a : (season B).W.T}
  (k : Dock P a) (e : P infinity = h)
  {X Y : (season B).W.vp}

/-- Given detection through D and crop compatibility, retract
the pane reading through g, even on a smaller input page mapped
in by `p`. -/
theorem Dock.retract (r : Frame V q a X) (p : Y ⟶ X) (sp : IsSplitMono p) (yc : Y.IsConcrete)
    (D : (season B).Run) (see : Sees V q D a)
    (crop : ∀ n, D.j n ≤ g n → ∀ i,
      (p ≫ k.read e r (long B) i).raw n ≫ B.paneCrop h (g n) (D.j n) =
      (p ≫ k.read e r D i).raw n) :
    ∃ ℓ : ∀ n, V.obj.ι → (B.paneObj h (g n) ⟶ Y.raw n),
      (∀ n, D.j n ≤ g n →
        ∑ i, (p ≫ k.read e r (long B) i).raw n ≫ ℓ n i = 𝟙 _) ∧
      ∀ i, Thin D.j (fun n => ℓ n i) := by
  obtain ⟨A,ac,row,hr,b,sb,hb⟩ := k.factorization e r D see
  obtain ⟨T,hT,cT⟩ := thaw hr ac
  obtain ⟨⟨⟨ret,hret⟩⟩⟩ : IsSplitMono (p ≫ b) := inferInstance
  refine ⟨(fun n i => B.paneCrop h (g n) (D.j n) ≫ T n i ≫ ret.raw n),fun n le => ?_,fun i => ?_⟩
  · have cp (i) :
        (p ≫ k.read e r (long B) i).raw n ≫ B.paneCrop h (g n) (D.j n) =
          (p ≫ b).raw n ≫ (row i).raw n := by
      rw [crop n le, hb, ← Category.assoc]; rfl
    exact sum_inv _ _ _ _ (fun i => (row i).raw n) (T n) cp (hT n) (congrArg (VP.eval n).map hret)
  · have gc := (long B).paneVP_concrete h
    have dc := D.paneVP_concrete h
    exact (Thin.of_tame (season_tame gc dc ((long B).crop D h))).comp
      ((cT i).comp (.of_tame (season_tame ac yc ret)))

end Season

/-! ## Reindexing to a fixed width -/

variable {V : Primary} {q : ℝ} {X : S.W.vp}

private lemma uniq {C : Type*} [Category* C] [Preadditive C]
    {X Y : Obj C} {x : C} {r : RepBy X x} {s t : RepBy Y x} {f : X ⟶ Y}
    (h : r.Rel s f (𝟙 _)) (h' : r.Rel t f (𝟙 _)) : s = t := by
  have i : f = (r.backIso s (Iso.refl _)).hom := by
    rw [RepBy.backIso_hom, Iso.refl_hom, h.back]
  rw [i] at h h'
  exact r.uniq_post s h h'

abbrev sheetMatch (f : S.Batch) (w : Wrd Unit) :
    f.step.MatchTray (S.sheetTray w) (f.dst.sheetTray w) :=
  (f.sheet_match w 0).toMatchTray

/-- Frame on reindexing, when width also matches. -/
abbrev Frame.step (r : Frame V q a X) (f : S.Batch)
    {b : f.dst.W.T} (eq : f.step.tm a = b) : Frame V q b (f.pull.obj X) :=
  f.step.stepRep (S.blank _) (f.dst.blank _) ((sheetMatch f _).box eq) r

namespace Dock
variable {h : ℝ}

lemma step_view (k : Dock P a) (e : P infinity = h) (n : S.Run)
    (f : S.Batch) (eq : f.step.tm a = f.dst.twist Q)
    (le : P ≤ Q) (e' : Q infinity = h) :
    f.step.stepRep (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank
      ((f.panes_match n 1).box eq) (k.view e n) = (f.run n).paneRep e' := by
  have h := f.step.go_rel (n.paneSolid 1).blank ((f.run n).paneSolid 1).blank
    (f.panes_match n 1) (step_twist f.step P) eq k.higher (f.dst.twist_mono le)
    (f.pane_along n e) (f.step.along_step ..) (k.up_rel (n.paneRep e))
  rw [CategoryTheory.Functor.map_id] at h
  exact uniq h ((f.run n).paneRep_go e e' le)

lemma read_step (k : Dock P a) (e : P infinity = h) (r : Frame V q a X)
    (n : S.Run) (f : S.Batch) (eq : f.step.tm a = f.dst.twist Q)
    (le : P ≤ Q) (e' : Q infinity = h) (i) :
    (r.step f eq).Rel ((f.run n).paneRep e')
      ((Γmap ((f.run n).iris V q i)).app (f.dst.twist Q)) (f.pull.map (k.read e r n i)) := by
  rw [← k.step_view e n f eq le e']
  have nr := (f.matches_row V q i n).natRel (n.rowHas V q i)
    ((f.run n).rowHas V q i) (f.panes_match n _) (f.panes_match n _)
  have t := f.step.along_step (S.blank _) (f.dst.blank _) ((sheetMatch f _).box eq) r
  exact t.rel (f.step.along_step ..) (r.rel_send (k.view e n) _)
    (f.step.skip_of_π (n.paneSolid _).blank ((f.run n).paneSolid _).blank (f.panes_match n _)
      (n.paneSolid _).blank ((f.run n).paneSolid _).blank (f.panes_match n _) eq nr)

end Dock

abbrev Low (C : Context) (s : Spec) (V : Primary) (P : Width) :=
  eaves C s (plus V s.lo) ≤ P

abbrev textVP (S : Scroll C) (s : Spec) (V : Primary) (P : Width) :=
  S.page (primaryBook C s V) P

variable {s : Spec} {h : ℝ}

abbrev textFrame (S : Scroll C) (hp : Low C s V P) :
    Frame V s.lo (S.twist P) (textVP S s V P) :=
  S.pageRep _ hp

lemma text_concrete : (textVP S s V P).IsConcrete :=
  let A := primaryBook C s V
  (A.vp P).license_pull (A.concrete P) _ S.stem.linLe.le

lemma Dock.read_fixed (k : Dock P (S.twist P)) (hp : Low C s V P) (e : P infinity = h)
    (n : S.Run) (i) (j) :
    (k.read e (textFrame S hp) n i).raw j = (S.bead s j).expand V i P h (n.j j) := by
  have v : k.view e n = n.paneRep e := uniq (k.up_rel (n.paneRep e)) (n.paneRep_go e e le_rfl)
  erw [Dock.read, v, (n.rel_readPrimary s V i hp e).send]
  exact n.readPrimary_raw s V i hp e j

/-- Width seen at a point. -/
abbrev Finds (a : S.W.T) (j : S.α) (Q : Width) :=
  (S.pick j).step.tm a = (S.pick j).dst.twist Q

abbrev Frame.compare (r : Frame V s.lo a X) (f : S.Batch)
    (eq : f.step.tm a = f.dst.twist Q) (hq : Low C s V Q) :
    textVP f.dst s V Q ≅ f.pull.obj X :=
  (textFrame _ hq).sendIso (r.step f eq) (Iso.refl _)

lemma Frame.compare_rel (r : Frame V s.lo a X) (f : S.Batch)
    (eq : f.step.tm a = f.dst.twist Q) (hq : Low C s V Q) :
    (textFrame _ hq).Rel (r.step f eq) (𝟙 _) (r.compare f eq hq).hom := by
  rw [Frame.compare, RepBy.sendIso_hom, Iso.refl_hom]
  exact RepBy.rel_send ..

/-- Canonical identification with the page at this point;
no uniform cost claim for this change of gauge. -/
def Frame.point (r : Frame V s.lo a X) {j} (eq : Finds a j Q) (hq : Low C s V Q) :
    (S.bead s j).sec V Q ≅ X.raw j :=
  (VP.eval ()).mapIso (r.compare (S.pick j) eq hq)

lemma Dock.point_read (k : Dock P a) (e : P infinity = h) (r : Frame V s.lo a X)
    {j} (eq : Finds a j Q) (hq : Low C s V Q) (le : P ≤ Q) (e' : Q infinity = h)
    (n : S.Run) (i) :
    (r.point eq hq).hom ≫ (k.read e r n i).raw j =
      (S.bead s j).expand V i Q h (n.j j) := by
  let f := S.pick j
  have rel := (r.compare_rel f eq hq).comp (k.read_step e r n f eq le e' i)
  rw [Category.id_comp] at rel
  have t := rel.unique ((f.run n).rel_readPrimary s V i hq e')
  exact Eq.trans (congrArg (VP.eval ()).map t) ((f.run n).readPrimary_raw s V i hq e' ())

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
