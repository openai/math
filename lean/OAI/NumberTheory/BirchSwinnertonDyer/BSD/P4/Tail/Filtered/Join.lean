module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.SelfJoin.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rail.Core.RailExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.StationExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.JoinEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic

/-!
# Filtered mixtures on a deleted self-join

Choose the weight of a face to be a negative constant times the number of
target vertices, **except on pure source**, where we use the same formula
as pure target (negative constant times number of vertices). We use a
long enough forward translation in the join to pay when crossing from pure
source.

The models of readings shifted by weight lift to a diagram. On unit annuli:
rows acyclic below top by insertion, and all edges increasing the target part
indeed vanish.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Mix BSD.P3.Stars Model

universe v u

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {ι G : Type} [Group G] [LinearOrder ι] {p : Aster ι G → Prop}
  {ℓ : ℝ} {bw : ι → ℝ}
  {C : Type u} [Category.{v} C] [Abelian C]
  [HasCofilteredLimitsOfSize.{v,v} C]
  {X : Subtype p ⥤ Pro C}
  (D : Filtered X)
  {A : Sample p}
  {j : Join A A}

/-- Choose readings on the join and model them. -/
structure Covered (j : Join A A) where
  view : j.View X
  cover x : D.Cover (view.read x)

variable {b : Base ι G}

lemma covered_nonempty [AB5StarOfSize.{v,v} C]
    (hp : Habitat b p) (hx : D.Cuts) (j : Join A A) :
    Nonempty (D.Covered j) :=
  let v : j.View X := ⟨fun _ => (Reading.nonempty hp hx.subdivision_run _).some⟩
  ⟨⟨v, fun _ => (D.exists_cover _).some⟩⟩

/-- Lift tape to a fixed root. -/
def tape {J : Finset ι} {S : Subtype p} (t : Tape S J) :
    Tape (p := Fixed p S.val.root) ⟨_, S.property, rfl⟩ J :=
  { t with
    good_piece := fun i s e => ⟨t.good_piece i s e, rfl⟩
    good_overlap := fun i s e => ⟨t.good_overlap i s e, rfl⟩ }

variable {D}

namespace Covered

variable (M : D.Covered j)

def base (x) : Model (M.view.diagram.obj x) := (M.cover x).carrier

section Row
variable (a : FaceIx A.block)

def rowCover (s) : D.Cover (M.view.onRow a s) :=
  (M.cover _).adjust (j.art_row a s)

def rowBase (s) : Model ((rowDiag M.view.diagram a).obj s) :=
  M.base (row _ a s)

lemma rowLift : Liftable (M.rowBase a) := by
  intro s t f
  apply (M.rowCover a t).detect (M.rowCover a s).carrier
  intro i
  let π := (M.view.legs a).π i
  change Lifts _ _ (_ ≫ π.app t)
  rw [π.naturality]
  exact ((M.rowCover a s).lifts_π i).comp
    (D.lifts (((j.tape a).rail.piece i).map f) rfl)

/-- Projections of the modeled row to its pieces. -/
def rowLegs :
    ((tape (j.tape a)).eval (D.root (A.stars.obj a).val.root)).Legs
      (M.rowLift a).diagram where
  π i := {
    app := fun s => (M.rowCover a s).legs.π i
    naturality := fun s t f => (((M.rowLift a).tracks f).square
      ((M.rowCover a t).track i)
      ((M.rowCover a s).track i)
      (D.rooted_tracks _ (((j.tape a).rail.piece i).map f) rfl rfl)).mpr
        (((M.view.legs a).π i).naturality f)
  }
  eq i := by ext s; exact (M.rowCover a s).legs.eq i

/-- Exactness on unit annuli of modeled row. -/
lemma row_exact (hx : D.Cuts) (hi : D.Insert ℓ bw) (hj : j.Large ℓ bw)
    (n : ℤ) (hn : n < (A.block \ a.val).card) :
    ((cubeFr (A.block \ a.val)).cochain ((M.rowLift a).diagram ⋙ Sys.gr)).ExactAt n := by
  have core : Rail.Core ((M.rowLegs a).post ((Functor.whiskeringRight ..).obj Sys.gr)) :=
    .of_app fun s => (M.rowCover a s).gr hx
  refine core.cell_exact ?_ _ _ (fun i => hi _ ((tape (j.tape a)).piece i)
    ((hj a).piece i) _ hn) (fun i => hi _ ((tape (j.tape a)).overlap i)
    ((hj a).overlap i) (n-1) (by omega))
  intro i
  apply +allowSynthFailures NatTrans.epi_of_epi_app
  intro s
  have := hx.epi_right ((j.tape a).thread s) i
  exact inferInstanceAs (Epi (Sys.gr.map ((D.rail ((j.tape a).thread s)).right i)))

end Row

variable {J : Finset ι}

/-- Weight with step `r+2`. -/
def wt (r : ℝ) (x : Mix J J) : ℝ :=
  -(r+2) * (if x.tgt = ∅ then x.src else x.tgt).card

lemma wt_pure (r : ℝ) (a : Faces J) :
    wt r (target _ _ a) = wt r (source _ _ a) := by
  simp [wt, a.property.2.ne_empty]

lemma wt_row (r : ℝ) (a : Faces J) (s) :
    wt r (row _ a s) = -(r+2) * a.val.card := by
  simp [wt, a.property.2.ne_empty]

omit [LinearOrder ι] in
lemma gap {r : ℝ} (hr : 0 ≤ r) {s t : Finset ι} (le : s ⊆ t) (ne : s ≠ t) :
    1 + -(r+2) * t.card - -(r+2) * s.card < -r := by
  have c : s.card + 1 ≤ t.card := Finset.card_lt_card (lt_of_le_of_ne le ne)
  have := mul_le_mul_of_nonneg_left (show (s.card : ℝ) + 1 ≤ t.card by exact_mod_cast c)
    (show 0 ≤ r+2 by linarith)
  linarith

def model (r : ℝ) (x) : Model (M.view.diagram.obj x) :=
  (M.base x).shift (wt r x)

def bound (A : Sample p) (r : ℝ) := (r+2) * A.block.card + 2

private lemma gr_zero {X Y : Pro C} {P : Model X} {Q : Model Y}
    {f} {g} (t : Tracks P Q f g) (h : Delay P Q f 1) : Sys.gr.map g = 0 := by
  obtain ⟨u,rfl⟩ := t.tr_factor zero_le_one h
  rw [Sys.gr.map_comp, ← Sys.tr1, Sys.gr_map_tr1, comp_zero]

section Estimates

variable (hp : Habitat b p) (hx : D.Cuts) (hs : D.Speed)
  {r : ℝ} (hr : 0 ≤ r) (hf : j.Forward (bound A r))
include hp hx hs hr hf

lemma exit_delay (x y : Mix A.block A.block) (e : x.tgt = ∅) (n : y.tgt ≠ ∅)
    (f : x ⟶ y) :
    Delay (M.model r x) (M.model r y) (M.view.diagram.map f) 1 := by
  rw [model, model, delay_shift_target_iff, delay_shift_source_iff]
  apply (M.cover x).approaches_res hp hx hs (M.cover y) (j.mono f.le)
    _ (hf f.le e n)
  rw [wt, wt, _root_.ite_eq_left e, _root_.ite_eq_right n, bound]
  have := mul_le_mul_of_nonneg_left (show (x.src.card : ℝ) ≤ A.block.card by
    exact_mod_cast Finset.card_le_card x.src_sub)
    (show 0 ≤ r+2 by linarith)
  linarith [show 0 ≤ (r+2) * y.tgt.card by positivity]

lemma jump_delay {H} (bd : A.test.val.Bounded r H) (x y : Mix A.block A.block)
    (hne : x.tgt ≠ y.tgt) (f : x ⟶ y) :
    Delay (M.model r x) (M.model r y) (M.view.diagram.map f) 1 := by
  have n' : y.tgt ≠ ∅ :=
    fun e => hne ((Finset.subset_empty.mp (f.le.2.trans e.le)).trans e.symm)
  by_cases n : x.tgt = ∅
  · exact M.exit_delay hp hx hs hr hf x y n n' f
  rw [model, model, delay_shift_target_iff, delay_shift_source_iff]
  apply (M.cover x).approaches_res hp hx hs (M.cover y) (j.mono f.le)
    _ (j.delay_target bd f.le n)
  rw [wt, wt, _root_.ite_eq_right n, _root_.ite_eq_right n']
  exact gap hr f.le.2 hne

lemma liftable {H} (bd : A.test.val.Bounded r H) :
    Liftable (M.model r) := by
  intro x y f
  by_cases hxy : x = y
  · subst y
    rw [Subsingleton.elim f (𝟙 x), M.view.diagram.map_id]
    exact Lifts.id _
  by_cases hn : x.tgt ≠ y.tgt
  · exact delay_zero_iff.mp ((M.jump_delay hp hx hs hr hf bd _ _ hn f).mono zero_le_one)
  have h : x.tgt = y.tgt := not_not.mp hn
  by_cases n : x.tgt = ∅
  · rw [model, model, lifts_shift_iff]
    have n' := h.symm.trans n
    apply (M.cover x).approaches_res hp hx hs (M.cover y) (j.mono f.le)
      _ (j.delay_source bd f.le n')
    rw [wt, wt, _root_.ite_eq_left n, _root_.ite_eq_left n']
    have := gap hr f.le.1 (fun e => hxy (Mix.ext e h))
    linarith
  let a : Faces A.block := ⟨x.tgt, x.tgt_sub, Finset.nonempty_iff_ne_empty.mpr n⟩
  obtain ⟨s, sx⟩ := (mem_range_row (x := x) _ a).mpr rfl
  obtain ⟨t, ty⟩ := (mem_range_row (x := y) _ a).mpr h.symm
  clear_value a
  subst x y
  rw [model, model, wt_row, wt_row]
  exact (M.rowLift a (homOfLE ((row _ a).le_iff_le.mp f.le))).shift _

lemma clean {H} (bd : A.test.val.Bounded r H)
    (L : Liftable (M.model r)) (hi : D.Insert ℓ bw) (hj : j.Large ℓ bw) :
    Ouro.Plain (L.diagram ⋙ Sys.gr) where
  jump x y e f := by
    exact gr_zero (L.tracks f) (M.jump_delay hp hx hs hr hf bd _ _ e f)
  row a i hi' := by
    let k := -(r+2) * a.val.card
    let P := (M.rowLift a).display.shift k
    let Q := L.display.whisker (rowFunctor A.block a)
    let e := P.liftIso Q (Iso.refl _) (fun s => by
      change Both ((M.base (row _ a s)).shift k)
        ((M.base (row _ a s)).shift (wt r (row _ a s))) _
      rw [wt_row]
      exact ⟨Lifts.id _, Lifts.id _⟩)
    let f : (M.rowLift a).diagram ⋙ Sys.gr ⋙ Sys.shift k ≅ rowDiag (L.diagram ⋙ Sys.gr) a :=
      Functor.isoWhiskerLeft _ (Sys.grShift k).symm ≪≫ Functor.isoWhiskerRight e Sys.gr
    exact Post.cell_exact (Sys.shift k) _ (X := (M.rowLift a).diagram ⋙ Sys.gr) f i
      (M.row_exact a hx hi hj i hi')

end Estimates

omit [LinearOrder ι] in
/-- Canonical identification at a pure face lifts to the models. -/
lemma pure_both {n : ℕ} {S : Subtype p} {t : Thread p}
    (e : t = Thread.const n S)
    (q : Reading X t) (N : D.Cover q) :
    Both N.carrier (D.model S) (q.pure e) := by
  subst t
  constructor
  · exact N.lifts_π 0
  · apply N.detect
    intro i
    change Lifts (D.model S) (D.model S)
      ((q.pure rfl).inv ≫ (q.pure rfl).hom)
    rw [Iso.inv_hom_id]
    exact Lifts.id _

variable {r : ℝ}

def identify : targetDiag M.view.diagram ≅ sourceDiag M.view.diagram :=
  M.view.targetIso ≪≫ M.view.sourceIso.symm

lemma identify_both (r : ℝ) (a) :
    Both (M.model r (target _ _ a)) (M.model r (source _ _ a)) (M.identify.app a) := by
  rw [model, model, wt_pure]
  apply Both.shift
  have s := pure_both (j.art_source a) _ (M.cover _)
  have t := pure_both (j.art_target a) _ (M.cover _)
  exact ⟨t.hom.comp s.inv, s.hom.comp t.inv⟩

variable (L : Liftable (M.model r))

/-- Identification on modeled mixture. -/
def glue (L : Liftable (M.model r)) : targetDiag L.diagram ≅ sourceDiag L.diagram :=
  (L.display.whisker _).liftIso (L.display.whisker _) M.identify (M.identify_both r)

@[reassoc]
lemma glue_comm (a) :
    Sys.run.map ((M.glue L).hom.app a) ≫ L.runIso.hom.app (source _ _ a) =
    L.runIso.hom.app (target _ _ a) ≫ M.identify.hom.app a :=
  (M.identify_both r a).hom.tracks.comm

end Covered

open HomologicalComplex
universe v' u'

variable [AB5StarOfSize.{v,v} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C']
  (F : Pro C ⥤ C') [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Transfer the vanishing lemma from filtered mixture to germs. -/
private lemma transfer {J : Finset ι}
    (M : Mix J J ⥤ Sys C) (good : ∀ x, (M.obj x).Good)
    (clean : Ouro.Plain (M ⋙ Sys.gr))
    (e : targetDiag M ≅ sourceDiag M)
    (d i : ℤ) (hi : i - d < J.card)
    (R : Mix J J ⥤ Pro C) (q : M ⋙ Sys.run ≅ R)
    {L : Faces J ⥤ Pro C}
    (s : sourceDiag R ≅ L) (t : targetDiag R ≅ L)
    (w : ∀ x,
      Sys.run.map (e.hom.app x) ≫ q.hom.app (source J J x) =
        q.hom.app (target J J x) ≫ t.hom.app x ≫ s.inv.app x)
    {B : Faces J ⥤ C'}
    (a : (Ouro.Quilt.fold J).functor ⋙ B ⟶ R ⋙ F) (b : B ⟶ L ⋙ F)
    (hs : ∀ x, a.app (source J J x) ≫ F.map (s.hom.app x) = b.app x)
    (ht : ∀ x, a.app (target J J x) ≫ F.map (t.hom.app x) = b.app x) :
    homologyMap (((simplex J).offset d).cochainMap b) i = 0 := by

  let g := a ≫ Functor.whiskerRight q.inv F
  have p (y) : g.app y ≫ F.map (q.hom.app y) = a.app y := by
    rw [show g.app y = a.app y ≫ F.map (q.inv.app y) from rfl,
      Category.assoc, ← F.map_comp]
    erw [Iso.inv_hom_id_app, F.map_id, Category.comp_id]
  let z : targetDiag (M ⋙ Sys.run) ⟶ L :=
    Functor.whiskerLeft (targetMap J J).functor q.hom ≫ t.hom
  refine SelfJoin.vanish M good clean e d i hi (Sys.run ⋙ F) (B := B) g ?_ b
    (Functor.whiskerRight z F) ?_
  · intro x
    rw [Functor.comp_map]
    erw [← cancel_mono (F.map (q.hom.app (source J J x))), p, Category.assoc,
      ← F.map_comp, w, F.map_comp, ← Category.assoc, p, F.map_comp,
      ← Category.assoc, ht, ← hs, Category.assoc, ← F.map_comp,
      Iso.hom_inv_id_app, F.map_id, Category.comp_id]
  · intro x
    change g.app _ ≫ F.map (q.hom.app _ ≫ t.hom.app _) = _
    erw [F.map_comp, ← Category.assoc, p]
    exact ht x

lemma eval_zero (hx : D.Cuts) (hi : D.Insert ℓ bw) (hs : D.Speed)
    (stage : Stage b ℓ p) (K : FaceLimit (X ⋙ F))
    (A : Sample p) (firm : A.test.val.Firm ℓ bw)
    (d i : ℤ) (size : i - d < A.block.card) :
    homologyMap (K.eval d A) i = 0 := by
  have hp := stage.domain.habitat
  obtain ⟨r, bd, hr⟩ :=
    ((A.relax stage.valid).eventually_bounded.and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨j, hj, hf⟩ := Join.exists_forward stage A firm A (Covered.bound A r)
  obtain ⟨M⟩ := D.covered_nonempty hp hx j
  have L := M.liftable hp hx hs hr hf bd
  have := F.additive_of_preserves_binary_products
  have represents (x) := (M.view.read x).post_represents hp
    (Post.subdivision F (Iso.refl _) hx.subdivision_run)
  refine transfer F L.diagram L.display.good (M.clean hp hx hs hr hf bd L hi hj)
    (M.glue L) d i size M.view.diagram L.runIso M.view.sourceIso M.view.targetIso
    (M.glue_comm L) (B := faceIncl A.block ⋙ K.diagram)
    (K.atJoin M.view represents le_rfl le_rfl) (K.atSample A) ?_ ?_
  · exact fun x => K.thread_proj (M.view.read _) (represents _) (j.face _).ge _
      ((Thread.le_const ..).mp (j.art_source x).le)
  · exact fun x => K.thread_proj (M.view.read _) (represents _) (j.face _).ge _
      ((Thread.le_const ..).mp (j.art_target x).le)

lemma vanishing_impl [HasLimitsOfSize.{0,0} C'] [AB5StarOfSize.{0,0} C']
    (hx : D.Cuts) (hi : D.Insert ℓ bw) (hs : D.Speed)
    (stage : Stage b ℓ p) (h : p = b.Valid ∨ AcyclicShrink X)
    (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    {Y : Subtype p ⥤ C'} (e : X ⋙ F ≅ Y) (K : FaceLimit Y)
    (d i : ℤ) (size : i - d + 1 ≤ J.card) :
    ((faceCochain d J).obj K.diagram).ExactAt i := by
  obtain ⟨m, s, t⟩ := exists_firm b J axes stage.pos bw
  let A : Sample p := ⟨J, ⟨m, fun x => stage.short_le _ (s x)⟩⟩
  have stable : Stable (X ⋙ F) b ℓ bw := by
    rcases h with rfl|shrink
    · exact Tests13.stable
        ⟨Post.subdivision F (Iso.refl _) hx.subdivision_run,
          Post.epic F (Iso.refl _) hx.epic_run, Post.insert F (Iso.refl _) hi.insert_run⟩
        stage.pos
    · exact (Post.tests F (Iso.refl _)
        ⟨hx.subdivision_run, shrink, hi.insert_run⟩).stable stage
  let Q := K.transport e.symm
  change ((faceCochain d A.block).obj Q.diagram).ExactAt i
  have := Q.mono_eval stable A t d i size
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap (Q.eval d A) i), Category.id_comp, zero_comp]
  exact eval_zero F hx hi hs stage Q A t d i size

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
