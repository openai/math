module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

/-!
# Recording a player in a deck

`Player.Album` interprets physical states as objects of an abelian category
(usually structured complexes), comparing with actual Čech via a
faithful functor. `Player.Record` adds lifts of the individual wires.
This gives a deck with formulas for all restrictions.

## Coats

Twistwise identification after forgetting and integrating.

Such an identification extends canonically to slots, and regularity etc.
pulls back across it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

section coat
open _root_.CategoryTheory.Functor CategoryTheory.Functor QSlot

variable {T U A C H : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [Category* A] [Category* C] [Category* H]
variable [Abelian A] [Abelian C] [Abelian H]
variable {O : A ⥤ H} {M : C ⥤ H}
variable {X : T ⥤ A} {Y : U ⥤ C} {i : TMap T U}

/-- Identification after forgetting, reindexing and integrating. -/
structure Coat (O : A ⥤ H) (M : C ⥤ H) (i : TMap T U) (X : T ⥤ A) (Y : U ⥤ C) where
  iso : X ⋙ O ≅ (i.functor ⋙ Y) ⋙ M

namespace Coat

variable (e : Coat O M i X Y)

abbrev app (x : T) : O.obj (X.obj x) ≅ M.obj (Y.obj (i x)) := e.iso.app x

omit [Abelian A] [Abelian C] [Abelian H] in
@[reassoc]
lemma map {x y} (h : x ⟶ y) :
    O.map (X.map h) ≫ (e.app y).hom = (e.app x).hom ≫ M.map (Y.map (i.functor.map h)) :=
  e.iso.hom.naturality h

include e

lemma killed [O.Faithful] [O.PreservesZeroMorphisms] [M.PreservesZeroMorphisms]
    {p} (h : Killed Y (i.cut p)) : Killed X p := by
  intro x
  have q : Killed (X ⋙ O) p := ((h.reindex i).map M).of_iso e.iso.symm
  apply O.map_injective
  rw [O.map_zero]; exact q x

omit [Abelian A] [Abelian C] [Abelian H] in
lemma reg [O.Faithful] [M.PreservesMonomorphisms] {p}
    (h : Reg Y (i.cut p)) : Reg X p := by
  intro x
  have q : Reg (X ⋙ O) p := ((h.reindex i).map M).of_iso e.iso.symm
  exact O.mono_of_mono_map (q x)

variable [PreservesFiniteColimits O] [PreservesFiniteColimits M]

def slot {ps : List (Cut T)} {qs} (h : ps.map i.cut = qs) :
    Coat O M i (QSlot X ps) (QSlot Y qs) := by
  subst qs
  exact ⟨(asIso (comparison ..)).symm ≪≫ mapIso _ e.iso ≪≫
    asIso (comparison ..) ≪≫ isoWhiskerRight (reindex ..) _⟩

variable {ps : List (Cut T)} {qs : List (Cut U)}

@[reassoc]
lemma slot_π (h : ps.map i.cut = qs) (x) :
    O.map ((π X ps).app x) ≫ ((e.slot h).app x).hom =
      (e.app x).hom ≫ M.map ((π Y qs).app (i x)) := by
  subst qs
  simp only [app,slot,Iso.trans_hom, Iso.symm_hom, asIso_inv, QSlot.mapIso_hom,
    asIso_hom, Iso.app_hom, NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app]
  erw [π_inv_comparison_app_assoc,
    π_map_app_assoc, π_comparison_app_assoc,  ← M.map_comp, π_reindex_hom_app]

lemma regular [O.Faithful] [M.PreservesMonomorphisms] (h : Regular Y (ps.map i.cut)) :
    Regular X ps := by
  intro p qs e'
  obtain ⟨_,e',p⟩ := e'
  exact (e.slot rfl).reg (h _ _ ⟨_,e'.map _,p.map _⟩)

end Coat
end coat

/-!
## Coating the states
-/

open P2 BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000

namespace Perf.Player

variable {X : Perf C T v u} (D : X.Player o)
variable {σ τ : State T (o.axes T)} {F G : List (Edge ℝ)}
variable {A : Type*} [Category* A] [Abelian A]

abbrev View := CochainComplex (Obj D.P) ℤ

abbrev fold : (Chart (X.W o).I ⥤ Obj D.P) ⥤ D.View :=
  (cech (X.W o).I).cochainFunctor

variable (O : A ⥤ D.View)

/-- How the deck states will be interpreted. -/
structure Album where
  val : State T (o.axes T) → (Form ⥤ A)
  lining (σ : State T (o.axes T)) :
    Coat O D.fold (X.pitch σ) (val σ) (D.model σ)

namespace Album
variable {D O} (R : D.Album O)
variable [PreservesFiniteColimits O]

def sheet (σ F) :
    Coat O D.fold (X.pitch σ) (QSlot (R.val σ) (T.scene.cuts F)) (D.stave σ F) :=
  (R.lining σ).slot (X.cuts_eq _ F).symm

variable [O.Faithful]

lemma cell (σ) : CellCond T.scene (R.val σ) where
  regular {F} fr :=
    (R.lining σ).regular (by
      have h := D.regular σ fr
      rw [X.cuts_eq] at h; exact h)
  margin g _ h := ((R.lining σ).slot rfl).killed ((D.floor σ).margin X o g h)

abbrev bundle (σ : State T (o.axes T)) : Bundle T.scene A := ⟨R.val σ,.cell (R.cell σ)⟩

abbrev see (σ) (d) :
    O.obj ((R.bundle σ).obj.obj d) ≅ D.fold.obj ((D.model σ).obj (X.pitch σ d)) :=
  (R.lining σ).app d

abbrev view (σ F d) :
    O.obj (((R.bundle σ).slot F).obj d) ≅ D.fold.obj ((D.stave σ F).obj (X.pitch σ d)) :=
  (R.sheet σ F).app d

@[reassoc]
lemma see_map (σ) {d d'} (h : d ⟶ d') :
    O.map ((R.bundle σ).obj.map h) ≫ (R.see σ d').hom =
      (R.see σ d).hom ≫ D.fold.map ((D.model σ).map (homOfLE ((X.pitch σ).monotone h.le))) :=
  (R.lining σ).map h

@[reassoc]
lemma view_map (σ F) {d d'} (h : d ⟶ d') :
    O.map (((R.bundle σ).slot F).map h) ≫ (R.view σ F d').hom =
      (R.view σ F d).hom ≫ D.fold.map ((D.stave σ F).map (homOfLE ((X.pitch σ).monotone h.le))) :=
  (R.sheet σ F).map h

@[reassoc]
lemma view_π (σ F d) :
    O.map (((R.bundle σ).π F).app d) ≫ (R.view σ F d).hom =
      (R.see σ d).hom ≫ D.fold.map ((D.π σ F).app _) :=
  (R.lining σ).slot_π _ _

lemma view_nil (σ d) : R.view σ [] d = R.see σ d := by
  have p : O.map (𝟙 _) ≫ (R.view σ [] d).hom =
      (R.see σ d).hom ≫ D.fold.map (𝟙 _) := R.view_π ..
  rw [O.map_id,D.fold.map_id,Category.id_comp,Category.comp_id] at p
  exact Iso.ext p

@[reassoc]
lemma view_res (σ) (p : T.scene.Covers F G) (d) :
    O.map (((R.bundle σ).res p).app d) ≫ (R.view σ F d).hom =
      (R.view σ G d).hom ≫ D.fold.map ((D.res σ p).app _) := by
  rw [← cancel_epi (O.map (((R.bundle σ).π G).app d)),view_π_assoc,
    ← D.fold.map_comp, ← O.map_comp_assoc,← NatTrans.comp_app, Bundle.π_res,
    ← NatTrans.comp_app, view_π]
  rw [show D.π σ G ≫ D.res σ p = D.π σ F from QSlot.π_res ..]

end Album

abbrev note (r : Run e σ τ) (p : T.scene.Covers F [e]) (d) :
    D.fold.obj ((D.stave σ F).obj (X.pitch σ d)) ⟶
      D.fold.obj ((D.stave τ F).obj (X.pitch τ d)) :=
  D.fold.map ((D.playOn r p).app _ _ (X.pitch_step o r d).le)

/-- Integrated play on the edge. -/
abbrev key (r : Run e σ τ) (d) :=
  D.fold.map ((D.play r).app _ _ (X.pitch_step o r d).le)

lemma note_self (r : Run e σ τ) (d) : D.note r .refl d = D.key r d := by
  rw [note,playOn_self]

@[reassoc]
lemma res_note (r : Run e σ τ) (p : T.scene.Covers F [e]) (d) :
    D.fold.map ((D.res _ p).app _) ≫ D.note r p d =
      D.key r d ≫ D.fold.map ((D.res _ p).app _) := by
  rw [note,key,← D.fold.map_comp,← D.fold.map_comp,playOn]
  exact congrArg D.fold.map (Sat.res_descend ..)

/-- Integrated play preceded by projection to the edge. -/
def press (r : Run e σ τ) (d) :=
  D.fold.map ((D.π σ [e]).app _) ≫ D.key r d

@[reassoc]
lemma map_press (r : Run e σ τ) {d d'} (h : d ⟶ d') :
    D.fold.map ((D.model σ).map (homOfLE ((X.pitch σ).monotone h.le))) ≫ D.press r d' =
      D.press r d ≫ D.fold.map ((D.stave τ [e]).map (homOfLE ((X.pitch τ).monotone h.le))) := by
  simp only [press,key,← D.fold.map_comp]
  rw [NatTrans.naturality_assoc, Sat.pre, Category.assoc,Sat.post]

section
variable {f g : Edge ℝ} {τ' υ : State T (o.axes T)}

lemma tri_note (t : T.Turn e f g) (b : Bend σ.arity τ.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (n : Run g σ υ)
    (p : T.scene.Covers F [e]) (q : T.scene.Covers F [f]) (r : T.scene.Covers F [g]) (d) :
    D.note l p d ≫ D.note m q d = D.note n r d := by
  rw [note,note,← D.fold.map_comp,← Sat.comp_app,note]
  exact congrArg D.fold.map (D.tri t b l m n p q r _ _ _ _)
  rw [← add_assoc,X.pitch_step o l,X.pitch_step o m]

set_option maxHeartbeats 200000 in
lemma sq_note (t : Skew e f) (b : Bend σ.arity τ.arity υ.arity)
    (b' : Bend σ.arity τ'.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (l' : Run f σ τ') (m' : Run e τ' υ)
    (p : T.scene.Covers F [e]) (q : T.scene.Covers F [f]) (d) :
    D.note l p d ≫ D.note m q d = D.note l' q d ≫ D.note m' p d := by
  simp only [note,← D.fold.map_comp]
  rw [← Sat.comp_app,← Sat.comp_app]
  · exact congrArg D.fold.map (D.sq t b b' l m l' m' p q _ _ _ _)
  · rw [← add_assoc,X.pitch_step o l',X.pitch_step o m']
  · rw [← add_assoc,X.pitch_step o l,X.pitch_step o m]

end

variable [PreservesFiniteColimits O] [O.Faithful]

/-- Recipe to record a player in more structured complexes.
`write`: each press (physical wire component precomposed by projection)
comes from an arrow in the structured category. -/
structure Record extends D.Album O where
  write {e : Edge ℝ} {σ τ : State T (o.axes T)} (r : Run e σ τ) (d : Form) :
    ∃ f : (toAlbum.bundle σ).obj.obj d ⟶ ((toAlbum.bundle τ).slot [e]).obj d,
      O.map f ≫ (toAlbum.view τ [e] d).hom = (toAlbum.see σ d).hom ≫ D.press r d

def plainAlbum : D.Album (𝟭 D.View) where
  val σ := ((X.pitch σ).functor ⋙ D.model σ) ⋙ D.fold
  lining _ := ⟨Iso.refl _⟩

/-- Default: no added structure. -/
def plain : D.Record (𝟭 D.View) where
  toAlbum := D.plainAlbum
  write {e σ τ} r d := by
    exact ⟨_, (Iso.eq_comp_inv _).mp (show _ ≫ _ = _ from rfl)⟩

namespace Record

variable {D O} (R : D.Record O)

def letter (r : Run e σ τ) : (R.bundle σ).obj ⟶ (R.bundle τ).slot [e] where
  app d := (R.write r d).choose
  naturality d d' h := by
    apply O.map_injective
    rw [O.map_comp, O.map_comp, ← cancel_mono (R.view τ [e] d').hom]
    have eq := fun x => (R.write r x).choose_spec
    rw [Category.assoc, eq, Album.see_map_assoc, D.map_press r h,
        Category.assoc (O.map _), Album.view_map, ← Category.assoc (O.map _), eq, Category.assoc]

def tap (r : Run e σ τ) : On [e] (R.bundle σ) (R.bundle τ) :=
  .of (QSlot.down _ (R.letter r) ((R.bundle τ).killed_cuts .refl))

lemma π_tap (r : Run e σ τ) :
    (R.bundle σ).π [e] ≫ (R.tap r).ar [e] .refl = R.letter r := by
  rw [tap, On.of_ar]
  exact QSlot.π_down ..

@[reassoc]
lemma tap_edge (r : Run e σ τ) (d) :
    O.map (((R.tap r).ar [e] .refl).app d) ≫ (R.view τ [e] d).hom =
      (R.view σ [e] d).hom ≫ D.key r d := by
  rw [← cancel_epi (O.map (((R.bundle σ).π [e]).app d)), Album.view_π_assoc,
    ← O.map_comp_assoc, ← NatTrans.comp_app, π_tap]
  exact (R.write r d).choose_spec

@[reassoc]
lemma tap_note (r : Run e σ τ) (p : T.scene.Covers F [e]) (d) :
    O.map (((R.tap r).ar F p).app d) ≫ (R.view τ F d).hom =
      (R.view σ F d).hom ≫ D.note r p d := by
  rw [← cancel_epi (O.map (((R.bundle σ).res p).app d)), Album.view_res_assoc,
    ← O.map_comp_assoc, ← NatTrans.comp_app, (R.tap r).res .refl p, NatTrans.comp_app,
    O.map_comp_assoc, Album.view_res,tap_edge_assoc,res_note]

abbrev deck : Deck T (o.axes T) A where
  v := R.bundle
  play := R.tap
  tri {_ _ _} t {_ _ υ} b {_ _ n} {F} {he} {hf} {hg} := by
    ext d
    apply O.map_injective
    rw [NatTrans.comp_app, O.map_comp, ← cancel_mono (R.view υ F d).hom,
      Category.assoc, tap_note, tap_note_assoc, tap_note, D.tri_note t b _ _ n _ _ hg]
  sq {_ _} p {_ _ _ υ} b b' {l} {m} {l'} {m'} {F} {_} {_} := by
    ext d
    apply O.map_injective
    rw [NatTrans.comp_app,NatTrans.comp_app,O.map_comp,O.map_comp,
      ← cancel_mono (R.view υ F d).hom]
    simp only [Category.assoc, tap_note, tap_note_assoc]
    rw [D.sq_note p b b' l m l' m']

@[reassoc]
lemma view_play (r : Run e σ τ) (p : T.scene.Covers F [e]) (d) :
    O.map (((R.deck.play r).ar F p).app d) ≫ (R.view τ F d).hom =
      (R.view σ F d).hom ≫ D.fold.map ((D.playOn r p).app _ _ (X.pitch_step o r d).le) :=
  R.tap_note ..

@[reassoc]
lemma view_play_edge (r : Run e σ τ) (d) :
    O.map (((R.deck.play r).ar [e] .refl).app d) ≫ (R.view τ [e] d).hom =
      (R.view σ [e] d).hom ≫ D.fold.map ((D.play r).app _ _ (X.pitch_step o r d).le) :=
  R.tap_edge ..

end Record

end Perf.Player
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
