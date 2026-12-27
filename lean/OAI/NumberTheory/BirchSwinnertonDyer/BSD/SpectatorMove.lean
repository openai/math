module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame

/-!
# Moving with spectators

A purely algebraic extension operation on wide morphisms between
ribbons, in peel coordinates. It suffices that entries of the
spectator map commute with the *source* core. No support condition
is needed for the morphism being extended! This saves carrying such
conditions while proving that ribbon moves are exterior.

From the extension theorem we get a convenient test criterion to
prove that two morphisms are related by spectator extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Knot

variable {R : Type*} [Ring R] {S T U : Subring R}
  {X X' X'' Y Y' Z Z' Z'' : Raw R}
  {K : Knot X Y Z} {K' : Knot X' Y' Z'} {K'' : Knot X'' Y' Z''}

/-- One-sided law: composing onward with a supported map on the left
factor does not require support of either incoming map. -/
theorem Tight.map_right (h : K'.Tight) (h' : K''.Tight)
    (hc : Cross S T U) (hx : X'.over S) (hy : Y'.over T)
    (f : X ⟶ X') (g : Y ⟶ Y') {f' : X' ⟶ X''} (hf : f'.over S) :
    K.map K' f g ≫ K'.map K'' f' (𝟙 _) = K.map K'' (f ≫ f') g := by
  rw [map,Category.assoc,Category.assoc,h.hom_map K'' hc hx _ hy.id]
  let m := mkron f'.matrix (1 : Matrix Y'.shape Y'.shape R)
  let F : standard R (X'.shape * Y'.shape) ⟶ standard R (X''.shape * Y'.shape) :=
    Raw.hom m (Matrix.mul_one _) (Matrix.one_mul _)
  have e : F ≫ grid (𝟙 X'') (𝟙 Y') = grid f' (𝟙 _) := by
    refine Proj.Hom.ext_matrix ?_
    dsimp [F,m]
    rw [hc.mul _ _ _ _ hf hy,f'.left_matrix,Matrix.mul_one]
  have e' : grid f g ≫ F = grid (f ≫ f') g := by
    have c : Cross ⊤ (Subring.center R) ⊤ := ⟨le_top,le_top,
      fun _ _ _ hy => Subring.mem_center_iff.mp hy _⟩
    refine Proj.Hom.ext_matrix ?_
    dsimp [F,m]
    rw [c.mul _ _ _ _ (fun _ _ => trivial),Matrix.one_mul]
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  rw [← e,Category.assoc,h'.grid_hom,reassoc_of% e']
  rfl

end BSD.Log.Knot

namespace BSD.P4.Ribbon.More
open Log P2

variable {C : Context} {X X' Y Y' : Ribbon} {D D' : C.R.Rect}

/-- Spectator map is suitable for extending a move from `X`. -/
def CanMove (_h : More C X D Y) (f : C.specs.obj D ⟶ C.specs.obj D') : Prop :=
  ∃ T, Cross (C.inBlock (X.axes C)) T ⊤ ∧ f.over T

theorem over_specs (h : More C X D Y) :
    (C.specs.obj D).over (C.inBlock D.live) := h.plain.valid.over

theorem canMove_id (h : More C X D Y) : h.CanMove (𝟙 _) :=
  ⟨_,⟨le_top,le_top,h.cross.commute⟩, h.over_specs.id⟩

theorem canMove_inc (h : More C X D Y) (h' : More C X' D' Y') (le : D ≤ D')
    (d : Disjoint (X.axes C) D'.live) : h.CanMove (Box.inc C.specs le) := by
  have b := h.plain.block.union h'.plain.block
  have x : C.Block (X.axes C) := ⟨h.src.finite,h.src.subset⟩
  refine ⟨_,⟨le_top,le_top,(x.cross b (h.disjoint.union_right d)).commute⟩,?_⟩
  intro i j
  refine C.R.palette.live.mono ?_ (C.specs_inc_over le i j)
  exact C.model.subset_spread _

variable {h : More C X D Y} {f : C.specs.obj D ⟶ C.specs.obj D'}

namespace CanMove
variable (c : h.CanMove f) (h' : More C X' D' Y')
include c h'

section Band
variable {v : Place ℚ} (m : (X.wide C).band v ⟶ (X'.wide C).band v)

theorem band : ∃ n, h.BMoves h' f m n := by
  obtain ⟨_,hc,hf⟩ := c
  let p : Wide.Band.Rep ((Y.wide C).band v) ((Y'.wide C).band v) := {
    Allows := m.Allows
    mono := fun hk => hk.mono
    exists_toll := m.fits
    app := fun hk hl => (X.peelB C D Y v _ _).map (X'.peelB C D' Y' v _ _) (m.app hk hl) f
    tr_app := by
      intro k k' k'' l l' l'' ak al hk hl
      rw [← h.laws.tr, (h.tightB ..).map_comp _ _ hc (h.src.over_B _ _ _)
        ((h.src.wide_over.band v).tr ak al) hf, Wide.Band.Hom.tr_app, Category.id_comp]
    app_tr := by
      intro k k' k'' l l' l'' hk hl ak al
      rw [← h'.laws.tr,(h'.tightB ..).map_right (h'.tightB ..) h'.cross (h'.src.over_B _ _ _)
        h'.over_specs _ _ ((h'.src.wide_over.band v).tr ak al), Wide.Band.Hom.app_tr]
  }
  exact ⟨p.hom, fun hk => p.allows hk, fun hk hl => (p.hom_app hk hl).symm⟩

theorem of_app (n : (Y.wide C).band v ⟶ (Y'.wide C).band v)
    (e : ∀ k l, ∃ i j, ∃ (a : m.Allows k i) (b : m.Allows j l) (c : n.Allows k i) (d : n.Allows j l),
      (X.peelB C D Y v k j).map (X'.peelB C D' Y' v i l) (m.app a b) f = n.app c d) :
    h.BMoves h' f m n := by
  obtain ⟨p,hp⟩ := c.band h' m
  have : p = n := by
    refine Wide.Band.Hom.ext p n (fun k l => ?_)
    obtain ⟨i,j,a,b,r,s,e⟩ := e k l
    exact ⟨i,j,hp.allows a,hp.allows b,r,s,(hp.app a b).symm.trans e⟩
  subst n
  exact hp

end Band

variable (m : X.wide C ⟶ X'.wide C)

theorem wide : ∃ n, h.Moves h' f m n := by
  choose p hp using fun v => c.band h' (m.localMap v)
  obtain ⟨_,hc,hf⟩ := c
  have move {a b} (ha : (X.wide C).High a) (hb : (X'.wide C).High b) (hab : m.Allows a b) :
      Wide.Intertwines p (h.high ha) (h'.high hb)
        ((X.peelE C D Y a).map (X'.peelE C D' Y' b) (m.onE ha hb hab) f) := by
    have w := m.intertwines ha hb hab
    refine ⟨fun v => (hp v).allows (hab v),fun v l' => ?_⟩
    obtain ⟨l,hl,e⟩ := w.test v l'
    refine ⟨l,(hp v).allows hl,?_⟩
    rw [← (hp v).app (hab v) hl, ← h.laws.read _ _ ha, ← h'.laws.read _ _ hb]
    rw [(h.tightB ..).map_comp _ _ hc (h.src.over_B _ _ _)
        (h.src.wide_over.read v l ha le_rfl) hf, e, Category.id_comp,
      (h'.tightE hb).map_right (h'.tightB ..) h'.cross (h'.src.over_E hb)
        h'.over_specs _ _ (h'.src.wide_over.read v l' hb le_rfl)]
  let n : Y.wide C ⟶ Y'.wide C := {
    localMap := p
    fee := m.fits.imp (fun _ hm v => (hp v).fits (hm v))
    preserves := by
      intro a ha
      obtain ⟨b,hb,hab,-⟩ := m.both_high m a
      exact ⟨b,h'.high hb,_,move (h.high_iff.mp ha) hb hab⟩
  }
  refine ⟨n,hp,?_⟩
  intro a b ha hb hab
  exact (move ha hb hab).unique (n.intertwines ..)

variable (n : Y.wide C ⟶ Y'.wide C)

/-- Section test criterion: it suffices to compare formulas at
selected pairs of endpoints with source as high as desired. -/
theorem of_onE (e : ∀ z, ∃ a b, ∃ (_ : z ≤ a)
    (ha : (X.wide C).High a) (hb : (X'.wide C).High b) (hm : m.Allows a b) (hn : n.Allows a b),
    (X.peelE C D Y a).map (X'.peelE C D' Y' b) (m.onE ha hb hm) f =
      n.onE (h.high ha) (h'.high hb) hn) : h.Moves h' f m n := by
  obtain ⟨p,hp⟩ := c.wide h' m
  have : p = n := by
    refine Wide.Hom.ext_E p n fun z => ?_
    obtain ⟨a,b,le,ha,hb,hm,hn,e⟩ := e z
    exact ⟨a,b,le,h.high ha,h'.high hb,hp.allows hm,hn,(hp.onE ha hb hm).symm.trans e⟩
  subst n
  exact hp

theorem of_local (v) (e : h.BMoves h' f (m.localMap v) (n.localMap v)) :
    h.Moves h' f m n := by
  obtain ⟨p,hp⟩ := c.wide h' m
  have : p = n := Wide.Hom.ext_local p n v ((hp.band v).unique e)
  subst n
  exact hp

end CanMove

theorem moves_id (h : More C X D Y) : h.Moves h (𝟙 _) (𝟙 _) (𝟙 _) := by
  refine h.canMove_id.of_onE h _ _ fun z => ?_
  obtain ⟨a,ha,hza⟩ := (X.wide C).exists_high_ge z
  exact ⟨a,a,hza,ha,ha,.id _ le_rfl,.id _ le_rfl,by simp [(h.tightE ha).map_id]⟩

theorem src_block (h : More C X D Y) : C.Block (X.axes C) :=
  ⟨h.src.finite,h.src.subset⟩

variable {X'' Y'' : Ribbon} {D'' : C.R.Rect} {f' : C.specs.obj D' ⟶ C.specs.obj D''}

namespace BMoves
variable {v : Place ℚ}
  {m : (X.wide C).band v ⟶ (X'.wide C).band v}
  {m' : (X'.wide C).band v ⟶ (X''.wide C).band v}
  {n : (Y.wide C).band v ⟶ (Y'.wide C).band v}
  {n' : (Y'.wide C).band v ⟶ (Y''.wide C).band v}

theorem comp {h' : More C X' D' Y'} {h'' : More C X'' D'' Y''}
    (w : h.BMoves h' f m n) (w' : h'.BMoves h'' f' m' n')
    (c : h.CanMove (f ≫ f')) (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C)))
    (of' : f'.over (C.inBlock (D'.live ∪ D''.live)))
    (d : Disjoint (X.axes C ∪ X'.axes C) (D'.live ∪ D''.live)) :
    h.BMoves h'' (f ≫ f') (m ≫ m') (n ≫ n') := by
  refine c.of_app h'' _ _ fun k l => ?_
  obtain ⟨x,a⟩ := m.low k
  obtain ⟨i,a'⟩ := m'.low x
  obtain ⟨y,b'⟩ := m'.high l
  obtain ⟨j,b⟩ := m.high y
  refine ⟨i,j,a.comp a',b.comp b',
    (w.allows a).comp (w'.allows a'),(w.allows b).comp (w'.allows b'),?_⟩
  rw [← Wide.Band.Hom.app_app a b a' b', ← Wide.Band.Hom.app_app
      (w.allows a) (w.allows b) (w'.allows a') (w'.allows b'),
    ← w.app a b,← w'.app a' b']
  exact ((h'.tightB v x y).map_comp _ _
    ((h.src_block.union h'.src_block).cross (h'.plain.block.union h''.plain.block) d)
    (fun i j => C.inBlock_mono Set.subset_union_right (h'.src.over_B v x y i j))
    (om.app a b) of').symm

theorem comp_same {h' : More C X' D Y'} {h'' : More C X'' D Y''}
    (w : h.BMoves h' (𝟙 _) m n) (w' : h'.BMoves h'' (𝟙 _) m' n')
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C))) :
    h.BMoves h'' (𝟙 _) (m ≫ m') (n ≫ n') := by
  rw [← Category.id_comp (𝟙 _)]
  exact w.comp w' (by simpa using h.canMove_id) om
    (by rw [Set.union_self]; exact h.over_specs.id) (h.crossed h')

end BMoves

namespace Moves
variable {m : X.wide C ⟶ X'.wide C} {m' : X'.wide C ⟶ X''.wide C}
  {n : Y.wide C ⟶ Y'.wide C} {n' : Y'.wide C ⟶ Y''.wide C}

theorem comp {h' : More C X' D' Y'} {h'' : More C X'' D'' Y''}
    (w : h.Moves h' f m n) (w' : h'.Moves h'' f' m' n')
    (c : h.CanMove (f ≫ f')) (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C)))
    (of' : f'.over (C.inBlock (D'.live ∪ D''.live)))
    (d : Disjoint (X.axes C ∪ X'.axes C) (D'.live ∪ D''.live)) :
    h.Moves h'' (f ≫ f') (m ≫ m') (n ≫ n') :=
  c.of_local _ _ _ .two ((w.band .two).comp (w'.band _) c (om.localMap _) of' d)

theorem comp_same {h' : More C X' D Y'} {h'' : More C X'' D Y''}
    (w : h.Moves h' (𝟙 _) m n) (w' : h'.Moves h'' (𝟙 _) m' n')
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C))) :
    h.Moves h'' (𝟙 _) (m ≫ m') (n ≫ n') :=
  h.canMove_id.of_local _ _ _ .two ((w.band .two).comp_same (w'.band _) (om.localMap _))

end Moves
end BSD.P4.Ribbon.More

end OAI.NumberTheory.BirchSwinnertonDyer
