module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Sounding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame

/-!
# Whole ports

Tame families of models on a wide system, and their constituent maps
in Panel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4 Wide Depth P3.Vol CategoryTheory Panel
open scoped ENNReal

variable {I J V : Type} {T : Profile I} {h : V → ℝ} {s : Sea T h}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {x : Caps s} {k l k' l' : Cut T}

open Laurent
variable {X Z : Sounding C s}

/-- The Laurent model on a sounding. -/
structure Buoy (X : Sounding C s) where
  coords : ∀ i, (X.wide i).Coords
  model : ∀ i, Model (coords i) (s.s i) 0
  tame : Model.Tame (tameSys C) h T model

namespace Buoy
variable (M : Buoy X)

abbrev reindex (e : J → I) : Buoy (X.reindex e) :=
  ⟨_,_,M.tame.reindex e⟩

abbrev coordsAt (v : s.Channel) (i : I) := (M.coords i).band (v i)

theorem tame_coordsAt (v : s.Channel) :
    Band.Coords.Tame (tameSys C) T (M.coordsAt v) :=
  M.tame.coords.band (s.place v).moderate

abbrev Y := Panel.of T _ M.tame.Y.format

/-- Local streams, uniform family. -/
abbrev areas : Panel C (T.reindex (Sigma.fst (β := s.Place))) :=
  .of _ _ ((M.tame.obj.reindex Sigma.fst).band s.small.joint).LA.format

abbrev L := M.areas.sigma s.small.natCard

abbrev area (v : s.Channel) := M.areas.select v

def proj : M.L ⟶ M.Y :=
  enter _ (called_drop M.tame.proj M.tame.mH (fun i => (M.model i).proj_drop))

theorem proj_mat (i) : M.proj.mat i = (M.model i).proj.mat := rfl

/-- All-place expansion. -/
def expand (hx : X.High x) : X.E x ⟶ M.L :=
  enter _ (called_left (M.tame.coords.expandAll s.small x.small hx))

theorem expand_mat (hx : X.High x) (i) :
    (M.expand hx).mat i = ((M.coords i).expandAll (s.s i) (hx i)).mat := rfl

@[reassoc] theorem expand_proj (hx : X.High x) :
    M.expand hx ≫ M.proj = 0 := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,expand_mat,proj_mat,zero_lit, ← DSeq.mat_comp,lit_eq]
  exact (M.model i).expand_proj (hx i) (x.covers i)

/-- Mask at the prescribed poles. -/
abbrev canvas (x : Caps s) : M.L ⟶ M.L :=
  M.L.mask (fun i w => - x.pick i w.1 ≤ w.2)

@[reassoc] theorem expand_canvas (hx : X.High x) :
    M.expand hx ≫ M.canvas x = M.expand hx := by
  apply comp_mask_eq.mpr
  rintro i ⟨v,w⟩ z
  rw [expand_mat]
  have hc := (M.coords i).expandAll_σπ (s.s i) (hx i) v
  have e := DSeq.ent_congr hc w z
  rw [DSeq.comp_σπ_apply] at e
  intro ne
  refine (M.coords i).expand_allows v (hx i) (k := - x.pick i v) (by simp) (y := w) (x := z) ?_ le_rfl
  rw [← e]
  exact ne
/-! Local maps and prefixes -/

def Past (l : Cut T) : Prop := ∀ i, (M.model i).H ≤ l i

variable (v : s.Channel)

abbrev wire : M.area v ⟶ M.L :=
  M.areas.wire s.small.natCard v

abbrev tap : M.L ⟶ M.area v :=
  M.areas.tap s.small.natCard v

def project : M.area v ⟶ M.Y := M.wire v ≫ M.proj

theorem project_mat (i) :
    (M.project v).mat i =
    (DSeq.σι ((X.wide i).areas (s.s i)) (v i) ≫ (M.model i).proj).mat := rfl

@[reassoc] theorem pref_project (hl : M.Past l) :
    (M.area v).pref l ≫ M.project v ≫ M.Y.pref l = M.project v ≫ M.Y.pref l := by
  apply mask_comp_eq.mpr
  intro i y w
  rw [pref,comp_mask]
  split
  next hy =>
    rw [project,comp_mat, wire, wire_mat, proj_mat, Mat.inj_comp_apply]
    intro e
    exact lt_of_not_ge fun h => not_le.mpr hy ((M.model i).proj_allows (hl i) e h)
  · simp

/-- Expansion at one place. -/
def ex (hx : X.High x) : X.E x ⟶ M.area v :=
  M.expand hx ≫ M.tap v

theorem ex_mat (hx : X.High x) (i) :
    (M.ex v hx).mat i = ((M.coords i).expand (v i) (hx i)).mat :=
  congrArg DSeq.Hom.mat ((M.coords i).expandAll_σπ (s.s i) (hx i) (v i))

/-- Inclusion by band coordinates. -/
def raw (k l) : X.B v k l ⟶ M.area v :=
  enter _ (called_left ((M.tame_coordsAt v).incl k.moderate l.moderate))

def take (k l) : M.area v ⟶ X.B v k l :=
  enter _ (called_right ((M.tame_coordsAt v).proj k.moderate l.moderate))

theorem raw_mat (k l i) :
    (M.raw v k l).mat i = ((M.coordsAt v i).incl (k i) (l i)).mat := rfl
theorem take_mat (k l i) :
    (M.take v k l).mat i = ((M.coordsAt v i).proj (k i) (l i)).mat := rfl

@[reassoc] theorem raw_take (k l) :
    M.raw v k l ≫ M.take v k l = 𝟙 _ := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,raw_mat,take_mat,← DSeq.mat_comp,Band.Coords.incl_proj,id_lit]

@[reassoc] theorem pref_take (k l : Cut T) :
    (M.area v).pref l ≫ M.take v k l = M.take v k l := by
  refine mask_comp_eq.mpr (fun i y w => ?_)
  rw [take_mat]
  exact fun h => ((M.coordsAt v i).proj_mid h).2

@[reassoc] theorem take_raw (k l) :
    M.take v k l ≫ M.raw v k l = (M.area v).tail k ≫ (M.area v).pref l := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,take_mat,raw_mat,← DSeq.mat_comp,Band.Coords.proj_incl]
  rw [tail,pref,mask_mask,mask_lit]
  rfl

@[reassoc] theorem ex_take (hx : X.High x)
    (hk : ∀ i, (k i : ℝ) ≤ -x.pole i (v i)) (l) :
    M.ex v hx ≫ M.take v k l = X.read v l hx hk := by
  refine lit_ext (fun i => ?_)
  rw [comp_mat,ex_mat,take_mat, ← DSeq.mat_comp,
    (M.coords i).expand_proj (v i) (hx i) (hk i)]
  rfl

@[reassoc] theorem ex_tail (hx : X.High x) (hk : ∀ i, (k i : ℝ) ≤ -x.pole i (v i)) :
    M.ex v hx ≫ (M.area v).tail k = M.ex v hx := by
  refine comp_mask_eq.mpr (fun i y w => ?_)
  rw [ex_mat]
  exact fun e => (M.coords i).expand_allows (v i) (hx i) (hk i) e le_rfl

@[reassoc] theorem read_raw (hx : X.High x) (hk : ∀ i, (k i : ℝ) ≤ -x.pole i (v i)) (l) :
    X.read v l hx hk ≫ M.raw v k l = M.ex v hx ≫ (M.area v).pref l := by
  rw [← ex_take,Category.assoc,take_raw,M.ex_tail_assoc _ hx hk]


/-! Boundary to the prefix. We specify the bottom by pole
and the top by depth. -/

def boundary (p j : Cut T) : X.B v (-p) j ⟶ M.Y :=
  M.raw v _ _ ≫ M.project v ≫ M.Y.pref j

/-- Full expansion–projection at infinity. -/
def spread (hx : X.High x) : X.E x ⟶ M.Y :=
  M.ex s.arch hx ≫ M.project s.arch

@[reassoc] lemma read_boundary (hx : X.High x) (h : M.Past l) :
    X.readA hx l ≫ M.boundary s.arch x.a l =
    M.spread hx ≫ M.Y.pref l := by
  rw [spread,Category.assoc,boundary, Sounding.readA,read_raw_assoc,
    M.pref_project _ h]

end Buoy

/-! Betti calibration on arch Laurent stream -/

namespace Glass
variable {B : Type} (G : Glass B X Z) (M : Buoy X) (N : Buoy Z)

def polar (b : B) : M.area s.arch ⟶ N.area s.arch :=
  enter _ (called_drop
    ((G.tame b).laurent (M.tame_coordsAt _) (N.tame_coordsAt _) (.one T) (G.fits b))
    (.const _ 0) (fun i => (G.fits b i).laurent_drop _ _))

theorem polar_mat (b i) :
    (G.polar M N b).mat i =
    ((G.beta b i).laurent (M.coordsAt s.arch i) (N.coordsAt s.arch i)).mat := rfl

end Glass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
