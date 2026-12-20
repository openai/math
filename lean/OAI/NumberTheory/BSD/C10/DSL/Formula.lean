module
public import OAI.NumberTheory.BSD.C10.Sec.Engine
public import OAI.NumberTheory.BSD.C10.DSL.Squares
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Tensor] {X Y Z : C.Obj}

/-- Right-extending a cut on spectator tensor. -/
def Cut.incR (Z : C.Obj) (U : (X ⊗ₒ Y).Cut) : (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (X.assoc Y Z).hom.map (U ⊗ₛ ⊤)

/-- Insert spectator across an arrow to a pair:
`X E ⟶ Y Z E ⟶ Y E Z`. -/
def Hom.passR (f : X ⟶ₒ Y ⊗ₒ Z) (E : C.Obj) : X ⊗ₒ E ⟶ₒ Y ⊗ₒ E ⊗ₒ Z :=
  Y.id ⊗ₕ (Z.braid E).hom ∘ₒ (Y.assoc Z E).hom ∘ₒ f ⊗ₕ E.id

/-- Pullback through an arrow to a pair, taking a cylinder in the detached
right factor. -/
def Hom.pullR (f : X ⟶ₒ Y ⊗ₒ Z) {E : C.Obj} (U : (Y ⊗ₒ E).Cut) : (X ⊗ₒ E).Cut :=
  (f.passR E).comap (U.incR Z)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
variable {X Y Z : P.External}

def Hom.passR (f : X ⟶ₓ Y ⊗ₓ Z) (E : P.External) : X ⊗ₓ E ⟶ₓ Y ⊗ₓ E ⊗ₓ Z :=
  Y.id ⊗ₕₓ (Z.braid E).hom ∘ₓ (Y.assoc Z E).hom ∘ₓ f ⊗ₕₓ E.id

@[simp, extproj] theorem Hom.passR_fin (f : X ⟶ₓ Y ⊗ₓ Z) (E : P.External) (i) :
    (f.passR E).fin i = (f.fin i).passR (E.fin i) := rfl

@[simp, extproj] theorem Hom.passR_lim (f : X ⟶ₓ Y ⊗ₓ Z) (E : P.External) :
    (f.passR E).lim = f.lim.passR E.lim := rfl

variable [P.Exact]

def Cut.incR (Z : P.External) (U : (X ⊗ₓ Y).Cut) : (X ⊗ₓ Y ⊗ₓ Z).Cut :=
  (X.assoc Y Z).hom.map (U ⊗ₛₓ ⊤)

@[simp, extproj] theorem Cut.incR_fin (Z : P.External) (U : (X ⊗ₓ Y).Cut) (i) :
    (U.incR Z).fin i = (U.fin i).incR (Z.fin i) := rfl

@[simp, extproj] theorem Cut.incR_lim (Z : P.External) (U : (X ⊗ₓ Y).Cut) :
    (U.incR Z).lim = U.lim.incR Z.lim := rfl

def Hom.pullR (f : X ⟶ₓ Y ⊗ₓ Z) {E : P.External} (U : (Y ⊗ₓ E).Cut) : (X ⊗ₓ E).Cut :=
  (f.passR E).comap (U.incR Z)

@[simp, extproj] theorem Hom.pullR_fin (f : X ⟶ₓ Y ⊗ₓ Z) {E : P.External}
    (U : (Y ⊗ₓ E).Cut) (i) :
    (f.pullR U).fin i = (f.fin i).pullR (U.fin i) := rfl

@[simp, extproj] theorem Hom.pullR_lim (f : X ⟶ₓ Y ⊗ₓ Z) {E : P.External}
    (U : (Y ⊗ₓ E).Cut) :
    (f.pullR U).lim = f.lim.pullR U.lim := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10
namespace Engine
variable (e : Engine) {c d z : Cfg} {p : Pack palette}

section
variable (f : Face c d p) (x : Exit p)

/-- With spectator E, collect the exit object on the far right. -/
def exitR (E : e.P.External) :
    e.sec d ⊗ₓ E ⟶ₓ e.sec c ⊗ₓ E ⊗ₓ e.out x :=
  (e.exit f x).passR E

def exitRFin (i : Ind) (E : e.C.Obj) :
    (e.sec d).fin i ⊗ₒ E ⟶ₒ (e.sec c).fin i ⊗ₒ E ⊗ₒ (e.out x).fin i :=
  ((e.exit f x).fin i).passR E

def exitRLim (E : e.L.Obj) :
    (e.sec d).lim ⊗ₒ E ⟶ₒ (e.sec c).lim ⊗ₒ E ⊗ₒ (e.out x).lim :=
  (e.exit f x).lim.passR E

@[simp, extproj] theorem exitR_fin (E : e.P.External) (i : Ind) :
    (e.exitR f x E).fin i = e.exitRFin f x i (E.fin i) := rfl

@[simp, extproj] theorem exitR_lim (E : e.P.External) :
    (e.exitR f x E).lim = e.exitRLim f x E.lim := rfl

def pullCut {E : e.P.External} (U : (e.sec c ⊗ₓ E).Cut) : (e.sec d ⊗ₓ E).Cut :=
  (e.exitR f x E).comap (U.incR (e.out x))

def pullFin (i : Ind) {E : e.C.Obj} (U : ((e.sec c).fin i ⊗ₒ E).Cut) :
    ((e.sec d).fin i ⊗ₒ E).Cut :=
  (e.exitRFin f x i E).comap (U.incR ((e.out x).fin i))

/-- Pull a (spectator) cut back along an exit, taking cylinder on exit factor. -/
def pull {E : e.L.Obj} (U : ((e.sec c).lim ⊗ₒ E).Cut) :
    ((e.sec d).lim ⊗ₒ E).Cut :=
  (e.exitRLim f x E).comap (U.incR (e.out x).lim)

@[simp, extproj] theorem pullCut_fin {E : e.P.External} (U : (e.sec c ⊗ₓ E).Cut) (i : Ind) :
    (e.pullCut f x U).fin i = e.pullFin f x i (U.fin i) := rfl

@[simp, extproj] theorem pullCut_lim {E : e.P.External} (U : (e.sec c ⊗ₓ E).Cut) :
    (e.pullCut f x U).lim = e.pull f x U.lim := rfl

end

def renameR (f : c.Iso d) (E : e.P.External) :
    e.sec c ⊗ₓ E ≅ₓ e.sec d ⊗ₓ E :=
  (e.rename f).tens (.refl E)

def splitR (b : Block c d z) (E : e.P.External) :
    e.sec d ⊗ₓ E ≅ₓ (e.sec c ⊗ₓ E) ⊗ₓ e.sec z :=
  let A := e.sec c
  let Z := e.sec z
  let h := (e.split b).tens (.refl E)
  let k := (External.Iso.refl A).tens (Z.braid E)
  ((h.trans (A.assoc Z E)).trans k).trans (A.assoc E Z).symm

theorem splitR_hom (b : Block c d z) (E : e.P.External) :
    (e.splitR b E).hom = (External.assoc _ _ _).symm.hom ∘ₓ (e.split b).hom.passR E := rfl

end Engine

namespace Formula

/-- Candidate semantics: a family of cuts in all contexts reached from c.
Only the valid families (below) are formulas. -/
abbrev Values (e : Engine) (c : Cfg) (E : e.P.External) :=
  ∀ d : Cfg, c.Hom d → (e.sec d ⊗ₓ E).Cut

section
variable {e : Engine} {c d : Cfg} {p : Pack palette} {E : e.P.External}
variable (f : Face c d p) (x : Exit p)

/-- Exit-image semantics. Any square may be used to compute the image. -/
def IsExitMap (t : Values e d E) (s : Values e c (E ⊗ₓ e.out x)) : Prop :=
  ∀ {c' d' : Cfg} {f' : Face c' d' p} {g h}, f.Sq f' g h →
    s c' g = (e.exitR f' x E).map (t d' h)

/-- Exit-preimage semantics. -/
def IsExitComap (t : Values e c (E ⊗ₓ e.out x)) (s : Values e d E) : Prop :=
  ∀ {c' d' : Cfg} {f' : Face c' d' p} {g h}, f.Sq f' g h →
    s d' h = (e.exitR f' x E).comap (t c' g)

end

/-- Syntax, presented as a validity predicate on semantic families. -/
inductive Valid {e : Engine} :
    ∀ {c : Cfg} {E : e.P.External}, Values e c E → Prop
  | top {c E} : Valid (⊤ : Values e c E)
  | bot {c E} : Valid (⊥ : Values e c E)
  | inf {c E} {t s : Values e c E} : Valid t → Valid s → Valid (t ⊓ s)
  | sup {c E} {t s : Values e c E} : Valid t → Valid s → Valid (t ⊔ s)
  | map {c E F} (f : E ⟶ₓ F) {t : Values e c E} :
      Valid t → Valid (fun d g => ((e.sec d).id ⊗ₕₓ f).map (t d g))
  | comap {c E F} (f : E ⟶ₓ F) {t : Values e c F} :
      Valid t → Valid (fun d g => ((e.sec d).id ⊗ₕₓ f).comap (t d g))
  | cyl {c E} (F : e.P.External) {t : Values e c E} :
      Valid t → Valid (fun d g => (t d g).incR F)
  | exitMap {c d p E} (f : Face c d p) (x : Exit p) {t : Values e d E} {s} :
      IsExitMap f x t s → Valid t → Valid s
  | exitComap {c d p E} (f : Face c d p) (x : Exit p) {t} {s : Values e d E} :
      IsExitComap f x t s → Valid t → Valid s

theorem Valid.tr {e : Engine} {c d : Cfg} {E : e.P.External}
    {t : Values e c E} (vt : Valid t) (g : c.Hom d) :
    Valid (fun _ h => t _ (g.trans h)) := by
  induction vt generalizing d with
  | top => exact .top
  | bot => exact .bot
  | inf _ _ ih ig => exact .inf (ih g) (ig g)
  | sup _ _ ih ig => exact .sup (ih g) (ig g)
  | map f _ ih => exact .map f (ih g)
  | comap f _ ih => exact .comap f (ih g)
  | cyl F _ ih => exact .cyl F (ih g)
  | exitMap f x spec _ ih =>
    exact .exitMap (f.push g) x
      (fun sq => spec ((f.push_sq g).trans sq)) (ih (f.pushHom g))
  | exitComap f x spec _ ih =>
    exact .exitComap (f.pullBack g) x
      (fun sq => spec ((f.pull_sq g).trans sq)) (ih (f.pullHom g))

theorem Valid.const (e : Engine) (c : Cfg) {E : e.P.External} (U : E.Cut) :
    Valid (fun d (_ : c.Hom d) => (⊤ : (e.sec d).Cut) ⊗ₛₓ U) := by
  have h : (fun d (_ : c.Hom d) => (⊤ : (e.sec d).Cut) ⊗ₛₓ U) =
      (fun d (_ : c.Hom d) => ((e.sec d).id ⊗ₕₓ U.incl).map ⊤) := by
    funext d _
    ext i : 1
    dsimp only [extproj]
    rw [Obj.Hom.map_top, Obj.Hom.range_tens, Obj.Hom.range_id, Obj.Cut.range_incl]
  rw [h]
  exact Valid.map U.incl (Valid.top (e := e) (c := c))

end Formula

/-- A unary formula in a base configuration and spectator object,
denoting a cut in the section tensor the spectator in every extension.
We store it extensionally by these evaluations. -/
structure Formula (e : Engine) (c : Cfg) (E : e.P.External) where
  values : Formula.Values e c E
  valid : Formula.Valid values

namespace Formula
variable {e : Engine} {c d z : Cfg} {p : Pack palette} {E F : e.P.External}

/-- Evaluate a formula in context given by the config homomorphism. -/
def eval (t : Formula e c E) (g : c.Hom d) : (e.sec d ⊗ₓ E).Cut := t.values d g

theorem values_injective : Function.Injective (@values e c E) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl
  rfl

@[ext] theorem ext {t s : Formula e c E}
    (h : ∀ {d} (g : c.Hom d), t.eval g = s.eval g) : t = s :=
  values_injective (funext fun _ => funext fun g => h g)

instance : Max (Formula e c E) :=
  ⟨fun t s => ⟨_, .sup t.valid s.valid⟩⟩

instance : Min (Formula e c E) :=
  ⟨fun t s => ⟨_, .inf t.valid s.valid⟩⟩

instance : LE (Formula e c E) :=
  ⟨fun t s => ∀ ⦃d⦄ (g : c.Hom d), t.eval g ≤ s.eval g⟩

instance : LT (Formula e c E) :=
  ⟨fun t s => t ≤ s ∧ ¬ s ≤ t⟩

instance : Lattice (Formula e c E) :=
  Function.Injective.lattice _ values_injective Iff.rfl lt_iff_le_not_ge
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (Formula e c E) where
  top := ⟨_, .top⟩
  bot := ⟨_, .bot⟩
  le_top _ _ _ := le_top
  bot_le _ _ _ := bot_le

theorem le_def {t s : Formula e c E} :
    t ≤ s ↔ ∀ ⦃d⦄ (g : c.Hom d), t.eval g ≤ s.eval g := Iff.rfl

section
variable (g : c.Hom d)

theorem eval_mono : Monotone (fun t : Formula e c E => t.eval g) := fun _ _ h => h g

@[simp] theorem eval_top : (⊤ : Formula e c E).eval g = ⊤ := rfl
@[simp] theorem eval_bot : (⊥ : Formula e c E).eval g = ⊥ := rfl

@[simp] theorem eval_inf (t s : Formula e c E) :
    (t ⊓ s).eval g = t.eval g ⊓ s.eval g := rfl

@[simp] theorem eval_sup (t s : Formula e c E) :
    (t ⊔ s).eval g = t.eval g ⊔ s.eval g := rfl

def evalHom : BoundedLatticeHom (Formula e c E) (e.sec d ⊗ₓ E).Cut where
  toFun t := t.eval g
  map_sup' := eval_sup g
  map_inf' := eval_inf g
  map_top' := eval_top g
  map_bot' := eval_bot g

@[simp] theorem evalHom_apply (t : Formula e c E) : evalHom g t = t.eval g := rfl

@[simp] theorem eval_finset_sup {ι : Type*} (s : Finset ι) (t : ι → Formula e c E) :
    (s.sup t).eval g = s.sup (fun i => (t i).eval g) :=
  map_finset_sup (evalHom g) s t

@[simp] theorem eval_finset_inf {ι : Type*} (s : Finset ι) (t : ι → Formula e c E) :
    (s.inf t).eval g = s.inf (fun i => (t i).eval g) :=
  map_finset_inf (evalHom g) s t

end

/-- Transport (strengthen context). -/
def tr (f : c.Hom d) (t : Formula e c E) : Formula e d E :=
  ⟨_, t.valid.tr f⟩

@[simp] theorem eval_tr (f : c.Hom d) (t : Formula e c E) (g : d.Hom z) :
    (t.tr f).eval g = t.eval (f.trans g) := rfl

@[simp] theorem tr_id (t : Formula e c E) : t.tr c.id = t := rfl

@[simp] theorem tr_tr (f : c.Hom d) (g : d.Hom z) (t : Formula e c E) :
    (t.tr f).tr g = t.tr (f.trans g) := rfl

section
variable (f : c.Hom d)

theorem tr_mono : Monotone (tr (e := e) (E := E) f) :=
  fun _ _ h _ g => h (f.trans g)

@[simp] theorem tr_top : (⊤ : Formula e c E).tr f = ⊤ := rfl
@[simp] theorem tr_bot : (⊥ : Formula e c E).tr f = ⊥ := rfl

@[simp] theorem tr_inf (t s : Formula e c E) :
    (t ⊓ s).tr f = t.tr f ⊓ s.tr f := rfl

@[simp] theorem tr_sup (t s : Formula e c E) :
    (t ⊔ s).tr f = t.tr f ⊔ s.tr f := rfl

def trHom : BoundedLatticeHom (Formula e c E) (Formula e d E) where
  toFun := tr f
  map_sup' := tr_sup f
  map_inf' := tr_inf f
  map_top' := tr_top f
  map_bot' := tr_bot f

@[simp] theorem trHom_apply (t : Formula e c E) : trHom f t = t.tr f := rfl

end

/-- Map by a spectator arrow. -/
def map (f : E ⟶ₓ F) (t : Formula e c E) : Formula e c F :=
  ⟨_, t.valid.map f⟩

/-- Inverse image by a spectator arrow. -/
def comap (f : E ⟶ₓ F) (t : Formula e c F) : Formula e c E :=
  ⟨_, t.valid.comap f⟩

/-- Add a spectator on the right. -/
def cyl (F : e.P.External) (t : Formula e c E) : Formula e c (E ⊗ₓ F) :=
  ⟨_, t.valid.cyl F⟩

/-- Impose only on the spectator. -/
def const (e : Engine) (c : Cfg) {E : e.P.External} (U : E.Cut) : Formula e c E :=
  ⟨_, .const e c U⟩

@[simp] theorem eval_map (f : E ⟶ₓ F) (t : Formula e c E) (g : c.Hom d) :
    (t.map f).eval g = ((e.sec d).id ⊗ₕₓ f).map (t.eval g) := rfl

@[simp] theorem eval_comap (f : E ⟶ₓ F) (t : Formula e c F) (g : c.Hom d) :
    (t.comap f).eval g = ((e.sec d).id ⊗ₕₓ f).comap (t.eval g) := rfl

@[simp] theorem eval_cyl (F : e.P.External) (t : Formula e c E) (g : c.Hom d) :
    (t.cyl F).eval g = (t.eval g).incR F := rfl

@[simp] theorem eval_const (U : E.Cut) (g : c.Hom d) :
    (const e c U).eval g = (⊤ : (e.sec d).Cut) ⊗ₛₓ U := rfl

theorem tr_map (f : E ⟶ₓ F) (t : Formula e c E) (g : c.Hom d) :
    (t.map f).tr g = (t.tr g).map f := rfl

theorem tr_comap (f : E ⟶ₓ F) (t : Formula e c F) (g : c.Hom d) :
    (t.comap f).tr g = (t.tr g).comap f := rfl

theorem tr_cyl (F : e.P.External) (t : Formula e c E) (g : c.Hom d) :
    (t.cyl F).tr g = (t.tr g).cyl F := rfl

theorem tr_const (U : E.Cut) (g : c.Hom d) :
    (const e c U).tr g = const e d U := rfl

section

variable (f : Face c d p) (x : Exit p)

/- Exit-related operations are specified semantically by the square condition.
When the engine laws hold we'll prove existence (so that the choice satisfies
the specification). -/

/-- Formal image along an exit. -/
def exitMap (t : Formula e d E) : Formula e c (E ⊗ₓ e.out x) :=
  Classical.epsilon fun s => IsExitMap f x t.values s.values

/-- Formal preimage along an exit. -/
def exitComap (t : Formula e c (E ⊗ₓ e.out x)) : Formula e d E :=
  Classical.epsilon fun s => IsExitComap f x t.values s.values

/-- Impose a formula under an exit. -/
def exitPull (t : Formula e c E) : Formula e d E :=
  (t.cyl (e.out x)).exitComap f x

end

end Formula
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
variable {u : Ultrafilter ι} {s : ι → ℝ} (h : P.Ultra u s)
variable {X Y : P.External} (f : X.lim ⟶ₒ Y.lim)

/-- Lift a limiting graph to external relation. -/
def graphLift : (X ×ₓ Y).Cut :=
  .ofLim h f.graph

theorem graphLift_lim : (graphLift h f).lim = f.graph := rfl

def graphLiftFst : (graphLift h f).sub ⟶ₓ X :=
  (X.fst Y) ∘ₓ (graphLift h f).incl

def graphLiftSnd : (graphLift h f).sub ⟶ₓ Y :=
  (X.snd Y) ∘ₓ (graphLift h f).incl

theorem graphLiftFst_lim_bijective : Function.Bijective (graphLiftFst h f).lim := by
  constructor
  · rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨x',y'⟩,hx'⟩ e
    change x = x' at e
    obtain rfl := e
    have e' : y = y' :=
      (Obj.Hom.mem_graph.mp hx).symm.trans (Obj.Hom.mem_graph.mp hx')
    cases e'
    rfl
  · exact fun x => ⟨⟨(x, f x), f.graph_mem x⟩, rfl⟩

theorem graphLiftSnd_lim_eq :
    (graphLiftSnd h f).lim = f ∘ₒ (graphLiftFst h f).lim :=
  Obj.Hom.ext fun p => (Obj.Hom.mem_graph.mp p.2).symm

theorem id_tens_graphLiftSnd_lim [D.Tensor] (Z : D.Obj) :
    Z.id ⊗ₕ (graphLiftSnd h f).lim =
      Z.id ⊗ₕ f ∘ₒ Z.id ⊗ₕ (graphLiftFst h f).lim := by
  rw [Obj.Hom.tens_comp_tens, Obj.Hom.id_comp, graphLiftSnd_lim_eq]

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Formula
variable {e : Engine} {c d : Cfg} {E F : e.P.External} (f : E.lim ⟶ₒ F.lim)

/-- Map by a limiting arrow, by graph representatives.
If Lean cannot infer F from f, use the named argument. -/
def mapLim (t : Formula e c E) : Formula e c F :=
  (t.comap (External.graphLiftFst e.ultra f)).map (External.graphLiftSnd e.ultra f)

/-- Preimage by a limiting arrow, by graph representatives. -/
def comapLim (t : Formula e c F) : Formula e c E :=
  (t.comap (External.graphLiftSnd e.ultra f)).map (External.graphLiftFst e.ultra f)

@[simp] theorem lim_eval_mapLim (t : Formula e c E) (g : c.Hom d) :
    ((t.mapLim f).eval g).lim = ((e.sec d).lim.id ⊗ₕ f).map (t.eval g).lim := by
  dsimp only [mapLim, eval_map, eval_comap, extproj]
  rw [External.id_tens_graphLiftSnd_lim, Obj.Hom.comp_map, Obj.Hom.map_comap_of_surjective]
  exact Obj.Hom.tens_surjective Function.surjective_id
    (External.graphLiftFst_lim_bijective ..).surjective

@[simp] theorem lim_eval_comapLim (t : Formula e c F) (g : c.Hom d) :
    ((t.comapLim f).eval g).lim = ((e.sec d).lim.id ⊗ₕ f).comap (t.eval g).lim := by
  dsimp only [comapLim, eval_map, eval_comap, extproj]
  rw [External.id_tens_graphLiftSnd_lim, Obj.Hom.comp_comap, Obj.Hom.map_comap_of_surjective]
  exact Obj.Hom.tens_surjective Function.surjective_id
    (External.graphLiftFst_lim_bijective ..).surjective

theorem tr_mapLim (t : Formula e c E) (g : c.Hom d) :
    (t.mapLim f).tr g = (t.tr g).mapLim f := rfl

theorem tr_comapLim (t : Formula e c F) (g : c.Hom d) :
    (t.comapLim f).tr g = (t.tr g).comapLim f := rfl

end OAI.NumberTheory.BSD.C10.Formula
