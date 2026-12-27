module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Basic

/-!
# Single-block phase input

`Perf.Glow` : a Sat endomorphism on each live edge restriction at the specified
fuel, in arbitrary coefficient realization. `Glow.Lawful` asks for the triangle and commuting
laws on forests.

`Perf.Player` packages realization and glow for one voice.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000

namespace Perf

variable (X : Perf C T v u) (o : Voice)
section
variable {P : Type*} [Category.{0} P] [Preadditive P]
variable (p : (X.W o).Paint P) {F F' : List (Edge ℝ)}

abbrev raw (w) (F) := WX.Paint.origin (X.W o) w (X.cuts (o.axes T) F)

abbrev cell (w) (F) := p.slot w (X.cuts (o.axes T) F)

variable {w : (X.W o).α → Wrd (X.W o).I}

lemma floor_pa (hw : (X.W o).Valid w) : Floor (X.W o) (p.pa w) := by
  rw [p.pa_def]
  let K := (CategoryTheory.Functor.whiskeringRight (Chart (X.W o).I) _ _).obj p.obs
  have : PreservesFiniteLimits K := ⟨fun _ _ _ => by unfold K; infer_instance⟩
  have : PreservesFiniteColimits K := ⟨fun _ _ _ => by unfold K; infer_instance⟩
  exact Floor.map (D := Chart (X.W o).I ⥤ Obj (X.W o).vp) (floor_station hw) K

lemma restr_raw (hw : (X.W o).Valid w) (r : T.scene.Covers F F') :
    QSlot.Restr ((X.W o).XG (.clear _) w) (X.cuts (o.axes T) F') (X.cuts (o.axes T) F) :=
  (floor_station hw).restr X o r

lemma restr_pa (hw : (X.W o).Valid w) (r : T.scene.Covers F F') :
    QSlot.Restr (p.pa w) (X.cuts (o.axes T) F') (X.cuts (o.axes T) F) :=
  (X.floor_pa o p hw).restr X o r

/-- Phase endomorphism on each live edge. -/
structure Glow where
  edge {e : Edge ℝ} (l : Live (o.axes T) e) {w : _} (hw : (X.W o).Valid w) :
    Sat (X.cell o p w [e]) (X.cell o p w [e]) (X.fuel o l)

namespace Glow

variable {X o p} (G : X.Glow o p)

/-- Phase endomorphism, on a list covering the edge. -/
def descend (l : Live (o.axes T) e) (hw : (X.W o).Valid w) (r : T.scene.Covers F [e]) :
    Sat (X.cell o p w F) (X.cell o p w F) (X.fuel o l) :=
  (G.edge l hw).descend (X.restr_pa o p hw r) (X.restr_pa o p hw r)

structure Lawful : Prop where
  /-- Centrality wrt changed integral wires. -/
  central {F : List (Edge ℝ)} (lit : Lit (o.axes T) F) (fr : Forest F)
    {e : Edge ℝ} (l : Live (o.axes T) e) (r : T.scene.Covers F [e])
    {w w' : _} (hw : (X.W o).Valid w) (hw' : (X.W o).Valid w')
    {d} (f : Sat (X.raw o w F) (X.raw o w' F) d) :
    (G.descend l hw r).comp (p.push f) =
      ((p.push f).comp (G.descend l hw' r)).relax (add_comm ..).le
  /-- Two phases commute. -/
  swap {F : List (Edge ℝ)} (lit : Lit (o.axes T) F) (fr : Forest F)
    {e e' : Edge ℝ} (l : Live (o.axes T) e) (l' : Live (o.axes T) e')
    (r : T.scene.Covers F [e]) (r' : T.scene.Covers F [e'])
    {w : _} (hw : (X.W o).Valid w) :
    (G.descend l hw r).comp (G.descend l' hw r') =
      ((G.descend l' hw r').comp (G.descend l hw r)).relax (add_comm ..).le
  /-- Phase triangle law. -/
  tri {F : List (Edge ℝ)} (lit : Lit (o.axes T) F) (fr : Forest F)
    {x y z : ℝ} (a : Live (o.axes T) (x,y)) (b : Live (o.axes T) (y,z))
    (c : Live (o.axes T) (x,z))
    (r : T.scene.Covers F [(x,y)]) (s : T.scene.Covers F [(y,z)])
    (t : T.scene.Covers F [(x,z)]) {w : _} (hw : (X.W o).Valid w) :
    ((G.descend a hw r).comp (G.descend b hw s)).relax
        (le_add_of_nonneg_right (X.fuel_nonneg o c)) =
      (G.descend c hw t).relax (le_add_of_nonneg_left
        (add_nonneg (X.fuel_nonneg o a) (X.fuel_nonneg o b)))

lemma descend_self (l : Live (o.axes T) e) (hw : (X.W o).Valid w) (r) :
    G.descend (F := [e]) l hw r = G.edge l hw :=
  Sat.descend_self ..

variable (X o p) in
/-- Trivial phase. -/
def dim : X.Glow o p where
  edge l _ _ := (Sat.id _).relax (X.fuel_nonneg o l)

lemma dim_descend (l : Live (o.axes T) e) (hw : (X.W o).Valid w) (r : T.scene.Covers F [e]) :
    (dim X o p).descend l hw r = (Sat.id _).relax (X.fuel_nonneg o l) := by
  unfold descend
  simp only [dim]
  rw [Sat.descend_relax, Sat.descend_id]

lemma dim_lawful : (dim X o p).Lawful where
  central := by
    intros; rw [dim_descend, dim_descend, Sat.relax_comp_left, Sat.id_comp,
      Sat.relax_comp_right, Sat.comp_id]; rfl
  swap := by intros; rw [dim_descend, dim_descend, Sat.relax_comp, Sat.relax_comp]; rfl
  tri := by intros; rw [dim_descend, dim_descend, dim_descend, Sat.relax_comp, Sat.comp_id]; rfl

end Glow
end

universe k

structure Player where
  P : Type k
  [cat : Category.{0} P]
  [add : Preadditive P]
  paint : (X.W o).Paint P
  glow : X.Glow o paint
  lawful : glow.Lawful

namespace Player

attribute [instance] cat add

variable {X o} (D : X.Player o)
variable {F G : List (Edge ℝ)} {σ τ : State T (o.axes T)}

/-- Physical sheaf. -/
abbrev model (σ) := D.paint.pa (X.word σ)

/-- Physical sheaf-slot. -/
abbrev stave (σ) (F) := X.cell o D.paint (X.word σ) F

lemma floor (σ) : Floor (X.W o) (D.model σ) :=
  X.floor_pa o _ (X.valid_word o σ)

lemma restr (σ) (r : T.scene.Covers F G) :
    QSlot.Restr (D.model σ) (X.cuts (o.axes T) G) (X.cuts (o.axes T) F) :=
  X.restr_pa o _ (X.valid_word o σ) r

lemma pm (σ) : IsPMat (X.W o).rays (D.model σ) :=
  D.paint.isPMat (X.valid_word o σ)

lemma regular (σ) (f : Forest F) : QSlot.Regular (D.model σ) (X.cuts (o.axes T) F) :=
  (D.floor σ).regular X o f

lemma stavePM (σ) (f : Forest F) : IsPMat (X.W o).rays (D.stave σ F) :=
  D.paint.trayPM (X.blank_tray o σ f)

abbrev π (σ F) : D.model σ ⟶ D.stave σ F :=
  QSlot.π ..

abbrev res (σ) (r : T.scene.Covers F G) : D.stave σ G ⟶ D.stave σ F :=
  QSlot.res _ _ _ (D.restr σ r)

/-- Transaction from the integral stave. -/
abbrev txn (σ F) :
    Txn D.paint.obs (TMap.id _) (X.stave o σ F) (D.stave σ F) :=
  D.paint.txn _ _

abbrev push {a} (f : Sat (X.stave o σ F) (X.stave o τ G) a) :
    Sat (D.stave σ F) (D.stave τ G) a :=
  D.paint.push f

lemma rel {a} (f : Sat (X.stave o σ F) (X.stave o τ G) a) :
    (D.txn σ F).Rel (D.txn τ G) f (D.push f) :=
  D.paint.rel f

abbrev phase (σ) (l : Live (o.axes T) e) :
    Sat (D.stave σ [e]) (D.stave σ [e]) (X.fuel o l) :=
  D.glow.edge l (X.valid_word o σ)

variable (X o) in
/-- Player with trivial phase. -/
def silent {P : Type*} [Category.{0} P] [Preadditive P] (p : (X.W o).Paint P) :
    X.Player o where
  P := P
  paint := p
  glow := .dim ..
  lawful := Glow.dim_lawful

end Player
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
