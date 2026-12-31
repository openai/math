module

public import OAI.NumberTheory.Langlands.EN.Patchbay
public import OAI.NumberTheory.Langlands.EN.GeoUL.Stream

/-!
# Label track category

Horizontal track category PC with paths. Lift arrays of micro arrows to tracks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open scoped Ac
open Arrows.Scene.Windows

variable {I : Type} {F : LabelFamily I} {s : ULScale I} (B : Patchbay F s) (M : I → Type)
variable [Env]

abbrev MarkMor (X Y : B.C) := ∀ i, M i → Mor (B.src X i) (B.src Y i)

variable [SortTheorem] [UltraResults]

abbrev tracks := B.L.tracks B.S M

@[implicit_reducible] def PC : Ac := (B.tracks M).cat

/-- Constant inclusion. -/
@[implicit_reducible] def const : AF B.S.W.HC (B.PC M) := (B.tracks M).const

/-- Path evaluation. -/
@[implicit_reducible] def path (p : ∀ i, M i) : AF (B.PC M) B.S.W.HC := (B.tracks M).path p

theorem path_const (p : ∀ i, M i) (X : B.S.W.HC) :
    B.path M p (B.const M X) = X := rfl

theorem path_map_const (p : ∀ i, M i) {X Y : B.S.W.HC} (f : Mor X Y) :
    (B.path M p).map ((B.const M).map f) = f :=
  (B.tracks M).path_map_const p f

theorem path_ext {X Y : B.PC M} {f g : Mor X Y}
    (h : ∀ p, (B.path M p).map f = (B.path M p).map g) : f = g :=
  (B.tracks M).mor_ext h

theorem path_reflects {X Y : B.PC M} (f : Mor X Y)
    (h : ∀ p, ((B.path M p).map f).IsIso) : f.IsIso :=
  (B.tracks M).reflects f h

theorem path_units {X : B.PC M} (f : Mor X X)
    (h : ∀ p, IsUnit ((B.path M p).map f)) : IsUnit f :=
  (Mor.isUnit_iff _).mpr (B.path_reflects M f fun p => (Mor.isUnit_iff _).mp (h p))

/-- Cable terminal in tracks. -/
abbrev port (X : B.C) := B.const M (B.tgt X)

variable (X Y Z : B.C) [PatchTheorem]

theorem arrow_lift (f : B.MarkMor M X Y) :
    (B.tracks M).Arrow fun p => B.lift X Y (fun i => f i (p i)) := by
  rw [B.L.tracks_arrow_iff B.S X.tgt Y.tgt]
  intro h
  exact ⟨fun i m => ((B.Ss i).view _ ((X.src i).prod (Y.src i))
      ((B.first h i).graphSb ((B.mic h i).map (f i m)))).state,
    fun p => B.rep_graph_lift X Y h (fun i => f i (p i))⟩

theorem exists_load :
    ∃ T : B.MarkMor M X Y →+ Mor (B.port M X) (B.port M Y), ∀ p f,
      (B.path M p).map (T f) = B.lift X Y (fun i => f i (p i)) := by
  let t (f) : Mor (B.port M X) (B.port M Y) :=
    (B.tracks M).mkMor _ (B.arrow_lift M X Y f)
  have eval (p f) : (B.path M p).map (t f) = B.lift X Y (fun i => f i (p i)) :=
    (B.tracks M).path_map_mkMor ..
  have add (f g) : t (f + g) = t f + t g := by
    apply B.path_ext M
    intro p
    rw [AF.map_add, eval, eval, eval]
    exact B.lift_add X Y (fun i => f i (p i)) _
  exact ⟨.mk' t add, eval⟩

/-- Lift arrays of horizontal arrows to tracks. -/
def load : B.MarkMor M X Y →+ Mor (B.port M X) (B.port M Y) :=
  (B.exists_load M X Y).choose

theorem path_load (p : ∀ i, M i) (f) :
    (B.path M p).map (B.load M X Y f) = B.lift X Y (fun i => f i (p i)) :=
  (B.exists_load M X Y).choose_spec p f

theorem load_const (f : B.ArrayMor X Y) :
    B.load M X Y (fun i _ => f i) = (B.const M).map (B.lift X Y f) := by
  apply B.path_ext M
  intro p
  rw [path_load, path_map_const]

theorem load_add (f g : B.MarkMor M X Y) :
    B.load M X Y (fun i m => f i m + g i m) = B.load M X Y f + B.load M X Y g :=
  map_add _ f g

theorem load_aid :
    B.load M X X (fun _ _ => aid _) = aid _ := by
  apply B.path_ext M
  intro p
  rw [path_load, lift_aid, AF.map_aid]
  rfl

theorem load_seq (f g) :
    B.load M X Z (fun i m => f i m ≫ₐ g i m) =
      B.load M X Y f ≫ₐ B.load M Y Z g := by
  apply B.path_ext M
  intro p
  rw [AF.map_seq, path_load, path_load, path_load]
  exact B.lift_seq X Y Z _ _

theorem load_congr {f g : B.MarkMor M X Y} (q : ∀ᶠ i in F.U.f, ∀ m, f i m = g i m) :
    B.load M X Y f = B.load M X Y g := by
  apply B.path_ext M
  intro p
  rw [path_load, path_load]
  exact B.lift_congr X Y (q.mono fun i h => h (p i))

def loadEnd : B.MarkMor M X X →+* Mor (B.port M X) (B.port M X) where
  toAddMonoidHom := B.load M X X
  map_one' := B.load_aid M X
  map_mul' f g := B.load_seq M X X X g f

theorem loadEnd_apply (f) : B.loadEnd M X f = B.load M X X f := rfl

end OAI.NumberTheory.Langlands.EN.Patchbay
