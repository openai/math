module

public import OAI.CategoryTheory.Langlands.GPMap
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows.Step.Rescale
public import OAI.NumberTheory.Langlands.EN.GeoUL.RepAt.Fixed

/-!
# Fixed-label horizontal ultralimits

In the `fixedLens` variant of `Patchbay`, there is no need for cables:
we use a common row category (and the transfer theorem thus uses
`GPMap` directly).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open scoped Ac Topology
open Arrows.Scene.Windows Filter

variable {I : Type} {U : UFrame I} {s : ULScale I}

structure FixedBay (U : UFrame I) (s : ULScale I) where
  Gs : I → Geo finiteKit
  G : Geo finiteKit
  L : GeoUL U.fixedLens s Gs G
  [mic_control : ∀ i, Control (Gs i)]
  [mic_split : ∀ i, Split (Gs i)]
  [mac_control : Control G]
  [mac_split : Split G]

namespace FixedBay

open CategoryTheory.Langlands

attribute [instance] mic_control mic_split mac_control mac_split

variable (B : FixedBay U s)

abbrev S := B.G.socket
abbrev Ss (i) := (B.Gs i).socket
abbrev Row := B.S.plan.rows

/-- Row of a finite cell. -/
abbrev slot (A : Type) [Finite A] [AddCommGroup A] : B.Row :=
  (B.S.wireFor A).row

variable [Env]

abbrev tgt := B.S.W.inc
abbrev src (i) := (B.Ss i).W.inc
abbrev mac (h) := B.S.W.eval h
abbrev mic (h) (i) := (B.Ss i).W.eval (h * s.T i)

abbrev first (h : ℝ) (i) : AF B.Row (B.Ss i).W.D := (B.Ss i).W.dual (h * s.T i)
abbrev last (h) := B.S.W.dual h

structure Transfer where
  atWidth (h) : GPMap (B.first h) (B.last h)
  rep_view (h) {A : ALab finiteKit} (w : B.S.plan.Wire A)
      (u : ∀ i, Sb (B.first h i w.row)) :
    B.L.Rep (fun i => ((B.Ss i).view _ w (u i)).state)
      (B.S.view _ w ((atWidth h).sub u)).state
  sub_drop {a b t} (q : Step a b t) {X : B.Row}
      (u : ∀ i, Sb (B.first a i X)) :
    (atWidth b).sub (fun i => (B.Ss i).W.drop _ _ (t * s.T i) (u i)) =
      B.S.W.drop a b t ((atWidth a).sub u)
  len (h) {X : B.Row} (u : ∀ i, Sb (B.first h i X)) :
    Tendsto (fun i => (len _).sb (u i) / s.L i) U.f (𝓝 ((len _).sb ((atWidth h).sub u)))

end FixedBay

class FixedBayTheorem : Prop where
  exists_transfer [Env] {I : Type} {U : UFrame I} {s : ULScale I} (B : FixedBay U s) :
    Nonempty B.Transfer

namespace FixedBay

variable (B : FixedBay U s) [Env]

abbrev ArraySub (h : ℝ) (X : B.Row) := ∀ i, Sb (B.first h i X)
abbrev ArrayMor (X Y : B.Row) := ∀ i, Mor (B.src i X) (B.src i Y)

variable [FixedBayTheorem]

def transfer : B.Transfer := (FixedBayTheorem.exists_transfer B).some

abbrev atWidth (h) := B.transfer.atWidth h

section Sub

variable (h : ℝ) (X : B.Row)

/-- Lift predicate arrays. -/
def sub (u : B.ArraySub h X) : Sb (B.last h X) :=
  (B.atWidth h).sub u

theorem sub_bot : B.sub h X (fun _ => ⊥) = ⊥ :=
  (B.atWidth h).bot _

theorem sub_top : B.sub h X (fun _ => ⊤) = ⊤ :=
  (B.atWidth h).top _

theorem sub_inf (u v) :
    B.sub h X (fun i => u i ⊓ v i) = B.sub h X u ⊓ B.sub h X v :=
  (B.atWidth h).inf _ _

theorem sub_sup (u v) :
    B.sub h X (fun i => u i ⊔ v i) = B.sub h X u ⊔ B.sub h X v :=
  (B.atWidth h).sup _ _

theorem sub_mono {u v : B.ArraySub h X} (p : ∀ i, u i ≤ v i) :
    B.sub h X u ≤ B.sub h X v := by
  rw [← inf_eq_left, ← sub_inf]
  exact congrArg _ (funext fun i => inf_eq_left.mpr (p i))

theorem lim_len (u : B.ArraySub h X) :
    Tendsto (fun i => (len _).sb (u i) / s.L i) U.f (𝓝 ((len _).sb (B.sub h X u))) :=
  B.transfer.len h u

theorem sub_drop {a b t} (q : Step a b t) (u : B.ArraySub a X) :
    B.sub b X (fun i => (B.Ss i).W.drop _ _ (t * s.T i) (u i)) =
      B.S.W.drop a b t (B.sub a X u) :=
  B.transfer.sub_drop q u

theorem sub_cross {a b t} (q : Step a b t)
    (u : B.ArraySub a X) (v : B.ArraySub b X)
    (p : ∀ i, (B.Ss i).W.Cross _ _ (t * s.T i) (u i) (v i)) :
    B.S.W.Cross a b t (B.sub a X u) (B.sub b X v) := by
  rw [← B.S.W.drop_le q, ← B.sub_drop X q]
  apply B.sub_mono
  intro i
  exact ((B.Ss i).W.drop_le (q.scale s i)).mpr (p i)

theorem rep_scan (A : Type) [Finite A] [AddCommGroup A] (u : B.ArraySub h (B.slot A)) :
    B.L.Rep (fun i => ((B.Ss i).scan _ A (u i)).state)
      (B.S.scan _ A (B.sub h _ u)).state :=
  B.transfer.rep_view h (B.S.wireFor A) u

end Sub

variable (X Y Z : B.Row)

private theorem horizontal (f : B.ArrayMor X Y) :
    B.S.W.Horizontal (fun h => (B.atWidth h).map (fun i => (B.mic h i).map (f i))) := by
  intro a b t q
  dsimp only
  rw [← (B.atWidth a).sub_graph, ← (B.atWidth b).sub_graph]
  apply B.sub_cross _ q
  intro i
  exact (B.Ss i).W.horizontal (f i) (q.scale s i)

theorem exists_lift :
    ∃ T : B.ArrayMor X Y →+ Mor (B.tgt X) (B.tgt Y), ∀ h f,
      (B.mac h).map (T f) = (B.atWidth h).map (fun i => (B.mic h i).map (f i)) := by
  let t (f : B.ArrayMor X Y) : Mor (B.tgt X) (B.tgt Y) :=
    B.S.W.mkMor _ (B.horizontal X Y f)
  have eval (h) (f : B.ArrayMor X Y) :
      (B.mac h).map (t f) = (B.atWidth h).map (fun i => (B.mic h i).map (f i)) :=
    B.S.W.eval_map_mkMor ..
  have add (f g : B.ArrayMor X Y) : t (f + g) = t f + t g := by
    apply B.S.W.mor_ext
    intro h
    rw [AF.map_add, eval, eval, eval, ← (B.atWidth h).map_add]
    exact congrArg _ (funext fun i => AF.map_add _ (f i) (g i))
  exact ⟨.mk' t add, eval⟩

/-- Lift horizontal arrows. -/
def lift : B.ArrayMor X Y →+ Mor (B.tgt X) (B.tgt Y) :=
  (B.exists_lift X Y).choose

theorem eval_lift (h : ℝ) (f) :
    (B.mac h).map (B.lift X Y f) =
      (B.atWidth h).map (fun i => (B.mic h i).map (f i)) :=
  (B.exists_lift X Y).choose_spec h f

theorem lift_add (f g : B.ArrayMor X Y) :
    B.lift X Y (fun i => f i + g i) = B.lift X Y f + B.lift X Y g :=
  map_add _ f g

theorem lift_aid : B.lift X X (fun _ => aid _) = aid _ := by
  apply B.S.W.mor_ext
  intro h
  simp only [B.eval_lift, AF.map_aid]
  exact (B.atWidth h).map_aid X

theorem lift_seq (f g) :
    B.lift X Z (fun i => f i ≫ₐ g i) = B.lift X Y f ≫ₐ B.lift Y Z g := by
  apply B.S.W.mor_ext
  intro h
  simp only [B.eval_lift, AF.map_seq]
  exact (B.atWidth h).map_seq _ _

def liftEnd : B.ArrayMor X X →+* Mor (B.tgt X) (B.tgt X) where
  toAddMonoidHom := B.lift X X
  map_one' := B.lift_aid X
  map_mul' f g := B.lift_seq X X X g f

theorem liftEnd_apply (f) : B.liftEnd X f = B.lift X X f := rfl

theorem lift_inc (f : Mor X Y) :
    B.lift X Y (fun i => (B.src i).map f) = B.tgt.map f := by
  apply B.S.W.mor_ext
  intro h
  rw [B.eval_lift]
  simp only [tgt, mic, src, eval_map_inc]
  exact (B.atWidth h).map_gen f

theorem lift_castMap {A D : Type} [Finite A] [Finite D]
    [AddCommGroup A] [AddCommGroup D] (f : D →+ A) :
    B.lift (B.slot A) (B.slot D) (fun i => (B.Ss i).castMap f) = B.S.castMap f := by
  simp only [Socket.castMap_def]
  exact B.lift_inc (B.slot A) (B.slot D) ((B.S.wireFor D).exact (B.S.wireFor A) ⟨f, trivial⟩)

theorem sub_range (h : ℝ) (f : B.ArrayMor X Y) :
    B.sub h Y (fun i => ((B.mic h i).map (f i)).range) =
      ((B.mac h).map (B.lift X Y f)).range := by
  rw [eval_lift]
  exact (B.atWidth h).range _

theorem sub_ker (h : ℝ) (f : B.ArrayMor X Y) :
    B.sub h X (fun i => ((B.mic h i).map (f i)).ker) =
      ((B.mac h).map (B.lift X Y f)).ker := by
  rw [eval_lift]
  exact (B.atWidth h).ker _

theorem sub_push (h : ℝ) (f : B.ArrayMor X Y) (u : B.ArraySub h X) :
    B.sub h Y (fun i => ((B.mic h i).map (f i)).push (u i)) =
      ((B.mac h).map (B.lift X Y f)).push (B.sub h X u) := by
  rw [eval_lift]
  exact (B.atWidth h).push _ _

theorem sub_pull (h : ℝ) (f : B.ArrayMor X Y) (u : B.ArraySub h Y) :
    B.sub h X (fun i => ((B.mic h i).map (f i)).pull (u i)) =
      ((B.mac h).map (B.lift X Y f)).pull (B.sub h Y u) := by
  rw [eval_lift]
  exact (B.atWidth h).pull _ _

end FixedBay

end OAI.NumberTheory.Langlands.EN
