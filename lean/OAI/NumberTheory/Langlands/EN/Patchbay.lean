module

public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.ALab.Cable.LabelTransfer
public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows.Step.Rescale

/-!
# Horizontal ultralimits

Here `Patchbay`: setup bundling choices of sockets and geometries,
and interface for ultralimit on horizontal arrows. `PatchTheorem`
is the transfer theorem (Prop).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open scoped Ac Topology
open ALab Filter Arrows.Scene.Windows

variable {I : Type} {F : LabelFamily I} {s : ULScale I}

/-- Setup for horizontal ultralimits. -/
structure Patchbay (F : LabelFamily I) (s : ULScale I) where
  Gs : (i : I) → Geo (F.K i)
  G : Geo F.kit
  L : GeoUL F.lens s Gs G
  Ss : ∀ i, Socket (Gs i)
  S : Socket G
  [mic_control : ∀ i, Control (Gs i)]
  [mic_split : ∀ i, Split (Gs i)]
  [mac_control : Control G]
  [mac_split : Split G]

namespace Patchbay

attribute [instance] mic_control mic_split mac_control mac_split

variable (B : Patchbay F s)

/-- Cable type (wires attached to replica). -/
abbrev C := Cable F (fun i => (B.Ss i).plan) B.S.plan

/-- Default wires. -/
@[implicit_reducible] def cable (R : Replica F) : B.C where
  rep := R
  src i := (B.Ss i).wire _
  tgt := B.S.wire _

variable [Env]

/-- Macro window evaluation at width `h`. -/
abbrev mac (h : ℝ) := B.S.W.eval h

/-- Micro window evaluation at width scaled from `h`. -/
abbrev mic (h : ℝ) (i : I) := (B.Ss i).W.eval (h * s.T i)

/-- Macro row evaluation. -/
abbrev last (h : ℝ) := B.S.W.dual h

/-- Micro row evaluation. -/
abbrev first (h : ℝ) (i : I) := (B.Ss i).W.dual (h * s.T i)

/-- Source box. -/
abbrev src (X : B.C) (i : I) := (B.Ss i).box (X.src i)

/-- Target box. -/
abbrev tgt (X : B.C) := B.S.box X.tgt

/-- Horizontal arrow family. -/
abbrev ArrayMor (X Y : B.C) := ∀ i, Mor (B.src X i) (B.src Y i)

/-- Transfer relation for subobjects by state ultralimit. -/
def Rep (h : ℝ) (X : B.C)
    (u : ∀ i, Sb (B.mic h i (B.src X i))) (v : Sb (B.mac h (B.tgt X))) : Prop :=
  B.L.Rep (fun i => ((B.Ss i).view _ (X.src i) (u i)).state)
    (B.S.view _ X.tgt v).state

structure Live : Prop where
  uniq {h X u v w} (p : B.Rep h X u v) (q : B.Rep h X u w) : v = w
  exists_transfer (h : ℝ) :
    ∃ T : Cable.Transfer F (B.first h) (B.last h),
      ∀ (X : B.C) u, B.Rep h X u (T.sub X u)
  cross {a b t : ℝ} {X us vs u v}
      (pu : B.Rep a X us u) (pv : B.Rep b X vs v)
      (p : ∀ i, (B.Ss i).W.Cross (a * s.T i) (b * s.T i) (t * s.T i) (us i) (vs i)) :
    B.S.W.Cross a b t u v
  lim_len {h X u v} (p : B.Rep h X u v) :
    Tendsto (fun i => (len _).sb (u i) / s.L i) F.U.f (𝓝 ((len _).sb v))

end Patchbay

/-- Horizontal transfer theorem. -/
class PatchTheorem : Prop where
  live [Env] {I : Type} {F : LabelFamily I} {s : ULScale I} (B : Patchbay F s) : B.Live

namespace Patchbay

variable (B : Patchbay F s) [Env] [PatchTheorem]

theorem live : B.Live := PatchTheorem.live B

section Rep

variable {B} {h : ℝ} {X : B.C} {u : ∀ i, Sb (B.mic h i (B.src X i))}
  {v w : Sb (B.mac h (B.tgt X))}

theorem Rep.uniq (p : B.Rep h X u v) (q : B.Rep h X u w) : v = w :=
  B.live.uniq p q

theorem Rep.lim_len (p : B.Rep h X u v) :
    Tendsto (fun i => (len _).sb (u i) / s.L i) F.U.f (𝓝 ((len _).sb v)) :=
  B.live.lim_len p

omit [PatchTheorem] in
theorem Rep.congr (p : B.Rep h X u v)
    {u' : ∀ i, Sb (B.mic h i (B.src X i))}
    (q : ∀ᶠ i in F.U.f, u i = u' i) : B.Rep h X u' v := by
  apply GeoUL.RepAt.congr p
  exact q.mono fun i hi => congrArg (fun x => ((B.Ss i).view _ (X.src i) x).state) hi

end Rep

/-- Transfer on subobjects and arrows, at a given width. -/
def transfer (h : ℝ) : Cable.Transfer F (B.first h) (B.last h) :=
  (B.live.exists_transfer h).choose

theorem rep_sub (h : ℝ) (X : B.C) (u) :
    B.Rep h X u ((B.transfer h).sub X u) :=
  (B.live.exists_transfer h).choose_spec X u

theorem Rep.sub_eq {B : Patchbay F s} {h : ℝ} {X : B.C} {u v} (p : B.Rep h X u v) :
    (B.transfer h).sub X u = v :=
  (B.rep_sub h X u).uniq p

theorem rep_bot (h : ℝ) (X : B.C) : B.Rep h X (fun _ => ⊥) ⊥ := by
  simpa only [Cable.Transfer.bot] using B.rep_sub h X (fun _ => ⊥)

theorem rep_top (h : ℝ) (X : B.C) : B.Rep h X (fun _ => ⊤) ⊤ := by
  simpa only [Cable.Transfer.top] using B.rep_sub h X (fun _ => ⊤)

variable (X Y Z : B.C)

theorem rep_graph (h : ℝ) (f) :
    B.Rep h (X.prod Y)
      (fun i => (B.first h i).graphSb (f i))
      ((B.last h).graphSb ((B.transfer h).map X Y f)) := by
  rw [← (B.transfer h).graph_map]
  apply B.rep_sub

private theorem horizontal (f : B.ArrayMor X Y) :
    B.S.W.Horizontal (fun h => (B.transfer h).map X Y (fun i => (B.mic h i).map (f i))) := by
  intro a b t q
  refine B.live.cross (B.rep_graph X Y a _) (B.rep_graph X Y b _) fun i => ?_
  exact (B.Ss i).W.horizontal (f i) (q.scale s i)

theorem exists_lift :
    ∃ T : B.ArrayMor X Y →+ Mor (B.tgt X) (B.tgt Y), ∀ h f,
      (B.mac h).map (T f) = (B.transfer h).map X Y (fun i => (B.mic h i).map (f i)) := by
  let t (f : B.ArrayMor X Y) : Mor (B.tgt X) (B.tgt Y) :=
    B.S.W.mkMor _ (B.horizontal X Y f)
  have eval (h) (f : B.ArrayMor X Y) :
      (B.mac h).map (t f) = (B.transfer h).map X Y (fun i => (B.mic h i).map (f i)) :=
    B.S.W.eval_map_mkMor ..
  have add (f g : B.ArrayMor X Y) : t (f + g) = t f + t g := by
    apply B.S.W.mor_ext
    intro h
    rw [AF.map_add, eval, eval, eval, ← (B.transfer h).map_add]
    exact congrArg _ (funext fun i => AF.map_add _ (f i) (g i))
  exact ⟨.mk' t add, eval⟩

/-- Lift horizontal arrows. -/
def lift : B.ArrayMor X Y →+ Mor (B.tgt X) (B.tgt Y) :=
  (B.exists_lift X Y).choose

theorem eval_lift (h : ℝ) (f) :
    (B.mac h).map (B.lift X Y f) =
      (B.transfer h).map X Y (fun i => (B.mic h i).map (f i)) :=
  (B.exists_lift X Y).choose_spec h f

theorem rep_graph_lift (h : ℝ) (f : B.ArrayMor X Y) :
    B.Rep h (X.prod Y)
      (fun i => (B.first h i).graphSb ((B.mic h i).map (f i)))
      ((B.last h).graphSb ((B.mac h).map (B.lift X Y f))) := by
  rw [eval_lift]
  apply B.rep_graph

theorem lift_add (f g : B.ArrayMor X Y) :
    B.lift X Y (fun i => f i + g i) = B.lift X Y f + B.lift X Y g :=
  map_add _ f g

theorem lift_aid : B.lift X X (fun _ => aid _) = aid _ := by
  apply B.S.W.mor_ext
  intro h
  simp only [B.eval_lift, AF.map_aid]
  exact (B.transfer h).map_aid X

theorem lift_seq (f g) :
    B.lift X Z (fun i => f i ≫ₐ g i) = B.lift X Y f ≫ₐ B.lift Y Z g := by
  apply B.S.W.mor_ext
  intro h
  simp only [B.eval_lift, AF.map_seq]
  exact (B.transfer h).map_seq X Y Z _ _

theorem lift_congr {f g : B.ArrayMor X Y} (p : ∀ᶠ i in F.U.f, f i = g i) :
    B.lift X Y f = B.lift X Y g := by
  apply B.S.W.mor_ext
  intro h
  refine (B.last h).graphSb_le_graphSb.mp (le_of_eq ?_)
  refine (B.rep_graph_lift X Y h f).uniq ((B.rep_graph_lift X Y h g).congr ?_)
  filter_upwards [p] with i hi
  rw [hi]

theorem lift_boxExact (f) :
    B.lift X Y (fun i => (B.Ss i).boxExact (Y.src i) (X.src i) (f i)) =
      B.S.boxExact Y.tgt X.tgt (Y.rep.limitHom X.rep f) := by
  apply B.S.W.mor_ext
  intro h
  rw [B.eval_lift]
  simp only [Socket.boxExact_def, mic, eval_map_inc]
  exact (B.transfer h).map_exact X Y f

theorem lift_exact (R T : Replica F) (f) :
    B.lift (B.cable R) (B.cable T) (fun i => (B.Ss i).exact (f i)) =
      B.S.exact (T.limitHom R f) :=
  B.lift_boxExact (B.cable R) (B.cable T) f

theorem rep_range (h : ℝ) (f) :
    B.Rep h Y (fun i => ((B.mic h i).map (f i)).range)
      ((B.mac h).map (B.lift X Y f)).range := by
  rw [B.eval_lift, ← Cable.Transfer.range]
  apply B.rep_sub

theorem rep_ker (h : ℝ) (f) :
    B.Rep h X (fun i => ((B.mic h i).map (f i)).ker)
      ((B.mac h).map (B.lift X Y f)).ker := by
  rw [B.eval_lift, ← Cable.Transfer.ker]
  apply B.rep_sub

def liftEnd : B.ArrayMor X X →+* Mor (B.tgt X) (B.tgt X) where
  toAddMonoidHom := B.lift X X
  map_one' := B.lift_aid X
  map_mul' f g := B.lift_seq X X X g f

theorem liftEnd_apply (f) : B.liftEnd X f = B.lift X X f := rfl

variable {B} {h : ℝ} {X Y}

theorem Rep.push {u v} (p : B.Rep h X u v) (Y : B.C) (f) :
    B.Rep h Y (fun i => ((B.mic h i).map (f i)).push (u i))
      (((B.mac h).map (B.lift X Y f)).push v) := by
  rw [← p.sub_eq, B.eval_lift, ← Cable.Transfer.push]
  apply B.rep_sub

theorem Rep.pull {u v} (p : B.Rep h Y u v) (X : B.C) (f) :
    B.Rep h X (fun i => ((B.mic h i).map (f i)).pull (u i))
      (((B.mac h).map (B.lift X Y f)).pull v) := by
  rw [← p.sub_eq, B.eval_lift, ← Cable.Transfer.pull]
  apply B.rep_sub

end Patchbay

end OAI.NumberTheory.Langlands.EN
