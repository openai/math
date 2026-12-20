module

public import OAI.NumberTheory.BSD.C07.Melt.Rank.Marks
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Frost
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C06.LexCut.Defs

/-!
# Rank reading via LexMod evaluators

Assuming:
* Width pencils and acyclicity propagation (`FreeFlow`, local interface).
* Room data `Pour.Ready`.
* A LexMod F good at a low diagonal L.
* A cut X of F also good at L.
* Recognition of the event to be measured: `Packed` (one pour), `Duo` (two),
  for the marks action at through-entries.

Get:
* `reading`: rank measurement = dual quotient rank at step evaluation,
  for one pour.
* `reading_pair`: rank measurement ≥ that, for two.

Step evaluations also have the necessary goodness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Rank

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {E : Geo} {J : Scope} {C : Stage}
variable {F : LexMod (widthChart E J) C}

/-- Local interface to the width pencil API. -/
structure FreeFlow (E : Geo) (J : Scope) (C : Stage) : Prop where
  good {F : LexMod (widthChart E J) C} {L W : Width} :
    F.Good L → Clear J L W → F.Good W
  comp (F : LexMod (widthChart E J) C) {U V W : Width} {x y : MarkVal} :
    GoodWidthIn J U → GoodWidthIn J V → GoodWidthIn J W →
    x ∈ marks E (V - U) → y ∈ marks E (W - V) →
    F.act V W y ∘ₒ F.act U V x = F.act U W (y * x)
  mono (F : LexMod (widthChart E J) C) {U V w : Width} :
    GoodWidthIn J U → GoodWidthIn J V → V - U = w → Pen E w →
    JointMono (fun i => F.act U V (pen E w i))
  epi (F : LexMod (widthChart E J) C) {U V w : Width} :
    GoodWidthIn J U → GoodWidthIn J V → V - U = w → Pen E w → F.Good (U - w) →
    JointEpi (fun i => F.act U V (pen E w i))

/-- Two-ray step. -/
def Spout.run (s : Spout) (F : LexMod (widthChart E J) C) (U V : Width) (β : Index₂) :
    F.eval U ⟶ₒ F.eval V := F.act U V (s.ink E β)

/-- Through-test. -/
def Pour.test (p : Pour) (F : LexMod (widthChart E J) C) (U H : Width) (α β : Index₂) :
    F.eval U ⟶ₒ F.eval H := F.act U H (p.ink E α β)

/-- Ready for reading at diagonal ends `U`, `H`. The projections
to the branch and splittings need not be uniquely specified. -/
def Packed [C.Full] (p : Pour) (F : LexMod (widthChart E J) C) (X : F.Cut) (U H : Width)
    {A : C.Obj} (M : A.Cut) : Prop :=
  ∃ π, Glass (p.test F U H) π M (X.obj (.ofTag U))

variable {s s' : Spout} {p p' : Pour}
variable {L U V V' W H H' : Width}
variable (flow : FreeFlow E J C)

namespace Spout

lemma run_cut (s : Spout) (X : F.Cut) (U V : Width) (β : Index₂) :
    (s.run F U V β).map (X.obj (.ofTag U)) ≤ X.obj (.ofTag V) :=
  X.map_le _ _ _

private lemma y_eq (s : Spout) (U : Width) : U + s.y - U = s.y := add_sub_cancel_left ..

private lemma z_eq (he : V - U = s.inc) : V - (U + s.y) = s.z := by
  rw [← sub_sub, he, inc, add_sub_cancel_left]

include flow

lemma run_eq (F : LexMod (widthChart E J) C) (h : s.Valid E J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (he : V - U = s.inc) :
    s.run F U V = fun β =>
      F.act (U + s.y) V (pen E s.z β.2) ∘ₒ F.act U (U + s.y) (pen E s.y β.1) := by
  funext β
  refine (flow.comp F hu (hu.add h.yUp.valid) hv ?_ ?_).symm
  · rw [y_eq]
    exact h.yPen.1 _
  · rw [z_eq he]
    exact h.zPen.1 _

lemma run_mono (F : LexMod (widthChart E J) C) (h : s.Valid E J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (he : V - U = s.inc) :
    JointMono (s.run F U V) := by
  rw [run_eq flow F h hu hv he]
  have mid := hu.add h.yUp.valid
  have out := (flow.mono F mid hv (z_eq he) h.zPen).comp (flow.mono F hu mid (y_eq ..) h.yPen)
  exact out

lemma run_epi (good : F.Good L) (h : s.Ready E J L U V) :
    JointEpi (s.run F U V) := by
  rw [run_eq flow F h.toValid h.src.valid h.dst.valid h.sub]
  have out := (flow.epi F h.mid.valid h.dst.valid (z_eq h.sub) h.zPen (flow.good good h.z)).comp
    (flow.epi F h.src.valid h.mid.valid (y_eq ..) h.yPen (flow.good good h.y))
  exact out

lemma run_comp [MarkAPI] (F : LexMod (widthChart E J) C)
    (h : s.Ready E J L U V) (k : s'.Valid E J)
    (hw : GoodWidthIn J W) (he : W - V = s'.inc) (β γ : Index₂) :
    s'.run F V W γ ∘ₒ s.run F U V β = F.act U W (s'.ink E γ * s.ink E β) := by
  refine flow.comp F h.src.valid h.dst.valid hw ?_ ?_
  · rw [h.sub]
    exact h.toValid.mem _
  · rw [he]
    exact k.mem _

end Spout

include flow
variable [MarkAPI]

lemma Pour.detects (F : LexMod (widthChart E J) C) (h : p.Ready E J L U V H) :
    Detects (p.test F U H) (p.front.run F U V) :=
  ⟨p.aft.run F V H, Spout.run_mono flow F h.aft h.step.valid h.top.valid h.high,
    fun α β => Spout.run_comp flow F h.front h.aft h.top.valid h.high β α⟩

variable [C.Full] {A : C.Obj} {M : A.Cut}

lemma reading {X : F.Cut}
    (ready : p.Ready E J L U V H)
    (hg : F.Good L) (hx : X.sub.Good L)
    (packed : Packed p F X U H M) :
    F.Good V ∧ X.sub.Good V ∧
    A.vol - len M = (F.eval V).vol - len (X.obj (.ofTag V)) := by
  refine ⟨flow.good hg ready.step, flow.good hx ready.step, ?_⟩
  obtain ⟨_, glass⟩ := packed
  exact glass.rank (Pour.detects flow F ready) (Spout.run_epi flow hg ready.front)
    (p.front.run X.sub U V) (Spout.run_epi flow hx ready.front)
    (fun _ => (X.incl.naturality_act U V _).symm)

lemma reading_pair {X : F.Cut}
    (h : p.Ready E J L U V H) (h' : p'.Ready E J L U V' H')
    (hw : W = V + p'.front.inc)
    (hg : F.Good L) (hx : X.sub.Good L)
    (duo : Duo (p.test F U H) (p'.test F U H') M (X.obj (.ofTag U))) :
    F.Good W ∧ X.sub.Good W ∧
    (F.eval W).vol - len (X.obj (.ofTag W)) ≤ A.vol - len M := by
  have e : W = V' + p.front.inc := by rw [hw, h.front.dst_eq, h'.front.dst_eq, add_right_comm]
  have h₂ : p'.front.Ready E J L V W := by
    rw [h.front.dst_eq]
    exact h'.front.add h.front.toValid.up e
  have h₁ : p.front.Ready E J L V' W := by
    rw [h'.front.dst_eq]
    exact h.front.add h'.front.toValid.up hw
  refine ⟨flow.good hg h₂.dst, flow.good hx h₂.dst, ?_⟩
  refine duo.rank (Pour.detects flow F h) (Pour.detects flow F h')
    (Spout.run_epi flow hg h.front) (Spout.run_epi flow hg h₂)
    (p.front.run_cut X U V) (p'.front.run_cut X V W)
    (p'.front.run_cut X U V') (p.front.run_cut X V' W) (fun i j => ?_)
  rw [Spout.run_comp flow F h.front h₂.toValid h₂.dst.valid h₂.sub,
    Spout.run_comp flow F h'.front h₁.toValid h₁.dst.valid h₁.sub,
    mul_comm]

end OAI.NumberTheory.BSD.C07.Rank
