module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synchrony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dip.Dip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

open Synchrony _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

/-- A finite list (take ι finite) of distinct slots with geometric pencils. -/
structure Gallery (ι : Type) where
  s : ι ↪ PencilSlot
  geom (i) : (s i).P.IsGeom

variable {ι : Type} (G : Gallery ι)

namespace Gallery

abbrev P : ι → Pencil := fun i => (G.s i).P
abbrev a : ι → ℚ := fun i => (G.s i).a

lemma pos (i) : 0 < G.a i := (G.s i).pos

lemma arith (i) : (G.P i).IsArith := (G.geom i).radical.isArith

def Over (F : Level) (e : Term (Marker G.P)) :=
  ∀ m ∈ e.vars, m.AtLevel F

lemma eventually_over (e : Term (Marker G.P)) : ∀ᶠ F in atTop, G.Over F e := by
  apply (eventually_all_finset e.vars).mpr
  rintro (d|⟨i,x⟩) -
  · exact d.eventually_atLevel.mono (fun _ h _ => h)
  · let := G.arith
    exact Pencil.eventually_goodPoint _ _


/-- Profile-indexed condition. -/
structure Cut where
  p : Pole
  pin : p.IsPin
  e : Term (Marker G.P)
  b : FlagBound

variable {G}

def Cut.Over (k : G.Cut) (F : Level) :=
  k.p.Valid F ∧ G.Over F k.e

lemma Cut.eventually_over (k : G.Cut) : ∀ᶠ F in atTop, k.Over F :=
  (k.p.eventually_atLevel.and (G.eventually_over k.e)).mono
    (fun _ h => ⟨⟨k.pin,h.1⟩,h.2⟩)

variable {u : Factorial} (J : Joint u) (d : Pole)

def Cut.joint (k : G.Cut) {p : Pole} (h : k.p ≤ p) :
    Subobject (J.W.obj (p + d)) :=
  ((k.e.eval (J.marks G.s (k.p + d))).atBound k.b).push (J.W.incl (by gcongr))

variable (G) (u) (F : Level)

abbrev canvas [Finite ι] : Canvas :=
  ⟨u,F,Canvas.volume G.a,Canvas.volume_pos G.pos⟩

variable [Fintype ι] [DecidableEq ι]

abbrev marks (p : Pole) := (G.canvas u F).mark G.P G.a p

abbrev incl (p q : Pole) := roomIncl ((G.canvas u F).coords G.P G.a) F p q

variable {G}

def Cut.ordinary (k : G.Cut) (p : Pole) :
    Subobject ((G.canvas u F).obj G.P G.a p) :=
  ((k.e.eval (G.marks u F k.p)).atBound k.b).push (G.incl u F k.p p)

end Gallery

/-- Ordinary section laws for the joint realization:
for each gallery (finite family of pencil slots at their widths),
all arithmetic profiles (pins) at a level, and all expressions with
place directions and jet data defined over the level, evaluation at
profiles translated by a fixed width-zero pole d has the literal-list
length; and joint conditions, even across profiles, give the same
intersection length as in the ordinary section model.

Any finite collection of profiles and expressions will be defined at
all sufficiently large levels (`Cut.eventually_over`).
-/
structure OrdinaryJets {u : Factorial} (J : Joint u) : Prop where
  length {ι : Type} [Finite ι] (G : Gallery ι) (F : Level)
      {d p : Pole} (hd : d.width = 0) (hp : p.Valid F)
      {e} (he : G.Over F e) (t) :
    size ((e.eval (J.marks G.s (p + d))).level t) =
      (G.canvas u F).levelLength G.P G.a p e t
  cross {ι : Type} [Fintype ι] [DecidableEq ι] (G : Gallery ι) (F : Level)
      {d p : Pole} (hd : d.width = 0) (hp : p.Valid F)
      {ι' : Type} (k : ι' → G.Cut) (hk : ∀ i, (k i).Over F) (h : ∀ i, (k i).p ≤ p) :
    size (⨅ i, (k i).joint J d (h i)) = size (⨅ i, (k i).ordinary u F p)

namespace Gallery

variable {u : Factorial} (J : Joint u) {d p q : Pole} {F : Level}

section

variable [Fintype ι] [DecidableEq ι]

abbrev ok (F : Level) : Marker G.P → Prop := fun m => m.AtLevel F

lemma aligned (hf : J.Full) (hd : d.width = 0) (hp : p.Valid F) :
    Aligned (G.ok F) (J.marks G.s (p + d)) (G.marks u F p) := by
  intro e he t
  let := G.arith
  rw [marks, Canvas.size_eval (C := G.canvas u F) G.a hp he,
    J.law G.s (fun i => hf.geom _ (G.geom i)), Pole.width_add, hd, add_zero,
    show Canvas.volume G.a / (G.canvas u F).c = 1 from div_self (Canvas.volume_pos G.pos).ne',
    one_mul]

end

lemma lower [Fintype ι] [DecidableEq ι] (d)
    (hp : p.Valid F) (hq : q.Valid F) (h : p ≤ q) :
    LowerPair (J.W.incl (add_le_add_left h d)) (G.incl u F p q)
      (G.ok F) (J.marks G.s (q+d)) (G.marks u F q) (J.marks G.s (p+d)) (G.marks u F p) := by
  -- see [Dip](../Dip/Dip.lean) for the gate and lift.
  let := G.arith
  exact Dip.lower (P:=G.P) J.standard.hasLengths
    (J.restricts.reindex (fun z : Σ i, (G.P i).Point => ⟨G.s z.1,z.2⟩))
    (G.canvas u F) G.a hp hq h _ (add_sub_add_right_eq_sub ..).symm

/-- Synchronization also identifies corresponding cuts as limits of
simultaneous expression levels in the common tops. -/
lemma sync [Fintype ι] [DecidableEq ι] (hf : J.Full)
    (hd : d.width = 0) (hp : p.Valid F) (k : G.Cut) (hk : k.Over F) (h : k.p ≤ p) :
    Sync (G.ok F) (J.marks G.s (p + d)) (G.marks u F p)
      (k.joint J d h) (k.ordinary u F p) := by
  have : Mono (G.incl u F k.p p) := roomIncl_mono hk.1 hp h
  exact (G.lower J d hk.1 hp h).sync_bound (G.aligned J hf hd hp) k.e hk.2 k.b

end Gallery

theorem ordinaryJets {u : Factorial} (J : Joint u) (hf : J.Full) : OrdinaryJets J where
  length {ι} _ G F d p hd hp e he t := by
    classical
    let := Fintype.ofFinite ι
    let := G.arith
    rw [Canvas.levelLength_eq (C := G.canvas u F) (e := e) hp he]
    exact G.aligned J hf hd hp e he t
  cross G F _ _ hd hp _ k hk h :=
    (G.aligned J hf hd hp).size_eq (sync_iInf fun i => G.sync J hf hd hp (k i) (hk i) (h i))

end Synthetic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
