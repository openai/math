module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Hyp.Balcony
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival.Lanes
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Line.EncoreLines

/-! Columns on the vertices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

lemma Line.Reaches.other {R : Type} [Ring R] {p : ℕ} {A B : Line R p} {F G g}
    (k : A.Reaches B G g) (e : ∀ m x, G m x = F m x) : A.Reaches B F g := by
  have eq : G = F := funext fun m => funext (e m)
  exact eq ▸ k


open scoped Tower in
private lemma aim {R : Type} [Ring R] {p : ℕ} (A : Line R p) {Y : Tower R} (f : A.X ⟶t Y) :
    A.Reaches (Line.raw p Y) (fun m => f.f m) (f.L p ∘ₗ A.e.symm.toLinearMap) :=
  ⟨f,fun _ _ => rfl, fun u => congrArg (f.L p) (A.e.symm_apply_apply u).symm⟩

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Wald Function
open scoped Tower
variable (j : Office F)
local notation "N" => h.net j b D
local notation "P" => Bench.Net.wire (h.net j b D)
open Bench

open Lab Channel

variable (o : F.Opus b)
local notation "B" => F.band
local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

-- Nominal labels
def renameNom :
    h.signal.T ≃ₗ[A.E.R] (F.kit.Pos → master (A.spools.warp p) p) :=
  LinearEquiv.ofBijective _ (A.spools.peekL_bijective p F.kit.Pos)

def Col (F : Festival A p I) (x : ↥F.J) :=
  Line.grid p F.kit.Wide (F.band.vertex x 0).line

def Slot (F : Festival A p I) (x : ↥F.J) :=
  Line.grid p F.kit.Pos (F.band.vertex x 0).line

def pick (F : Festival A p I) (x : ↥F.J) :
    (Col F x).V →ₗ[A.E.R] (Slot F x).V :=
  LinearMap.pi fun i => LinearMap.proj (.inr i)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma reaches_pick (F : Festival A p I) (x) :
    (Col F x).Reaches (Slot F x) (fun _ u i => u (.inr i)) (pick F x) :=
  Line.pi fun i => Line.proj p (F.band.vertex x 0).line (.inr i : F.kit.Wide)

def ask (x : ↥F.J) :
    h.signal.T →ₗ[A.E.R] (Slot F x).V :=
  Lab.across (micIn (A.spools.warp p) p x) ∘ₗ h.renameNom.toLinearMap

lemma reaches_ask (x : ↥F.J) :
    (Line.raw p h.signal.names).Reaches (Slot F x)
      (fun m t i => ((((A.spools.warp p).F m).slotCap _ ∅ 0).cycles 0
        (A.spools.mark p F.kit.Pos m i ∅ t)))
      (h.ask x) := by
  have k := Line.pi (fun i : F.kit.Pos =>
    (Line.linear p ((A.spools.warp p).slotCap [timer p (tack K x)] ∅ 0)).comp
      ((Line.hom p (A.spools.pinlet p ∅)).comp (Line.hom p (A.spools.peek p F.kit.Pos i))))
  exact k


-- Correction sections.
def spine (X : Fan) := h.signal.shine X (show ↥F.S from ⟨_,h.prime⟩)

def balcony (x : ↥F.J) (c : ℝ) :
    (Col F x).X ⟶t h.signal.loc (.vertex x) (rat p).toPlace where
  f := j.U.upper x c
  down_f i u := (j.wing.down x c i u).symm

def capella (x : ↥F.J) (c : ℝ) :=
  ((h.spine (.vertex x)).comp (h.balcony j x c)).L p ∘ₗ
    (Col F x).e.symm.toLinearMap

private lemma lead (x : ↥F.J) (c : ℝ) :
    (Col F x).Reaches (Line.raw p (h.signal.parts (.vertex x)))
      (fun m u => (h.spine (.vertex x)).f m (j.U.upper x c m u))
      (h.capella j x c) := by
  exact aim (Col F x) ((h.spine (.vertex x)).comp (h.balcony j x c))

lemma sailing (x : ↥F.J) (c : ℝ) (X : Fan) (le : X ≤ .vertex x) (sh : X.Short F.h) :
    (Col F x).Reaches (Line.raw p (h.signal.parts X))
      (fun m u => (h.spine X).f m
        ((F.B.switch (F.ink.a m) (Fan.test_mono le)).loc (rat p).toPlace (j.U.upper x c m u)))
      (h.signal.see X (.vertex x) ∘ₗ h.capella j x c) := by

  refine ((Line.hom p (h.signal.send X (.vertex x))).comp (h.lead j x c)).other (fun m u => ?_)
  exact h.signal.send_shine le sh ⟨_,h.prime⟩ m _

def ray (b : Board) (e : Edge F.J) := (h.signal.flare b e).L p

-- flash v may need eq.rec
lemma flashes (b : Board) (e : Edge F.J) :
    (Line.raw p h.signal.names).Reaches
      (Line.raw p (h.signal.parts (e.long b)))
      (fun m t => (h.spine (e.long b)).f m
        (F.B.flash (F.ink.a m) (rat p).toPlace (F.ink.l m)
          (e.long b).test e.x e.y t)) (h.ray b e) := by
  refine (Line.hom p (h.signal.flare b e)).other (fun m t => ?_)
  have k (v : ↥F.S) (ev : F.v = v) :
      (h.signal.flare b e).f m t = (h.signal.shine (e.long b) v).f m
        (F.B.flash (F.ink.a m) v (F.ink.l m) (e.long b).test e.x e.y t) := by
    subst v
    exact h.signal.flare_f e m t
  exact k ⟨_,h.prime⟩ (Subtype.ext h.v_p)


def Output (e : Edge F.J) (g : (F.bench b D).Cool (F.pass b)) :=
  Line.raw p (((Q).y e).root (Q).cold g.near.u)

lemma reaches_output (e : Edge F.J) :
    (Output e g).Reaches (Line.raw p (h.signal.parts (e.long b)))
      (fun m z => (h.spine (e.long b)).f m
        (j.H.ins (e.long b) e.x (b.rim K e) b.B b.C (Q).cold
          (rat p).toPlace (tuner p) m z))
      ((P).iy g.near e) := by
  refine (Line.hom p ((N).rope (e.long b) e.x b.B (b.rim K e) (Q).cold g.near)).other ?_
  have s := Site.long («Q» := Q) e
  intro m z
  exact h.rope_f b D j ⟨s.root,s.cut⟩ _ _ _ m ⟨_,h.prime⟩ rfl z


private lemma reach_ear {R : Type} [Ring R] {U V : LiftChain R}
    {ι : Type} [Fintype ι] (p) (r : Ears ι U V) :
    (Line.cap p U).Reaches (Line.grid p ι V)
      (fun m z i => ((r.read i).f m).cycles 0 z)
      (r.ear p).toLinearMap := by
  have e : (r.ear p).toLinearMap = LinearMap.pi (fun i => port p (r.read i)) := by
    ext z i
    exact r.ear_apply p z i
  rw [e]
  exact Line.pi fun i => Line.linear p (r.read i)

-- Cold Output → cold column
lemma reaches_play (e : Edge F.J) :
    (Output e g).Reaches (Line.grid p I (F.band.root b (Q).cold e).line)
      (fun m z i => (F.coat.dec e.x b.B b.C m (b.rim K e) (-drip K e.x (Q).cold) i).cycles 0 z)
      (h.play g e).toLinearMap := by

  exact reach_ear p (h.cans (front F b e.x (b.rim K e)) b.B (-drip K e.x (Q).cold))

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
