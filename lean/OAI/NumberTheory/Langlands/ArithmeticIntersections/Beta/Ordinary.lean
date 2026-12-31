module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.SampleJoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarGrouping
import OAI.NumberTheory.Langlands.Rack.ImageJoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.SlotRamp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Ordinary samples in sectors

Use as generators all paths on the finite configuration coming from
the prime system whose readings lie in `samples` throughout the sector.
Includes in particular each static ramp there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Mixed Arith

variable {B : Base} {p : Nat.Primes} {a : Params p} [IsAlgClosed (C p)]

section

variable [HaveSys]

/-- Lift any evaluated repertoire to ordinary sectors. -/
abbrev sectorize (D : Chamber a) (v : B.R.Place)
    (g : (e : (B.prime p).Eval) → Rack.Gens e.system D.Site) :
    Rack.Gens v.system D.Site :=
  fun A => {x | ∃ y : D.Site → (B.prime p).system A,
    x = (fun i => (B.prime p).res v (y i)) ∧
    (∀ i, (B.prime p).sections.Good (y i)) ∧
    ∀ e : (B.prime p).Eval, e.Picks v →
      (fun i => (B.prime p).sections.rep (y i) e) ∈ g e A}

/-- Ordinary generators. -/
def ordinary (s : Spindle B.R) (m : Marking B) (D : Chamber a)
    (v : B.R.Place) : Rack.Gens v.system D.Site :=
  sectorize D v (samples s m D)

/-- Including even frozen inputs from general linkage. -/
def chorus (n : Marking B) (D : Chamber a) (v : B.R.Place) : Rack.Gens v.system D.Site :=
  sectorize D v (fun e _ => {x | Berg D.center_mem (n p e (Study.line _) D.box.trunk) x})

lemma Hosts.ordinary_le [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
    {n m : Marking B} {s : Spindle B.R} {D : Chamber a} {v : B.R.Place}
    (w : Hosts p n s) (j : n.JointAt p) (l : m ≤ n)
    (dom : (Study.line (C p)).Domain D.box.trunk) :
    ordinary s m D v ≤ chorus n D v := by
  rintro _ _ ⟨y,rfl,hy,k⟩
  exact ⟨y,rfl,hy,fun e h => w.berg j dom l (k e h)⟩

variable [B.R.SystemGrouping] {s : Spindle B.R} {m : Marking B}
  {D : Chamber a} {v : B.R.Place}

omit [IsAlgClosed (C p)] in
lemma good_sectorize (hv : v.SectorOf (B.prime p)) {g A x}
    (hx : x ∈ sectorize D v g A) (i) : v.sections.Good (x i) := by
  obtain ⟨_, _, _, _, hg⟩ := hv.system.eval
  obtain ⟨_, rfl, hy, _⟩ := hx
  exact (hg (hy i)).1

lemma good_ordinary (hv : v.SectorOf (B.prime p)) {A} {x}
    (hx : x ∈ ordinary s m D v A) (i) : v.sections.Good (x i) :=
  good_sectorize hv hx i

variable [B.R.GroupingEval] [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]

omit [Rack.TransferAPI.{0,0}] in
lemma chorus_joint {n : Marking B} (j : n.JointAt p)
    (dom : (Study.line (C p)).Domain D.box.trunk) (hv : v.SectorOf (B.prime p))
    (e : v.Eval) :
    Rack.Joint D.test e.system (fun A =>
      (fun x i => v.sections.rep (x i) e) '' chorus n D v A) := by
  obtain ⟨f, _, hf, _, hg⟩ := hv.system.eval
  apply (joint_bergs D.center_mem (j (e.expand _) dom)).image_surj (f e) (hf e)
  rintro A _ ⟨x, ⟨y,rfl,hy,he⟩, rfl⟩
  exact ⟨_, he _ (hv.eval.picks_expand e), funext fun i => ((hg (hy i)).2 e).symm⟩

lemma ordinary_mix {n : Marking B} (j : n.JointAt p)
    (dom : (Study.line (C p)).Domain D.box.trunk) (hv : v.SectorOf (B.prime p))
    {g : Rack.Gens v.system D.Site}
    (gen : ∀ {A x}, x ∈ g A → ∃ s, Hosts p n s ∧ ∃ m ≤ n, x ∈ ordinary s m D v A)
    (e : v.Eval) :
    Rack.Joint D.test e.system (fun A =>
      (fun x i => v.sections.rep (x i) e) '' g A) := by
  apply (chorus_joint j dom hv e).mono
  rintro A _ ⟨x,hx,rfl⟩
  obtain ⟨_,w,_,l,h⟩ := gen hx
  exact ⟨x,w.ordinary_le j l dom A h,rfl⟩

lemma RampWorks.joint_rep_ordinary
    {T : PlaceTower} {d : Flow B s} (w : RampWorks d T p)
    (j : Marking.JointAt (d.marking T ⊔ m) p)
    (D : Chamber a) (hv : v.SectorOf (B.prime p)) (e : v.Eval) :
    Rack.Joint D.test e.system (fun A =>
      (fun x i => v.sections.rep (x i) e) '' (ordinary s m D v A)) :=
  ordinary_mix (w.has m j) (w.trunk_domain D) hv
    (fun hx => ⟨s,⟨_,_,w,le_sup_left⟩,m,le_sup_right,hx⟩) e

end

variable {s : Spindle B.R}

/-- Ordinary static ramp. -/
def Belt.atPlace [HaveSys] (L : Belt p s) (v : B.R.Place) (hx : 0 < L.X.rank)
    (k : ℤ) (t : ℝ) : v.system (L.X.row hx) :=
  ((L.profile k).lat v t).pt

omit [IsAlgClosed (C p)] in
lemma Belt.rep_atPlace [HaveSys] (L : Belt p s) {v : B.R.Place} (e : v.Eval) (hx k t) :
    v.sections.rep (L.atPlace v hx k t) e = L.static e hx k t :=
  Place.Lat.rep_pt _ e

lemma RampWorks.ramp_ordinary [HaveSun] [B.Regular] [B.R.GroupingEval]
    [Full B.R] [SolarGrouping B.R] {T : PlaceTower} {d : Flow B s}
    (w : RampWorks d T p)
    {L : Belt p s} (h : L.Fits a) (D : Chamber a)
    {v : B.R.Place} (hv : v.SectorOf (B.prime p))
    (hL : v.Under (B.place L.b.F (.finite L.b.v))) (hx) (m : Marking B) :
    D.frozen (L.atPlace v hx) ∈ ordinary s m D v (L.X.row hx) := by
  refine ⟨D.frozen (L.atPlace (B.prime p) hx), funext fun i => ?_,
    fun i => ?_, fun e he => ?_⟩
  · rw [D.frozen_eq, D.frozen_eq]
    exact ((w.profile h (D.jump_allowed i)).res_lat hv hx (D.height_mem i).1).symm
  · rw [D.frozen_eq]
    exact Place.Lat.good_pt _
  · simp_rw [D.frozen_eq, L.rep_atPlace, ← D.frozen_eq]
    exact InSamples.ramp h ((B.subsector_prime h.blade.over).picks_of_under hL he) hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
