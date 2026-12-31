module

public import OAI.Geometry.PlaneColoring.PipesDefinitions
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning
public import OAI.Geometry.PlaneColoring.Fan.Model

/-!
# Regal plans

A plan packages the lot parameters, origin, and angular directions of a Fan.
In a moving plan, directions specify just one `home` slot: the full slot domain
also allows arbitrary choices of the odd-indexed phases in the intervals
constrained by the fixed ones.

A plan applies to any score.
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan FiniteModel

structure Valid (lot : Lot) : Prop where
  lower : 1 ≤ h lot
  upper : h lot ≤ 5
  five : cap lot = 5
  pairs : no3 lot = true
  wave (hm : moving lot ≠ 0) : lot.msb ∧
    ((h lot = 2 ∧ moving lot = 2) ∨ (h lot = 4 ∧ moving lot = 10))

structure Ordered (lot : Lot) (α : J → ℝ) : Prop where
  lt {i j : J} : i < j → j < h lot → α i < α j
  span {j : J} : j < h lot → α j < α 0 + 1

structure Plan where
  lot : Lot
  ix : Ix
  base : ℂ
  α : J → ℝ
  valid : Valid lot
  ordered : Ordered lot α

namespace Plan

variable (p : Plan)

@[ext] structure Slot where
  α : J → ℝ
  ordered : Ordered p.lot α
  fix (j) : fixedPhase p.lot j → α j = p.α j

def home : Slot p where
  α := p.α
  ordered := p.ordered
  fix _ _ := rfl

def stage : Stage where
  lot := p.lot
  ix := p.ix
  Slot := Slot p
  has := ⟨p.home⟩
  simple hs := by
    have hm : moving p.lot = 0 := by
      by_contra h
      exact Bool.false_ne_true (hs.symm.trans (p.valid.wave h).1)
    refine ⟨fun i k => Slot.ext (funext fun j => ?_)⟩
    have hf : fixedPhase p.lot j := by simp [fixedPhase, hm]
    exact (i.fix j hf).trans (k.fix j hf).symm

def angle (i : Slot p) (d : D) : ℝ := i.α d.j + d.k.toNat

def point (i : Slot p) (v : V) : ℂ := p.base + displacement p.lot i.α v

lemma angle_fix {d : D} (hd : fixedPhase p.lot d.j) (i : Slot p) :
    p.angle i d = p.angle p.home d := congrArg (· + _) (i.fix _ hd)

variable {H : Cover} (s : Pipes.Score H)

def phase (a : ℝ) : Phase H where
  α := a
  read t x k := s.letter x (↑(a + k : ℝ)) t
  sync t X hX := (s.sync a t hX.toFinset).mono fun ε h z hz => by
    simpa [shift, AddCircle.coe_add, Pipes.coe_intCast] using
      h z.1 z.2 (hX.mem_toFinset.mpr hz)

def frame (i : Slot p) : Frame H p.lot where
  phase j := phase s (i.α j)
  lt := i.ordered.lt
  span := i.ordered.span

lemma frame_angle (i : Slot p) (d : D) :
    (p.frame s i).angle d = p.angle i d := rfl

lemma frame_sample (i : Slot p) (x : ℂ) (d : D) (t : Bool) :
    (p.frame s i).sample x d t = s.letter x (p.angle i d) t := by
  simp only [frame, Frame.sample, phase, Int.cast_natCast, angle]

variable [H.Good] [H.HasParity]

def fan : Model H p.stage where
  valid := by
    change validLot p.lot
    refine ⟨p.valid.lower, p.valid.upper, ?_⟩
    rw [p.valid.five]; decide
  base := p.base
  bound x := by
    change _ ≤ (cap p.lot).toNat
    rw [p.valid.five]
    exact Cover.HasParity.card_le H x
  small _ _ _ h := h.card
  frame := p.frame s
  agree i i' j _ hj := congrArg (phase s) ((Slot.fix i j hj).trans (Slot.fix i' j hj).symm)

lemma fan_point (i : p.stage.Slot) (v : V) : (p.fan s).point i v = p.point i v := rfl

end Plan

end OAI.Geometry.PlaneColoring.Regal
