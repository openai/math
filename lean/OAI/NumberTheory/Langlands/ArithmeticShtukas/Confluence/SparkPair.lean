module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Belay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Peep
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! Pair of sparks measuring a mark. Small-slot projector as its mate. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}

/-- A mark spark and a main spark, with an exact-mark choice `n` and passive
slot projection `back`. Accuracy of the mark spark will be tracked separately. -/
structure Crack (j : s.Day t) (d : ℝ) (R : S.Region) (X Y : K) where
  m : Spark j R X X
  p : Spark j R X Y
  n : s.Ray X X
  marked : Marked s.D.W t (t - d) n
  held_n : Held s R n
  back : s.D.W.Mat j.big j.small
  passive : s.D.R.stored.Supports ⊥ back
  split : j.inc ≫ₐ back = aid _

namespace Crack

variable (c : Crack j d R X Y)

def backX : s.D.W.Mat (s.rightWire j.big X) (s.rightWire j.small X) :=
  s.D.R.active.wl (s.root X) c.back

def k : s.SunRay j.big X X := c.backX ≫ₐ j.incX X

def flaw : ℝ := Confluence.flaw s.D.W t (t - d) c.m.f

theorem splitX : j.incX X ≫ₐ c.backX = aid _ := by
  rw [backX, Stage.Day.incX, ← Active.wl_seq, c.split, Active.wl_aid]

theorem held_k (laws : j.Laws d) : Held s R c.k :=
  ((c.passive.wl _).seq (laws.supports_inc.wl _)).mono bot_le

theorem range_k :
    (s.D.W.coeff c.k t).range = (s.D.W.coeff (j.incX X) t).range := by
  rw [k, s.D.W.coeff_seq]
  apply Mor.Epic.range_seq
  apply Mor.Epic.of_seq (f := s.D.W.coeff (j.incX X) t)
  rw [← s.D.W.coeff_seq, c.splitX, Wires.coeff_aid]
  exact (IsoA.refl _).hom_epic

end Crack

/-- Distance on matrix ranges at this width. -/
def gap (D : Cloud) (t : ℝ) {X X' Y : D.N} (f : D.W.Mat X Y) (f' : D.W.Mat X' Y) : ℝ :=
  (len D.C).sbDist (D.W.coeff f t).range (D.W.coeff f' t).range

variable (c : Crack j d R X Y)

theorem Crack.gap_f : gap s.D t c.m.f c.n = c.flaw := by
  rw [gap, c.marked]; rfl

theorem Crack.gap_g (laws : j.Laws d) : gap s.D t c.m.g c.k = c.flaw := by
  have a := laws.tied_mark X
  have b := laws.tied_push c.m.sun (laws.tied_top _)
  rw [Mor.push_top, Mor.push_top] at b
  rw [gap, c.range_k]
  exact congrArg₂ (· - ·)
    (laws.tied_len (laws.tied_sup b a)).symm
    (laws.tied_len (laws.tied_inf b a)).symm

theorem gap_pre (D : Cloud) (t : ℝ) {X Y Z : D.N} {a : D.W.Mat Z X}
    (h : a.IsIso) (f g : D.W.Mat X Y) :
    gap D t (a ≫ₐ f) (a ≫ₐ g) = gap D t f g := by
  rw [gap, gap, Wires.coeff_seq, Wires.coeff_seq,
    (coeff_iso t h).epic.range_seq, (coeff_iso t h).epic.range_seq]

theorem gap_post (D : Cloud) (t : ℝ) {X Y Z : D.N} {a : D.W.Mat Y Z}
    (h : a.IsIso) (f g : D.W.Mat X Y) :
    gap D t (f ≫ₐ a) (g ≫ₐ a) = gap D t f g := by
  have m := (coeff_iso t h).monic
  rw [gap, gap, Wires.coeff_seq, Wires.coeff_seq, Mor.range_seq, Mor.range_seq,
    Length.sbDist, Length.sbDist, ← Mor.push_sup, ← m.push_inf,
    (len D.C).sb_push_monic m, (len D.C).sb_push_monic m]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
