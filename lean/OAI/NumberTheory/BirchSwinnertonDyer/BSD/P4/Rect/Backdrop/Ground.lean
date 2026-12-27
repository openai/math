module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Soil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Chisel

/-!
# Scalar residue laws

Pointwise scalar slot laws used for packet flight laws.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits
open Packet
open Log (Proj)

variable {τ υ ξ : ℕ}
variable {C : Context} {p q r : Packet}

variable (D : Backdrop C)

theorem ground_zero (hp : Here C p.face) : IsZero (D.ground 0 p) := by
  exact Gravel.zero D hp

theorem ground_cell_empty (τ : ℕ) (A : Plate) (ha : Here C A.face) (h : ¬ A.Live) :
    IsZero (D.ground τ (.cell A)) := by
  exact Gravel.cell D τ A ha h

theorem ground_step_empty (τ : ℕ) (s : Scene) (hs : Here C s.face) (I : Slab) (h : I.hi ≤ I.lo) :
    IsZero (D.ground τ (.step s I)) := by
  exact Gravel.slab D τ s hs I h

theorem ground_step_dead (τ : ℕ) (s : Scene) (hs : Here C s.face) (I) (h : s.mask = ∅) :
    IsZero (D.ground τ (.step s I)) := by
  exact Gravel.step D τ s hs I h


variable {D} {E G : Backdrop C}

theorem plumb_over (b : D ≤ E) (h : Spanway τ p υ q) (hq : Here C q.face) :
    (plumb b h).over (C.inBlockQ (D.foot p.face ∪ E.foot q.face)) := by
  exact Gravel.over b h hq

@[reassoc]
theorem plumb_plumb (b : D ≤ E) (h : Spanway τ p υ q)
    (d : E ≤ G) (k : Spanway υ q ξ r) (hr : Here C r.face) :
    plumb b h ≫ plumb d k = plumb (b.trans d) (h.trans k) := by
  exact Gravel.comp b h d k hr

theorem plumb_rise (τ : ℕ) (b : D ≤ E) (e : D.SameOff E p.face) (hp : Here C p.face) :
    ∃ v, plumb b (.refl τ p) ≫ v = 𝟙 _ ∧ v ≫ plumb b (.refl τ p) = 𝟙 _ ∧
      v.over (C.inBlockQ (D.foot p.face ∪ E.foot p.face)) := by
  exact Gravel.rise τ b e hp

variable (D)

theorem plumb_id (τ : ℕ) (hp : Here C p.face) :
    plumb (le_refl D) (.refl τ p) = 𝟙 _ := by
  rw [plumb, (D.base_valid τ hp).res_id]
  exact (payQ C).map_id (D.groundZ τ p)

theorem plumb_face (h : Spanway τ p υ q) (e : p.face = q.face) (hq : Here C q.face) :
    ∃ v, v ≫ plumb (le_refl D) h = 𝟙 _ ∧ v.over (C.inBlockQ (D.foot q.face)) := by
  exact Gravel.face D h e hq

theorem plumb_show {s B} (b : Thick τ s B) (hb : Here C B.face) :
    ∃ v, v ≫ plumb (le_refl D) (.showCell b) = 𝟙 _ ∧
      v.over (C.inBlockQ (D.foot B.face)) := by
  exact D.plumb_face (.showCell b) b.face hb

theorem plumb_cell_split (τ : ℕ) (A : Plate) (ha : Here C A.face) (i) (hi : i ∈ A.face) (c) :
    BisectOver
      (plumb (le_refl D) (.act τ (A.le_left i c)))
      (plumb (le_refl D) (.act τ (A.le_right i c))) (C.inBlockQ (D.foot A.face)) := by
  exact Gravel.plate_fork D τ A ha i hi c

theorem plumb_step_split (τ : ℕ) (s : Scene) (hs : Here C s.face) (I : Slab) (c) :
    BisectOver
      (plumb (le_refl D) (.turn τ (.self s (I.le_left c))))
      (plumb (le_refl D) (.turn τ (.self s (I.le_right c)))) (C.inBlockQ (D.foot s.face)) := by
  exact Gravel.step_fork D τ s hs I c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
