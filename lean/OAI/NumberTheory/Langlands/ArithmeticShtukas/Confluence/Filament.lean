module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.SparkPair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Shuttle
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! The two through-arrow tests, and their exact-mark counterparts. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}


private theorem dist_push {C : Ac.{0}} [Abel C] [Measured C] {X Y : C}
    (f : Mor X Y) (p q : Sb X) :
    (len C).sbDist (f.push p) (f.push q) ≤ (len C).sbDist p q := by
  have a : f.push (p ⊓ q) ≤ f.push p ⊓ f.push q :=
    le_inf (f.push_mono inf_le_left) (f.push_mono inf_le_right)
  have b : p ⊓ q ⊓ f.ker ≤ (p ⊔ q) ⊓ f.ker :=
    inf_le_inf_right _ (inf_le_left.trans le_sup_left)
  rw [Length.sbDist, Length.sbDist, ← f.push_sup]
  linarith [(len C).sb_mono a, (len C).sb_mono b,
    (len C).sb_push_add f (p ⊓ q), (len C).sb_push_add f (p ⊔ q)]

theorem gap_seq (D : Cloud) (t : ℝ) {X Y Z : D.N}
    (f g : D.W.Mat X Y) (u : D.W.Mat Y Z) :
    gap D t (f ≫ₐ u) (g ≫ₐ u) ≤ gap D t f g := by
  rw [gap, gap, Wires.coeff_seq, Wires.coeff_seq, Mor.range_seq, Mor.range_seq]
  exact dist_push ..

theorem gap_nonneg (D : Cloud) (t : ℝ) {X Y : D.N} (f g : D.W.Mat X Y) :
    0 ≤ gap D t f g :=
  sub_nonneg.mpr ((len D.C).sb_mono (inf_le_left.trans le_sup_left))

namespace Crack

variable (c : Crack j d R X Y) (w : Shuttle s.D j.big)

def liveL : s.Ray X Y := c.m.f ≫ₐ c.p.f
def liveG : s.SunRay j.big X Y := c.m.g ≫ₐ c.p.g
def liveR : s.Ray X Y := w.carry c.liveG

theorem sun (laws : j.Laws d) :
    j.Sun X Y c.liveL c.liveG (c.m.h ≫ₐ c.p.h) :=
  laws.seq c.m.sun c.p.sun

def idealL : s.Ray X Y := c.n ≫ₐ c.p.f
def idealG : s.SunRay j.big X Y := c.k ≫ₐ c.p.g
def idealR : s.Ray X Y := w.carry c.idealG

theorem gapL : gap s.D t c.liveL c.idealL ≤ c.flaw :=
  (gap_seq ..).trans_eq c.gap_f

theorem gapR (laws : j.Laws d) : gap s.D t (c.liveR w) (c.idealR w) ≤ c.flaw := by
  rw [liveR, idealR, Shuttle.carry, Shuttle.carry,
    gap_pre _ _ (w.atX _).inv_isIso, gap_post _ _ (w.atX _).hom_isIso]
  exact (gap_seq ..).trans_eq (c.gap_g laws)

theorem held_liveL : Held s R c.liveL := c.m.held_f.seq c.p.held_f
theorem held_liveG : Held s R c.liveG := c.m.held_g.seq c.p.held_g
theorem held_idealL : Held s R c.idealL := c.held_n.seq c.p.held_f

theorem held_idealG (laws : j.Laws d) : Held s R c.idealG :=
  (c.held_k laws).seq c.p.held_g

variable {w}

theorem held_liveR (hw : w.Held (berth s R)) : Held s R (c.liveR w) :=
  hw.carry c.held_liveG

theorem held_idealR (laws : j.Laws d) (hw : w.Held (berth s R)) : Held s R (c.idealR w) :=
  hw.carry (c.held_idealG laws)

theorem idealG_eq (laws : j.Laws d) :
    c.idealG = c.backX ≫ₐ c.p.h ≫ₐ j.incX Y := by
  rw [idealG, k, Mor.seq_assoc, laws.square c.p.sun]

end Crack
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
