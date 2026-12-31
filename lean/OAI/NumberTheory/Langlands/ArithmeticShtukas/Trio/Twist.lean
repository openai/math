module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Post

/-!
# Conjugation and cost estimates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio)
  {X X' Y Y' Z Z' : c.A.N} {t : ℝ}

/-- Active discrepancy of two passive cuts under a passive arrow. -/
def sends (f : Mor X Y) (p : Sb (c.EV t X)) (q : Sb (c.EV t Y)) : Prop :=
  c.post f p ≤ q

lemma sends_cyl {f : Mor X Y} {p : Sb (c.EV t X)} {q}
    (h : c.sends f p q) (Z) :
    c.sends (f ▷ₐ Z) (c.A.R.cyl Z p) (c.A.R.cyl Z q) := by
  unfold sends; rw [← c.cyl_post]
  exact c.A.R.cyl_mono _ h

lemma sends_square {f : Mor X Y} {f' : Mor X' Y'} {p : Sb (c.EV t X)} {q}
    (i : Mor X X') (j : Mor Y Y') (e : f ≫ₐ j = i ≫ₐ f') (h : c.sends f p q) :
    c.sends f' (c.post i p) (c.post j q) := by
  unfold sends; rw [← c.post_seq, ← e, c.post_seq]
  exact c.post_mono _ h

def twist (i : IsoA X X') (j : IsoA Y Y') (f : Mor X' Y') : Mor X Y :=
  i.hom ≫ₐ f ≫ₐ j.inv

variable (i : IsoA X X') (j : IsoA Y Y') (k : IsoA Z Z')
  (f : Mor X' Y') (g : Mor Y' Z')

lemma twist_seq :
    c.twist i j f ≫ₐ c.twist j k g = c.twist i k (f ≫ₐ g) := by simp [twist]

lemma twist_eq {a : Mor X Y} (h : a ≫ₐ j.hom = i.hom ≫ₐ f) :
    c.twist i j f = a := by
  rw [twist,← Mor.seq_assoc, ← h]; simp

lemma twist_zero : c.twist i j 0 = 0 := by simp [twist]

/-- Kernel size in active. -/
def cost (t : ℝ) (u : Mor X Y) : ℝ := rk (((c.EV t).map u).ker)

lemma cost_tensor (t) (W) :
    c.cost t (f ▷ₐ W) = c.cost t f * c.A.W.rank W := by
  rw [cost, ← (c.A.R.activeAt t).wr_passive, ← c.A.R.cyl_ker]
  exact c.A.R.sb_cyl ..

lemma cost_twist (t) :
    c.cost t (c.twist i j f) = c.cost t f := by
  unfold cost twist
  rw [AF.map_seq, AF.map_seq, Mor.ker_seq, Mor.ker_seq,
    show ((c.EV t).map j.inv).ker = ⊥ from ((c.EV t).iso j).inv_monic.ker, Mor.pull_bot]
  change rk (c.pre _ _) = _
  rw [← c.post_pre]
  exact c.post_rank _ i.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
