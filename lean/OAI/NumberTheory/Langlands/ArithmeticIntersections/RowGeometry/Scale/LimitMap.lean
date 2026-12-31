module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Time

/-!
# Limit maps

Contractions level by level, including passage of the kernel witness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Scale
open Filter Topology

variable {L : ℕ → Type*} [∀ n, Lattice (L n)] [∀ n, OrderBot (L n)]
variable {M : ℕ → Type*} [∀ n, Lattice (M n)] [∀ n, OrderBot (M n)]

def lift (s : Scale L) (t : Scale M) (f : ∀ n, L n → M n) (a : s.Space) : t.Space :=
  t.lim (fun n => f n (s.out a n))

structure Contract (s : Scale L) (t : Scale M) (f : ∀ n, L n → M n) : Prop where
  bot (n) : f n ⊥ = ⊥
  sup (n x y) : f n (x ⊔ y) = f n x ⊔ f n y
  gap_le (n x y) : (t.r n).gap (f n x) (f n y) ≤ (s.r n).gap x y

variable {s : Scale L} {t : Scale M} {f : ∀ n, L n → M n}
variable (c : s.Contract t f) {x y : ∀ n, L n} {a : s.Space}

namespace Contract

include c

lemma bdd (h : s.Bdd x) : t.Bdd (fun n => f n (x n)) := by
  obtain ⟨C,b⟩ := h
  refine ⟨C,b.mono fun n u => ?_⟩
  have k := c.gap_le n (x n) ⊥
  simp only [c.bot, Subrank.gap, inf_bot_eq, t.zero, s.zero, sub_zero] at k
  exact k.trans u

lemma lim_gap {b} (h : s.Rep x a) (k : s.Rep y b) :
    gap (t.lim (fun n => f n (x n))) (t.lim (fun n => f n (y n))) ≤ gap a b :=
  le_of_tendsto_of_tendsto'
    ((c.bdd h.bdd).rep.gap (c.bdd k.bdd).rep) (h.gap k)
    (fun _ => c.gap_le ..)

lemma map (h : s.Rep x a) :
    t.Rep (fun n => f n (x n)) (s.lift t f a) := by
  have l := c.lim_gap h (s.rep_out a)
  have r := c.lim_gap (s.rep_out a) h
  rw [gap_self,gap_nonpos] at l r
  rw [lift, le_antisymm r l]
  exact (c.bdd h.bdd).rep

lemma sends : Sends (s.lift t f) where
  bot := (c.map s.rep_bot).of_eq t.rep_bot (Eventually.of_forall c.bot)
  sup a b := (c.map ((s.rep_out a).sup (s.rep_out b))).of_eq
    ((c.map (s.rep_out a)).sup (c.map (s.rep_out b)))
    (Eventually.of_forall fun _ => c.sup ..)
  gap_le a b := c.lim_gap (s.rep_out a) (s.rep_out b)

lemma exists_killed
    (h : ∀ n x, ∃ y ≤ x, f n y = ⊥ ∧ s.r n y = s.r n x - t.r n (f n x))
    (a : s.Space) :
    ∃ b ≤ a, s.lift t f b = ⊥ ∧ rk b = rk a - rk (s.lift t f a) := by
  choose y le fy rank using fun n => h n (s.out a n)
  have k := s.rep_out a
  have yrep := (k.bdd.of_le (Eventually.of_forall le)).rep
  refine ⟨_, yrep.of_le k (Eventually.of_forall le),
    (c.map yrep).of_eq t.rep_bot (Eventually.of_forall fy), ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq yrep.rank (k.rank.sub (c.map k).rank)
    (Eventually.of_forall rank)

end Contract
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Scale
