module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Panel
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Port.Swap

/-!
# Limits on fixed wires via chains of comparisons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Placing a countable chain of comparisons -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Port

variable {X Y : W} {S : WireSys W}

variable (S) in
/-- A two-wire comparison. -/
def Rung (ε : ℝ) (A B : S.pred (X ⊗ₒ Y)) : Prop :=
  ∃ U V, S.mass U = 1 ∧ S.mass V = 1 ∧
    ∃ (p r : Port X U) (q t : Port Y V), dist (seat S p q A) (seat S r t B) ≤ ε

lemma combine {ε : ℝ} {A B C : S.pred (X ⊗ₒ Y)}
    (mx : S.mass X = 1) (my : S.mass Y = 1)
    (a : Seam S (ε/2) A B) (b : Seam S (ε/2) (reverseEdge S B) (reverseEdge S C)) :
    Rung S ε A C := by
  obtain ⟨U, mu, p, r, g⟩ := a
  obtain ⟨V, mv, q, t, h⟩ := b
  refine ⟨_, _, mu, mv, p, r, q, t,
    (dist_triangle _ (seat S r q B) _).trans ?_⟩
  rw [← add_halves ε]
  apply add_le_add
  · rw [← dist_seat S (.refl _) q _ _ mu my mu mv] at g
    simpa [row, seat_seat] using g
  · rw [← dist_seat S (.refl _) r _ _ mv mx mv mu] at h
    rw [← dist_reverseEdge, reverseEdge_seat, reverseEdge_seat]
    simpa [row, seat_seat] using h

private lemma glue {p q : Port X Y} (h : p.Apart q) :
    ∃ s : Port Y Y, p.trans s = q := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨.ofIso (r.insertIso (tBraid ..)), ?_⟩
  rw [trans_assoc, ← ofIso_trans_port, ← trans_assoc, inl_ofIso]
  rfl

/-- Coherently embed a path of wires with consecutive edges sharing a port. -/
lemma lace {r : W → ℝ} (pk : Packs r) (U : ℕ → W) (h : ∀ n, r (U n) = 1)
    (a b : ∀ n, Port X (U n)) :
    ∃ Z, r Z = 1 ∧ ∃ p : ∀ n, Port (U n) Z,
      ∀ n, (a (n+1)).trans (p (n+1)) = (b n).trans (p n) := by
  obtain ⟨Z, m, ⟨s⟩⟩ := pk U h
  have pair (n : ℕ) : ∃ d : Port Z Z,
      ((a (n+1)).trans (s.p _)).trans d = (b n).trans (s.p _) :=
    glue ((s.apart (Nat.succ_ne_self n)).through ⟨_, rfl⟩ ⟨_, rfl⟩)
  choose d hd using pair
  let c : ℕ → Port Z Z := Nat.rec (.refl Z) (fun n p => (d n).trans p)
  refine ⟨Z, m, fun n => (s.p n).trans (c n), fun n => ?_⟩
  dsimp only
  rw [show c (n+1) = (d n).trans (c n) from rfl]
  rw [← trans_assoc, ← trans_assoc, hd, trans_assoc]

lemma chain (pk : Packs S.mass) {ε : ℕ → ℝ} {A : ℕ → S.pred (X ⊗ₒ Y)}
    (h : ∀ n, Rung S (ε n) (A n) (A (n+1))) :
    ∃ R C, S.mass R = 1 ∧ S.mass C = 1 ∧
      ∃ (p : ℕ → Port X R) (q : ℕ → Port Y C),
        ∀ n, dist (seat S (p n) (q n) (A n))
          (seat S (p (n+1)) (q (n+1)) (A (n+1))) ≤ ε n := by
  choose U V g using h
  choose p r q t d using fun n => (g n).2.2
  obtain ⟨R, mr, i, hi⟩ := lace pk U (fun n => (g n).1) p r
  obtain ⟨C, mc, j, hj⟩ := lace pk V (fun n => (g n).2.1) q t
  refine ⟨R, C, mr, mc, fun n => (p n).trans (i n), fun n => (q n).trans (j n), fun n => ?_⟩
  dsimp only
  rw [hi, hj, ← seat_seat, ← seat_seat, dist_seat S _ _ _ _ (g n).1 (g n).2.1 mr mc]
  exact d n

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## Limits on fixed wires -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

namespace Panel

variable {S : WireSys W} (b : Panel S)

open scoped Topology

structure Fade where
  z : Button S
  index : ℕ → ℕ
  late : Tendsto index atTop atTop
  p (n : ℕ) : Port b.R z.R
  q (n : ℕ) : Port b.C z.C
  limit : Tendsto (fun n => seat S (p n) (q n) (b.P (index n) (index n))) atTop (𝓝 z.P)

namespace Fade

variable {b} (d : b.Fade)

abbrev frame (n : ℕ) : S.pred (d.z.R ⊗ₒ d.z.C) :=
  seat S (d.p n) (d.q n) (b.P (d.index n) (d.index n))

lemma flickers {L : WireSys W} {j : S.Emb L} (g : Sticks j b.ins) :
    Flickers j d.z.P := by
  intro ε he
  obtain ⟨n, tag, small⟩ := ((d.late.eventually (g ε he)).and
    (Metric.tendsto_nhds.mp d.limit ε he)).exists
  exact ⟨d.frame n, tag.port _ _ b.massR b.massC d.z.massR d.z.massC, small.le⟩

variable {X Y : W} (u : Rack d.z.R X) (v : Rack d.z.C Y)

def render (A : S.pred (d.z.R ⊗ₒ d.z.C)) (e : Edge) : S.pred (X ⊗ₒ Y) :=
  seat S (u.p e.1) (v.p e.2) A

lemma reindex (n : ℕ) :
    d.render u v (d.frame n) =
      b.ins.read (fun _ => d.index n) (fun _ => d.index n)
        (u.pre (fun _ => d.p n)) (v.pre (fun _ => d.q n)) :=
  funext fun _ => seat_seat ..

lemma cont (mx : S.mass X = 1) (my : S.mass Y = 1) (w : Word) :
    Continuous (fun A => w.eval (d.render u v A)) := by
  have : TopologicalLattice (S.pred (X ⊗ₒ Y)) := RankMetric.topologicalLattice _
  induction w with
  | «var» e =>
    have : Isometry (seat S (u.p e.1) (v.p e.2)) :=
      isometry_iff_dist_eq.mpr (fun _ _ => dist_seat S _ _ _ _ d.z.massR d.z.massC mx my)
    exact this.continuous
  | top => exact continuous_const
  | bot => exact continuous_const
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

lemma presents {r : Word → ℝ} (h : Arrives r b.ins) :
    Presents r d.z := by
  intro X Y mx my u v w
  have f : Tendsto (fun n => rk (w.eval (d.render u v (d.frame n)))) atTop
      (𝓝 (rk (w.eval (d.z.read u v)))) :=
    ((continuous_rk.comp (d.cont u v mx my w)).tendsto _).comp d.limit
  refine tendsto_nhds_unique f (Metric.tendsto_nhds.mpr fun ε he => ?_)
  obtain ⟨N, g⟩ := h w ε he
  apply (d.late.eventually (eventually_ge_atTop N)).mono
  intro n hn
  rw [Real.dist_eq, reindex]
  exact g _ _ (fun _ => hn) (fun _ => hn) X Y mx my _ _

end Fade

lemma playback [S.Complete] (pk : Packs S.mass)
    (i : ℕ → ℕ) (hi : Tendsto i atTop atTop)
    (g : ∀ n, Rung S ((1/2)^n) (b.P (i n) (i n)) (b.P (i (n+1)) (i (n+1)))) :
    Nonempty b.Fade := by
  obtain ⟨R, C, mr, mc, p, q, h⟩ := chain pk g
  have c : CauchySeq (fun n => seat S (p n) (q n) (b.P (i n) (i n))) := by
    refine cauchySeq_of_le_geometric (1/2) 1 (by norm_num) (fun n => ?_)
    rw [one_mul]
    exact h n
  obtain ⟨A, m⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨⟨⟨R, C, mr, mc, A⟩, i, hi, p, q, m⟩⟩

end Panel

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
