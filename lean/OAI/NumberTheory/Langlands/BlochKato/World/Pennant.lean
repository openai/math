module

public import OAI.NumberTheory.Langlands.BlochKato.World.Horn

/-!
# Wick pairing and motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Analysis.Langlands Combinatorics.Langlands Langlands

open Section Langlands.ArithmeticIntersections Packet Langlands.Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

section
variable (b i)

abbrev pennon (P : Pack) (f : Age (C.G k)) (u : W.fresh.space.pred Mat.one) : b.F :=
  b.viewer.triangle i P f ⊔ b.viewer.bar u

def _root_.OAI.NumberTheory.Langlands.BlochKato.World.dye (W : World C k B E r s) (P : Pack) (f : Age (C.G k))
    (u : W.fresh.space.pred Mat.one) : W.mega.space.pred Mat.one :=
  (⨆ n : ℕ, W.stage.slot P (.single 0 (f.trunc n).toProfile)) ⊓ W.fresh.emb u

inductive Pennant : b.F → W.mega.space.pred Mat.one → Prop where
  | ext (u) : Pennant (b.viewer.bar u) (W.fresh.emb u)
  | test (P : Pack) (f : Age (C.G k)) (u : W.fresh.space.pred Mat.one)
      (hp : 0 ≤ f) (hn : T.score.Null f) (width : Age.H f < P.size) (d : Apart P u) :
      Pennant (b.pennon i P f u) (W.dye P f u)

/-- Auxiliary (true) symmetry transformation laws. -/
structure Twitch : Prop where
  bar (g : Sym) (u) : g • b.viewer.bar u = b.viewer.bar (g • u)
  triangle (g : Sym) (P f) :
    g • b.viewer.triangle i P f = b.viewer.triangle i (g • P) f

end

section
omit [LMS.CompletionTheory.{0}]

private theorem exists_pennant {x} (h : b.viewer.Lantern i x) :
    ∃ u, b.Pennant i x u := by
  cases h with
  | ext u => exact ⟨_,.ext u⟩
  | test _ _ _ a c d e => exact ⟨_,.test _ _ _ a c d e⟩

private theorem Pennant.lit {x u} (h : b.Pennant i x u) :
    b.viewer.Lantern i x := by
  cases h with
  | ext u => exact .ext u
  | test _ _ _ a c d e => exact .test _ _ _ a c d e

end

private theorem Cruise.talk (c : Cruise b i p h R) {x u} (ha : b.Pennant i x u) :
    b.TalksTo i p x u R := by
  cases ha with
  | ext => exact c.t.ext _
  | test _ _ _ a b d e => exact c.t.test _ _ a b d e

def Moored (R : b.Room i p → W.Sea p.val → Prop)
    (x : b.Room i p) (z : W.Air p.val) := x ∈ b.horn i p ∧ R x z.ref

theorem Cruise.move (c : Cruise b i p h R)
    (g : b.Room i p → b.Room i p) (k : W.Air p.val → W.Air p.val)
    (α : b.F → b.F) (β : W.mega.space.pred Mat.one → W.mega.space.pred Mat.one)
    (hg : Isometry g) (hk : Isometry k)
    (hα : ∀ a t, g (b.note i p a t) = b.note i p (α a) t)
    (hβ : ∀ u t, k (W.vapor p.val u t) = W.vapor p.val (β u) t)
    (hab : ∀ a u, b.Pennant i a u → b.Pennant i (α a) (β u))
    {x z} (h : Moored R x z) : Moored R (g x) (k z) := by
  refine c.induction (fun y w => Moored R (g y) (k w)) ?_ ?_ ?_ h.1 h.2
  · exact (horn_closed.preimage (hg.continuous.comp continuous_fst)).inter
      (c.sim.closed.preimage ((hg.continuous.comp continuous_fst).prodMk
        (hk.continuous.comp continuous_snd)))
  · intro x z y w hx hy t ht ht'
    rw [hg.interp, hk.interp]
    exact ⟨horn_convex hx.1 hy.1 ht ht', c.interp_pair hx.2 hy.2 ht ht'⟩
  · intro a ha t ht
    obtain ⟨u,j⟩ := exists_pennant ha
    refine ⟨u, c.talk j, ?_⟩
    rw [hα, hβ]
    have k := hab _ _ j
    exact ⟨note_mem k.lit ht, c.talk k t ht⟩

section
variable {G L : Type} [Group G] [ActsOnScores G]
variable [CompleteLattice L] [Ranked L] [CutOK L] [MulAction G L] [RankAction G L]

omit [HaveMarker] [LMS.CompletionTheory.{0}] in
private theorem lit_smul (g : G) (x : L) (t) :
    g • ((Score2.ind x).addConst (-rk x)).scale t =
      ((Score2.ind (g • x)).addConst (-rk (g • x))).scale t := by
  rw [Score2.smul_eq, RankAction.rk_smul]
  ext
  simp

end

section

variable [Fam.BasicAPI] [Cart.WindowAPI]
variable (c : Cruise b i p h R)
include c

theorem Cruise.sym_note (g : Sym) (x t) :
    g • b.note i p x t = b.note i p (g • x) t := by
  rw [note, note, ← c.window.ren.sun, spark, lit_smul, Fam.sym_gen]
  rfl

theorem Cruise.circuit_note (g : Circuit) (x t) :
    g • b.note i p x t = b.note i p (g • x) t := by
  rw [note, note, ← c.window.gate.sun, spark, lit_smul, Fam.circuit_gen]
  rfl

end

variable {q : Nat.Primes}

private theorem shift_sim {f : W.Sea q → W.Sea q}
    (sim : BT.Similarity f 1) (z : f 0 = 0)
    {u v} (t)
    (eq : f (W.mega.sun (W.spec q) u (t * logPrime q)) =
      W.mega.sun (W.spec q) v (t * logPrime q)) :
    f (W.vapor q u t).ref = (W.vapor q v t).ref := by
  have rank (x) : rk (f x) = rk x :=
    by simpa [z] using sim.rk_sub x 0
  unfold World.vapor
  rw [ref_vapor, ref_vapor, sim.shift, ← eq, rank]

theorem sym_vapor (g : Sym) (u t) :
    g • W.vapor q u t = W.vapor q (g • u) t := by
  apply Yard.ext
  rw [Yard.ref_smul]
  exact shift_sim (Mega.Ref.similarity_smul g) (by simp) t (by simp)

theorem circuit_vapor (g : Circuit) (u t) :
    g • W.vapor q u t = W.vapor q (g • u) t := by
  apply Yard.ext
  rw [Yard.ref_circuit]
  exact shift_sim (W.marker.similarity_drive _ g) (by simp) t (by rw [drive_sun, W.smul_space])

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
