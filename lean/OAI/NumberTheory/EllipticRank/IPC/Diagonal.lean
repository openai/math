module

public import OAI.NumberTheory.EllipticRank.IPC.Triangle
public import OAI.NumberTheory.EllipticRank.IPC.Reverse
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma Ready.triangle (R : D.Ready) {α : Shape P.g} (n : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {A G : Exact E.Ω} {z : E.Ω → α.Label} (g : τ.Good G)
    (s : A.stamp 0 = A) (e : G = A + tap z)
    (lx : τ.Live A x) (ly : τ.Live A y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ x) +
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ y) +
      τ.p (A + tap z (-1)) + 7 * P.s.fee α.vol := by
  subst G
  refine (R.reverse_diff n hx hy g (lx.up Test.fst_le) (ly.up Test.fst_le) m).trans
    (add_le_add ?_ le_rfl)
  have k {x} (h : D.machine.Typed α x) (l : τ.Live A x) :
      (τ.enlarge {f.root}).Live (A + tap f.sym) (D.machine.T f _ x) :=
    (R.works.known _ _ _ h _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  refine (Expedition.triangle (by simp [s]) (add_right_comm ..) (f.add_good g m _)
    (k hx lx) (k hy ly)).trans (add_le_add le_rfl ?_)
  rw [add_right_comm, f.add_p (stamp_good g (by simp)) m, zero_mul, add_zero]

namespace Stage

variable {S : D.Stage}

lemma Sound.diagonal (R : D.Ready) (g : S.Sound)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (x y z : D.Tag (.key t)) (mx : x.ticket ∈ S.box)
    (my : y.ticket ∈ S.box) (mz : z.ticket ∈ S.box)
    (nx : x.ticket ≠ z.ticket) (ny : y.ticket ≠ z.ticket) :
    S.τ.H S.foot (x.sig - y.sig) ≤
    t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  refine (R.triangle (α := t.shape) (by pay [v]) (g.toSafe.type mx) (g.toSafe.type my)
    (z := z.sig) g.good (S.base_stamp _) (S.restore_one mz).symm
    (.le (S.in_base mx (by simpa using nx))) (.le (S.in_base my (by simpa using ny)))
    S.fuel_fresh).trans ?_
  have l : S.τ.p (S.base {z.ticket} + tap z.sig (-1)) ≤ -1 * t.stamp.rate + t.stamp.err :=
    g.linear _ mz _ (by norm_num)
  refine (add_le_add (add_le_add (add_le_add
    (g.absorb h mz mx nx.symm _ S.fuel_fresh)
    (g.absorb h mz my ny.symm _ S.fuel_fresh)) l) le_rfl).trans ?_
  pay [t.stamp.nn,t.shape.vol_nonneg]

lemma State.diag (R : D.Ready) (g : S.State)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (has : S.wallet.Has (.ofFamily fun _ : Fin 3 => .key t)) :
    S.wallet.q.diff (.single P.W t) (.single P.W t) ≤
      t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  obtain ⟨T,p,i,a⟩ := g.draw R has
  let x (j : Fin 3) : D.Tag (.key t) := p.atSlot j
  have m (j) : (x j).ticket ∈ T.box := a (p.mem j)
  have n (j k) (d : j ≠ k) : (x j).ticket ≠ (x k).ticket :=
    fun e => d (p.inj e)
  have s (j) : (Draw.single (x j)).box ⊆ T.box := by simp [m]
  rw [i.diff (.single P.W t) (.single P.W t) (.single (x 0)) (.single (x 1)) (s 0) (s 1)
    (by simpa using n 0 1 (by decide)), Draw.solo_beam, Draw.solo_beam]
  exact i.sound.diagonal R t h v _ _ _ (m _) (m _) (m 2)
    (n _ _ (by decide)) (n _ _ (by decide))

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
