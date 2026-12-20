module
public import OAI.NumberTheory.EllipticRank.Gate.Tone
public import OAI.NumberTheory.EllipticRank.Gate.Plain
public import OAI.NumberTheory.EllipticRank.Arrow.Lane
public import OAI.NumberTheory.EllipticRank.Housing.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv Arrow Housing

namespace Script

variable (t : Script) (r : Shard)

/-- Restrict to mark keys. -/
def lyr (p : t.Price r) : Db (aln (t.S r) t.Mark) t.clock :=
  p ∘ (t.read r).query

open Mark

/-- Preservation by slot operations (via sum test, no gate nodes). -/
def PlainSum (p : t.Price r) (u : t.U) (s : t.stock.Scalar) : ℝ :=
  let c := Ctx.single (aln (t.S r) t.Mark) (mask (some u))
  let f := t.slotMul r s
  (t.lyr r p).ent (c.prod c)
    (fun z i => z.2 i + (f (z.1 i).1, f (z.1 i).2))

/-- Lyric constraints at mark keys. -/
structure Voice (p : t.Price r) : Prop where
  graph (a) (ha : Gate t.stock a) : IsGraph (t.lyr r p) t.s (gate a)

  playAdd (a b) (ha : Gate t.stock a) (hb : Gate t.stock b)
      (h : Gate t.stock (a+b)) :
    Adds (t.lyr r p) t.s (gate a) (gate b) (gate (a+b))

  lane (a L) (ha : Gate t.stock a) :
    Slides (t.lyr r p) t.s (t.laneMul r L) (t.laneMul r L) (gate a) (gate a)

  post (s a) (hs : Scalar t.stock s) (ha : Gate t.stock a)
      (h : Gate t.stock (t.stock.post s a)) :
    Slides (t.lyr r p) t.s (t.slotMul r s) LinearMap.id
      (gate a) (gate (t.stock.post s a))

  pre (s a) (hs : Scalar t.stock s) (ha : Gate t.stock a)
      (h : Gate t.stock (t.stock.pre a s)) :
    Slides (t.lyr r p) t.s LinearMap.id (t.slotMul r s)
      (gate (t.stock.pre a s)) (gate a)

  missing (a) (ha : Gate t.stock a) (h : Missing t.toEnv t.stock a) :
    Slides (t.lyr r p) t.s LinearMap.id 0 (gate a) (gate a)

  square (a b c d) (ha : Gate t.stock a) (hb : Gate t.stock b)
      (hc : Gate t.stock c) (hd : Gate t.stock d)
      (h : Square t.toEnv t.stock c a d b) :
    Squares (t.lyr r p) t.s (gate a) (gate b) (gate c) (gate d)

  keeps (a) (ha : Gate t.stock a) (u : t.U) (b)
      (good : t.Limit r (t.item u) b) :
    Keeps (t.lyr r p) (b - (t.lyr r p).rate (mask (some u)) + t.s)
      (mask (some u)) (mask (some u)) (gate a) (gate a)

  keepsSlot (s) (hs : Scalar t.stock s) (u : t.U) (b)
      (good : t.Limit r (t.item u) b) : t.PlainSum r p u s ≤ b + t.s

  active (a) (tol) (nn : 0 ≤ tol) (h : Ready t.toEnv t.stock tol a) :
    Active (t.lyr r p) (tol * (t.S r).vol + t.s) (gate a)
