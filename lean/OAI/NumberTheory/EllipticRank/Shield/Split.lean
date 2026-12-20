module

public import OAI.NumberTheory.EllipticRank.Shield.Balance
public import OAI.NumberTheory.EllipticRank.Down.SoundScan

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Split
variable {z : Plates true} [Rooted z] [HIdx z.L] {r : Rolling z} {b : Span z}

local instance (r : Rolling z) (b : Span z) : HIdx (r.trial b).L :=
  inferInstanceAs (HIdx z.L)

variable (t : Deck (r.trial b).toPlates)

def side (c : Span z) : Deck (r.trial c).toPlates := { t with }

def root : Deck z :=
  { t with
    charge := by
      have le : z.sharp ≤ (r.trial b).sharp := by
        rw [Rooted.sharp]
        exact (r.trial b).sharp_ge
      have g := t.charge
      change (r.trial b).fare t.p _ ≺ₐ[z.sharp.v] 1
      trop only [le,g] }

variable (a : Stencil) [z.G.Small a.I]

local instance (r : Rolling z) (b : Span z) (I : NSA.Obj.{0}) [z.G.Small I] :
    (r.trial b).G.Small I := inferInstanceAs (z.G.Small I)

omit [HIdx z.L] in
lemma thin (hz : Thin z) (r : Rolling z) (c : Span z) : Thin (r.trial c).toPlates :=
  ⟨hz.mod,hz.test⟩

abbrev tri (G : Scale) (x y z : G.R) := x+y+z

lemma cost_split (hz : Thin z) (c d : Span z)
    (eq : z.unit = b.amount + c.amount + d.amount) :
    tri z.G (t.cost a) ((side t c).cost a) ((side t d).cost a) =
      (root t).cost a := by
  rw [t.cost_formula _ (thin hz ..), (side t c).cost_formula _ (thin hz ..),
    (side t d).cost_formula _ (thin hz ..), (root t).cost_formula _ hz, eq,
    add_mul, add_mul]
  rfl

lemma fee_split (split : r.SoundScan) :
    ∃ c d : Span z, z.unit = b.amount + c.amount + d.amount ∧
      tri z.G (t.fee a) ((side t c).fee a) ((side t d).fee a) ≤ (root t).fee a := by
  obtain ⟨c,d,h,k⟩ := split b
  refine ⟨c,d,h,?_⟩
  rw [t.fee_fluency, (side t c).fee_fluency, (side t d).fee_fluency, (root t).fee_fluency]
  exact k t.s t.live t.live t.p t.has a.I ((root t).out a) ((root t).path a)
    (by legal) (by legal) (fun i => t.cut_le _) ((root t).path_flies _)
    (fun e => (side t e).path_flies _)

private lemma peel {G : Scale} {P Q x y z l m n ε : G.R}
    (u : tri G x y z ≤ P) (v : tri G l m n = Q)
    (h : m ≤ y) (k : n ≤ z) (w : P - Q ≤ ε) :
    x ≤ l + ε := by
  unfold tri at *
  linarith

lemma bridge (gz : Gauges z) (hz : Thin z) (split : r.SoundScan)
    (l u : Stencil) [z.G.Small l.I] [z.G.Small u.I]
    (p : Profile t.span)
    (below : ∀ k, l.depth k ≤ p.target k)
    (above : ∀ k, p.target k ≤ u.depth k)
    {ε : (r.trial b).G.R} (w : (root t).vol u - (root t).vol l ≤ ε) :
    t.fee u ≤ t.cost l + ε := by
  obtain ⟨c,d,h,k⟩ := fee_split t u split
  have sib (e : Span z) : (side t e).cost l ≤ (side t e).fee u :=
    ((side t e).scan_mono l (fun i => (below i).trans (above i)) _).trans ((side t e).fee_lower u)
  exact peel (G := z.G) k (cost_split t l hz c d h) (sib c) (sib d)
    (((root t).gauge_bound gz l u (fun i j => (below i).trans
      ((p.slope i j).trans (by have v := above j; standardize with v; omega)))).trans w)

lemma balance (gz : Gauges z) (hz : Thin z) (split : r.SoundScan) :
    t.Balance := by
  intro p l u _ _ below above
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨m,n,_,_,low,high,w⟩ := (root t).fine p hz h
  exact (t.scan_mono l (fun i => (below i).trans (high i)) _).trans
    ((bridge t gz hz split m n p low high w).trans
      (add_le_add (t.scan_mono m (fun i => (low i).trans (above i)) _) le_rfl))
