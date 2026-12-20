module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Support
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Defs

/-! The collision shelf. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

inductive Addr
  | packet (j : ℕ)
  | beam (j : ℕ)
  | desk (j : ℕ) (c : Load)

open Addr

instance : DecidableEq Addr := Classical.typeDecidableEq _

def rail : Addr → ℕ
  | packet j | desk j _ => encode (j, false)
  | beam j => encode (j, true)

def pad (j : ℕ) : Finset Addr := {packet j} ∪ {beam j}

def reland (π : ℕ → ℕ) : Addr → Addr
  | packet j => packet (π j)
  | beam j => beam (π j)
  | desk j c => desk (π j) c

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]

def cap (p : Param) (c : Load) := ∑ j ∈ c.s, c.w j * p.L^2

def beta (p : Param) (t : Torch W R ι κ) := p.P * p.alpha / 0.1 * t.gen.size

def base (L : Lodge W R) (t : Torch W R ι κ) (price : Load → Price W R) : Addr → W.C.Ob
  | packet _ => L.pkt
  | beam _ => t.fresh
  | desk _ c => (price c).aux

def Ready (p : Param) (L : Lodge W R) (v : W.Place)
    (t : Torch W R ι κ) (err : ℝ) (c : Load) (P : Price W R) : Prop :=
  ∀ {j}, j ∈ c.s → ∀ {A f}, Bid L.rel A f (cap p c) →
    L.OK v p.T err (P.aux * A)
      ((beta p t * (c.w j)⁻¹) • P.eval (A * L.pkt)
        (fun r => f r * ((c.w j * t.gen.size⁻¹) • t.tag r)))

variable [W.Strict] [BackAPI]

/-- Finite and global input data. -/
structure Board (M : Type 1) [RankLat M] (p : Param) (L : Lodge W R)
    (v : W.Place) (t : Torch W R ι κ) (ρ err : ℝ) where
  lodge : L.Good v
  torch : t.Good L p ρ
  price : Load → Price W R
  good (c) : (price c).Good L.rel
  ready (c) : Ready p L v t err c (price c)
  atlas : Atlas (base L t price) M

namespace Board

variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)

def left (j : ℕ) := b.atlas.port (packet j)
def right (j : ℕ) := b.atlas.port (beam j)
def pairChart (j : ℕ) := b.left j * b.right j
def next (j : ℕ) (i : ι) := (b.pairChart j).pre (t.move i)

omit [BackAPI] in
theorem sides (j : ℕ) : Disjoint ({packet j} : Finset Addr) {beam j} := by simp

theorem loc_left (j) : b.atlas.Loc {packet j} L.pkt (b.left j) :=
  b.atlas.loc_port _

theorem loc_right (j) : b.atlas.Loc {beam j} t.fresh (b.right j) :=
  b.atlas.loc_port _

theorem loc_pair (j) : b.atlas.Loc (pad j) (L.pkt * t.fresh) (b.pairChart j) :=
  (b.loc_left j).mul (b.loc_right j) (sides j)

theorem loc_next (j i) : b.atlas.Loc (pad j) (L.pkt * t.fresh) (b.next j i) :=
  (b.loc_pair j).pre (b.torch.on i) (b.torch.iso i)

abbrev blk := b.atlas.block rail
def singleHit (j : ℕ) (i : ι) := b.atlas.spin (b.pairChart j) (b.next j i)
def singleTag (j : ℕ) (r : R) := dil t.gen.size⁻¹ (b.atlas.send (b.left j) (t.tag r))
def singleGen (j : ℕ) := dil t.gen.size⁻¹ (b.atlas.send (b.right j) t.gen)

/-- Witness that y at scale beta is cheap, in a spectator chart away
from the pad plus the designated packet. -/
structure Fits (j : ℕ) (y : F M) (s : Finset Addr) (A : W.C.Ob) (e : Chart W Addr)
    (f : W.G.Back.NFlag) : Prop where
  loc : b.atlas.Loc s A e
  away : Disjoint s (pad j)
  cheap : L.OK v p.T err A f
  image : b.atlas.send (e * b.left j) f = dil (beta p t) y

def OK (j : ℕ) (y : F M) : Prop := ∃ s A e f, b.Fits j y s A e f

include b

theorem size_lb : 1 ≤ t.gen.size := b.torch.size.1

theorem size_pos : 0 < t.gen.size := zero_lt_one.trans_le b.size_lb

theorem beta_bounds : 0 ≤ beta p t ∧ beta p t ≤ p.P^2 := by
  unfold beta
  constructor
  · exact mul_nonneg (by money) b.size_pos.le
  · refine (mul_le_mul_of_nonneg_left b.torch.size.2 (by money)).trans ?_
    money

end Board
end OAI.NumberTheory.BSD.RADCOM.C14.Shelf
