module

public import OAI.NumberTheory.EllipticRank.FW.Board
public import OAI.NumberTheory.EllipticRank.Geo.Rise

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW
open scoped Classical Stage Shape Rise

/-- Index for one projection (hue with glyph). -/
@[ext] structure Block where
  hue : Hue
  glyph : Glyph

def Block.Compat (a b : Block) := FW.Compat a.hue a.glyph b.hue b.glyph

theorem Block.Compat.symm {a b : Block} : a.Compat b → b.Compat a := FW.Compat.symm

/-- Projected cardinality. -/
def Block.rank (a : Block) (p : Stage) := p.width (p.full a.hue)

variable {p : Stage}

def block (s : Board p) (i : Hue) : Block := ⟨i,s.glyph i⟩

def Pending (s : Board p) (i : Hue) := s.n i < p.full i

theorem compat {s : Board p} {i j : Hue} (hi : Pending s i) (hj : Pending s j) (ne : i ≠ j) :
    (block s i).Compat (block s j) :=
  s.compat hi hj ne

def Stage.blank (p : Stage) : Board p where
  n := p.full
  le _ := le_rfl
  hit := ⟨.red, by decide,rfl⟩
  glyph _ := default
  blank _ _ := rfl
  grey := rfl
  compat h := (lt_irrefl _ h).elim

instance : Nonempty (Board p) := ⟨p.blank⟩

def encodeBoard (p : Stage) : Board p ↪ (Hue → Fin (p.spec+1) × Glyph) where
  toFun s i := (⟨s.n i,Nat.lt_succ_of_le ((s.le i).trans (p.full_hi i))⟩,s.glyph i)
  inj' := by
    intro s t e
    refine Board.ext (fun i => ?_) (fun i _ => ?_)
    · exact congrArg Fin.val (congrArg Prod.fst (congrFun e i))
    · exact congrArg Prod.snd (congrFun e i)

instance : Fintype (Board p) :=
  Fintype.ofInjective _ (encodeBoard p).injective

namespace Stage
@[scoped lcash_rule] theorem card_board (p : Stage) :
    1 ≤ (Fintype.card (Board p) : ℝ) ∧ (Fintype.card (Board p) : ℝ) ≤ (p.A:ℝ)^2 := by
  refine ⟨by exact_mod_cast Fintype.card_pos,?_⟩
  have h := Fintype.card_le_of_embedding (encodeBoard p)
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,hue_card] at h
  grows [h]
end Stage

/-- Gate channel: block and bit. -/
@[ext] structure PortID where
  block : Block
  bit : ℕ

/-- Global edge (one-bit step context). -/
@[ext] structure Step (p : Stage) where
  s : Board p
  i : Hue
  active : Pending s i

namespace Step
variable (f : Step p)

def t := f.s.push f.i 1
def a := block f.s f.i

def r : Rise p :=
  ⟨f.s.toShape, f.t.toShape,f.i,f.s.push_move _ _ f.active⟩

/-- Context-independent step ID (block and count). -/
def id : PortID := ⟨f.a,f.r.bit⟩

@[simp] theorem src : f.r.src = f.s.toShape := rfl
@[simp] theorem dst : f.r.dst = f.t.toShape := rfl
@[simp] theorem hue : f.r.hue = f.i := rfl

def encode (p : Stage) : Step p ↪ Board p × Hue :=
  ⟨fun f => (f.s,f.i), fun _ _ e => Step.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

instance : Fintype (Step p) := Fintype.ofInjective _ (encode p).injective

end Step

namespace Stage
@[scoped lcash_rule lhs] theorem card_step (p : Stage) :
    (Fintype.card (Step p) : ℝ) ≤ (p.A:ℝ)^3 := by
  have h := Fintype.card_le_of_embedding (Step.encode p)
  rw [Fintype.card_prod,hue_card] at h
  grows [h]

theorem width_mono (p : Stage) : Monotone p.width := by
  intro a b h
  unfold width
  gcongr

theorem width_pos (p : Stage) (k) : 0 < p.width k := pow_pos (by decide) _

end Stage

theorem push_pending {s : Board p} {i j} (k) (ne : i ≠ j) :
    Pending (s.push j k) i ↔ Pending s i := by
  simp [Pending,ne]

theorem push_block (s : Board p) {i j} (k) (ne : i ≠ j) :
    block (s.push j k) i = block s i := by
  rw [block,s.push_glyph_off j k i ne]
  rfl

namespace Step

variable (f : Step p)

/-- Step in parallel context (used with `j` pending). -/
def slide (j) (ne : f.i ≠ j) : Step p :=
  ⟨f.s.push j 1,f.i,(push_pending 1 ne).mpr f.active⟩

theorem slide_id (j ne) : (f.slide j ne).id = f.id :=
  PortID.ext (push_block f.s 1 ne) (f.s.push_off j 1 f.i ne)

theorem slide_t (j ne) : (f.slide j ne).t = f.t.push j 1 :=
  f.s.push_comm j 1 f.i 1

end Step
end OAI.NumberTheory.EllipticRank.Geo
