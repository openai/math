module
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open Gate Gems DeskTheory Real

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

/-- Integer-coordinate log bound `w` (raw, not divided by n). -/
def Box (w : ℝ) (x : p.Line) :=
  ∀ j, z.Range w (x j)

/-- A timbrous line. -/
def Timbre (c : z.StageDoor) (x : c.Ω → p.Line) :=
  ∀ j, z.Timbre c (fun a => x a j)

/-- Range and timbre for all voices. -/
structure Blend (c : z.StageDoor) (w : ℝ) (x : c.Ω → p.Line) : Prop where
  range a : p.Box w (x a)
  timbre : p.Timbre c x

variable {p}
variable {u w : ℝ}

section
variable {x y : p.Line}

lemma Box.mono (h : p.Box u x) (e : u ≤ w) : p.Box w x := fun j => (h j).mono e

lemma Box.neg (h : p.Box u x) : p.Box u (-x) := fun j => (h j).neg

lemma Box.add (hx : p.Box u x) (hy : p.Box w y) : p.Box (max u w + 1) (x + y) :=
  fun j => (hx j).add (hy j)

lemma Box.zero (h : p.Box u x) (e : u < 0) : x = 0 := funext fun j => (h j).zero e

/-- Decode recording exactly inside a narrow box. -/
lemma Box.replay_record (h : p.Box w x) (room : 2 * exp w < (2:ℝ)^z.dial.k) :
    p.replay (p.record x) = x := by
  funext j v
  apply z.encode.injective
  funext i
  simp only [replay, record_ear,z.replay_coord,z.record_coord]
  apply (ZMod.valMinAbs_spec ..).mpr

  have t := abs_le.mp (h j v i)
  refine ⟨rfl, ?_, ?_⟩
  · exact_mod_cast (show -((2:ℝ)^z.dial.k) < (z.encode (x j v) i : ℝ) * 2 by linarith)
  · exact_mod_cast (show (z.encode (x j v) i : ℝ) * 2 ≤ (2:ℝ)^z.dial.k by linarith)

lemma Box.eq_of_record (hx : p.Box w x) (hy : p.Box w y)
    (room : 2 * exp w < (2:ℝ)^z.dial.k) (e : p.record x = p.record y) :
    x = y := by rw [← hx.replay_record room, e,hy.replay_record room]

end

variable {c d : z.StageDoor} {x y : c.Ω → p.Line}

lemma Blend.mono (h : p.Blend c u x) (e : u ≤ w) : p.Blend c w x :=
  ⟨fun a => (h.range a).mono e,h.timbre⟩

lemma Blend.neg (h : p.Blend c u x) : p.Blend c u (-x) :=
  ⟨fun a => (h.range a).neg,fun j => (h.timbre j).neg⟩

lemma Blend.add (hx : p.Blend c u x) (hy : p.Blend c w y) :
    p.Blend c (max u w + 1) (x + y) :=
  ⟨fun a => (hx.range a).add (hy.range a),fun j => (hx.timbre j).add (hy.timbre j)⟩

lemma Blend.left (h : p.Blend c u x) :
    p.Blend (c.prod d) u (x ∘ Prod.fst) :=
  ⟨fun a => h.range a.1,fun j => (h.timbre j).left⟩

lemma Blend.right (h : p.Blend c u x) :
    p.Blend (d.prod c) u (x ∘ Prod.snd) :=
  ⟨fun a => h.range a.2,fun j => (h.timbre j).right⟩

variable [Laws z.theater.P]

/-- Line entropy cap via individual timbre caps and subadditivity. -/
lemma Blend.cap (h : p.Blend c w x) (pos : 0 ≤ w) :
    c.ent x / z.stage.E z.shard ≤ Nat.card p.T * ((w + 2) / z.n) := by
  rw [div_le_iff₀ (z.stage.E_pos _),mul_assoc,← Gate.FSum.const]
  exact (subadd c x).trans (Gate.FSum.le fun j =>
    (div_le_iff₀ (z.stage.E_pos _)).mp ((h.timbre j).cap pos (fun a => h.range a j)))

lemma Blend.record_cap (h : p.Blend c w x) (pos : 0 ≤ w) :
    c.ent (p.record ∘ x) / z.stage.E z.shard ≤ Nat.card p.T * ((w + 2) / z.n) :=
  (div_le_div_of_nonneg_right (c.ent_comp_le _ _) (z.stage.E_pos _).le).trans (h.cap pos)
