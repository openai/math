module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CastList

/-!
# Station presentation and tickets
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] 

namespace Office

open Patchwork
variable {o : Office d}

variable (o)

@[instance_reducible] def proj (p : Nat.Primes) (s : ℕ) : Projection o.K s := ⟨_, Harp.atBs (B.prime p)⟩

variable {s : ℕ}

abbrev D (j : d.c.space p s) := (d.c.X s).localD p j
abbrev place (j : d.c.space p s) := (d.c.S s).samples.loc p j
abbrev hop (j : d.c.space p s) :=
  ((d.c.X s).path p (((d.c.X s).world p).eval j)).emb

def fence (j : d.c.space p s) :=
  (show Epoch p d.c.N from ⟨fun _ => place j, d.c.ap⟩).fence s

abbrev tariff (j : d.c.space p s) := (D j).tariff (fence j)

abbrev SetPiece (j : d.c.space p s) :=
  Patch (tariff j).K ((o.proj p s).space o.row)

namespace Side
variable {o} (t : o.Side)

abbrev ply (k : ℝ) (j : d.c.space p s) :=
  (o.V.story.ply (place j) d.c.ap (hop j) s 0 t.u k).pull (o.V.word s)

abbrev rebate (k : ℝ) (j : d.c.space p s) :=
  -(t.ply k j).val.price.toReal / 2

abbrev voice (k : ℝ) (j : d.c.space p s) :=
  (D j).singlePatch (fence j) ((o.proj p s).space o.mic) (t.ply k j) (t.rebate k j)

@[instance_reducible] def stage (k : ℝ) (r : Reed (Harp.port p o.A)) (j : d.c.space p s) :
    o.SetPiece j :=
  let l := o.proj p s
  let e := l.mul o.star o.mic
  ((r.patch _ (l.space o.star)).tensor (t.voice k j)).act e.hom e.inv

lemma on_stage (k : ℝ) (r : o.StringSet p) (i : d.c.Sky p) :
    (t.part k r i).patch s = t.stage k (r s) (i.rep s) := rfl

end Side

variable {o}

def Nightly (x : d.Frame p o.row) : Prop :=
  ∃ f : ∀ s (j : d.c.space p s), o.SetPiece j,
    ∀ i s, (x i).strip.patch s = f s (i.rep s)

variable {x y : d.Frame p o.row}

omit [VerticalSystem] in
lemma Nightly.ticket (hx : Nightly x) (hy : Nightly y) : Ticket x y := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  refine ⟨fun J s j => (tariff j).p (scale s * J)
    ((f s j).connect ((o.proj p s).map _ _ (aid _)) (g s j)),
    fun i J s => ?_⟩
  dsimp only
  rw [←hf, ←hg]
  rfl

abbrev acted (x : d.Frame p o.row) : d.Frame p o.row :=
  fun i => (d.screen o.n i).charts.act o.e (x i)

omit [VerticalSystem] in
lemma Nightly.act (hx : Nightly x) : Nightly (acted x) := by
  obtain ⟨f,hf⟩ := hx
  refine ⟨fun s j => (f s j).act ((o.proj p s).map _ _ o.e.hom)
    ((o.proj p s).map _ _ o.e.inv), fun i s => ?_⟩
  dsimp only
  rw [←hf]
  rfl

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
