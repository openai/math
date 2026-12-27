module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Chord


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Filter
attribute [local instance 2000] Preorder.smallCategory

variable {K : Type} [Fintype K] {P : K → Pencil} {u : Factorial}

structure Seed (T : TilePackage u P) where
  piece : Bar K → Twist P → T.T.W.Patch
  vol {a : Bar K} (ha : a.Early) (s) : (piece a s).size = a.vol
  mono {a b : Bar K} (hb : b.Early) (h : a ≤ b) (s) : piece a s ≤ piece b s
  rect (x) : piece (x, 0) 0 = T.T.W.span x
  meet_zero {a b : Bar K} (ha : a.Early) (hb : b.Early) : piece (a ⊓ b) 0 = piece a 0 ⊓ piece b 0
  cue {s m} {f : Fin m → Bar K × Twist P} (c : Cue s f)
    {a : Bar K} (ha : a.Early) (t) :
    piece a (t + s) ≤ Finset.univ.sup (fun j => piece (a + (f j).1) (t + (f j).2))
  ok {a b : Bar K} (ha : a.Early) (hb : b.Early) (s t) :
    ∀ᶠ M in atTop, ∀ p : Sampling (T.T.W.obj M), T.T.Clean p →
      p.Ok (T.T.W.unput M (piece a s))
        (T.T.W.unput M (piece b t)) (T.T.W.unput M (piece (a + b) (s + t)))

theorem Seed.exists (T : TilePackage u P) (hg : ∀ i, (P i).IsGeom) : Nonempty (Seed T) := by
  · classical
    have : ∀ i, (P i).IsArith := fun i => (hg i).radical.isArith
    have full : ∀ i, (P i).IsFull := fun i => (hg i).isFull
    exact ⟨{
      piece := Mixed.chord T
      vol := fun _ _ => Mixed.chord_vol T full ..
      mono := Mixed.chord_mono T full
      rect := Mixed.chord_rect T full
      meet_zero := Mixed.chord_meet T full
      cue := fun {_ _ _} c {_} h => Mixed.chord_cue T full c h
      ok := Mixed.chord_ok T full
    }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
