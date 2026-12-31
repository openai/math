module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Fit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Duet

/-!
# Boxes over a venue

A family of slots receiving the joint action of the light algebras.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}


variable (V) in
structure Box where
  n : ℕ
  s : Set (Paint K)
  d : Paint K
  over : V.Over n s d

abbrev Over.box {n s d} (g : V.Over n s d) : V.Box := ⟨n,s,d,g⟩

abbrev Box.obj (i : V.Box) : DC R₀ := (W.F i.n).slot i.s i.d

abbrev Box.l (i : V.Box) : Light p →+* End i.obj :=
  (V.lx i.n).act i.over.left

abbrev Box.r (i : V.Box) : Light p →+* End i.obj :=
  (V.ly i.n).act i.over.right

variable (V) in
inductive Straight : {i j : V.Box} → (i.obj →+ j.obj) → Prop
  | move {n s d s' d'} (g : V.Over n s d) (g' : V.Over n s' d')
      (le : d ≤ d') (k : (W.F n).To s d s' d') :
      Straight (i := g.box) (j := g'.box) k.map.f.toAddMonoidHom
  | down {n m s d} (g : V.Over n s d) (g' : V.Over m s d) (le : m ≤ n) :
      Straight (i := g.box) (j := g'.box) ((W.slot s d).down le).f.toAddMonoidHom

variable (V) in
structure Rhythm : Prop extends V.PairGood where
  nn : 0 ≤ V.e
  leftDown {n m s d} (g : V.Over n s d) (g' : V.Over m s d) (le : m ≤ n) a z :
    ((W.slot s d).down le).f ((g.box.l a).f z) =
      (g'.box.l a).f (((W.slot s d).down le).f z)
  rightDown {n m s d} (g : V.Over n s d) (g' : V.Over m s d) (le : m ≤ n) a z :
    ((W.slot s d).down le).f ((g.box.r a).f z) =
      (g'.box.r a).f (((W.slot s d).down le).f z)

namespace Rhythm

variable (g : V.Rhythm)

def run (i : V.Box) : Duet p →+* End i.obj :=
  R.Double.pair i.l i.r (g.comm _ i.over.left i.over.right)

@[simp] lemma run_L (i : V.Box) (a) : g.run i (Duet.L a) = i.l a :=
  R.Double.pair_left ..

@[simp] lemma run_R (i : V.Box) (a) : g.run i (Duet.R a) = i.r a :=
  R.Double.pair_right ..

lemma run_tag (i : V.Box) (F r s) :
    g.run i (Duet.tag p F r s) = i.l (badge p F r).ind * i.r (badge p F s).ind := by
  simp [Duet.tag, Duet.box]

lemma run_gap (i : V.Box) (I J) :
    g.run i (Duet.gap I J) = i.l I.zone.ind * i.r J.zone.ind := by
  simp [Duet.gap, Duet.box]

lemma run_natural {i j : V.Box} {f : i.obj →+ j.obj}
    (hf : V.Straight f) (a : Duet p) (z : i.obj) :
    f ((g.run i a).f z) = (g.run j a).f (f z) := by
  induction a using R.Double.induction generalizing z with
  | left a =>
    rw [run_L, run_L]
    cases hf with
    | move u v le k => exact (V.lx _).natural u.left v.left le k a z
    | down u v le => exact g.leftDown u v le a z
  | right a =>
    rw [run_R, run_R]
    cases hf with
    | move u v le k => exact (V.ly _).natural u.right v.right le k a z
    | down u v le => exact g.rightDown u v le a z
  | add a b ha hb => simp [ha,hb]
  | mul a b ha hb => simp [ha,hb]

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
