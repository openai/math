module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Box
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade

/-!
# Diagram and bank on a gap summand

Along with the straight maps put in loops at each box. This guarantees
the bank action respects the complex operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


def stride (a : Duet p) (i : V.Box) : AddMonoid.End i.obj :=
  (g.run i a).f.toAddMonoidHom

@[simp] lemma stride_apply (a : Duet p) (i : V.Box) (z : i.obj) :
    g.stride a i z = (g.run i a).f z := rfl

structure Loop (u : ∀ i : V.Box, AddMonoid.End i.obj) : Prop where
  natural {i j} {f} (hf : V.Straight (i := i) (j := j) f) (z) :
    f (u i z) = u j (f z)
  move (i a z) : u i ((g.run i a).f z) = (g.run i a).f (u i z)

inductive Edge : {i j : V.Box} → (i.obj →+ j.obj) → Prop
  | step {i j : V.Box} {f : i.obj →+ j.obj} : V.Straight f → Edge f
  | loop {u} (h : g.Loop u) (i) : Edge (u i)

abbrev hall : R.Arcade := {
  I := V.Box
  V := fun i => i.obj
  edge := g.Edge
}

lemma stride_loop (a) : g.Loop (g.stride a) where
  natural hf z := g.run_natural hf a z
  move i b z :=
    DFunLike.congr_fun (congrArg Hom.f (((Commute.all a b).map (g.run i)).eq)) z

lemma stride_natural (a) : g.hall.Natural (g.stride a) := by
  intro i j f hf z
  cases hf with
  | step h => exact g.run_natural h a z
  | loop h i => exact h.move i a z

lemma stride_central (a) : g.hall.Central (g.stride a) :=
  fun _ hu i z => (hu (Edge.loop (stride_loop g a) i) z).symm

variable (I J : Gap p)

abbrev band : g.hall.Band where
  project := g.stride (Duet.gap I J)
  natural := g.stride_natural _
  central := g.stride_central _
  idem i z := by
    have e := congrArg (g.run i) (Duet.gap_mul_self I J)
    rw [map_mul] at e
    exact DFunLike.congr_fun (congrArg Hom.f e) _

abbrev vault := (g.band I J).Bank

private def dep (a : Duet p) : g.vault I J :=
  (g.band I J).create (g.stride (Duet.gap I J * a))
    (g.stride_natural _) (g.stride_central _) fun i z => by
      have e : g.run i (Duet.gap I J) * g.run i (Duet.gap I J * a) =
          g.run i (Duet.gap I J * a) := by
        rw [← map_mul, ← mul_assoc, Duet.gap_mul_self]
      exact DFunLike.congr_fun (congrArg Hom.f e) _

open R.Arcade.Band

private lemma dep_act (a) :
    (g.dep I J a).act = g.stride (Duet.gap I J * a) :=
  create_act ..

@[no_expose] def deposit : Duet p →+* g.vault I J where
  toFun := g.dep I J
  map_zero' := by ext; rw [dep_act,mul_zero,Bank.zero_act]; simp
  map_one' := by ext; rw [dep_act,mul_one,Bank.one_act]
  map_add' a b := by
    ext
    rw [dep_act,mul_add,Bank.add_act,dep_act,dep_act]
    simp
  map_mul' a b := by
    ext
    rw [dep_act, Bank.mul_act, dep_act, dep_act,
      show Duet.gap I J * (a*b) = Duet.gap I J * a * (Duet.gap I J * b) by
        rw [mul_mul_mul_comm _ a _ b, Duet.gap_mul_self]]
    simp only [stride_apply,map_mul,Hom.mul_f,LinearMap.comp_apply]

lemma deposit_act (a) (i : V.Box) (z : i.obj) :
    (g.deposit I J a).act i z = (g.run i (Duet.gap I J * a)).f z := by
  change (g.dep I J a).act i z = _
  rw [dep_act]
  rfl

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
