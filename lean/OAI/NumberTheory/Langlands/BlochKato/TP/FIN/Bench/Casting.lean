module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Bare
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Wax
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill.Cast

/-! Reading mill bands. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP Filter Function
open scoped NNReal DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable (Q : Bench A p I)

lemma root_restore (e) {i j} (h : j ≤ i) :
    (Q.rootRay e h).comp (Q.restore e.x i) =
      (Q.east e j).comp (((Q.mx e).up h).comp (Q.left e i)) := by
  rw [rootRay,east,Beam.comp_assoc,Beam.comp_assoc,← Q.growX_left,
    ← Beam.comp_assoc _ (Q.growX _ _),Q.fits_growX e i j h h]
  rw [Beam.comp_assoc,Beam.comp_assoc]

lemma leaf_restore (e) (i j) :
    (Q.leafRay e i j).comp (Q.restore e.y i) =
      (Q.west e i j).comp (Q.right e i) := by
  rw [leafRay,west,Beam.comp_assoc,Beam.comp_assoc,Q.growY_right]

variable (n : ℕ) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t')

lemma evx (e) :
    (Q.mill w t t' le).evx e =
      ((Q.rootRay e (Q.wide_anti le)).comp (Q.restore e.x (Q.wide w t))).Γ := by
  rw [Q.root_restore]
  rfl

lemma evy (e) :
    (Q.mill w t t' le).evy e =
      ((Q.leafRay e (Q.wide w t) (Q.wide w t')).comp (Q.restore e.y _)).Γ := by
  rw [Q.leaf_restore]
  rfl


set_option backward.isDefEq.respectTransparency.types false in
lemma casts {ok} (g : Q.Cool ok) (trip : LongTrip Q.toRoute ok w t t') (hot : Q.Hot w t)
    (vm : ∀ j, (Q.sealed w t (Q.vm j)).Cart)
    (vt : ∀ j, (Q.sealed w t (Q.vx j)).Cart)
    (et : ∀ e, (Q.sealed w t' (Q.y e)).Cart)
    (onto : ∀ x, Surjective (((Q.restore x (Q.hot t)).tail bow x).f n)) :
    Q.ReadsBand n w t t' le := by
  have bond : Q.Bond w t t' le := vt
  intro k
  rewrite [band,dite_eq_left bond]
  have res := (Q.mill w t t' le).cast_band n bond et
    (Q.rootBand n (i:=Q.pole t) (j:=Q.pole t') (Q.reach le))
    (Q.leafBand n (Q.pole t) (Q.pole t'))
    (g.Vsound n (Q.pole t))
    (fun i => outerSound (Q:=Q) (w:=w) (t:=t') n (g.held.y i))
    (fun j => by
      have h := wax_restore n g.held hot j (vm j) (vt j) (onto j)
      exact h)
    (fun i v => by
      rw [Q.evx]
      have h := wax_root n i le (vt i.x) (et i)
        ((Q.restore i.x (Q.wide w t)).Γ.f n v)
      exact h)
    (fun i v => by
      rw [Q.evy]
      have h := wax_leaf n i g trip (vt i.y) (et i)
        ((Q.restore i.y (Q.wide w t)).Γ.f n v)
      exact h) k
  exact res

end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
