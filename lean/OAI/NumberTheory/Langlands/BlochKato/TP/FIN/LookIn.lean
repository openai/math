module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Casting
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.ManifestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Pavilion
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Loft
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Rig.Diapason

/-! Festival manifest. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP Local Filter Function
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop}

-- Single-D version of Diapason.
lemma Rig.early (g : Q.Rig ok) :
    ∃ h, ∀ᶠ D in atTop, ok (Q.vary D).day ((Q.vary D).hot h) := by
  obtain ⟨yes,go,big,endly⟩ := g.tickets
  obtain ⟨h,ha⟩ := ((falling 0).eventually (endly arch g.infinity 0)).exists
  have bulk : ∀ᶠ (D : ℝ≥0) in atTop, ∀ v ∈ Q.S, yes v D D := by
    rw [eventually_all_finset]
    intro v hv
    filter_upwards [duration_top.eventually (big v hv)] with D hd
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    exact hd _ (le_mul_of_one_le_left D.2 (by linarith))
  use h
  filter_upwards [bulk] with D yesD
  let R := (Q.vary D).toRoute
  have infi : arch ∈ R.S := g.infinity
  apply go R.day (R.hot h) (R.day_here infi) (R.hot_here infi)
  intro v hv
  rcases eq_or_ne v arch with rfl | ne
  · rw [R.day_arch infi,R.hot_arch infi]
    simpa only [zero_sub] using ha
  rw [R.day_ne ne,R.hot_ne ne,R.cold_eq hv]
  exact yesD v hv

end Bench

/-- Excision input from Blade. -/
def FrozenCart : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {p : ℕ} [Fact p.Prime] {E : Point} {N : Node K E.R} {T},
    N.Handle p T → ∀ (R : Route) {w}, w ≠ arch → ∀ t, ((R.frozen w t).slot N).Cart


namespace Bench

lemma Cool.manifest_often [Fabric.ForestTheorem] (cart : FrozenCart)
    {Q : Bench A p I} {ok : Holes → Holes → Prop} (g : Q.Cool ok)
    {h} (early : ok Q.day (Q.hot h)) (low : Q.Color (Q.hot h) 1)
    (onto : ∀ t x n, Surjective (((Q.restore x (Q.hot t)).tail bow x).f n))
    (w) (hw : w ∈ Q.S) (ne : w ≠ arch) :
    ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t', ∀ n,
      Q.Manifest n w t t' le := by
  filter_upwards [heat g.held w] with t hot
  filter_upwards [heat g.held w,g.access.trips w hw ne t,eventually_ge_atTop h]
    with t' hot' trip small le n
  exact g.manifest n le trip.hot early low small hot hot'
    (Q.casts n w t t' le g trip hot
      (fun x => cart (g.held.vm x) Q.toRoute ne t)
      (fun x => cart (g.held.vx x) Q.toRoute ne t)
      (fun e => cart (g.held.y e) Q.toRoute ne t')
      (fun x => onto t x n))

end Bench

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem lookIn [Fabric.ForestTheorem] (cart : FrozenCart)
    (fr : Fabric.FrostTheorem) (rc : Pixel.ReceiptAPI K) :
    ManifestAPI K := by
  intro A p _ I _ _ F g
  filter_upwards [Board.nimble p] with b nimble
  have r := g.rig nimble rc fr 0
  obtain ⟨h,early⟩ := r.early
  filter_upwards [g.cool nimble rc fr,early,r.color_fee h] with D c fee low
  apply Bench.Cool.manifest_often cart c fee low
  intro t x n
  rw [(F.bench b D).restore_jump]
  exact (g.off_jump (b:=b) D c.ready.a_lt_C.le _ _ _ _ (by intro e; cases e) n).2

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
