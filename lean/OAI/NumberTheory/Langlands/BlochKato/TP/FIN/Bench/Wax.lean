module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.ResetBand
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stop.Stencil

/-! Wax photographs on bands: local laws. -/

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

abbrev sealed (w : VPlace) (t) (N : Node K A.E.R) := (Q.frozen w t).slot N

variable {Q} {w : VPlace} {t t' : ℝ≥0} {N M : Node K A.E.R}

def wax (n) (c : (Q.sealed w t N).Cart) :
    (N.Γ (Q.wide w t)).X n →ₗ[A.E.R] (Q.stripe n (Q.pole t) N).Band :=
  c.stencil n

variable (n : ℕ)

lemma wax_change (c : (Q.sealed w t N).Cart) (d : (Q.sealed w t' M).Cart)
    {l : Beam N Q.cold M Q.cold} {h : Beam N (Q.hot t) M (Q.hot t')}
    {s : Beam N (Q.stake w t) M (Q.stake w t')}
    {f : Beam N (Q.wide w t) M (Q.wide w t')}
    (a : Moves Q.hot_le_cold Q.hot_le_cold l h)
    (b : Moves Q.wide_le_stake Q.wide_le_stake s f)
    (g : Moves Q.wide_le_hot Q.wide_le_hot h f) (z) :
    wax n d (f.Γ.f n z) =
      (Q.stripe n (Q.pole t) N).pass (Q.stripe n (Q.pole t') M)
        (h.slot.f n) (wax n c z) := by
  have k := c.stencil_map n d
    (lo:=l.slot.f n) (hi:=h.slot.f n) (stakes:=s.slot.f n) (wide:=f.slot.f n)
    (a.at_n n) (b.at_n n) (g.at_n n) z
  exact k

lemma outerSound {T} (m : N.Handle p T) :
    ((Q.sealed w t N).outer n).Sound :=
  m.up_inj Q.wide_le_stake n

lemma wax_onto (c : (Q.sealed w t N).Cart) {T} (m : N.Handle p T)
    (u : N.Focus (Q.stake w t) 0) :
    Surjective (wax n c) :=
  c.surjective_stencil n (outerSound n m) (u n 1 (by decide))

lemma wax_restore (g : Q.Held) (hot : Q.Hot w t) (x : ↥Q.J)
    (c : (Q.sealed w t (Q.vm x)).Cart) (d : (Q.sealed w t (Q.vx x)).Cart)
    (onto : Surjective (((Q.restore x (Q.hot t)).tail bow x).f n)) :
    Surjective (fun z => wax n d ((Q.restore x (Q.wide w t)).Γ.f n z)) := by
  intro v
  obtain ⟨u,hu⟩ := Q.restore_onto n t g x onto v
  obtain ⟨z,rfl⟩ := wax_onto n c (g.vm x) (hot.stake.vm x) u
  have r {i j} (h : i ≤ j) : Moves h h (Q.restore x j) (Q.restore x i) :=
    Q.fits_restore x _ _ h h
  have m := wax_change n c d (r _) (r _) (r _) z
  exact ⟨z,m.trans hu⟩


lemma wax_root (e : Edge Q.J) (le : t ≤ t')
    (c : (Q.sealed w t (Q.vx e.x)).Cart) (d : (Q.sealed w t' (Q.y e)).Cart) (z) :
    wax n d ((Q.rootRay e (Q.wide_anti le)).Γ.f n z) =
      Q.rootBand n (Q.reach le) e (wax n c z) := by
  have k := wax_change n c d
    (Q.rootMoves e _ _ le_rfl (Q.hot_anti le))
    (Q.rootMoves e _ _ (Q.stake_anti le) (Q.wide_anti le))
    (Q.rootMoves e _ _ (Q.hot_anti le) (Q.wide_anti le)) z
  exact k

lemma wax_leaf (e : Edge Q.J) {ok} (g : Q.Cool ok) (trip : LongTrip Q.toRoute ok w t t')
    (c : (Q.sealed w t (Q.vx e.y)).Cart) (d : (Q.sealed w t' (Q.y e)).Cart) (z) :
    wax n d ((Q.leafRay e _ _).Γ.f n z) =
      Q.leafBand n (Q.pole t) (Q.pole t') e (wax n c z) := by
  have k := wax_change n c d
    (g.leafMoves e _ _ g.access.cold trip.hot)
    (g.leafMoves e _ _ trip.stake trip.wide)
    (g.leafMoves e _ _ trip.hot trip.wide) z
  exact k

end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
