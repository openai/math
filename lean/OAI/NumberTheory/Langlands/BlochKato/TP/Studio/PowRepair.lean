module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpPow

/-!
# Finite powers preserve Loom and repair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R : Type} [Ring R] (I : Type) [Finite I]

namespace Fabric

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] {F : Fabric R D}

theorem Relay.pow {c p g} (h : F.Relay c p g) : (F.pow I).Relay c p g :=
  ⟨h.monic.pow I, h.guard.pow I⟩

theorem Shuttle.pow {c a b} (h : F.Shuttle c a b) : (F.pow I).Shuttle c a b := by
  obtain ⟨p, g, q, u, f, r, t, rfl, rfl⟩ := h
  exact ⟨p, g, q, u, f.pow I, r.pow I, t.pow I, rfl, rfl⟩

end

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

theorem Debit.pow {c v} (h : F.Debit t c v) : (F.pow I).Debit t c v := by
  obtain ⟨_, _, s, h⟩ := h
  exact ⟨_, _, s.pow I, h⟩

theorem Passes.pow (h : F.Passes t a) : (F.pow I).Passes t a := by
  intro i j x ne hx ha b hb
  obtain ⟨_, d⟩ := h ne hx ha b hb
  exact ⟨_, d.pow I⟩

theorem Loom.pow (h : F.Loom t a) : (F.pow I).Loom t a where
  ok := h.ok
  pos := h.pos.pow I
  covered i _ _ d := (h.covered i d).pow I
  lower J g n hn := pow_w_van I (h.lower J g n hn)
  upper J g n hn := pow_w_van I (h.upper J g n hn)
  passes := h.passes.pow I
  reg g := (h.reg g).pow I

theorem Boost.pow (h : F.Boost t a) : (F.pow I).Boost t a where
  lower g _ J e d n hn := pow_slot_van I (h.lower g J e d n hn)
  upper g _ J e d n hn := pow_slot_van I (h.upper g J e d n hn)

end Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem Fabric.traces_pow (F : Fabric R (Paint K)) : F.Traces (F.pow I) where
  monic _ h := h.pow I
  crt h := h.pow I
  forest _ h := h.pow I
  split _ _ _ _ _ _ _ _ _ h := h.pow I

namespace Warp

variable {p : ℕ} {X : Warp R (Paint K)} {t : Bed (Pole K) (Seam K) ℝ}

theorem traces_pow (X : Warp R (Paint K)) : X.Traces (X.pow I) :=
  fun m => (X.F m).traces_pow I

theorem Merit.pow (h : X.Merit p t) : (X.pow I).Merit p t where
  flat := h.flat.pow I
  loom n := (h.loom n).pow I
  boost n := (h.boost n).pow I

theorem Repair.pow [Fact p.Prime] (h : X.Repair p t) : (X.pow I).Repair p t where
  toMerit := h.toMerit.pow I
  paddle n := (X.traces_pow I n).paddle (h.paddle n)
  cotuned n := (X.traces_pow I n).cotuned (h.cotuned n)

end Warp
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
