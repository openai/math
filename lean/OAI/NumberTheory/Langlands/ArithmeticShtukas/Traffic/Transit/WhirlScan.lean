module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.WhirlLeg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchSlab
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivered
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Whirl through palette sample
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {r : ParadeRhythm X V U} {p : Spark g} {i j : G.Pad U}
    {h : I → s.Packet → TimeGroup K} {δ : g.d.Leg → ℝ}

namespace Traffic.Transit

open Lab _root_.CategoryTheory
variable {q : Fuel} {u : Traffic R G s} (w : u.Transit D q S)
include w

variable [Theme.GrowLaw] [BookLaw] [CableKit] [Price.InitialAPI]
    (b : G.Parade D q (g.district s I) (fun k => g.district s (J k)) r.f)
    (hi : G.Drum (g.district s I) (fun k => g.district s (J k)) p.slot r (p.palette U) i)
    (hh : g.Weave s U h) (rows : ∀ᶠ k in X.f, g.Weave s (V k) (h ∘ r.row k))
include b hi hh rows

lemma twirl_slab (hj : G.Drum (g.district s I) (fun k => g.district s (J k)) p.slot r
    (p.twirl U h) j) :
    Slab X (G.stalls D r p.face i) (G.stalls D r p.face j)
      (D.dispatch (u.weave (.id U) h) (G.gPatch (p.twirl U h).toRamp) p.face p.face i j)
      (G.scan D r p.face i) (G.scan D r p.face j)
      (fun k => D.dispatch (u.weave (.id (V k)) (h ∘ r.row k))
        (G.gPatch (p.twirl (V k) (h ∘ r.row k)).toRamp) p.face p.face
        (r.pad G i k) (r.pad G j k)) := by
  obtain ⟨δ, hδ⟩ := hh.driftTo
  obtain ⟨d, hd⟩ := Gov.oft (rows.mono fun _ hw => hw.driftTo)
  have lim : Tendsto d X.f (𝓝 δ) := glimpse (f := r.f) hδ hd
  have pos : PosRate X (g.clock.vol ∘ d) :=
    ⟨_, g.clock.vol_pos _, (g.clock.continuous_vol.tendsto _).comp lim⟩
  refine (w.delivers hh hi.toHere hj.toHere hδ).pieces w.law b.ci b.bij b.bij
    (k' := fun k => u.weave (.id (V k)) (h ∘ r.row k))
    (rows.mono fun _ hk => w.sample _ hh hk) hi.sync_rows hj.sync_rows pos ?_
  filter_upwards [rows, hi.rows, hj.rows, hd] with k hk hi hj hd
  exact w.delivers (p := p) hk hi hj hd

lemma whirl_slab (hp : p.Short) :
    Slab X (G.stalls D r p.face i) (G.stalls D r p.face i)
      (u.whirl D p i h) (G.scan D r p.face i) (G.scan D r p.face i)
      (fun k => u.whirl D p (r.pad G i k) (h ∘ r.row k)) := by
  obtain ⟨j, hj⟩ := b.drum_exists hi.steady (hp.twirl_pal hh)
    (rows.mono fun _ hk => hp.twirl_pal hk)
  rw [w.whirl_eq hh hi.toHere hj.toHere hp]
  refine ((w.twirl_slab b hi hh rows hj).comp (b.slab hj hi)).congr ?_
  filter_upwards [rows, hi.rows, hj.rows] with k hk hi hj
  exact (w.whirl_eq hk hi hj hp).symm

end Traffic.Transit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
