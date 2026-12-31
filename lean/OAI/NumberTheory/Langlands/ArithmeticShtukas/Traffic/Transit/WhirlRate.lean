module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.WhirlScan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips.Resilient
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Proxy
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowMove
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowRate

/-!
# Whirling a proxy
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

variable [Theme.GrowLaw] [BookLaw] [CableKit]
    (b : G.Parade D q (g.district s I) (fun k => g.district s (J k)) r.f)
    (hi : G.Drum (g.district s I) (fun k => g.district s (J k)) p.slot r (p.palette U) i)
    (hh : g.Weave s U h) (rows : ∀ᶠ k in X.f, g.Weave s (V k) (h ∘ r.row k))
include b hi hh rows

variable [Price.InitialAPI] {a : Tips D G}

lemma whirl_rate (hp : p.Short) (z : a.Resilient) (c : I → Multiplier)
    {u₀ v} (s₀ : G.Proxy D r p.face i u₀ v) :
    Tendsto (fun k => (u.whirl D p (r.pad G i k) (h ∘ r.row k)).pull
      (a.read (c ∘ r.row k) p (r.pad G i k)) (v k)) X.f
      (𝓝 ((u.whirl D p i h).pull (a.read c p i) u₀)) :=
  Venue.Sleeve.rate (z.scan (r := r) hp hi.apt b.ci b.bij
    (hi.rows.mono fun _ hk => hk.apt) hi.sync_rows c)
    (s₀.move (w.whirl_slab b hi hh rows hp))

end Traffic.Transit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
