module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Thread

/-!
# Braided pencils suffice for paired scan sync
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable [CanvasLaw]

variable {t : Twin} {ι : Type} [Fintype ι] {d : ι → ℕ} {s : Lab.Stencil ι t.face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

/-- A sufficient condition on a pair of pencils. -/
structure Braided (W : u.Awake t.face (joint r)) (σ : Strait t)
    (p : Tracer a t d s) (q : Tracer o t d s) : Prop where
  cover : s.Covers t.face.cone
  enters : s.route.Enters (Lab.orthant ι) t.face.cone
  high : (atelier a t).High p
  cost (v : JointWord a t) (z) : costAt q (W.echo v) z = costAt p v z
  wide (v : JointWord a t) : ∀ᶠ z in probeHigh d, σ.Wide (costAt p v z)
  lace (v : JointWord a t) (z) :
    (coreFilm p).live (trunk v) z →
      ∀ n y, Lace W v p q z n y

variable {W : u.Awake t.face (joint r)} {σ : Strait t}
variable {p : Tracer a t d s} {q : Tracer o t d s}

private theorem exposed {v : JointWord a t} {D : MintHere a}
    (X : Visit σ v D) {z} (hz : X.p = slot p (Probe.bundle d z)) :
    Nonempty (X.win.look ≅ (searchlight p D).read z) := by
  change Nonempty (view D X.p ≅ _)
  rw [hz]
  exact ⟨(expose p D _).symm⟩

theorem Braided.sync [ScannerLaw]
    (B : Braided W σ p q)
    (a₀ : Polished a t) (o₀ : Polished o t) (g₀ : Timber a t)
    (v : JointWord a t)
    (n : Mint (mirror e t)) (m : n.Good 1) :
    Sync W σ v n := by
  have x := good_front (plugged t u) m
  have y := good_back m
  refine ⟨_,atTop,_,_,good_scan p a₀ x B.enters,good_scan q o₀ y B.enters,?_⟩
  obtain ⟨X⟩ := a₀.choose_spec.sightline .direct x
  obtain ⟨Y⟩ := o₀.choose_spec.sightline .direct y
  have w : ∀ᶠ z in probeHigh d, (coreFilm p).live (trunk v) z := B.high _
  filter_upwards [eventually_map.mp (w.and (B.wide v))] with z hz
  obtain ⟨_,_,c,l,r⟩ := window_pair W v p q (Probe.bundle d z) n a₀ o₀ g₀ B.cover B.high m
    X Y hz.2 (B.cost ..) (B.lace _ _ hz.1 ..)
  exact ⟨_,_,c,exposed _ l,exposed _ r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
