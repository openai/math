module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Local-window signal tests: interface

For the elementary tube definitions see `Geometry.TubeDefs`.
For the signal predicates see `World.Flash`. We have

* `TubeAPI`: causal stability, timelike stability, causally convex
  neighborhoods and push-up in tubes. Also limits for open or compact
  sets not necessarily of tube form.
* `FlashAPI`: localization and stability of signal predicates using
  only fixed windows. This is for transporting the tests even to
  geometries shadowing models *locally*, e.g., paced configurations.
* The station stride prescription and chamber-stage tests.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set Bichar
open scoped Topology Matrix.Norms.Elementwise

namespace Lor

/-! ## Some utilities -/

lemma CausallyConvex.chron [PathTheory] {M : Mfd 4} {g : Lor M}
    {U S : Set M} {x y : M} (hc : g.CausallyConvex U S)
    (good : g.GoodOn U) (h : g.Chron U x y) (hx : x ∈ S) (hy : y ∈ S) :
    g.Chron S x y :=
  h.restrict good fun _ ha hb => hc ha hb hx hy

open scoped Matrix

private theorem jac_add_const (x c v : V 4) :
    jac (flat 4) (flat 4) (fun p => p + c) x *ᵥ v = v := by
  have : HasFDerivAt (fun p => p + c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const c
  rw [jac_flat_mulVec, this.fderiv]
  rfl

section
variable [PathTheory] {g g' : Met} {s : ℝ} {p q c : V 4} {U V : Set (SmoothBranching.V 4)}

private theorem causal_translate (h : (ofSlice g).Causal U p q)
    (hm : MapsTo (· + c) U V) (he : ∀ x, g' (x + c) = g x) :
    (ofSlice g').Causal V (p + c) (q + c) := by
  refine h.map hm (fun _ _ => cdAt_flat_iff.mpr (by fun_prop)) ?_
  intro x _ v hv
  rw [jac_add_const]
  change (Cone.ofSlice (g' (x + c))).causal v
  rw [he]
  exact hv

lemma causal_shift_iff (h : ∀ x, x ∈ U ↔ x + tx s 0 ∈ V) :
    (ofSlice (shift s g)).Causal U p q ↔
      (ofSlice g).Causal V (p + tx s 0) (q + tx s 0) := by
  refine ⟨fun c => causal_translate c (fun x => (h x).mp) (fun _ => rfl), fun c => ?_⟩
  have m : MapsTo (· + -tx s 0) V U := fun _ hx => (h _).mpr (by simpa using hx)
  simpa using causal_translate (g' := shift s g) c m (by simp [shift])

private theorem chron_translate (h : (ofSlice g).Chron U p q)
    (hm : MapsTo (· + c) U V) (he : ∀ x, g' (x + c) = g x) :
    (ofSlice g').Chron V (p + c) (q + c) := by
  refine h.map hm (fun _ _ => cdAt_flat_iff.mpr (by fun_prop)) ?_
  intro x _ v hv
  rw [jac_add_const]
  change (Cone.ofSlice (g' (x + c))).time v
  rw [he]
  exact hv

lemma chron_shift_iff (h : ∀ x, x ∈ U ↔ x + tx s 0 ∈ V) :
    (ofSlice (shift s g)).Chron U p q ↔
      (ofSlice g).Chron V (p + tx s 0) (q + tx s 0) := by
  refine ⟨fun c => chron_translate c (fun x => (h x).mp) (fun _ => rfl), fun c => ?_⟩
  have m : MapsTo (· + -tx s 0) V U := fun _ hx => (h _).mpr (by simpa using hx)
  simpa using chron_translate (g' := shift s g) c m (by simp [shift])

end
end Lor

namespace Geometry

/-! ## Tubes: compactness and stability -/

class TubeAPI : Prop where
  /-- Causal closure for varying sliced geometries on a fixed compact set. -/
  causal_closed {ι : Type} {l : Filter ι} [l.NeBot]
    {g : Met} {G : ι → Met} {K : Set (V 4)} {p q : V 4} {x y : ι → V 4}
    (hK : IsCompact K) (hg : ∀ p ∈ K, Regular g p)
    (hG : ∀ᶠ i in l, ∀ p ∈ K, Regular (G i) p)
    (lim : TendstoLocallyUniformlyOn G g l K)
    (h : ∀ᶠ i in l, (Lor.ofSlice (G i)).Causal K (x i) (y i))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    (Lor.ofSlice g).Causal K p q

  chron_open {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {U : Set (V 4)} {p q : V 4} {x y : ι → V 4}
    (o : IsOpen U) (hg : ContinuousOn g U)
    (lim : TendstoLocallyUniformlyOn G g l U)
    (h : (Lor.ofSlice g).Chron U p q)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    ∀ᶠ i in l, (Lor.ofSlice (G i)).Chron U (x i) (y i)

  causal_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {g : Met} {G : ι → Met} {a b : ℝ} {I : Set ℝ} {p q : V 4} {x y : ι → V 4}
    (t : Tube g a b I) (hI : IsClosed I)
    (lim : TendstoLocallyUniformlyOn G g l (tube a b I))
    (ev : ∀ᶠ i in l, Tube (G i) a b I)
    (h : ∀ᶠ i in l, (Lor.ofSlice (G i)).Causal (tube a b I) (x i) (y i))
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    (Lor.ofSlice g).Causal (tube a b I) p q

  chron_limit {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {a b : ℝ} {I : Set ℝ} {p q : V 4} {x y : ι → V 4}
    (t : Tube g a b I) (hI : I.OrdConnected)
    (lim : TendstoLocallyUniformlyOn G g l (tube a b I))
    (h : (Lor.ofSlice g).Chron (tube a b I) p q)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 q)) :
    ∀ᶠ i in l, x i ∈ tube a b I → y i ∈ tube a b I →
      (Lor.ofSlice (G i)).Chron (tube a b I) (x i) (y i)

  pushUp {g : Met} {a b : ℝ} {I : Set ℝ}
    (t : Tube g a b I) (hI : I.OrdConnected) :
    (Lor.ofSlice g).PushUp (tube a b I)

  nhds {g : Met} {a b : ℝ} {I : Set ℝ}
    (t : Tube g a b I) (hI : I.OrdConnected) :
    ∃ U, IsOpen U ∧ tube a b I ⊆ U ∧ (∀ p ∈ U, Regular g p) ∧
      (Lor.ofSlice g).CausallyConvex U (tube a b I)

  shift {g : Met} {a b s : ℝ} {I J : Set ℝ}
    (t : Tube g a b I) (h : ∀ u ∈ J, u + s ∈ I) :
    Tube (shift s g) a b J

  persists {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {a b : ℝ} {I : Set ℝ}
    (t : Tube g a b I) (hI : IsCompact I)
    (lim : TendstoLocallyUniformlyOn G g l (tube a b I))
    (ev : ∀ᶠ i in l, ∀ p ∈ tube a b I, Regular (G i) p) :
    ∀ᶠ i in l, Tube (G i) a b I

namespace Tube
export TubeAPI (causal_limit chron_limit pushUp nhds shift persists)
end Tube

end Geometry
open Geometry

namespace World.Signal

open Graph

abbrev TubeE (g : Met) (I : Set ℝ) := Tube g rim stop I
abbrev TubeI (g : Met) (I : Set ℝ) := Tube g 0 rim I

lemma tube_e {I : Set ℝ} : tube rim stop I = chamber I := rfl

lemma tube_i {I : Set ℝ} : tube 0 rim I = txDisk I := by
  simp [tube, txDisk, mem_disk, rad_nonneg]

/-! ## Signal persistence -/

class FlashAPI : Prop where
  flash_congr {g h : Met} {I : Set ℝ} {D low high : ℝ}
    (f : Flash g I D low high)
    (he : ∀ p ∈ chamber I, ∃ c : ℝ, 0 < c ∧ h p = c • g p) :
    Flash h I D low high

  flash_shift {g : Met} {I J : Set ℝ} {s D low high : ℝ}
    (f : Flash g I D low high) (t : TubeE g I)
    (hJ : J.OrdConnected) (h : ∀ u ∈ J, u + s ∈ I) :
    Flash (shift s g) J D low high

  flash_localize {g : Met} {I : Set ℝ} {D low high : ℝ}
    (t : TubeE g I) (hI : I.OrdConnected) (hD : 0 < D)
    (loc : ∀ s, s - D ∈ I → s + D ∈ I →
      ∃ d ∈ Ioc 0 D, Flash (shift s g) (Icc (-d) d) d low high) :
    Flash g I D low high

  flash_tolerance {g : Met} {I : Set ℝ} {D low high : ℝ}
    (f : Flash g I D low high) (t : TubeE g I)
    (hD : 0 < D) (hI : IsCompact I) (hI' : I.OrdConnected) :
    ∃ ε > 0, ∀ g', TubeE g' I →
      (∀ p ∈ chamber I, dist (g' p) (g p) < ε) →
      Flash g' I D low high

  flash_persists {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {I : Set ℝ} {D low high : ℝ}
    (f : Flash g I D low high) (t : TubeE g I)
    (hD : 0 < D) (hI : IsCompact I) (hI' : I.OrdConnected)
    (ev : ∀ᶠ i in l, TubeE (G i) I)
    (lim : TendstoLocallyUniformlyOn G g l (chamber I)) :
    ∀ᶠ i in l, Flash (G i) I D low high

  flash_periodic {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {P D low high : ℝ}
    (f : Flash g univ D low high) (t : TubeE g univ)
    (hD : 0 < D) (hP : 0 < P)
    (ev : ∀ᶠ i in l, TubeE (G i) univ ∧ shift P (G i) = G i)
    (lim : TendstoLocallyUniformlyOn G g l (chamber univ)) :
    ∀ᶠ i in l, Flash (G i) univ D low high

  release_congr {g h : Met} {I : Set ℝ} {D : ℝ}
    (f : Release g I D)
    (he : ∀ p ∈ txDisk I, ∃ c : ℝ, 0 < c ∧ h p = c • g p) :
    Release h I D

  release_shift {g : Met} {I J : Set ℝ} {s D : ℝ}
    (f : Release g I D) (t : TubeI g I)
    (hJ : J.OrdConnected) (h : ∀ u ∈ J, u + s ∈ I) :
    Release (shift s g) J D

  release_localize {g : Met} {I : Set ℝ} {D : ℝ}
    (t : TubeI g I) (hI : I.OrdConnected) (hD : 0 < D)
    (loc : ∀ s, s ∈ I → s + D ∈ I →
      ∃ d ∈ Ioc 0 D, Release (shift s g) (Icc 0 d) d) :
    Release g I D

  release_tolerance {g : Met} {I : Set ℝ} {D : ℝ}
    (f : Release g I D) (t : TubeI g I)
    (hD : 0 < D) (hI : IsCompact I) (hI' : I.OrdConnected) :
    ∃ ε > 0, ∀ g', TubeI g' I →
      (∀ p ∈ txDisk I, dist (g' p) (g p) < ε) →
      Release g' I D

  release_persists {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {I : Set ℝ} {D : ℝ}
    (f : Release g I D) (t : TubeI g I)
    (hD : 0 < D) (hI : IsCompact I) (hI' : I.OrdConnected)
    (ev : ∀ᶠ i in l, TubeI (G i) I)
    (lim : TendstoLocallyUniformlyOn G g l (txDisk I)) :
    ∀ᶠ i in l, Release (G i) I D

  release_periodic {ι : Type} {l : Filter ι}
    {g : Met} {G : ι → Met} {P D : ℝ}
    (f : Release g univ D) (t : TubeI g univ)
    (hD : 0 < D) (hP : 0 < P)
    (ev : ∀ᶠ i in l, TubeI (G i) univ ∧ shift P (G i) = G i)
    (lim : TendstoLocallyUniformlyOn G g l (txDisk univ)) :
    ∀ᶠ i in l, Release (G i) univ D

alias Flash.congr := FlashAPI.flash_congr
alias Flash.shift := FlashAPI.flash_shift
alias Flash.localize := FlashAPI.flash_localize
alias Flash.tolerance := FlashAPI.flash_tolerance
alias Flash.persists := FlashAPI.flash_persists
alias Flash.periodic := FlashAPI.flash_periodic

alias Release.congr := FlashAPI.release_congr
alias Release.shift := FlashAPI.release_shift
alias Release.localize := FlashAPI.release_localize
alias Release.tolerance := FlashAPI.release_tolerance
alias Release.persists := FlashAPI.release_persists
alias Release.periodic := FlashAPI.release_periodic

end World.Signal
open World World.Signal

/-! ## Station and chamber prescriptions -/

class Bus [BaseStation] : Prop where
  itube : Tube BaseStation.i 0 rim univ
  etube : Tube BaseStation.e rim stop univ
  release : HasRelease BaseStation.i
  flash : HasFlash BaseStation.e 0.137 0.183

class BusStride [BaseStation] [Stride] : Prop where
  moves : Release BaseStation.i univ Stride.T ∧
    Flash BaseStation.e univ Stride.T 0.137 0.183

lemma Bus.stride [BaseStation] [BaseOK] [Bus] :
    ∀ᶠ n : ℕ in atTop, ∀ [Stride], Stride.reps = n → BusStride := by
  obtain ⟨D, hD, r⟩ := Bus.release
  obtain ⟨d, -, f⟩ := Bus.flash
  have t : Tendsto (fun n : ℕ => n * BaseStation.P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const BaseOK.P_pos
  filter_upwards [t.eventually (eventually_ge_atTop D), t.eventually (eventually_ge_atTop d)]
    with n h h' _ hn
  subst n
  exact ⟨r.of_le ordConnected_univ hD.le h, f.of_le h'⟩

open Chambers in
class Network [Chambers] : Prop where
  moves : ∀ᶠ n in atTop,
    Release (gi n) (Ici 0) period ∧ Flash (ge n) univ period 0.137 0.183
  tubes : ∀ᶠ n in atTop, TubeI (gi n) (Ici 0) ∧ TubeE (ge n) univ

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
