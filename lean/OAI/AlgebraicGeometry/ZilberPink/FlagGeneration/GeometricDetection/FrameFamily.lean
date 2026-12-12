module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameIdentities
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.MatrixExpansion

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Flat frames along arcs in a family
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

variable {L : Type} [Field L] {Y : Type*} {I : Type} [Fintype I]

/-- A family of flat frames with values over `K` at the center. -/
structure FrameFamily (w : ArcCoordinates K L Y I) (n : Type) [DecidableEq n] [Fintype n] where
  e : n → ℤ
  g : Y → Sq n L
  dg : I → Y → Sq n L
  ω : I → Y → Sq n L
  dω : I → I → Y → Sq n L
  g₀ : Sq n K
  ω₀ : I → Sq n K
  g_color : w.MatrixExpansion g dg
  ω_color (i) : w.MatrixExpansion (ω i) (dω i)
  legal (y : Y) : FlatFrame e (g y) (dg · y) (ω · y) (fun i j => dω i j y)
  g_home : g₀.map w.home = g w.here
  ω_home (i) : (ω₀ i).map w.home = ω i w.here

namespace FrameFamily

variable {w : ArcCoordinates K L Y I} (r : FrameFamily w n)

def A : Coeff K n :=
  fun D => ∑ i, D (w.center i) • r.ω₀ i

def flag : ModuleFlag K n := framed r.g₀ r.e

theorem unit : IsUnit r.g₀ := by
  have h : IsUnit (r.g₀.map w.home) := r.g_home.symm ▸ (r.legal w.here).unit
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h ⊢
  exact mt (fun e => (w.home.map_det _).symm.trans ((congrArg _ e).trans (map_zero _))) h

structure ArcFrame (a : I → K) where
  g : Sq n K⟦X⟧
  dg : I → Sq n K⟦X⟧
  ω : I → Sq n K⟦X⟧
  dω : I → I → Sq n K⟦X⟧
  g_yarn : w.ArcMatrix a r.g r.dg g dg
  ω_yarn (i) : w.ArcMatrix a (r.ω i) (r.dω i) (ω i) (dω i)

theorem nonempty (a) : Nonempty (r.ArcFrame a) := by
  obtain ⟨g,d,h⟩ := r.g_color.arcMatrix a
  choose o j k using fun i => (r.ω_color i).arcMatrix a
  exact ⟨g,d,o,j,h,k⟩

def arcFrame (a) := Classical.choice (r.nonempty a)

namespace ArcFrame

variable {r} {a : I → K} (W : r.ArcFrame a)

theorem g₀ : W.g.map constantCoeff = r.g₀ := W.g_yarn.ini r.g_home

theorem ω₀ (i) : (W.ω i).map constantCoeff = r.ω₀ i := (W.ω_yarn i).ini (r.ω_home i)

def weave : FormalTransport K n where
  ω := ∑ i, C (a i) • W.ω i
  G := W.g
  e := r.e

lemma g_spec (σ) (hσ : σ ∈ w.picks) :
    MatrixSpecialization σ (fun d : w.ArcPoint a σ => d.s) W.weave.G (fun d => r.g d.y) :=
  W.g_yarn.spec σ hσ

lemma ω_spec (σ) (hσ : σ ∈ w.picks) :
    MatrixSpecialization σ (fun d : w.ArcPoint a σ => d.s) W.weave.ω
      (fun d => ∑ i, σ (a i) • r.ω i d.y) := by
  intro j k
  dsimp only [weave]
  simp_rw [Matrix.sum_apply]
  exact RationalSpecialization.sum (fun i => (RationalSpecialization.constant _).mul ((W.ω_yarn i).spec _ hσ j k)) _

theorem unit : IsUnit W.g := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det,
    RingHom.mapMatrix_apply, W.g₀, ← isUnit_iff_isUnit_det]
  exact r.unit

lemma ready : W.weave.Ready := W.unit

theorem legal (h : w.Wide) : FlatFrame r.e W.g W.dg W.ω W.dω where
  unit := W.unit
  flat i j := by
    have t k := (W.ω_yarn k).spec _ w.member
    have lhs i j := ((W.ω_yarn j).deriv i _ w.member).add ((t i).mul (t j))
    exact (lhs i j).eq (lhs j i) (h a) (fun d => (r.legal _).flat i j)
  lower i s t hst := by
    have g := W.g_yarn.spec _ w.member
    have u := g.inv W.unit (fun _ => (r.legal _).unit)
    have v := ((W.ω_yarn i).spec _ w.member).mul g
    have e := u.mul (v.add (W.g_yarn.deriv i _ w.member))
    exact (e s t).vanishes (h a) (fun _ => (r.legal _).lower i s t hst)
