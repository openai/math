module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Exponential
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Translation by the residue along a distinguished coordinate
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

variable {L : Type} [Field L] {Y : Type*} {I : Type} [Fintype I]

section
open OAI.NumberTheory.Transcendence.PeriodBounds

private lemma le_iff {A B : Sq n L} (e : n → ℤ)
    (ha : IsUnit A) (hb : IsUnit B) :
    framed A e ≤ framed B e ↔ ∀ i j, e i < e j → (B⁻¹ * A) i j = 0 := by
  have a : FlagInterpolation.Shows (framed A e) e A := ⟨ha,rfl⟩
  have b : FlagInterpolation.Shows (framed B e) e B := ⟨hb,rfl⟩
  have t := a.maps_iff (M := 1) b
  rw [mul_one] at t
  simp [FlagInterpolation.Maps,OAI.NumberTheory.Transcendence.ShiftGE] at t
  exact t

omit [CharZero K] in
private lemma pulled {σ : K →+* L} {z : Y → L} (hz : (Set.range z).Infinite)
    {A B : Sq n K⟦X⟧} {G H : Y → Sq n L}
    (a : MatrixSpecialization σ z A G) (b : MatrixSpecialization σ z B H)
    (ha : IsUnit A) (hb : IsUnit B) (hg : ∀ y, IsUnit (G y)) (hh : ∀ y, IsUnit (H y))
    (e : n → ℤ) (h : ∀ y, framed (G y) e ≤ framed (H y) e) :
    framed (A.map (algebraMap _ K⸨X⸩)) e ≤ framed (B.map (algebraMap _ K⸨X⸩)) e := by
  let f := algebraMap K⟦X⟧ K⸨X⸩
  refine (le_iff _ (ha.map f.mapMatrix) (hb.map f.mapMatrix)).mpr ?_
  have inv : (f.mapMatrix B)⁻¹ = f.mapMatrix B⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← _root_.map_mul,
      mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hb),_root_.map_one])
  rw [inv,← _root_.map_mul]
  intro i j hij
  change f _ = 0
  rw [(((b.inv hb hh).mul a) i j).vanishes hz (fun y =>
    (le_iff _ (hg y) (hh y)).mp (h y) _ _ hij),map_zero]

end

open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine constant_logLine)

namespace FrameFamily.ArcFrame

variable {w : ArcCoordinates K L Y I} {r : FrameFamily w n} [DecidableEq I]

/-- The speed coordinate translates by pure residue on this arc. -/
theorem speed (h : w.Wide) (i : I) (c : K) {N : Sq n K} (hn : IsNilpotent N)
    (hs : w.center i = 1)
    (ho : ∀ d : w.ArcPoint (Pi.single i c) w.home,
      w.x d.y i • r.ω i d.y = N.map w.home)
    (hg : ∀ d : w.ArcPoint (Pi.single i c) w.home,
      framed (r.g d.y) r.e = framed (r.g w.here) r.e)
    (W : r.ArcFrame (Pi.single i c)) :
    W.weave.F =
      (r.flag.vecScale (algebraMap _ _)).map
        (IsNilpotent.exp ((logLine c : K⸨X⸩) • castL N)) := by
  let a : I → K := Pi.single i c
  have g := W.g_yarn.spec _ w.member
  have const : MatrixSpecialization w.home (fun d : w.ArcPoint a w.home => d.s) (castA r.g₀)
      (fun _ => r.g w.here) := by
    rw [← r.g_home]; exact .const _
  have ug : IsUnit (castA r.g₀) := r.unit.map ((algebraMap K K⟦X⟧).mapMatrix)

  have frame : framed (W.weave.G.map (algebraMap _ K⸨X⸩)) W.weave.e =
      r.flag.vecScale (algebraMap _ _) := by
    rw [flag,ModuleFlag.scale_frame]
    change _ = framed (castL r.g₀) r.e
    rw [← mapCastA_L]
    exact le_antisymm
      (pulled (h a) g const W.unit ug (fun _ => (r.legal _).unit)
        (fun _ => (r.legal _).unit) _ (fun d => (hg d).le))
      (pulled (h a) const g ug W.unit (fun _ => (r.legal _).unit)
        (fun _ => (r.legal _).unit) _ (fun d => (hg d).ge))
  rw [FormalTransport.F,FormalTransport.M, Matrix.map_mul, FormalTransport.framed_mul,frame,
    W.weave.exp_P N hn (logLine c) (constant_logLine _)]
  have p : RationalSpecialization w.home (fun d : w.ArcPoint a w.home => d.s) (1 + C c * X)
      (fun d => 1 + w.home c * d.s) :=
    RationalSpecialization.one.add ((RationalSpecialization.constant _).mul RationalSpecialization.s)
  have t : (1 + C c * X) • W.ω i = castA N := by
    refine ((W.ω_yarn i).spec _ w.member |>.smul p).eq (.const N) (h a) ?_
    intro d
    rw [← ho d, d.on_arc,hs,map_one, Pi.single_eq_same,mul_comm]
  have u : IsUnit (1 + C c * X) := by rw [isUnit_iff_constantCoeff]; simp
  rw [logLine, OAI.NumberTheory.Transcendence.Curves.FormalHol.derivative_prim,← t,smul_smul,mul_assoc,
    Ring.inverse_mul_cancel _ u,mul_one]
  simp [weave,Pi.single_apply,apply_ite C,ite_smul]
