module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.PathLift
import all OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism

/-!
# Passing the link down to the induced system

Using Induced's β and adapting CurveDetection/MetricVelocity.Link.pre (including code).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

namespace Station

variable {c} {T : Hall} (p : c.Station T)

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

open Matrix Groups PeriodBounds

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {L : Coeff c.U n} {W : Coeff c.B.U (c.Row × n)}
  (D : Induced c.down c.bar L W)

private def sheetRead (p : c.Station T) (n : Type) [DecidableEq n] :
    Matrix n (c.Row × n) T.A :=
  fiberProjection n fun j => p.k.ψ (c.basis j)

namespace PathLiftData

variable {p} {x y : T.Pt} {a : p.BaseArc x} {e : p.BaseArc y} (l : p.PathLiftData a) (r : p.PathLiftData e)

private def beam := D.β _ _ (l.lifts 1)

private lemma onto : Function.Surjective (l.beam D).mulVec :=
  mulVec_surjective_iff_exists_right_inverse.mpr (D.β_surj ..)

private lemma stays (i) (hi : 0 < i) : l.beam D = D.β _ _ (l.lifts i) := by
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  let X := Set.Ioi (0 : I)
  have : LocallyPathConnectedSpace X := isOpen_Ioi.locallyPathConnectedSpace
  have : ConnectedSpace X :=
    isConnected_iff_connectedSpace.mp ⟨⟨1,show (0:I)<1 from zero_lt_one⟩,isPreconnected_Ioi⟩
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr this
  exact D.β_const (X := X) ⟨_,a.cont.domRestrict⟩ ⟨_,l.w.cont.domRestrict⟩
    (fun i => l.lifts i) ⟨1,show (0:I)<1 from zero_lt_one⟩ ⟨i,hi⟩

private lemma optic (i) (hi : 0 < i) :
    (l.beam D).map η * (W.P (a.lift i)).val =
      (L.P (l.w.lift i)).val * fiberProjection n (fun j => c.drop (l.w.lift i) (c.basis j)) := by
  rw [l.stays D i hi]; exact D.β_P _ _ (l.lifts i)

private lemma focus_limit (n : Type) [DecidableEq n] :
    Tendsto (fun i => fiberProjection n (fun j => c.drop (l.w.lift i) (c.basis j))) (𝓝[>] 0)
      (𝓝 ((p.sheetRead n).map x.toRingHom)) := by
  refine tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => ?_
  simp only [sheetRead,fiberProjection,of_apply,map_apply]
  split_ifs
  · exact ((Sol.continuous_apply (c.basis v.1)).tendsto (p.k.pt x)).comp l.drop_limit
  · rw [map_zero]; exact tendsto_const_nhds

variable [Current]

private lemma ar (q : T.Route x y) :
    (L.tr (l.w.lift 1) (r.w.lift 1)
      (l.w.up r.w ((Hom.id T).send rfl rfl q))).val * (l.beam D).map ρ =
      (r.beam D).map ρ * (W.tr (a.lift 1) (e.lift 1) (a.up e (p.j.send rfl rfl q))).val := by
  rw [← l.up r]
  exact (D.β_tr ..).symm

private lemma turn :
    (L.tr (l.w.lift 1) (l.w.lift 1) l.w.inertia).val * (l.beam D).map ρ =
      (l.beam D).map ρ * (W.tr (a.lift 1) (a.lift 1) a.inertia).val := by
  rw [← l.inertia]
  exact (D.β_tr ..).symm

end PathLiftData

include D in
private lemma filt : ShiftGE L.grade W.grade 0 (p.sheetRead n) := by
  rw [D.grade]; intro i j h
  change L.grade i - L.grade j.2 < 0 at h
  exact ite_eq_right (fun e => by simp [e] at h)

include D in
lemma relay [Current] {V : Panel 2 T m} (f : Link p.coast.edge L (Hom.id T) V) :
    Nonempty (Link c.B.edge W p.j V) := by
  let l {x} (a : p.BaseArc x) := Classical.choice (p.cast_off D a)
  refine ⟨{ dR := f.dR * p.sheetRead n
            β := fun s a => f.β s (l a).w * (l a).beam D
            filt := ?_
            onto := ?_
            ar := ?_
            cmp := ?_
            turn := ?_ }⟩
  · intro s i
    rw [Matrix.map_mul, ← Matrix.mul_assoc, mulVecLin_mul, Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_) (f.filt s i)
    rintro _ ⟨v,h,rfl⟩
    exact FlagInterpolation.maps_std.mpr ((p.filt D).map' _ (map_zero (T.eval s))) h
  · exact fun s a => msurj_mul (f.onto s (l a).w) ((l a).onto D)
  · intro s t a e q
    erw [Matrix.map_mul,Matrix.map_mul,← Matrix.mul_assoc, f.ar _ _ _ (l e).w,
      Matrix.mul_assoc, Matrix.mul_assoc _ ((l e).beam D |>.map ρ)]
    exact congrArg (((f.β t (l e).w).map ρ) * ·) ((l a).ar D (l e) q)
  · intro s a
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc]
    refine (converges_mul (f.cmp s (l a).w) ((l a).focus_limit n)).congr'
      (eventually_mem_nhdsWithin.mono fun i hi => ?_)
    rw [Matrix.mul_assoc, ← (l a).optic D i hi, ← Matrix.mul_assoc]
  · intro s a T₀ h
    obtain ⟨Q,hQ,eQ⟩ := reduce_inertia _ T₀ _ ((l a).onto D) (h ▸ (l a).turn D)
    obtain ⟨inv,w⟩ := f.turn s (l a).w Q hQ
    refine ⟨by rw [Matrix.mul_assoc,← eQ,← Matrix.mul_assoc,inv], ?_⟩
    intro i
    rw [Matrix.map_mul,mulVecLin_mul,Submodule.map_comp]
    exact le_trans (Submodule.map_mono (ker_maps _ _ _ (by
      rw [← Matrix.map_mul,← Matrix.map_mul,eQ]) _)) (w i)

end Station

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
