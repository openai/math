module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Origin
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Vertical
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Extend
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! Extension, uniqueness, and additivity of pair lines. -/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace AlgebraicGeometry

theorem GeometricallyIntegral.of_smooth_connected {X S : Scheme} (f : X ⟶ S)
    [sm : Smooth f] [cg : GeometricallyConnected f] : GeometricallyIntegral f := by
  constructor
  intro K _ s W i p sq
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) sq sm
  have : ConnectedSpace W := cg.1 _ _ _ sq
  exact p.isIntegral_of_smooth

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian T]
  (reg : ∀ s, IsRegularLocalRing (S.Os s))
  {u : T ⟶ S} [Flat u] [Mono u]
  {A D : AGp S} {A' D' : AGp T}
  (a : Cart u A' A) (d : Cart u D' D)
include reg

theorem Cart.originExtension (sm : Smooth A.alg.π)
    (L' : A'.alg.X.Pic) (hz : A'.origin L' = 0) :
    ∃ L : A.alg.X.Pic, a.alg.hom.picMap L = L' ∧ A.origin L = 0 := by
  have : Flat a.alg.hom :=
    MorphismProperty.of_isPullback (P := @Flat) a.alg.pb.flip inferInstance
  have := a.alg.pb.mono_fst_of_mono
  obtain ⟨L,rfl⟩ := a.alg.hom.picMap_surjective (fun x => (A.alg.π.smoothAt x).regular) L'
  refine ⟨L - A.alg.π.picMap (A.origin L), ?_, ?_⟩
  · rw [map_sub, Scheme.Hom.picMap_picMap, a.alg.pb.w, ← Scheme.Hom.picMap_picMap,
      ← origin_base a, hz,map_zero,sub_zero]
  · rw [map_sub, origin_picMap_π,sub_self]

theorem Bi.originExtension (ha : Smooth A.alg.π) (hd : Smooth D.alg.π)
    (P' : A'.Bi D') (hz : (A'.prod D').origin P' = 0) :
    ∃ P : A.Bi D, P.base a d = P' ∧ (A.prod D).origin P = 0 :=
  (a.prod d).originExtension reg
    (inferInstanceAs (Smooth (Limits.pullback.fst A.alg.π D.alg.π ≫ _))) P' hz

variable [IsIntegral S] [IsIntegral T]

theorem Cart.detects_vertical (ha : A.Good) : a.Detects := by
  obtain ⟨_,_⟩ := ha
  have := GeometricallyIntegral.of_smooth_connected A.alg.π
  exact fun _ _ => A.alg.π.vertical_pic_ext reg a.alg.pb A.zeroHom.hom A.zeroHom.over

theorem IsBi.vertical (ha : A.Good) (hd : D.Good) (P : A.Bi D)
    (hz : (A.prod D).origin P = 0) (bi : A'.IsBi D' (P.base a d)) : A.IsBi D P :=
  IsBi.of_detects (Cart.detects_vertical reg _ ((ha.prod ha).prod hd))
    (Cart.detects_vertical reg _ ((hd.prod hd).prod ha)) P hz bi

end OAI.NumberTheory.Transcendence.AGp
