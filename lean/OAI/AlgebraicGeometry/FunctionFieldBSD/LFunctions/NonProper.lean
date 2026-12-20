module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.MainTerms
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Count
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Compactify
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Smooth nonproper point count via compactification -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Correction


open Limits in
lemma geom_target {k : Type} [Field k] {X Y : Scheme.{0}} [IsReduced Y]
    (i : X ⟶ Y) [QuasiCompact i] [IsDominant i] (s : Y ⟶ Sp k)
    (h : GeometricallyConnected (i ≫ s)) :
    GeometricallyConnected s := by
  constructor
  intro K _ u Z a b pb
  have : Flat a := MorphismProperty.of_isPullback pb.flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  have : ConnectedSpace (pullback i a : Scheme) :=
    h.geometrically_connectedSpace u _ _ ((IsPullback.of_hasPullback i a).paste_vert pb)
  have := (pullback.snd i a).denseRange.preconnectedSpace (pullback.snd i a).continuous
  exact ⟨⟨pullback.snd i a Classical.ofNonempty⟩⟩


variable [Mu.Weil] [FFPoly.Available] [PicCore.PicVar] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness]
  [Resolution.Available]

theorem smooth_qp {p : ℕ} [Fact p.Prime]
    {U : Scheme.{0}} (s : U ⟶ Sp (ZMod p))
    [IsQuasiProjective s] [GeometricallyConnected s]
    (x : Sp (ZMod p) ⟶ U)
    {d : ℕ} (hd : SmoothOfRelativeDimension (d+1) s) :
    ∃ (L : PolyFrac ℚ) (C : ℝ), 0 < L.eval 1 ∧ 0 ≤ C ∧
      ∀ (K : Type) [Field K] [Finite K] [CharP K p] (n : ℕ), 0 < n → Nat.card K = p ^ n →
        |(Nat.card (U.pt K) : ℝ) / (Nat.card K : ℝ)^d - (Nat.card K + L.ghost n)| ≤ C := by
  have := SmoothOfRelativeDimension.smooth (d+1) s
  have := GeometricallyConnected.connectedSpace s s.isOpenMap
  have := s.isIntegral_of_smooth
  obtain ⟨Y,i,t,_,_,_,_,_,rfl⟩ := Resolution.smooth_compactify
    (by rw [ringChar.eq _ p]; exact (Fact.out (p:=p.Prime)).pos) s
  have := IsProjective.isProper t
  have : QuasiCompact i := by
    have : QuasiCompact (i ≫ t) := IsQuasiProjective.quasiCompact
    exact QuasiCompact.of_comp i t
  have := geom_target i t inferInstance
  have : IsSFT t := by constructor
  let X := SFT.mk Y t

  have : IsProjective X.π := ‹IsProjective t›
  have : GeometricallyConnected X.π := ‹GeometricallyConnected t›
  let a : U := Classical.ofNonempty
  have rd := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hd).2 a
  rw [Scheme.Hom.rdim_comp,i.rdim_of_etale,zero_add] at rd
  have dx : SmoothOfRelativeDimension (d+1) t :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
      ⟨inferInstance, fun y => (t.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace y _).trans rd⟩
  have xx : (x ≫ i) ≫ t = 𝟙 _ := by
    rw [← Sp.map_pre ((x ≫ i) ≫ t),← Sp.map_id]
    exact congrArg Sp.map (Subsingleton.elim _ _)
  obtain ⟨L,C,hL,pos,h⟩ := two_terms X ⟨x ≫ i,xx⟩ dx
  obtain ⟨D,hD⟩ := PointCount.open_bound (d:=d) t (by rw [← t.rdim_eq_dim (i a),rd,Nat.cast_add,Nat.cast_one]) i
  refine ⟨L,C + D,hL,by positivity,fun K _ _ _ n hn hc => ?_⟩
  obtain ⟨l,u⟩ := hD K
  have qp : 0 < (Nat.card K : ℝ) ^ d := pow_pos (by exact_mod_cast Nat.card_pos) _
  have l' : (Nat.card (U.pt K) : ℝ) / (Nat.card K : ℝ)^d ≤
      Nat.card (Y.pt K) / (Nat.card K : ℝ)^d :=
    div_le_div_of_nonneg_right (by exact_mod_cast l) qp.le

  have u' : Nat.card (Y.pt K) / (Nat.card K : ℝ)^d ≤
      Nat.card (U.pt K) / (Nat.card K : ℝ)^d + D := by
    rw [div_le_iff₀ qp,add_mul,div_mul_cancel₀ _ qp.ne']
    exact_mod_cast u
  have g : |(Nat.card (Y.pt K) : ℝ) / _ - _| ≤ C := h K n hn hc
  rw [abs_le] at g ⊢
  constructor <;> linarith

end OAI.AlgebraicGeometry.FunctionFieldBSD.Correction
