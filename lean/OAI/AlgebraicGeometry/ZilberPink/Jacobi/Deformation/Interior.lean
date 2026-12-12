module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Chart
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Branch
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Connectedness
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt

/-!
# Thickening, open in the interior
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} (W : AffineChart E) (z : ι → W.A) (b : Finset ι) (rate : ι → ℕ)

open Transport

variable {W z b rate} {S : AffineChart E} {κ : Type}
  (D : Delta W z b rate) (σ : Hom S.H D.R.H)

structure ThickeningBase (B : CurveInduction S.H) (n : ℕ) where
  k : Hom B.Y.H D.R.H
  time : k.ψ D.t = B.t ^ n
  center {T : Type} [CommRing T] (f : B.Y.A →+* T)
    (ht : f B.t = 0) (y) : f (k.ψ y) = f (B.x.ψ (σ.ψ y))

structure OpenThickening extends CurveInduction S.H where
  l : ThickeningBase D σ toCurveInduction 1
  r : ThickeningBase D σ toCurveInduction 2
  exterior : OpenImm (fun p : star.U.Pt =>
    let y := star.loc.pt p
    ((x.pt y,y t),(D.v.pt (l.k.pt y),D.v.pt (r.k.pt y))))

open Analytic

variable [Finite κ]

lemma Charted.interior {Y : AffineChart E} {Z : Type} [Var Z] [_root_.AlgebraicGeometry.Smooth (model Z).π]
    [ConnectedSpace Z] {y : κ → Y.A} (h : Charted E y) (t : Y.A)
    (a : AffineChart.Away Y t) (dz : ∀ z : Z, HasDim z (Nat.card κ)) (f : Y.Pt → Z)
    (m : ∀ (X : Type) [Var X] (p : X → Y.Pt),
      (∀ r, Morph (fun x => p x r)) → Morph (f ∘ p))
    (i : Set.InjOn f {p | p t ≠ 0}) : OpenImm (f ∘ a.loc.pt) := by
  refine full_open (h.map (AffineChart.algHom a.loc) a.etale).dim dz
    (m _ _ (fun r => (morph_hall Y.H r).comp (qmorph_hall_hom _).morph)) ?_
  rw [← a.range_pt] at i
  exact fun x y h => a.inj (i ⟨x,rfl⟩ ⟨y,rfl⟩ h)

omit [Finite κ] in
private lemma Leg.ring_center {P : DeltaPool S κ} {n : ℕ} (l : Leg D σ P n)
    {T : Type} [CommRing T] (f : P.A →+* T) (ht : f P.t = 0) (y) :
    f (l.s y) = f (P.x (σ.ψ y)) := by
  let := (f.comp (algebraMap E P.A)).toAlgebra
  exact l.center ⟨f,fun _ => rfl⟩ ht y

lemma Charted.brook [Finite ι] {y : κ → S.A} (c : Charted E y)
    (h : σ.ψ D.t = 0) : Nonempty (OpenThickening D σ) := by
  obtain ⟨P,l,r,k⟩ := two_legs c h
  let Z := (S.Pt × ℂ) × (W.Pt × W.Pt)
  have : _root_.AlgebraicGeometry.Smooth (model Z).π := smooth_prod
    (smooth_prod inferInstance smooth_complex) (smooth_prod inferInstance inferInstance)
  have dim (p : Z) : HasDim p (Nat.card (Option (κ ⊕ (ι ⊕ ι)))) := by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simpa [Nat.card_eq_fintype_card,add_right_comm _ 1] using
      ((c.dim p.1.1).prod (pureDim_model ℂ p.1.2)).prod
        ((D.foundation.dim p.2.1).prod (D.foundation.dim p.2.2))
  let X := Sol (algebraMap E ℂ) P.A
  let f : X → Z := fun p =>
    ((p.comp P.x,p P.t),(p.comp l.v,p.comp r.v))
  have m (T : Type) [Var T] (p : T → X)
      (u : ∀ a, Morph (fun t => p t a)) : Morph (f ∘ p) :=
    ((into_hall S.H (fun _ => u _)).prodMk (u _)).prodMk
      ((into_hall W.H (fun _ => u _)).prodMk (into_hall W.H (fun _ => u _)))
  have i : Set.InjOn f {p | p P.t ≠ 0} := by
    intro p hp q _ e
    obtain ⟨⟨x,t⟩,u,v⟩ := Prod.mk.inj e |>.imp Prod.mk.inj Prod.mk.inj
    exact Sol.equivAlgHom.injective (k _ _ ⟨DFunLike.congr_fun x,t,hp⟩
      (DFunLike.congr_fun u) (DFunLike.congr_fun v))

  obtain ⟨j,_⟩ := P.reach 1 one_ne_zero
  have conn := P.chart.connect none (S.a.comp j) dim f m i
  have := P.chart.smooth
  let Y := house P.A conn
  have ne : P.t ≠ 0 := by
    obtain ⟨p,hp⟩ := (P.chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨a⟩ := AffineChart.away (X := Y) ne
  refine ⟨⟨⟨Y,AffineChart.hom P.x,_,P.ξ,P.t,P.chart,?_,a⟩,
    ⟨AffineChart.hom l.s,l.time,l.ring_center D σ⟩,
    ⟨AffineChart.hom r.s,r.time,r.ring_center D σ⟩,
    Charted.interior (Y := Y) P.chart _ a dim f m i⟩⟩
  intro g ng
  obtain ⟨d,x,t,n⟩ := P.reach g ng
  exact ⟨AffineChart.hom d, Hom.ext (RingHom.ext x),t,n⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
