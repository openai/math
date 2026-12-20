module
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FFPower
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.TransportDescent
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Cover
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Edge
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse

/-!
# Pair transport

Set R to the relative cohomology complex of the family over S. By proper
base change we can freely pull back its cohomology sheaves. Over U they have
bijective generizations by smoothness including the boundary; checking on
a single fiber gives finite local systems and vanishing below degree two
(weak Lefschetz). Choose a curve cover splitting degree two over U.

Recompute R over W in the covering curve, the preimage of U plus one point.
Below degree two its cohomology is supported at this one point, yielding
surjectivity of the hypercohomology edge in degree two. Finally any element
of the degree two stalk extends globally as it is split on the puncture.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Et OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

variable {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
  [EtIntegralBC.{0}]
  [Finiteness] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz]
  {ℓ : ℕ} [Fact ℓ.Prime]


lemma one (P : SchPair) (p : P.X ⟶ Sp k) [IsProper p]
    (V : P.X.Opens) (h : (V : Set P.X) = P.interior)
    [IsAffine V.toScheme] [SmoothOfRelativeDimension 2 (V.ι ≫ p)]
    (hℓ : (ℓ : k) ≠ 0) (t : ℕ) (i : ℤ) :
    Finite (P.H (ZMod (ℓ^t)) i) ∧ (i < 2 → Subsingleton (P.H (ZMod (ℓ^t)) i)) := by
  have e := P.exact_boundary_π (ZMod (ℓ^t)) (sub_add_cancel i 1)
  constructor
  · have := (Finiteness.proper p hℓ).finite t i
    have := (Finiteness.proper (P.inc ≫ p) hℓ).finite t (i-1)
    let g := P.π (ZMod (ℓ^t)) i
    suffices Module.Finite (ZMod (ℓ^t)) (P.H (ZMod (ℓ^t)) i) from Module.finite_of_finite (ZMod (ℓ^t))
    exact Module.Finite.of_exact (fun x => Subtype.ext_iff.trans (e x))
      (LinearMap.surjective_rangeRestrict g)
  · have w := WeakLefschetz.wl (Mu.ff_power _) p 2 P.inc V.ι
      (by rw [P.range_inc,V.range_ι,h]) hℓ
    intro lt
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y,rfl⟩ := (e x).mp (w.inj t (by simpa using lt)
      (((P.exact_π_inc _ _ _).mpr ⟨_,rfl⟩).trans (map_zero _).symm))
    exact (P.exact_inc_boundary _ _ _).mpr (w.surj t (by simpa using lt) y)

open Limits Family

attribute [local irreducible] CxSh.god

variable [EtProperBaseChange.{0}] [SmoothGeneric]
  {S : Scheme.{0}} (s : S ⟶ Sp k)
  [IsProjective s] [SmoothOfRelativeDimension 1 s] [IsIntegral S]
  (U : S.Opens)

omit [IsIntegral S] [EtProperBaseChange.{0}] [EtIntegralBC.{0}]
    [Finiteness] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakLefschetz] [SmoothGeneric] in
lemma restrict_smooth {X Y : Scheme.{0}} {p : X ⟶ S}
    {f : Y ⟶ X} {q : Y ⟶ U.toScheme} (h : IsPullback f q p U.ι)
    [Smooth (p ∣_ U)] : Smooth q := by
  rw [← IsPullback.isoIsPullback_hom_snd _ _ h (isPullback_morphismRestrict p U).flip]
  infer_instance

omit [SmoothOfRelativeDimension 1 s] in
lemma lisse (A : Family S) [Smooth (A.p ∣_ U)]
    {D : Scheme.{0}} (j : D ⟶ A.P.X)
    [IsClosedImmersion j] [Smooth ((j ≫ A.p) ∣_ U)]
    (r : Set.range j = A.P.boundary) (a : OneAffine s U A.p)
    (hℓ : (ℓ : k) ≠ 0) (t : ℕ) (i : ℤ) :
    Nonempty U.toScheme ∧
    ((EtSite.map U.ι).pullSheets (A.R' (ℓ^t) i).sheets).Lisse ∧
    (i < 2 → ∀ x : U.toScheme.GeomPt, Subsingleton ((A.R' (ℓ^t) i).stalk (x.push U.ι))) := by
  obtain ⟨σ,_,X,f,q,pb,V,h,_,_⟩ := a
  have : IsProper q := MorphismProperty.of_isPullback pb A.proper
  let Y : Family (Sp k) := ⟨A.P.preimage f,q,this⟩

  let n := ℓ ^ t
  have : NeZero n := inferInstanceAs (NeZero (ℓ ^ t))
  let M := A.R' n i
  let tU := (EtSite.map U.ι).pullSheets M.sheets
  obtain ⟨B,⟨e⟩⟩ := A.exists_bc U.ι
  have good : B.Good :=
    ⟨restrict_smooth U e.pb,_,pullback.snd j e.f.map,inferInstance,
      by rw [Scheme.Pullback.range_snd,r,e.pre],
      restrict_smooth U ((IsPullback.of_hasPullback ..).paste_vert e.pb)⟩
  have unit : IsUnit (n : Γ(U.toScheme, ⊤)) := by
    simpa [n] using (((isUnit_iff_ne_zero.mpr hℓ).pow t).map Sp.global).map
      (U.ι ≫ s).appTop.hom
  have gen ⦃x y⦄ (g : (EtSite U.toScheme).Gen x y) : Function.Bijective (g.act tU) := by
    have w : g.act tU = (g.push (EtSite.map U.ι)).act M.sheets :=
      funext (fun _ => (g.push_act ..).symm)
    rw [w]
    exact e.gen i g (good.gen unit i g) _ _ rfl rfl
  have := IsProjective.isProper s
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ s)
  obtain ⟨C,c,w⟩ := EtSite.clopen_of_gen (X := U.toScheme)
    (fun x => Nonempty (M.stalk (x.push U.ι) ≃ Y.P.H (ZMod n) i))
    (fun _ _ g =>
      let v := Equiv.ofBijective _ (gen g)
      ⟨fun h => h.map (v.symm.trans ·),fun h => h.map (v.trans ·)⟩)

  let z := Scheme.GeomPt.of (𝟙 (Sp k))
  let x := z.push σ
  have : Nonempty U.toScheme := ⟨x.center⟩
  let d : BaseChange A Y (σ ≫ U.ι) := ⟨A.P.preimageHom f,pb,rfl⟩
  have hx : x.center ∈ C := by
    rw [w]
    dsimp only [x]
    rw [← OverPoint.push_comp]
    exact ⟨(Equiv.ofBijective _ (d.bijective n i z)).trans
      (Equiv.ofBijective _ (Y.germ_field n i z)).symm⟩
  obtain ⟨fin,zero⟩ := one Y.P q V h hℓ t i
  refine ⟨inferInstance, EtSite.lisse_of_gen gen (fun T op ne =>
    ⟨x,(op.eq_univ ne).ge (Set.mem_univ _),
      ((w x).mp hx).some.finite_iff.mpr fin⟩), fun lt y => ?_⟩
  have := zero lt
  exact ((w y).mp ((c.eq_univ ⟨_,hx⟩).ge (Set.mem_univ _))).some.injective.subsingleton

variable [EtIntegralBC.{1}] [Resolution.Available]

lemma transport (φ : Sp k ⟶ S) (mark : φ ≫ s = 𝟙 _)
    (bad : Set.range φ ⊆ (U : Set S)ᶜ)
    (A : Family S) [Smooth (A.p ∣_ U)]
    {D : Scheme.{0}} (j : D ⟶ A.P.X) [IsClosedImmersion j] [Smooth ((j ≫ A.p) ∣_ U)]
    (r : Set.range j = A.P.boundary) (a : OneAffine s U A.p)
    (hℓ : (ℓ : k) ≠ 0) (t : ℕ) :
    ∃ c : Cover s U φ, c.Extends A.p (ℓ^t) := by
  have l := lisse s U A j r a hℓ t
  have := (l 2).1
  obtain ⟨c,V,i,g,w,ne,_,cov,split⟩ := covering s U φ mark bad (l 2).2.1
  refine ⟨c,?_⟩
  intro Q q f pb pre R b h hp hb v
  have : IsProper q := MorphismProperty.of_isPullback pb A.proper
  let Y : Family c.W.toScheme := ⟨Q,q,this⟩
  let e : BaseChange A Y (c.W.ι ≫ c.f) := ⟨⟨f,pre.ge⟩,pb,pre⟩
  let n := ℓ ^ t
  have : NeZero n := inferInstanceAs (NeZero (ℓ ^ t))
  have split' : Split ((EtSite.map i).pullSheets (Y.R' n 2).sheets) := by
    have s₁ : Split ((EtSite.map (g ≫ U.ι)).pullSheets (A.R' n 2).sheets) := by
      rw [EtSite.map_comp, Geom.pull_comp]
      exact split
    rw [← w, EtSite.map_comp, Geom.pull_comp] at s₁
    exact s₁.via _ ((EtSite.map i).pull_map (e.map n 2).map) (fun _ => e.bijective n 2 _)

  have := c.integral
  have : Nonempty c.W.toScheme := ⟨i (Classical.ofNonempty)⟩
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp c.smooth).1
  have := isClosedImmersion_of_comp_eq_id (c.W.ι ≫ c.f ≫ s) c.mark
    (by rw [← Category.assoc c.W.ι, ← Category.assoc, c.mark_f, mark])
  let z := Scheme.GeomPt.of (𝟙 (Sp k))
  let T : Family (Sp k) := ⟨R,b,MorphismProperty.of_isPullback hp Y.proper⟩
  let d : BaseChange Y T c.mark := ⟨h,hp,hb⟩
  obtain ⟨u,eu⟩ := (d.bijective n 2 z).surjective (T.germ n 2 z v)
  obtain ⟨a,ha⟩ := Puncture.extend i (c.W.ι ≫ c.f ≫ s) c.mark z cov ne _ split' u
  have low : ∀ x, x.center ∉ Set.range c.mark → ((Y.R n).stalk x).IsHGE 2 := by
    intro x hx m hm
    obtain ⟨t⟩ := (x.nonempty_lift_iff i).mpr (cov hx)
    have hpush : Subsingleton ((A.R' n m).stalk (x.push (c.W.ι ≫ c.f))) := by
      rw [← t.push_up, ← OverPoint.push_comp, w, OverPoint.push_comp]
      exact (l m).2.2 hm _
    have : Subsingleton ((A.R' n m).stalk ((e.map n m).base.pt x)) := hpush
    exact (e.bijective n m x).surjective.subsingleton
  obtain ⟨b,hb⟩ := Y.germ_exists c.mark n 2 low a
  exact ⟨b, (T.germ_field n 2 z).injective ((d.germ_map n 2 z b).symm.trans
    ((congrArg _ ((hb _).trans ha)).trans eu))⟩

public instance transportInstance [EtExcision.{0}] : Transport where
  descend := by
    intro k _ _ _ P Q p q _ _ dim _ D j _ range _ curve f _ _ pre iso n hn v zero
    exact Singular.descend p q dim j range curve f pre iso hn v zero
  lift := by
    intro k _ _ _ S s _ _ _ U φ mark bad P p proper sm D j _ sd range a ℓ _ h t
    let A : Family S := ⟨P,p,proper⟩
    have : Smooth (A.p ∣_ U) := sm
    have : Smooth ((j ≫ A.p) ∣_ U) := sd
    exact transport s U φ mark bad A j range a h t

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
