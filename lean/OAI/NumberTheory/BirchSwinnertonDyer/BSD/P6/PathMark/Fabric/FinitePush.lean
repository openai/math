module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Relative

/-!
# Finite flat push
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

open AlgebraicGeometry

variable {X Y : QP ℚ} (p : X ⟶ Y)
variable {F G H : Fabric X}

theorem finite_chart [hp : IsFinite p.hom.scheme.left] (c : Y.space.AffChart) :
    ∃ (d : X.space.AffChart) (m : d.MapsTo p.hom c),
      over p c ⊆ d.region ∧ m.map.Finite := by
  obtain ⟨d,e⟩ := exists_affChart_opens (X := X.space) _
    (c.isAffineOpen.preimage p.hom.scheme.left)
  have m := (d.mapsTo_iff p.hom c).mpr e.le
  refine ⟨d,m,?_, (IsFinite.SpecMap_iff (CommRingCat.ofHom m.map)).mp ?_⟩
  · intro x hx
    have k := (c.contains_iff (p.hom.app _ x.pt)).mp hx
    rw [support_app] at k
    apply (d.contains_iff _).mpr
    rw [e]
    exact k
  change IsFinite (spMap m.map)
  refine IsZariskiLocalAtTarget.of_isPullback (P := @IsFinite)
    (IsPullback.mk' m.square.symm (fun _ _ _ h _ => (cancel_mono _).mp h) ?_) hp
  intro T a b eqn
  have k : Set.range a ⊆ Set.range (X.space.probe d.pt) := by
    rintro _ ⟨t,rfl⟩
    change a t ∈ d.opens
    rw [e]
    exact ⟨b t,congrArg (fun f => f t) eqn.symm⟩
  refine ⟨_,IsOpenImmersion.lift_fac _ _ k,?_⟩
  rw [←cancel_mono (Y.space.probe c.pt),Category.assoc,m.square,←Category.assoc,
    IsOpenImmersion.lift_fac,eqn]

private theorem descend {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [IsNoetherianRing A]
    {r : A →+* B} (hr : r.Finite) (f : M →ₛₗ[r] N) (h : Function.Bijective f)
    (hn : Module.Finite B N) :
    Module.Finite A M ∧ (r.Flat → Module.Projective B N → Module.Projective A M) := by
  let := r.toAlgebra
  let := Module.compHom N r
  have : IsScalarTower A B N := .of_algebraMap_smul (fun _ _ => rfl)
  let g : M →ₗ[A] N := { f with map_smul' := f.map_smul' }
  let e := LinearEquiv.ofBijective g h
  have : Module.Finite A B := hr
  have : Module.Finite A N := .trans B N
  have : Module.Finite A M := .equiv e.symm
  refine ⟨this, fun hf hp => ?_⟩
  have : Module.Flat A B := hf
  have : Module.Flat A N := .trans A B N
  have := Module.Flat.of_linearEquiv e
  have := Module.finitePresentation_of_finite A M
  exact Module.Flat.projective_of_finitePresentation

variable [IsFinite p.hom.scheme.left]

theorem Co.push_finite (h : F.Co) : (F.push p).Co := by
  refine (h.push_quasi p).co fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  obtain ⟨d,m,s,k⟩ := finite_chart p c
  have := noeth Y c
  exact ⟨c,hx,(descend k _ (F.local_bijective m s) (h.finite d)).1⟩

theorem Pack.push_finite [hp : Flat p.hom.scheme.left] (h : F.Pack) :
    (F.push p).Pack := by
  refine (h.co.push_finite p).pack fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  obtain ⟨d,m,s,k⟩ := finite_chart p c
  have := noeth Y c
  exact ⟨c,hx,(descend k _ (F.local_bijective m s) (h.co.finite d)).2
    (m.ringProp (@Flat) hp) (h.projective d)⟩

theorem Short.push_finite {f : F ⟶ G} {g : G ⟶ H} (h : Short f g) (l : G.Co) :
    Short (f.push p) (g.push p) := by
  refine h.push_of_local l fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  obtain ⟨d,m,s,-⟩ := finite_chart p c
  refine ⟨c,hx, fun w ↦ ?_⟩
  obtain ⟨v,e⟩ := (h.sect l.quasi d).surj (H.localizeAt m w)
  obtain ⟨v,rfl⟩ := (G.local_bijective m s).2 v
  exact ⟨v,(H.local_bijective m s).1 ((local_sect m v g).trans e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
