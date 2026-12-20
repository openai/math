module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Travel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Position
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projected
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Pencil

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces BFlag SurfaceTate

variable {k : Type} [Field k] {d : ℕ} {B : Base k} {M : Family B.S d}

private lemma stalk {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    [IsIso (f ∣_ V)] (x : X) (h : f x ∈ V) : Function.Bijective (f.mapOs x) := by
  let z : (f ⁻¹ᵁ V) := ⟨x,h⟩
  have : IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f) := by rw [← morphismRestrict_ι]; infer_instance
  let i := (f ⁻¹ᵁ V).ι
  have hg := (i ≫ f).bijective_mapOs z
  have hcomp := Scheme.Hom.comp_mapOs i f z
  have hg' : Function.Bijective ((i.mapOs z).comp (f.mapOs (i z))) :=
    hcomp ▸ hg
  exact ((i.bijective_mapOs z).of_comp_iff' (f.mapOs (i z))).mp hg'

private lemma complete [IsAlgClosed k] [FFAlg k] [EtIntegralBC.{0}] [EtHomotopy] [Transport]
    {U A S : Panel k d} [Smooth S.π] [Smooth (S.ι 1 ≫ S.π)]
    (a : Family.Dock B M A) (b : Family.Dock B M S) (ne : a.o.point ≠ b.o.point)
    (ν : U.X ⟶ A.X) [IsFinite ν] (w : ν ≫ A.π = U.π) (flag : A.F.pull ν = U.F)
    (iso : ∀ i : Mark d, ∃ V : A.X.Opens, IsIso (ν ∣_ V) ∧ ν (U.point i) ∈ V)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {m : ℕ} (L : Fin m → S.X.Line) (c : ℕ) (triv : ∀ i, (S.ι 1).lineMap (L i) = 1)
    (pos : 0 < c)
    (lattice : ∀ (t : ℕ) (z : KummerRoot.On (ℓ^t) (Sp k))
      (α : S.F.pair.H (ZMod (ℓ^t)) 2) (r : ℕ), r.Coprime (ℓ^t) →
      ∃ v : Fin m → Fin (ℓ^t),
        c • S.F.pair.π (ZMod (ℓ^t)) 2 α =
          (z.pull S.π).c1 ((∏ i, L i ^ (v i).val) ^ r)) :
    ∃ D : DeformationData U, ∀ t : ℕ, D.Sufficient (ℓ ^ t) := by
  obtain ⟨R,cost,path,journey⟩ := Family.travel a b ne hℓ
  have bij (i) : Function.Bijective (ν.mapOs (U.point i)) := by
    obtain ⟨V,_,hv⟩ := iso i
    exact stalk ν V _ hv
  refine ⟨⟨A,ν,w,flag,bij,S,R,path,inferInstance,inferInstance,m,L,triv,c,pos,cost⟩,
    fun t => ⟨lattice t, fun α h => ?_⟩⟩
  have := U.integral_D
  let f := mapPair flag
  have : IsFinite f.map := (inferInstance : IsFinite ν)
  let i : Mark d := (.Y,⟨0,(show 0 < 2 by decide).trans_le U.surface.two_le⟩)
  obtain ⟨V,v,hv⟩ := iso i
  obtain ⟨β,e⟩ := Transport.descend (P := U.F.pair) (Q := A.F.pair)
    U.π A.π U.surface.dim (U.ι 1) rfl U.surface.dim_D f w
    (boundary_pre (congrArg BFlag.x flag.symm))
    ⟨V,v,_, ⟨_,U.ι_pointD (by decide) i⟩, hv⟩ (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) α h
  obtain ⟨D,T,surj⟩ := journey t
  obtain ⟨z,rfl⟩ := surj β
  exact ⟨D,T,z,e⟩

namespace Family.Attaches

variable {U : Sheet k d} {p : B.Place} {i : U.X ⟶ M.X}

abbrev dock (h : M.Attaches p.o U i) (pb : IsPullback i U.s M.s p.o) :
    Dock B M h.panel where
  o := p
  good := (M.ink.pull_eq_one p.o).mp h.good _
  i := i
  painted := h.painted
  pb := pb

lemma corner (h : M.Attaches p.o U i) (j : Mark d) :
    h.panel.split.σ j ≫ U.p = Plane.corner (Sp k) j.1 := by
  rw [← Category.id_comp (Plane.corner ..),Plane.eq_corner_flag,
    Category.assoc,raw_comp,raw_comp, ← pull_axis]
  exact ⟨h.panel.split.σ_comp j, h.panel.split.σ_x j,
    (h.panel.split.σ_axis j)⟩

end Family.Attaches

instance deformation [EtIntegralBC.{0}] [EtHomotopy] [Transport] [Spectral]
    [Hermitian] [PicCore.Bertini] : GeometricDeformation where
  move {k} _ _ _ p _ _ Y _ _ _ dim := by
    have hp : p.Prime := Fact.out
    obtain ⟨e,pos,U,f,wf,iso,su,sdu⟩ := position Y dim p hp.two_le
    obtain ⟨A,P,book,casts,ea,ν,w,eu⟩ := U.projected
    obtain ⟨S,Q,qbook,qcasts,ss,sds,lat⟩ := Hermitian.exists_sheet k p pos
    obtain ⟨B,a,b,M,ne,ca,cb⟩ := pencil ⟨A,P,book,casts⟩ ⟨S,Q,qbook,qcasts⟩
    change M.Contains a.o A at ca
    change M.Contains b.o S at cb
    obtain ⟨i,ha,sqa⟩ := ca
    obtain ⟨j,hb,sqb⟩ := cb
    have hu := ha.comp U ν w ea eu
    refine ⟨_,hu.panel,f,wf,iso,su,sdu, fun ℓ hℓ nd => ?_⟩
    obtain ⟨m,L,c,triv,cp,lattice⟩ := lat ℓ hℓ nd
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hn : (ℓ : k) ≠ 0 := by
      rwa [Ne,CharP.cast_eq_zero_iff k p,Nat.prime_dvd_prime_iff_eq hp hℓ,eq_comm]
    have : Smooth hb.panel.π := ss
    have : Smooth (hb.panel.ι 1 ≫ hb.panel.π) := sds
    have := A.cover.finite
    have : IsFinite (ν ≫ A.p) := w.symm ▸ U.cover.finite
    have := IsFinite.of_comp ν A.p
    refine complete (ha.dock sqa) (hb.dock sqb) ne ν ?_
      (ha.flag hu) ?_ hn L c triv cp lattice
    · change ν ≫ A.p ≫ Plane.π _ = U.p ≫ Plane.π _
      rw [← Category.assoc,w]
    · exact fun k => Sheet.iso_corner ν w eu _ _ (hu.corner k)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
