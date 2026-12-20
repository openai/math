module
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Puncture
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois

/-!
# Splitting covers over a connected affine scheme
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


open Function

namespace Split

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

public lemma pull (s : Split a) {T : Site} (g : Geom T S) :
    Split (g.pullSheets a) := by
  obtain ⟨I,f,m,t⟩ := s
  exact ⟨I, _, Sheets.map_from_const fun i =>
    g.pull_global (m.global (Sheets.global_const S i)), fun _ => t _⟩

public lemma via (s : Split a) (f : ∀ x, A x → B x) (m : a.Map b f)
    (t : ∀ x, Bijective (f x)) : Split b := by
  obtain ⟨I,g,h,b⟩ := s
  exact ⟨I, fun x => f x ∘ g x, m.comp h, fun x => (t x).comp (b x)⟩

lemma of_sections (co : S.Preconnected) (l : a.Lisse) (I : Type)
    (f : ∀ x, I → A x) (g : ∀ i, a.Global fun x => f x i)
    (x : S.pt) (b : Bijective (f x)) : Split a := by
  refine ⟨I, f, Sheets.map_from_const g, fun y => ?_⟩
  obtain ⟨p⟩ := Site.FPath.nonempty co x y
  rw [← show _ = f y from funext (fun i => p.tr_global l (g i))]
  exact (p.tr l).bijective.comp b

public lemma via_iff (f : ∀ x, A x → B x) (m : a.Map b f)
    (t : ∀ x, Bijective (f x)) : Split a ↔ Split b := by
  let e x := Equiv.ofBijective _ (t x)
  exact ⟨fun s => s.via f m t, fun s =>
    s.via (fun x => (e x).symm)
      (fun _ _ h => m.reflect (fun x => (t x).1)
        (h.congr (fun x _ => ((e x).apply_symm_apply _).symm)))
      (fun _ => Equiv.bijective _)⟩

end Split


variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

lemma tuple {A : (EtSite (Sp R)).pt → Type*} {a : Sheets A} (l : a.Lisse) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Sp R) (_ : Etale f) (_ : IsFinite f)
      (I : Type) (s : ∀ x : X.GeomPt, I → A (x.push f)),
      (∀ i, ((EtSite.map f).pullSheets a).Global (fun x => s x i)) ∧
      ∃ x, Bijective (s x) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨x,-⟩ := OverPoint.center_surjective (Classical.ofNonempty : Sp R)
  have := l.finite x
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin (A x)
  obtain ⟨B,_,_,_,fm,e,m⟩ := (Sheets.Lisse.pi (fun _ : Fin n => l)).represent
  have inv : (EtSite.sol R B).Map _ (fun x => (e x).symm) :=
    fun _ _ h => m.reflect (fun x => (e x).injective)
      (h.congr (fun x _ => ((e x).apply_symm_apply _).symm))
  let f := Sp.map (algebraMap R B)
  refine ⟨_,f,EtSite.sp_etale, (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr fm),
    Fin n, fun y => (e _).symm (EtSite.ev y (EtSite.self R B)),
    fun i => ((EtSite.map f).pull_map ((Sheets.map_eval _ i).comp inv)).global
      (EtSite.global_ev _), ?_⟩
  by_contra! h
  replace h : ¬ Bijective ((e x).symm (e x k.symm)) := EtSite.sol_induction
    (motive := fun x y => ¬ Bijective ((e x).symm y)) h _ _
  rw [Equiv.symm_apply_apply] at h
  exact h k.symm.bijective

public lemma split_cover {S : Scheme.{0}} [IsAffine S] [ConnectedSpace S]
    {k : Type} [Field k] (π : S ⟶ Sp k) [Smooth π]
    {A : (EtSite S).pt → Type*} {a : Sheets A} (l : a.Lisse) :
    ∃ (X : Scheme.{0}) (f : X ⟶ S), ConnectedSpace X ∧ Etale f ∧ IsFinite f ∧
      Split ((EtSite.map f).pullSheets a) := by
  let p := S.isoSpec.inv
  have : ConnectedSpace (PrimeSpectrum Γ(S, ⊤)) :=
    S.isoSpec.hom.surjective.connectedSpace S.isoSpec.hom.continuous
  obtain ⟨X,f,_,_,I,s,hs,x,hx⟩ := tuple (l.pull (EtSite.map p))
  have c := irreducibleComponent_mem_irreducibleComponents x.center
  have d := (f ≫ p ≫ π).isClopen_component_of_smooth c
  let U : X.Opens := ⟨_, d.isOpen⟩
  have : ConnectedSpace U.toScheme := isConnected_iff_connectedSpace.mp c.1.isConnected
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (by rw [U.range_ι]; exact d.isClosed)
  obtain ⟨t⟩ := (x.nonempty_lift_iff U.ι).mpr (by rw [U.range_ι]; exact mem_irreducibleComponent)
  refine ⟨_, U.ι ≫ f ≫ p, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [EtSite.map_comp, EtSite.map_comp, Geom.pull_comp, Geom.pull_comp]
  exact Split.of_sections (EtSite.preconnected _) (((l.pull _).pull _).pull _)
    I (fun y => s (y.push U.ι)) (fun i => (EtSite.map U.ι).pull_global (hs i)) t.up
    (show Bijective (s (t.up.push U.ι)) by rwa [t.push_up])

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
