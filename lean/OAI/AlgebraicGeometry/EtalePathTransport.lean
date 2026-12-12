module

public import OAI.AlgebraicGeometry.LisseRepresentation
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArchPath
import OAI.NumberTheory.Transcendence.Deep.Et.EtO
import OAI.NumberTheory.Transcendence.Geo.Topos.OverSlice
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible

/-!
# Étale path transport on finite covers

Finite étale covers detect the topology and determine étale paths. Path transport
is compatible with sections. Continuous liftings give the same transport for
paths in the analytic topology.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.EtalePath

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Site
open OAI.AlgebraicGeometry.LisseRepresentation
open EtSite OverPoint

variable {X Y : Scheme.{0}} [IrreducibleSpace X]
    {x y z : X.GeomPt} {a b : Y.GeomPt}
    {U V : X.EtChart}

@[expose] public section

/-- Transport on a finite étale cover. -/
def transport (U : X.EtChart) [IsFinite U.hom] (p : EtPath x y) :
    x.Lift U.hom ≃ y.Lift U.hom :=
  p.tr (isLisse_finiteEtale U)

variable (U) [IsFinite U.hom]

lemma finite_lift (x : X.GeomPt) : Finite (x.Lift U.hom) :=
  (isLisse_finiteEtale U).finite x

lemma transport_refl : transport U (.refl x) = .refl _ :=
  FPath.tr_refl ..

lemma transport_trans (p : EtPath x y) (q : EtPath y z) :
    transport U (p.trans q) = (transport U p).trans (transport U q) :=
  p.tr_trans q _

lemma transport_symm (p : EtPath x y) : transport U p.symm = (transport U p).symm :=
  p.tr_symm _

lemma nonempty_path (x y : X.GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (preconnected _) x y

lemma locallyConstant_transport :
    IsLocallyConstant (transport (x := x) (y := y) U) :=
  FPath.locallyConstant_tr _

variable {U}

lemma transport_natural [IsFinite V.hom] (f : U ⟶ V) (p : EtPath x y) (u : x.Lift U.hom) :
    transport V p (u.res f) = (transport U p u).res f :=
  p.tr_hom _ _ ((EtSite X).yonMap f) u

/-- Transport on any represented lisse system is given by transport on the cover.
Building on `exists_finiteEtale_representation` this applies to every such system. -/
lemma transport_good {M : (EtSite X).pt → Type*} {c : Sheets M} (hc : c.Lisse)
    {e : ∀ x : X.GeomPt, x.Lift U.hom → M x} (he : c.Good (U := U) e)
    (p : EtPath x y) (u : x.Lift U.hom) :
    p.tr hc (e x u) = e y (transport U p u) :=
  p.tr_map _ _ he.map u

lemma transport_map [IrreducibleSpace Y] {f : Y ⟶ X} {V : Y.EtChart} [IsFinite V.hom]
    {i : V.left ⟶ U.left} (h : CommSq i V.hom U.hom f)
    (p : EtPath a b) (v : a.Lift V.hom) :
    transport U ((map f).sendPath p) (v.map h) = (transport V p v).map h := by
  rw [transport, Geom.sendPath_tr]
  exact p.tr_map _ _ (OverSite.squarePiece _ h).map v

lemma transport_embedding (e : EtEmbedding x y) (u : x.Lift U.hom) :
    (transport U e.path u).hom = Sp.map e.hom ≫ u.hom := by
  have h : transport U e.path u = e.gen.on u :=
    (e.gen.path_tr _ _).trans (e.gen.act_good ((EtSite X).chart_good_id U) u)
  rw [h]
  exact Gen.ofField_on _ e.comm u

end

public lemma transport_section (f : Y ⟶ X) (U : X.EtChart) [IsFinite U.hom]
    (i : Y ⟶ U.left) (e : i ≫ U.hom = f) (p : EtPath a b) :
    transport U ((map f).sendPath p)
      ⟨a.hom ≫ i, (Category.assoc ..).trans (congrArg (a.hom ≫ ·) e)⟩ =
      ⟨b.hom ≫ i, (Category.assoc ..).trans (congrArg (b.hom ≫ ·) e)⟩ := by
  rw [transport, Geom.sendPath_tr]
  exact p.tr_global ((isLisse_finiteEtale U).pull (map f)) (s := fun c =>
    ⟨c.hom ≫ i, (Category.assoc ..).trans (congrArg (c.hom ≫ ·) e)⟩) (by
      rw [Geom.pull_chart]; exact OverSite.triangle_global i e)

public lemma exists_finiteEtale_transport_subset (p : EtPath x y) (N : Set (EtPath x y)) (hN : N ∈ nhds p) :
    ∃ (U : X.EtChart) (_ : IsFinite U.hom) (u : x.Lift U.hom),
      ∀ q, transport U q u = transport U p u → q ∈ N := by
  obtain ⟨c, v, hv⟩ := p.nhds_basis hN
  obtain ⟨U, _, e, he⟩ := exists_finiteEtale_representation c.lisse
  obtain ⟨u, rfl⟩ := (e x).surjective v
  exact ⟨U, inferInstance, u, fun q h => hv q (by rw [transport_good _ he, transport_good _ he, h])⟩

public lemma eq_of_transport_eq {p q : EtPath x y}
    (e : ∀ (U : X.EtChart) [IsFinite U.hom], transport U p = transport U q) :
    p = q := by
  by_contra h
  obtain ⟨U, _, u, w⟩ := exists_finiteEtale_transport_subset q ({p}ᶜ) (isOpen_compl_singleton.mem_nhds (Ne.symm h))
  exact (w p (by rw [e U])) rfl

/-! ### Paths as natural isomorphisms -/

structure FiberTransport (x y : X.GeomPt) where
  t (U : X.EtChart) [IsFinite U.hom] : x.Lift U.hom ≃ y.Lift U.hom
  nat {U V : X.EtChart} [IsFinite U.hom] [IsFinite V.hom] (f : U ⟶ V) (u : x.Lift U.hom) :
    t V (u.res f) = (t U u).res f

namespace FiberTransport

variable (g : FiberTransport x y) {c d : (EtSite X).FTest}

structure FiniteEtaleTestModel (c : (EtSite X).FTest) where
  U : X.EtChart
  [fin : IsFinite U.hom]
  e (z : X.GeomPt) : z.Lift U.hom ≃ c.obj z
  good : c.sheets.Good (U := U) (fun z => e z)

attribute [local instance] FiniteEtaleTestModel.fin

lemma exists_finiteEtaleTestModel (c : (EtSite X).FTest) : Nonempty (FiniteEtaleTestModel c) := by
  obtain ⟨U, _, e, he⟩ := exists_finiteEtale_representation c.lisse
  exact ⟨⟨U, e, he⟩⟩

def equivOnTest (i : FiniteEtaleTestModel c) : c.obj x ≃ c.obj y :=
  (i.e x).symm.trans ((g.t i.U).trans (i.e y))

omit [IrreducibleSpace X] in
lemma equivOnTest_good [IsFinite U.hom] (i : FiniteEtaleTestModel c)
    {s : ∀ z : X.GeomPt, z.Lift U.hom → c.obj z}
    (hs : c.sheets.Good (U := U) s) (u : x.Lift U.hom) :
    g.equivOnTest i (s x u) = s y (g.t U u) := by
  obtain ⟨f, hf⟩ := (chart_good_iff (fun z v => (i.e z).symm (s z v))).mp
    (i.good.map.reflect (fun z => (i.e z).injective)
      (hs.congr fun z v => ((i.e z).apply_symm_apply _).symm))
  have e (z) (v) : (i.e z).symm (s z v) = v.res f := congrFun (congrFun hf z) v
  change i.e y (g.t _ ((i.e x).symm _)) = _
  rw [e, g.nat, ← e, Equiv.apply_symm_apply]

omit [IrreducibleSpace X] in
lemma equivOnTest_hom (i : FiniteEtaleTestModel c) (j : FiniteEtaleTestModel d) (f : c.sheets.Hom d.sheets) (s) :
    g.equivOnTest j (f x s) = f y (g.equivOnTest i s) := by
  obtain ⟨u, rfl⟩ := (i.e x).surjective s
  rw [g.equivOnTest_good i i.good]
  exact g.equivOnTest_good j (f.map i.good) u

def path : EtPath x y where
  test c := g.equivOnTest (exists_finiteEtaleTestModel c).some
  natural := g.equivOnTest_hom _ _

lemma transport_path (U : X.EtChart) [IsFinite U.hom] :
    transport U g.path = g.t U := by
  ext u : 1
  let m := (isLisse_finiteEtale U).model
  apply (m.equiv y).injective
  rw [← transport_good m.test.lisse m.to_map.good, FPath.tr_test]
  exact g.equivOnTest_good _ m.to_map.good u

end FiberTransport

public theorem existsUnique_path_of_transport (x y : X.GeomPt)
    (t : ∀ U : X.EtChart, [IsFinite U.hom] → x.Lift U.hom ≃ y.Lift U.hom)
    (nat : ∀ {U V : X.EtChart} [IsFinite U.hom] [IsFinite V.hom]
      (f : U ⟶ V) (u : x.Lift U.hom), t V (u.res f) = (t U u).res f) :
    ∃! p : EtPath x y, ∀ (U : X.EtChart) [IsFinite U.hom], transport U p = t U :=
  let g : FiberTransport x y := ⟨t, nat⟩
  ⟨g.path, g.transport_path, fun _ h => eq_of_transport_eq fun U _ => (h U).trans (g.transport_path U).symm⟩

/-! ### Finite monodromy -/

public theorem exists_finiteEtale_of_locallyConstant_action {I : Type*} [Finite I]
    (act : EtPath x x →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ (U : X.EtChart) (_ : IsFinite U.hom) (e : x.Lift U.hom ≃ I),
      ∀ p u, act p (e u) = e (transport U p u) := by
  obtain ⟨_, h, r⟩ := FPath.realize (preconnected _) act hc
  obtain ⟨U, _, e, he⟩ := exists_finiteEtale_representation h
  exact ⟨U, inferInstance, e x, fun p u => by rw [← r, transport_good _ he]⟩

public theorem existsUnique_chartHom_of_equivariant [IsFinite U.hom] [IsFinite V.hom]
    (f : x.Lift U.hom → x.Lift V.hom)
    (hf : ∀ (p : EtPath x x) u, transport V p (f u) = f (transport U p u)) :
    ∃! g : U ⟶ V, ∀ u, f u = u.res g := by
  obtain ⟨_, h, rfl⟩ := FPath.exists_map (preconnected _) (isLisse_finiteEtale U) (isLisse_finiteEtale V) f hf
  obtain ⟨g, rfl⟩ := (chart_good_iff _).mp h.good
  refine ⟨g, fun _ => rfl, fun k e => ?_⟩
  have t := FPath.map_unique (preconnected _) (isLisse_finiteEtale U) (isLisse_finiteEtale V)
    h ((EtSite X).yonMap k).map (funext e)
  exact chart_inj fun y v => congrFun (congrFun t.symm y) v

/-! ### Path lifting -/

section

open Arch Curves
open scoped unitInterval

variable [EtaleAnFacts] {T : Type} [TopologicalSpace T] {r s : T}
    (f : C(T, X.pt ℂ)) (U : X.EtChart) [IsFinite U.hom]

lemma continuous_lift_iff [LocallyPathConnectedSpace T]
    (v : ∀ t, (via f t).Lift U.hom) :
    Continuous (fun t => (⟨(v t).hom⟩ : U.left.pt ℂ)) ↔
      ∀ r s (p : πpath r s), transport U (path f p) (v r) = v s := by
  simp only [transport, path_tr]
  constructor
  · intro h r s p
    exact Sheets.IsLocal.tr_global _ (by
      rw [Geom.pull_chart]
      exact fun _ => Arch.via_good.mpr (h.comp continuous_subtype_val)) p
  · intro h
    have g := ((isLisse_finiteEtale U).pull (via f)).isLocal.global_of_tr h
    rw [Geom.pull_chart] at g
    exact (Arch.via_good.mp (g (⊤ : TopologicalSpace.Opens T))).comp
      (continuous_id.subtype_mk (fun _ => (show _ ∈ (⊤ : TopologicalSpace.Opens T) from trivial)))

/-- Transport for analytic paths is exactly by continuous lifting. -/
public theorem transport_arch_iff (p : Path r s) (u : (via f r).Lift U.hom)
    (w : (via f s).Lift U.hom) :
    transport U (path f (.mk p)) u = w ↔
      ∃ v : ∀ t : I, (via f (p t)).Lift U.hom,
        Continuous (fun t => (⟨(v t).hom⟩ : U.left.pt ℂ)) ∧
        (v 0).hom = u.hom ∧ (v 1).hom = w.hom := by
  rcases p with ⟨g,rfl,rfl⟩
  change transport U (path f (.mk (Path.id.map g.continuous))) u = w ↔ _
  rw [Path.Homotopic.Quotient.mk_map, path_map]
  have : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have : LocallyPathConnectedSpace I :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  constructor
  · rintro rfl
    let q (t : I) : πpath 0 t := .mk (PathConnectedSpace.somePath _ _)
    let v (t : I) := transport U (path (f.comp g) (q t)) u
    refine ⟨v, (continuous_lift_iff (f.comp g) U v).mpr ?_, ?_, ?_⟩
    · intro i j k
      unfold v
      rw [show q j = (q i).trans k from Subsingleton.elim .., path_trans, transport_trans]; rfl
    · unfold v
      rw [show q 0 = .refl _ from Subsingleton.elim .., path_refl, transport_refl]; rfl
    · unfold v
      rw [show q 1 = .mk Path.id from Subsingleton.elim ..]
  · rintro ⟨v, hc, hv, hw⟩
    exact (congrArg _ (Lift.ext hv.symm)).trans
      (((continuous_lift_iff (f.comp g) U v).mp hc 0 1 _).trans (Lift.ext hw))

end

/-! ### Compatibility with the affine description -/

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.Finite R A]

public lemma isFinite_hom_affine : IsFinite (affine R A).hom :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

attribute [local instance] isFinite_hom_affine

public lemma transport_liftSol [IrreducibleSpace (Sp R)] [ConnectedSpace (PrimeSpectrum R)]
    {r s : (Sp R).GeomPt} (p : EtPath r s)
    (v : r.Lift (affine R A).hom) :
    p.trSol (r.liftSol v) = s.liftSol (transport (affine R A) p v) :=
  transport_good lisse_sol affGood_sol p v

end

end OAI.AlgebraicGeometry.EtalePath
