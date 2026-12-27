module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Normal
public import Mathlib.Topology.Homotopy.Contractible
public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SceneInverse

public section

/-!
# Normal tiles
An arbitrarily small neighborhood chart around a point
of a closed complex submanifold, biholomorphic to a product
with contractible tangential factor, with the inclusion given
by the origin in the transverse factor.

Elementary construction via complement of the tangent space
and holomorphic inverse function theorem.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim

open Function Set _root_.Topology Topology TopologicalSpace Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {E : Scene Y} {C : Scene X} {i : Y → X} {c : ℕ}

/-- A normal coordinate tile for a closed embedding. -/
structure Tile (_h : E.ClosedCodim C i c) where
  N : Type
  [topN : TopologicalSpace N]
  B : Scene N
  b : N
  dim : B.cdim b = c
  T : Type
  [topT : TopologicalSpace T]
  A : Scene T
  [contractible : ContractibleSpace T]
  g : T → Y
  f : N × T → X
  emb : IsOpenEmbedding f
  iso (p) : ∃ k, (B.prod A).LocalIso C f k p
  hol : A.Hol E g
  comm (t) : f (b,t) = i (g t)
  test (p) : f p ∈ range i → p.1 = b

attribute [instance] Tile.topN Tile.topT Tile.contractible

namespace Tile
variable {h : E.ClosedCodim C i c} (e : Tile h)

theorem mem (p : e.N × e.T) : e.f p ∈ range i ↔ p.1 = e.b :=
  ⟨e.test p, fun hp => ⟨e.g p.2, (e.comm p.2).symm.trans
    (congrArg e.f (Prod.ext hp.symm rfl))⟩⟩

theorem mem_iff (y : Y) : i y ∈ range e.f ↔ y ∈ range e.g := by
  constructor
  · rintro ⟨⟨x,t⟩,he⟩
    have hb : x = e.b := e.test _ ⟨y,he.symm⟩
    subst x
    exact ⟨t, h.closed.injective ((e.comm t).symm.trans he)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_, e.comm t⟩

theorem model : e.A.ClosedCodim (e.B.prod e.A) (fun t => (e.b,t)) c :=
  .graph (e.A.hol_const e.B) (fun _ => e.dim)

theorem square : e.model.Square h e.f e.g := by
  refine e.model.square_of_submersion h (fun p => (e.iso p).choose_spec.hol)
    e.hol e.comm (fun p hp => ⟨p.2, Prod.ext (e.test _ hp).symm rfl⟩)
    (fun t => (e.iso _).choose_spec.bijective.2)

theorem probe (t : e.T) : h.Probe e.B (fun x => e.f (x,t)) e.b (e.g t) :=
  e.square.probe (e.model.probe_graph t)

/-- A probe fitting in this tile lifts to the model. In particular,
`Probe.fst_bijective` gives the local invertibility of its transverse
component in tile coordinates. -/
theorem factor {D : Scene Z} {q : Z → X} {z : Z} {y : Y}
    (t : h.Probe D q z y) (hq : range q ⊆ range e.f) :
    ∃ a q', e.g a = y ∧ q = (fun z => e.f (q' z)) ∧ e.model.Probe D q' z a := by
  obtain ⟨a,rfl⟩ := (e.mem_iff y).mp (hq ⟨z,t.comm⟩)
  choose q' he using show ∀ z, ∃ p, e.f p = q z from fun z => hq (mem_range_self z)
  have qc : Continuous q' := e.emb.isInducing.continuous_iff.mpr
    ((show e.f ∘ q' = q from funext he).symm ▸ t.hol.continuous)
  have t' : h.Probe D (fun z => e.f (q' z)) z (e.g a) := by rwa [funext he]
  refine ⟨a,q', rfl, (funext he).symm, (e.square.probe_iff ?_ ?_).mp t'⟩
  · intro z
    obtain ⟨_,k⟩ := e.iso (q' z)
    exact (k.holAt_iff_post qc.continuousAt).mpr (t'.hol z)
  · exact e.emb.injective (t'.comm.trans (e.comm a).symm)

end Tile

private lemma complement {U V : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    {I : Turn U} {L : U →ₗ[ℝ] V} (hi : Injective L) (hr : I.Respects (Turn.std V) L) :
    ∃ S : Submodule ℂ V, Bijective (fun p : S × U => p.1.1 + L p.2) := by
  let := I.module
  let := I.isScalarTower
  rw [← I.std_module] at hr
  obtain ⟨M,rfl⟩ := Turn.respects_std_iff.mp hr
  obtain ⟨S, hS⟩ := M.range.exists_isCompl
  exact ⟨S, (S.prodEquivOfIsCompl _ hS.symm).bijective.comp
    (bijective_id.prodMap (LinearEquiv.ofInjective M hi).bijective)⟩

/-- Extending an immersion into a chart vector space by adding
a complementary complex-linear subspace. -/
private theorem chart_extend {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {k : Y → V} {y : Y}
    (hk : E.HolAt (Salon V) k y) (hi : Injective (E.D (Salon V) k y)) :
    ∃ (S : Submodule ℂ V) (g : V → S × Y), ((Salon S).prod E).LocalIso (Salon V)
      (fun p => p.1.1 + k p.2) g (0,y) := by
  obtain ⟨S,hS⟩ := complement (V := V) hi hk.respects
  let L : S × V →ₗ[ℂ] V := S.subtype.coprod LinearMap.id
  have he := ((Salon S).hol_id 0).prodMap hk
  have hL : ((Salon S).prod (Salon V)).HolAt (Salon V) L (0,k y) := hol_linear L _
  refine ⟨S, (he.trans hL).localIso ?_⟩
  have dL : ((Salon S).prod (Salon V)).D (Salon V) L (0,k y) = L.restrictScalars ℝ :=
    Stage.D_linear (L.restrictScalars ℝ) _
  erw [he.smooth.D_trans hL.smooth, (Salon S).smoothAt_id.D_prodMap hk.smooth,
    Stage.D_id, dL]
  exact hS

variable {y : Y} (h : E.ClosedCodim C i c)

/-- A product chart germ along the embedding. -/
theorem product_germ (h : E.ClosedCodim C i c) (y : Y) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (D : Scene Z) (z : Z)
      (f : Z × Y → X) (g : X → Z × Y),
      (D.prod E).LocalIso C f g (z,y) ∧ (∀ᶠ a in 𝓝 y, f (z,a) = i a) := by
  obtain ⟨k,j,t,-⟩ := C.exists_chart (i y)
  obtain ⟨S,u,r⟩ := chart_extend ((h.hol y).trans t.hol) (by
    rw [(h.hol y).smooth.D_trans t.smooth]
    exact t.bijective.injective.comp (h.injective_D y))
  have t' := t.symm
  have r' := r.trans (p := j) (q := k) (P := C) (by
    simp only [ZeroMemClass.coe_zero, zero_add]
    exact t')
  refine ⟨S, inferInstance, Salon S, 0, _, _, r', ?_⟩
  simp only [ZeroMemClass.coe_zero, zero_add]
  exact (h.continuous.tendsto y).eventually t.left

include h in
private theorem test_germ {D : Scene Z} {z : Z}
    {f : Z × Y → X} {g : X → Z × Y}
    (r : (D.prod E).LocalIso C f g (z,y))
    (he : ∀ᶠ a in 𝓝 y, f (z,a) = i a) :
    ∀ᶠ p in 𝓝 (z,y), f p ∈ range i → p.1 = z := by
  have inv : ∀ᶠ a in 𝓝 y, g (i a) = (z,a) := by
    have ht : Tendsto (fun a => (z,a)) (𝓝 y) (𝓝 (z,y)) :=
      (continuous_const.prodMk continuous_id).tendsto y
    filter_upwards [he, ht.eventually r.left] with a ha he'
    rw [← ha]; exact he'
  rw [h.closed.isInducing.nhds_eq_comap, eventually_comap,
    ← he.self_of_nhds] at inv
  filter_upwards [r.continuousAt.eventually inv, r.left] with p hp hl
  rintro ⟨a,ha⟩
  have ha' : g (f p) = (z,a) := by rw [← ha]; exact hp a ha
  exact congrArg Prod.fst ((show g (f p) = p from hl).symm.trans ha')

private theorem select_prod [OpenLC Y] {z : Z} {P : Z × Y → Prop}
    (hp : ∀ᶠ p in 𝓝 (z,y), P p) :
    ∃ (U : Opens Z) (V : Opens Y), z ∈ U ∧ y ∈ V ∧ ContractibleSpace V ∧
      ∀ a : U, ∀ b : V, P (a,b) := by
  obtain ⟨u, hu, v, hv, sub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨s,us,os,zs⟩ := mem_nhds_iff.mp hu
  obtain ⟨t, ⟨yt,ot,ct⟩, vt⟩ := (OpenLC.basis y).mem_iff.mp hv
  exact ⟨⟨s,os⟩,⟨t,ot⟩, zs, yt, ct, fun a b => sub ⟨us a.2, vt b.2⟩⟩

/-- Arbitrarily small tiles around each point. -/
theorem tile [OpenLC Y] {W : Set X} (hW : W ∈ 𝓝 (i y)) :
    ∃ (e : Tile h) (t : e.T), e.g t = y ∧ range e.f ⊆ W := by
  obtain ⟨Z, _, D, z, f, g, r, he⟩ := h.product_germ y
  have hd : D.cdim z = c := by
    have hr := r.cdim_eq
    rw [he.self_of_nhds, h.dim, cdim_prod] at hr
    dsimp at hr
    omega
  rw [← he.self_of_nhds] at hW
  have want : ∀ᶠ p in 𝓝 (z,y),
      (D.prod E).LocalIso C f g p ∧ f (z,p.2) = i p.2 ∧
      (f p ∈ range i → p.1 = z) ∧ f p ∈ W :=
    r.eventually.and ((continuousAt_snd.eventually he).and
      ((h.test_germ r he).and (r.continuousAt.eventually (show ∀ᶠ x in _, x ∈ W from hW))))
  obtain ⟨U,V,uz,vy,cv,hp⟩ := select_prod want
  let b : U := ⟨z,uz⟩
  let F (p : U × V) := f (p.1,p.2)
  have iso (p : U × V) : ∃ k, ((D.cut U).prod (E.cut V)).LocalIso C F k p := by
    rcases p with ⟨a,t⟩
    obtain ⟨_,h1⟩ := D.localIso_cut U a
    obtain ⟨_,h2⟩ := E.localIso_cut V t
    exact ⟨_, (h1.prod h2).trans (hp a t).1⟩
  have emb : IsOpenEmbedding F := by
    have hl : IsLocalHomeomorph F :=
      LocalHomeo.isLocalHomeomorph fun p => ⟨_,(iso p).choose_spec.homeo⟩
    refine .of_continuous_injective_isOpenMap hl.continuous ?_ hl.isOpenMap
    rintro ⟨a,t⟩ ⟨a',t'⟩ e
    have ee := (hp a t).1.eq.symm.trans ((congrArg g e).trans (hp a' t').1.eq)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ee)) (Subtype.ext (congrArg Prod.snd ee))
  let e : Tile h :=
    { N := U
      B := D.cut U
      b := b
      dim := hd
      T := V
      A := E.cut V
      g := Subtype.val
      f := F
      emb := emb
      iso := iso
      hol := E.hol_cut V
      comm := fun t => (hp b t).2.1
      test := fun p m => Subtype.ext ((hp p.1 p.2).2.2.1 m) }
  exact ⟨e, ⟨y,vy⟩, rfl, by rintro _ ⟨p,rfl⟩; exact (hp p.1 p.2).2.2.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim
