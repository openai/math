module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand

/-! # Royalties from era earnings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Probe Galley
open Laureate Cuisine
open _root_.CategoryTheory DG Cache Filter
open scoped Ac

private lemma normalize {C D V : Type*} [Category* C] [Category* D] [Category* V]
    {M : Type} (F : C ⥤ V) (G : D ⥤ V)
    {r : Row M C} {s : Row M D}
    {x y} (j : r.src ≅ x) (u : F.obj x ≅ G.obj y) (f : y ⟶ s.src)
    (h : ∃ i : r.map F ≅ s.map G, i.hom.src = F.map j.hom ≫ u.hom ≫ G.map f) :
    ∃ v : F.obj r.tgt ≅ G.obj s.tgt, ∀ a,
      F.map (j.inv ≫ r.cash a) ≫ v.hom = u.hom ≫ G.map (f ≫ s.cash a) := by
  obtain ⟨i,e⟩ := h
  refine ⟨Row.tgtIso i,fun a => ?_⟩
  have sq : F.map (r.cash a) ≫ (Row.tgtIso i).hom =
      (F.map j.hom ≫ u.hom ≫ G.map f) ≫ G.map (s.cash a) := by
    rw [← e]
    exact i.hom.comm a
  rw [F.map_comp,Category.assoc,sq]
  simp

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U} [Db.Law]
    {T : Theme I} {p : Port x T} {m : T.Records} {E F : Face} {L : Layout S}
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {q : ℕ → Finpartition Ω}
    {lx ly : Qty → Prop} {t : Recipe U (p.bow m).v.lamp M} {G : Sweep.Grid}
    {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

local notation "b" => (p.dock m F L Seal.Mode.direct)

set_option backward.isDefEq.lazyProjDelta false in
theorem Press.paid_of_earns {n} (h : Press p m E F L lx ly t q)
    (large : Tendsto n atTop atTop)
    (g : a.Good L) (snp : Snapshot G b a.aperture)
    (w A short) (r : Row M (b).D.Obj)
    (j : r.src ≅ snp.source (tUnit _ ⊗ₒ reelbox A short))
    (wash : Galley.Wash s) (woven : Woven p m E w A)
    (left : lx w) (right : ∀ u, ly (meterWidth g snp u))
    (earns : ∀ u : Pixel G, Stand.Earns (p.years L) U m F t Ω r
      (addressee snp A short) j.hom (g.tick (snp.pixel u))
      (w + meterWidth g snp u) (A.mul (meterBox snp u))
      (meterCube g snp A u)) :
    (edition snp A short (fun i => j.inv ≫ r.cash i)).Paid q n := by
  refine h.paid large g snp w A short _ wash woven left right fun u => ?_
  obtain ⟨live,get⟩ := earns u
  intro D good l
  refine ⟨live,?_⟩
  exact normalize _ _ j _ _ (get D good l)
