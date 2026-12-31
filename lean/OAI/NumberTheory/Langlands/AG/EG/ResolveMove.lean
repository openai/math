module

public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.Net
import OAI.NumberTheory.Langlands.AG.BComplex.Acyclic
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.IsBCExact

import OAI.NumberTheory.Langlands.AG.StalkDefs
import OAI.NumberTheory.Langlands.AG.EG.Wide

/-! # Moving resolutions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}


namespace EG

open Langlands

variable {A B R : CommAlgCat.{0} k} {X' Y' : Space k}
  {f : X ⟶ Y} {g : Y' ⟶ Y} {p : X' ⟶ X} {q : X' ⟶ Y'}

private lemma one [IsLocalRing R] [IsScheme X]
    (z : X R) {y : Y A} (hy : IsChart y)
    (h : point (f.app z) (IsLocalRing.closedPoint R) ∈ Set.range (point y)) :
    ∃ B, ∃ x : X B, ∃ a : A ⟶ B, ∃ b : B ⟶ R,
      IsChart x ∧ Y.map a y = f.app x ∧ X.map b x = z := by
  rw [← ptMap_point] at h
  obtain ⟨B,x,hx,hx',le⟩ := IsScheme.exists_chart_subset
    (hy.isOpen_range.preimage (continuous_ptMap f)) h
  obtain ⟨a,ha⟩ := hy.factor (f.app x)
    (by rintro _ ⟨t,rfl⟩; rw [← ptMap_point]; exact le ⟨_,rfl⟩)
  obtain ⟨b,hb⟩ := hx.factor z (by
    rintro _ ⟨t,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map (continuous_point z)).mem_open
      hx.isOpen_range hx')
  exact ⟨_,_,_,_,hx,ha,hb⟩

private lemma cube [IsLocalRing R] [IsScheme X] [IsScheme Y] [IsScheme Y']
    (sq : IsPullback p q f g) (z : X' R) (flat : Flat (ofPoint z)) :
    ∃ A B C D, ∃ y : Y A, ∃ x : X B, ∃ a : A ⟶ B, ∃ b : A ⟶ C,
    ∃ i : B ⟶ D, ∃ j : C ⟶ D, ∃ l : D ⟶ R,
      IsChart y ∧ IsChart x ∧ Y.map a y = f.app x ∧ IsPushout a b i j ∧
      (ring l).Flat ∧ X.map l (X.map i x) = p.app z := by
  have e : f.app (p.app z) = g.app (q.app z) :=
    congrArg (fun h => h.app z) sq.w
  obtain ⟨A,y,hy,h⟩ := IsScheme.exists_chart
    (point (f.app (p.app z)) (IsLocalRing.closedPoint R))
  obtain ⟨B,x,a,m,hx,ha,hm⟩ := one (f := f) (p.app z) hy h
  rw [e] at h
  obtain ⟨C,w,b,n,hw,hb,hn⟩ := one (f := g) (q.app z) hy h
  obtain ⟨D,i,j,t⟩ : ∃ D, ∃ i : B ⟶ D, ∃ j : C ⟶ D, IsPushout a b i j :=
    ⟨_,_,_, IsPushout.of_hasPushout a b⟩
  obtain ⟨l,hl,hl'⟩ := t.exists_desc m n <| hy.map_injective (by
    dsimp only; rw [Y.map_comp,Y.map_comp,ha,hb,← f.naturality,← g.naturality,hm,hn,e])
  obtain ⟨v,hv,hv'⟩ := sq.exists_app (X.map i x) (Y'.map j w) (by
    rw [f.naturality,g.naturality,← ha,← hb,← Y.map_comp,← Y.map_comp,t.w])
  have p_app {E} (r : D ⟶ E) : p.app (X'.map r v) = X.map (i ≫ r) x := by
    rw [p.naturality,hv,X.map_comp]
  have q_app {E} (r : D ⟶ E) : q.app (X'.map r v) = Y'.map (j ≫ r) w := by
    rw [q.naturality,hv',Y'.map_comp]
  have : Mono (ofPoint v) := by
    rw [Space.mono_iff_injective]
    intro E r s u
    change X'.map r v = X'.map s v at u
    exact t.hom_ext
      (hx.map_injective (by dsimp only; erw [← p_app,u,p_app]))
      (hw.map_injective (by dsimp only; erw [← q_app,u,q_app]))
  have vl : X'.map l v = z := sq.app_ext (by rw [p_app,hl,hm]) (by rw [q_app,hl',hn])
  have hz : IsPullback (𝟙 _) (Spec.map l) (ofPoint z) (ofPoint v) :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp,← ofPoint_map,vl]⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,hy,hx,ha,t,(flat.base hz).spec,
    by rw [← X.map_comp,hl,hm]⟩

open Function BComplex

private lemma bij_of_lifts {L N : ModuleCat.{0} A} (u : L →ₗ[A] N)
    (h : ∀ p : PrimeSpectrum A,
      ∃ B, ∃ φ : A ⟶ B, (ring φ).Flat ∧
      ∃ q : PrimeSpectrum B, q.comap (ring φ) = p ∧
      ∃ L' N' : ModuleCat.{0} B, ∃ v : L' →ₗ[B] N',
      ∃ l : L →ₛₗ[ring φ] L', ∃ n : N →ₛₗ[ring φ] N',
        IsBC l ∧ IsBC n ∧ (∀ x, n (u x) = v (l x)) ∧ Bijective v) :
    Bijective u := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => eq_zero_of_near (A := ↑A) fun p => ?_
    obtain ⟨_,_,k,q,rfl,_,_,v,l,_,hl,_,e,b⟩ := h p
    have a : l x = 0 := b.1 (by rw [← e,hx,map_zero,map_zero])
    exact hl.nearZero k (.of_eq_zero q a)
  · intro y
    change y ∈ u.range
    refine mem_of_near fun p => ?_
    obtain ⟨_,_,k,q,rfl,_,_,_,_,_,hl,hn,e,b⟩ := h p
    exact hn.nearMem k q (hl.range_le_spanMap (fun x => (e x).symm) (b.2 _))

theorem resolves_pull [MeshAPI k] [FTSep X] [FTSep Y] [FTSep Y'] (hf : Flat f)
    {P : WPerf X} {M : QC X} (h : P.Resolves M) (hm : M.FrameFlat f)
    (sq : IsPullback p q f g) :
    (P.pull p).Resolves ((QC.pull p).obj M) := by
  obtain ⟨u,qi,nat⟩ := h
  have full {A B} {x : X A} {x' : X B}
      (φ : A ⟶ B) (e : X.map φ x = x') (k : (ring φ).Flat) (i : ℤ) :
      IsBC ((P.map ⟨e⟩).H i) ∧ IsBC ((singleMap (M.mapL φ e) 0).H i) ∧
      ∀ z, (singleMap (M.mapL φ e) 0).H i ((u x).H i z) =
        (u x').H i ((P.map ⟨e⟩).H i z) :=
    ⟨MeshFlatAPI.h_bc k (P.cart _) i, MeshFlatAPI.h_bc k (isCart_of_isBC (M.isBC φ e)) i,
      fun z => (comp_H ..).symm.trans (((nat φ e).H z).trans (comp_H ..))⟩
  have loc {R : CommAlgCat.{0} k} [IsLocalRing R] (z : X' R) (hz : Flat (ofPoint z)) :
      (u (p.app z)).QI := by
    obtain ⟨_,_,_,_,_,x,a,_,i,_,l,hy,hx,e,t,k,w⟩ := cube sq z hz
    have q₀ : (u (X.map i x)).QI :=
      qi_square t.cr (hf.chart hx hy e) (nat (x := x) i rfl)
        (P.cart _) (M.isBC _ rfl) (P.perf _) (hm _ _ a hx hy e)
        (qi x (hx.locally _))
    intro n
    obtain ⟨bl,br,E⟩ := full l w k n
    exact ⟨bl.injective_of_flat br E k (q₀ n).1, change_surj br (q₀ n).2 E⟩
  refine ⟨fun _ z => u (p.app z), ?_, fun _ _ _ _ φ e => nat φ ?_⟩
  · intro A z hz n
    change Bijective ((u (p.app z)).H n)
    apply bij_of_lifts
    intro r
    let l := toAt r
    have e : (ring l).Flat := flat_toLoc _
    have ft : Flat (ofPoint (X'.map l z)) := by
      rw [ofPoint_map]; exact (show Flat _ from locally_spec.mpr e).comp hz
    obtain ⟨bl,br,E⟩ := full l (p.naturality l z).symm e n
    exact ⟨_,l,e,_,primeMap_toAt_closed r,_,_,_,_,_, bl,br,E,loc _ ft n⟩
  · rw [← p.naturality,e]

end EG
end OAI.NumberTheory.Langlands.AG
