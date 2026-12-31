module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Partition by charts -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {S : Site} {X : Spc}
  {I : Type*} {U : I → Spc} {u : ∀ i, U i ⟶ X}

namespace Site

@[expose] public section

structure Partition (S : Site) (u : ∀ i, U i ⟶ X) : Prop where
  chart (i) : S.Chart (u i)
  bij : Bijective (fun p : Σ i, S.Pt (U i) => p.2.map (u p.1))

end

private lemma pt_map_injective {Y : Spc} (f : Y ⟶ X) [Mono f] :
    Injective (fun p : S.Pt Y => p.map f) := by
  rintro ⟨r,x⟩ ⟨s,y⟩ e
  obtain rfl : r = s := congrArg Pt.probe e
  exact congrArg _ ((cancel_mono f).1 (Pt.mk.inj e |>.2 |> eq_of_heq))

public lemma partition_onSet [S.Spatial] (V : I → Set X.Pt)
    (op : ∀ i, IsOpen (V i)) (uniq : ∀ z, ∃! i, z ∈ V i) :
    S.Partition (fun i => (X.onSet (V i)).ι) := by
  let f i := (X.onSet (V i)).ι
  have hc i : S.Chart (f i) := Spatial.chart (openImm_onSet (op i))
  have mem i (p : S.Pt _) : (p.map (f i)).loc ∈ V i :=
    Set.ext_iff.mp (range_ptMap_onSet _) _ |>.mp ⟨_,(p.loc_map _).symm⟩
  refine ⟨hc, ?_, ?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ e
    change p.map (f i) = q.map (f j) at e
    obtain rfl := (uniq _).unique (e ▸ mem i p) (mem j q)
    exact congrArg _ (pt_map_injective _ e)
  · intro p
    obtain ⟨i,hi,-⟩ := uniq p.loc
    obtain ⟨q,rfl⟩ := S.map_lift (hc i) p ((Set.ext_iff.mp (range_ptMap_onSet _) _).mpr hi)
    exact ⟨⟨i,q⟩,rfl⟩
end Site

private lemma reindex {J K : Type*} {f : J → K} (h : Bijective f) (M : K → Type*) :
    Bijective (fun z : ∀ k, M k => fun j => z (f j)) := by
  constructor
  · intro x y e
    funext k
    obtain ⟨j,rfl⟩ := h.2 k
    exact congrFun e j
  · intro x
    let z k : M k :=
      (h.2 k).choose_spec ▸ x (h.2 k).choose
    refine ⟨z,funext fun j => ?_⟩
    change z (f j) = _
    have aux t (e : f t = f j) : e ▸ x t = x j := by
      obtain rfl := h.1 e
      rfl
    exact aux _ _

public lemma Psh.Discontinuous.partition {F : Psh X} (d : F.Discontinuous S)
    (h : S.Partition u) :
    Bijective (fun x => fun i => F.ρ (u i) x) := by
  obtain ⟨D⟩ := d
  constructor
  · intro x y e
    apply (D.bij (S.id X)).1
    funext p
    obtain ⟨⟨i,q⟩,rfl⟩ := h.bij.2 p
    exact (D.natural (u i) (S.id X) (h.chart i) x q).symm.trans
      ((congrFun (congrArg (D.coord (h.chart i)) (congrFun e i)) q).trans
        (D.natural (u i) (S.id X) (h.chart i) y q))
  · intro t
    obtain ⟨z, hz⟩ := (reindex h.bij (fun p => D.pt p)).2
      (fun p => D.coord (h.chart p.1) (t p.1) p.2)
    obtain ⟨x,rfl⟩ := (D.bij (S.id X)).2 z
    refine ⟨x, funext fun i => (D.bij (h.chart i)).1 (funext fun q => ?_)⟩
    exact (D.natural (u i) (S.id X) (h.chart i) x q).trans (congrFun hz ⟨_,q⟩)

private lemma Cx.bij_prod {A : Cx} {B : I → Cx} (f : ∀ i, A.Hom (B i))
    (h : ∀ n, Bijective (fun x => fun i => (f i).f n x)) (n : ℕ) :
    Bijective (fun x => fun i => (f i).H n x) := by
  constructor
  · intro a b e
    apply sub_eq_zero.mp
    have g i : (f i).H n (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrFun e i)
    generalize a-b = x at *
    induction x using Cx.induction with
    | cls x hx =>
      simp only [Cx.Hom.H_cls] at g
      cases n with
      | zero =>
        have e : x = 0 := (h _).1 (funext fun i =>
          ((B i).eq_zero_of_cls (g i)).trans (map_zero _).symm)
        exact (A.cls_congr e).trans A.cls_zero
      | succ n =>
        choose y hy using fun i => (B i).exact_of_cls (g i)
        obtain ⟨z,rfl⟩ := (h _).2 y
        have e : A.d n z = x :=
          (h _).1 (funext fun i => ((f i).comm n z).symm.trans (hy i))
        exact (A.cls_congr e.symm).trans (A.cls_d z)
  · intro y
    have rep i (z : (B i).H n) : ∃ x hx, (B i).cls x hx = z := by
      induction z using Cx.induction; exact ⟨_, _, rfl⟩
    choose x hx e using fun i => rep i (y i)
    obtain ⟨z, rfl⟩ := (h _).2 x
    exact ⟨A.cls z ((h _).1 (funext fun i => ((f i).comm ..).symm.trans
      ((hx i).trans (map_zero _).symm))), funext e⟩

public lemma Coeff.partition_HH (A : Coeff X) (h : S.Partition u) (n : ℕ) :
    Bijective (fun x => fun i => A.pullH S (u i) n x) :=
  Cx.bij_prod (fun i => A.pullR S (u i))
    (fun m => (A.discontinuous_derived S m).partition h) n

public lemma Sh.partition_H (F : Sh S X) (h : S.Partition u) (n : ℕ) :
    Bijective (fun x => fun i => F.pullH (u i) n x) :=
  F.psh.one.partition_HH h n

public lemma Sh.partition_Γ (F : Sh S X) (h : S.Partition u) :
    Bijective (fun x => fun i => F.gammaPull (u i) x) := by
  constructor
  · intro x y e
    apply F.enter_bijective.1
    refine (F.partition_H h 0).1 (funext fun i => ?_)
    change F.pullH _ _ _ = F.pullH _ _ _
    rw [F.pullH_enter, F.pullH_enter]
    exact congrArg _ (congrFun e i)
  · intro y
    obtain ⟨z, hz⟩ := (F.partition_H h 0).2 (fun i => (F.pull _).enter (y i))
    obtain ⟨x,rfl⟩ := F.enter_bijective.2 z
    exact ⟨x, funext fun i => (F.pull _).enter_bijective.1
      ((F.pullH_enter _ _).symm.trans (congrFun hz i))⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
