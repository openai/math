module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Partition
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import Mathlib.Order.Disjointed

/-!
# Evaluation on profinite sets of closed points

When clopens are a basis of site neighborhoods along a compact set of points
detecting open covers (a "crown"), positive cohomology vanishes and morphisms
bijective between the crowns preserve all cohomology of sheaves.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {S : Site} {X Y : Spc}

@[expose] public section

structure Crown (S : Site) [S.Spatial] (C : Set X.Pt) : Prop where
  compact : IsCompact C
  detect (V : Set X.Pt) : IsOpen V → C ⊆ V → ∀ z, z ∈ V
  sep {x y : X.Pt} : x ∈ C → y ∈ C → x ≠ y →
    ∃ V : Set X.Pt, IsClopen V ∧ x ∈ V ∧ y ∉ V
  refine {U} {u : U ⟶ X} : S.Chart u → ∀ p : S.Pt U, (p.map u).loc ∈ C →
    ∃ (V : Set X.Pt) (_ : IsClopen V)
      (g : (X.onSet V).space ⟶ U) (q : S.Pt _),
      g ≫ u = (X.onSet V).ι ∧ q.map g = p

end

namespace Crown
variable [S.Spatial] {C : Set X.Pt} (c : S.Crown C)

private lemma chart {V : Set X.Pt} (h : IsOpen V) :
    S.Chart (X.onSet V).ι :=
  Spatial.chart (openImm_onSet h)

open TopologicalSpace in
include c in
public lemma partition {P : Set X.Pt → Prop}
    (mono : ∀ {V W}, P V → IsClopen W → W ⊆ V → P W)
    (loc : ∀ z ∈ C, ∃ V, IsClopen V ∧ z ∈ V ∧ P V) :
    ∃ (I : Type 1) (V : I → Set X.Pt), Finite I ∧
      (∀ i, IsClopen (V i)) ∧ (∀ z, ∃! i, z ∈ V i) ∧ ∀ i, P (V i) := by
  choose V hV mem hP using fun z : C => loc z z.prop
  obtain ⟨I,hI⟩ := c.compact.elim_finite_subcover V (fun i => (hV i).2)
    (fun _ h => Set.mem_iUnion.mpr ⟨_, mem ⟨_,h⟩⟩)
  let W (i : I) : Clopens X.Pt := ⟨V i, hV i⟩
  obtain ⟨Z,le,eq,dis⟩ := Fintype.exists_disjointed_le W
  have all := c.detect (⋃ i, (Z i : Set X.Pt)) (isOpen_iUnion fun i => (Z i).2.2) (by
    have e := congrArg (fun t : Clopens X.Pt => (t : Set X.Pt)) eq
    simp only [Clopens.coe_finset_sup, Finset.mem_univ, Set.iUnion_true] at e
    rw [e]
    intro z hz
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hI hz)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
  refine ⟨I, fun i => Z i, inferInstance, fun i => (Z i).2, ?_,
    fun i => mono (hP _) (Z i).2 (le i)⟩
  intro z
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (all z)
  refine ⟨i,hi,fun j hj => by_contra fun e => ?_⟩
  exact (show Z j ⊓ Z i ≤ ⊥ from dis e inf_le_left inf_le_right)
    (show z ∈ Z j ⊓ Z i from ⟨hj,hi⟩)

omit [S.Spatial] in
private lemma res_zero (F : Sh S X) {n : ℕ} {y : F.H n}
    {U V} {u : U ⟶ X} {v : V ⟶ X} (f : V ⟶ U) (e : f ≫ u = v)
    (h : F.pullH u n y = 0) : F.pullH v n y = 0 := by
  subst v
  rw [← F.pullH_pullH, h, map_zero]
  rfl

include c in
public lemma vanishes (F : Sh S X) (n : ℕ) :
    Subsingleton (F.H (n+1)) := by
  suffices ∀ x : F.H (n+1), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  let P V := F.pullH (X.onSet V).ι _ x = 0
  have mono {V W} (h : P V) (_ : IsClopen W) (le : W ⊆ V) : P W :=
    res_zero F ((X.onSet V).lift (X.onSet W).ι (fun x p => le (x.2 p))) rfl h
  have loc z (hz : z ∈ C) : ∃ V, IsClopen V ∧ z ∈ V ∧ P V := by
    obtain ⟨⟨r,_⟩,rfl⟩ := S.loc_surjective X z
    rename_i y
    obtain ⟨⟨U,u,hu,t,w⟩,h⟩ := F.local_zero ⟨r,y⟩ n x
    change t ≫ u = y at w
    rw [← w] at hz ⊢
    let p : S.Pt U := ⟨r,t⟩
    obtain ⟨V,hV,g,q,e,hq⟩ := c.refine hu p hz
    refine ⟨V,hV,?_,res_zero F g e h⟩
    change (p.map u).loc ∈ V
    have ep : p.map u = q.map (X.onSet V).ι := by rw [← hq, ← e]; rfl
    rw [ep, Pt.loc_map]
    exact Set.ext_iff.mp (range_ptMap_onSet _) _ |>.mp ⟨_,rfl⟩
  obtain ⟨I,V,-,op,uniq,h⟩ := c.partition mono loc
  exact (F.partition_H (partition_onSet _ (fun i => (op i).2) uniq) _).1
    (funext fun i => (h i).trans (map_zero _).symm)

variable (F : Sh S X)

public lemma onto_clopen {V : Set X.Pt} (h : IsClopen V) :
    Surjective (F.gammaPull (X.onSet V).ι) := by
  let W : Bool → Set X.Pt := fun | false => V | true => Vᶜ
  have op : ∀ i, IsOpen (W i) := by rintro (_|_); exact h.2; exact h.1.isOpen_compl
  have uniq z : ∃! i, z ∈ W i := by
    by_cases h : z ∈ V
    · refine ⟨false, h, ?_⟩
      rintro (_|_) hz; · rfl
      exact (hz h).elim
    · refine ⟨true, h, ?_⟩
      rintro (_|_) hz; · exact (h hz).elim
      rfl
  intro s
  obtain ⟨t,ht⟩ := (F.partition_Γ (partition_onSet W op uniq)).2
    (fun | false => s | true => 0)
  exact ⟨_,congrFun ht false⟩

include c in
public lemma onto (p : S.Pt X) (hp : p.loc ∈ C) :
    Surjective (fun s : F.gammaObj => s.val p) := by
  unfold Surjective
  revert hp
  suffices ∀ p x, p.loc ∈ C → ∃ s : F.gammaObj, s.val p = x from
    fun hp x => this p x hp
  refine F.induction_pt _ ?_
  intro U u hu s hs q hq
  obtain ⟨V,hV,g,r,e,hr⟩ := c.refine hu q hq
  have sur : Surjective (F.gammaPull (g ≫ u)) := by
    rw [e]; exact onto_clopen F hV
  obtain ⟨t,ht⟩ := sur ⟨_,F.mem_pull hs g⟩
  exact ⟨t, by rw [← hr]; exact congrArg (fun s => s.val r) ht⟩

private def eqLoc (s t : F.gammaObj) : Set X.Pt :=
  {z | ∀ p : S.Pt X, p.loc = z → s.val p = t.val p}

private lemma eqOpen (s t : F.gammaObj) (p : S.Pt X) (h : s.val p = t.val p) :
    ∃ V, V ⊆ eqLoc F s t ∧ IsOpen V ∧ p.loc ∈ V := by
  obtain ⟨U,u,hu,he,q,rfl⟩ := F.eq_local s.prop t.prop p h
  refine ⟨_,?_,(S.isOpenMap_ptMap hu).isOpen_range,_,(q.loc_map u).symm⟩
  rintro _ hz r rfl
  obtain ⟨r,rfl⟩ := S.map_lift hu r hz
  exact he r

private lemma openEq (s t : F.gammaObj) : IsOpen (eqLoc F s t) :=
  isOpen_iff_forall_mem_open.mpr fun z h => by
    obtain ⟨p,rfl⟩ := S.loc_surjective X z
    exact eqOpen F s t p (h p rfl)

include c in
private lemma separates {x : X.Pt} (hx : x ∈ C)
    {Z : Set X.Pt} (hz : IsCompact Z) (sub : Z ⊆ C) (miss : x ∉ Z) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ Z ⊆ Vᶜ := by
  choose U hU mem not_mem using fun y : Z =>
    c.sep (sub y.prop) hx (fun e => miss (e ▸ y.prop))
  obtain ⟨T,ht⟩ := hz.elim_finite_subcover _ (fun i => (hU i).2)
    (fun y hy => Set.mem_iUnion.mpr ⟨_,mem ⟨_,hy⟩⟩)
  refine ⟨(⋃ i ∈ T, U i)ᶜ, ?_, ?_, by rwa [compl_compl]⟩
  · exact (isClopen_biUnion_finset (fun i _ => hU i)).compl
  intro h
  obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
  exact not_mem i hi

include c

private lemma eq_of_eqLoc (s t : F.gammaObj) (h : C ⊆ eqLoc F s t) :
    s = t :=
  Subtype.ext (funext fun p => c.detect _ (openEq F _ _) h _ p rfl)

variable {D : Set Y.Pt} (d : S.Crown D)
    (f : Y ⟶ X) (hf : Set.BijOn (ptMap f) D C)
include d hf

private lemma local_comp (t : (F.pull f).gammaObj) (x : X.Pt) (hx : x ∈ C) :
    ∃ V, IsClopen V ∧ x ∈ V ∧ ∃ s : F.gammaObj,
      ∀ p : S.Pt Y, p.loc ∈ D → (p.map f).loc ∈ V → s.val (p.map f) = t.val p := by
  obtain ⟨y,hy,rfl⟩ := hf.surjOn hx
  obtain ⟨p,rfl⟩ := S.loc_surjective Y y
  obtain ⟨s,hs⟩ := c.onto F (p.map f) (by rwa [Pt.loc_map]) (t.val p)
  obtain ⟨W,hw,ow,hp⟩ := eqOpen _ (F.gammaPull f s) t p hs
  have hz := (d.compact.inter_right ow.isClosed_compl).image (continuous_ptMap f)
  have miss : ptMap f p.loc ∉ ptMap f '' (D ∩ Wᶜ) := by
    rintro ⟨z,⟨hz,hn⟩,e⟩
    exact hn (by rw [hf.injOn hz hy e]; exact hp)
  obtain ⟨V,hV,hx,dis⟩ := c.separates hx hz (by rintro _ ⟨_,h,rfl⟩; exact hf.mapsTo h.1) miss
  refine ⟨V,hV,hx,s,fun q hq hq' => ?_⟩
  have h : q.loc ∈ W := by
    rw [Pt.loc_map] at hq'
    exact by_contra fun e => dis ⟨_,⟨hq,e⟩,rfl⟩ hq'
  exact hw h q rfl

public lemma compare_Γ : Bijective (F.gammaPull f) := by
  constructor
  · intro s t h
    apply c.eq_of_eqLoc F s t
    intro z hz
    obtain ⟨y,_,rfl⟩ := hf.surjOn hz
    obtain ⟨p,rfl⟩ := S.loc_surjective Y y
    rw [← p.loc_map]
    obtain ⟨_,sub,_,mem⟩ := eqOpen F s t (p.map f) (congrArg (fun t => t.val p) h)
    exact sub mem
  · intro t
    obtain ⟨I,V,-,op,uniq,h⟩ := c.partition
      (by rintro _ _ ⟨s,h⟩ _ sub; exact ⟨s, fun p hd hx => h p hd (sub hx)⟩)
      (c.local_comp F d f hf t)
    choose s hs using h
    obtain ⟨r,hr⟩ := (F.partition_Γ
      (partition_onSet V (fun i => (op i).2) uniq)).2 (fun i => F.gammaPull _ (s i))
    refine ⟨r, d.eq_of_eqLoc _ _ _ ?_⟩
    rintro _ hd p rfl
    obtain ⟨i,hi,-⟩ := uniq (p.map f).loc
    refine Eq.trans ?_ (hs i p hd hi)
    obtain ⟨q,hq⟩ := S.map_lift (chart (op i).2) (p.map f) (by rwa [range_ptMap_onSet])
    change r.val (p.map f) = (s i).val (p.map f)
    rw [← hq]
    exact congrArg (fun t => t.val q) (congrFun hr i)

public lemma compare_H (n : ℕ) : Bijective (F.pullH f n) := by
  cases n with
  | zero =>
    apply (F.enter_bijective.of_comp_iff _).mp
    rw [show F.pullH f 0 ∘ F.enter = (F.pull f).enter ∘ F.gammaPull f from
      funext (F.pullH_enter f)]
    exact (F.pull f).enter_bijective.comp (c.compare_Γ F d f hf)
  | succ n =>
    exact ⟨fun _ _ _ => (c.vanishes F n).allEq ..,
      fun _ => ⟨0,(d.vanishes _ n).allEq ..⟩⟩

end Crown
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
