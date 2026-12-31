module

import OAI.NumberTheory.Langlands.Nested
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.Op.Projective
import OAI.NumberTheory.Langlands.AG.FlatExpansion
import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Grassmann expansion by incidence
-/

/-!
## Incidence isomorphism

A quotient of rank a, then a quotient of its kernel of rank b,
amounts to a quotient of rank a+b then a quotient of rank a.
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

namespace Grass
open Submodule

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {a b : ℕ}

/-- Compose quotients. -/

def narrow {r : ℕ} (q : QuotientPoint R V r)
    (s : QuotientPoint R (V ⧸ q.kernel) a) : QuotientPoint R V a where
  kernel := s.kernel.comap q.kernel.mkQ
  hasRank := by
    have h : q.kernel ≤ s.kernel.comap q.kernel.mkQ := by
      intro x hx
      rw [mem_comap, (show q.kernel.mkQ x = 0 by
        rwa [← LinearMap.mem_ker, ker_mkQ])]
      exact s.kernel.zero_mem
    apply HasRank.equiv _ (quotientQuotientEquivQuotient _ _ h)
    rw [map_comap_eq_of_surjective (mkQ_surjective _)]
    exact s.hasRank

lemma narrow_le {r : ℕ} (q : QuotientPoint R V r)
    (s : QuotientPoint R (V ⧸ q.kernel) a) :
    q.kernel ≤ (narrow q s).kernel := by
  intro x hx
  change q.kernel.mkQ x ∈ s.kernel
  rw [show q.kernel.mkQ x = 0 by rwa [← LinearMap.mem_ker, ker_mkQ]]
  exact s.kernel.zero_mem

/-- Quotient with combined rank. -/
def widen (q : QuotientPoint R V a) (s : QuotientPoint R q.kernel b) :
    QuotientPoint R V (b+a) where
  kernel := s.kernel.map q.kernel.subtype
  hasRank := by rw [Nat.add_comm]; exact q.hasRank.map_nested s.hasRank

end

variable {k : Type} [CommRing k] {X : Space k} {M : QC X} {a b r : ℕ}
  {R S : CommAlgCat.{0} k}

/-- Total quotient point. -/
def wide (u : Grass (K M a) b R) : Grass M (b+a) R :=
  ⟨u.base.base, widen u.base.pt u.pt⟩

def thinQ (u : Grass (Q M r) a R) : Grass M a R :=
  ⟨u.base.base, narrow u.base.pt u.pt⟩

lemma ext_wide {u v : Grass (K M a) b R}
    (h : u.base = v.base) (h' : wide u = wide v) : u = v := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  change x = y at h
  subst y
  have k := congrArg QuotientPoint.kernel (eq_of_heq (Point.mk.inj h').2)
  simp only [widen] at k
  replace k := congrArg (comap x.pt.kernel.subtype) k
  rw [comap_map_eq_of_injective x.pt.kernel.injective_subtype,
      comap_map_eq_of_injective x.pt.kernel.injective_subtype] at k
  cases QuotientPoint.ext k
  rfl

lemma ext_thinQ {u v : Grass (Q M r) a R}
    (h : u.base = v.base) (h' : thinQ u = thinQ v) : u = v := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  change x = y at h
  subst y
  have k := congrArg QuotientPoint.kernel (eq_of_heq (Point.mk.inj h').2)
  simp only [narrow] at k
  replace k := congrArg (map x.pt.kernel.mkQ) k
  rw [map_comap_eq_of_surjective x.pt.kernel.mkQ_surjective,
      map_comap_eq_of_surjective x.pt.kernel.mkQ_surjective] at k
  cases QuotientPoint.ext k
  rfl

lemma wide_map (φ : R ⟶ S) (u : Grass (K M a) b R) :
    (Grass M _).map φ (wide u) = wide ((Grass (K M a) b).map φ u) := by
  refine map_eq_iff.mpr ⟨rfl, grass_eq (spanMap_le.mpr ?_)⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨(K M a).map φ (x := u.base) rfl v,
    kernel_le (φ := φ) (x := u) rfl hv, rfl⟩

lemma thinQ_map (φ : R ⟶ S) (u : Grass (Q M r) a R) :
    (Grass M _).map φ (thinQ u) = thinQ ((Grass (Q M r) a).map φ u) := by
  refine map_eq_iff.mpr ⟨rfl, grass_eq (spanMap_le.mpr ?_)⟩
  intro v hv
  exact kernel_le (φ := φ) (x := u) rfl (show u.base.pt.kernel.mkQ v ∈ _ from hv)

def incidencePoint (u : Grass (K M a) b R) : Grass (Q M (b+a)) a R where
  base := wide u
  pt := ⟨u.base.pt.kernel.map (wide u).pt.kernel.mkQ,
    u.base.pt.hasRank.equiv
      (quotientQuotientEquivQuotient _ _ (map_subtype_le ..)).symm⟩

private lemma incidencePoint_thin (u : Grass (K M a) b R) : thinQ (incidencePoint u) = u.base := by
  refine congrArg (Point.mk u.base.base) (QuotientPoint.ext ?_)
  exact comap_map_eq_self (by rw [ker_mkQ]; exact map_subtype_le ..)

variable (M a b) in
/-- Incidence variety isomorphism. -/
def incidence : Grass (K M a) b ⟶ Grass (Q M (b+a)) a where
  app := incidencePoint
  naturality φ u := by
    refine ext_thinQ (wide_map φ u).symm ?_
    rw [← thinQ_map, incidencePoint_thin, incidencePoint_thin]
    rfl

lemma incidence_thin (u : Grass (K M a) b R) :
    thinQ ((incidence M a b).app u) = u.base := incidencePoint_thin u

instance : IsIso (incidence M a b) := by
  rw [Space.isIso_iff_bijective]
  intro R
  constructor
  · intro u v h
    exact ext_wide (by rw [← incidence_thin, ← incidence_thin, h])
      (congrArg Point.base h)
  · intro v
    let p := v.base.pt
    let q := narrow p v.pt
    have h : p.kernel ≤ q.kernel := narrow_le ..
    let w : QuotientPoint R q.kernel b := ⟨p.kernel.comap q.kernel.subtype,
      by simpa using p.hasRank.subquot q.hasRank h⟩
    refine ⟨⟨thinQ v,w⟩,ext_thinQ ?_ (incidence_thin _)⟩
    refine congrArg (Point.mk v.base.base) (QuotientPoint.ext ?_)
    exact map_comap_eq_self (by rw [range_subtype]; exact h)

end Grass

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Switching the finite-set decomposition

The indices on the two sides of incidence are
`FF = (I,J ⊆ Iᶜ)` and `BB = (W,T ⊆ W)`.
The bijection takes `W = I∪J, T = I`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Pieces

variable {ι : Type} {a b : ℕ}

abbrev FF (ι : Type) (a b : ℕ) :=
  Σ I : Pieces ι a, Pieces {i // i ∉ I.1} b
abbrev BB (ι : Type) (a b : ℕ) :=
  Σ W : Pieces ι (b+a), Pieces W.1 a

private def erase {P : ι → Prop} (S : Finset (Subtype P)) : Finset ι :=
  S.map (Function.Embedding.subtype _)

private lemma erase_inj {P : ι → Prop} :
    Function.Injective (erase (P := P)) :=
  Finset.map_injective _

private lemma erase_card {P : ι → Prop} (S : Finset (Subtype P)) :
    (erase S).card = S.card := Finset.card_map _

private lemma mem_erase {P : ι → Prop} (S : Finset (Subtype P)) (i : ι) :
    i ∈ erase S ↔ ∃ h, (⟨i,h⟩ : Subtype P) ∈ S := by simp [erase]

private lemma erase_surj (P : ι → Prop) (S : Finset ι) (hs : S.card = a)
    (hp : ∀ i ∈ S, P i) :
    ∃ I : Pieces (Subtype P) a, erase I.1 = S := by
  classical
  have e : erase (S.subtype P) = S := Finset.subtype_map_of_mem hp
  exact ⟨⟨S.subtype P,by rw [← erase_card, e, hs]⟩,e⟩

private lemma erase_disj (u : FF ι a b) : Disjoint u.1.1 (erase u.2.1) :=
  Finset.disjoint_left.mpr fun _ hi h => ((mem_erase ..).mp h).choose hi

private lemma erase_sub (v : BB ι a b) : erase v.2.1 ⊆ v.1.1 :=
  fun _ hi => ((mem_erase ..).mp hi).choose

variable [DecidableEq ι]

private def Switch (u : FF ι a b) (v : BB ι a b) : Prop :=
  v.1.1 = u.1.1 ∪ erase u.2.1 ∧ erase v.2.1 = u.1.1

private lemma has_bb (u : FF ι a b) : ∃ v, Switch u v := by
  let W : Pieces ι (b+a) := ⟨u.1.1 ∪ erase u.2.1, by
    rw [Finset.card_union_of_disjoint (erase_disj u), erase_card, u.1.2, u.2.2, add_comm]⟩
  obtain ⟨T,h⟩ := erase_surj (· ∈ W.1) _ u.1.2 (fun _ => Finset.mem_union_left _)
  exact ⟨⟨W,T⟩, rfl, h⟩

private lemma has_ff (v : BB ι a b) : ∃ u, Switch u v := by
  let I : Pieces ι a := ⟨erase v.2.1, by rw [erase_card, v.2.2]⟩
  have hsub : I.1 ⊆ v.1.1 := erase_sub v
  have c : (v.1.1 \ I.1).card = b := by
    rw [Finset.card_sdiff_of_subset hsub, v.1.2, I.2]; omega
  obtain ⟨J,h⟩ := erase_surj (· ∉ I.1) _ c (fun _ hi => (Finset.mem_sdiff.mp hi).2)
  refine ⟨⟨I,J⟩, show _ = I.1 ∪ erase J.1 from ?_, rfl⟩
  rw [h, Finset.union_sdiff_of_subset hsub]

private lemma Switch.erase {u : FF ι a b} {v} (h : Switch u v) :
    erase u.2.1 = v.1.1 \ erase v.2.1 := by
  rw [h.2,h.1]
  ext i
  have := @Finset.disjoint_left.mp (erase_disj u) i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private lemma switch_exists : ∃ σ : FF ι a b ≃ BB ι a b, ∀ u, Switch u (σ u) := by
  choose f hf using has_bb (ι:=ι) (a:=a) (b:=b)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, hf⟩
  · intro u u' e
    have h₁ : u.1 = u'.1 := Subtype.ext (by rw [← (hf u).2, e, (hf u').2])
    have h₂ : erase u.2.1 = erase u'.2.1 := by rw [(hf u).erase,e,(hf u').erase]
    cases u; cases u'; cases h₁; cases Subtype.ext (erase_inj h₂); rfl
  · intro v
    obtain ⟨u,h⟩ := has_ff v
    refine ⟨u,?_⟩
    have h₁ : (f u).1 = v.1 := Subtype.ext ((hf u).1.trans h.1.symm)
    have h₂ : erase (f u).2.1 = erase v.2.1 := (hf u).2.trans h.2.symm
    generalize f u = v' at *
    cases v; cases v'; cases h₁; cases Subtype.ext (erase_inj h₂); rfl

variable [Fintype ι] {K : Type 1} [Field K] (z : ι → K)

omit [DecidableEq ι] [Fintype ι] in
private def box (I J : Finset ι) := ∏ i ∈ I, ∏ j ∈ J, (z i - z j)

omit [Fintype ι] in
private lemma box_fst {I I' : Finset ι} (h : Disjoint I I') (J) :
    box z (I ∪ I') J = box z I J * box z I' J :=
  Finset.prod_union h

omit [Fintype ι] in
private lemma box_snd (I) {J J' : Finset ι} (h : Disjoint J J') :
    box z I (J ∪ J') = box z I J * box z I J' := by
  unfold box
  simp_rw [Finset.prod_union h, Finset.prod_mul_distrib]

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype ι] in
private lemma stripe_sub {P : ι → Prop} [Fintype (Subtype P)] (S : Finset (Subtype P)) :
    stripe (fun i : Subtype P => z i) S = box z (erase S) (erase Sᶜ) := by
  simp [stripe, box, erase]

omit [Fintype ι] in
private lemma mem_erase_c {P : ι → Prop} [Fintype (Subtype P)] (S : Finset (Subtype P)) (i : ι) :
    i ∈ erase Sᶜ ↔ P i ∧ i ∉ erase S := by
  by_cases h : P i <;> simp [mem_erase,h]

private lemma stripes {u : FF ι a b} {v} (h : Switch u v) :
    stripe z u.1.1 * stripe (fun i => z i.val) u.2.1 =
      stripe z v.1.1 * stripe (fun i => z i.val) v.2.1 := by
  have h₁ : erase (u.2.1ᶜ) = v.1.1ᶜ := by ext; rw [mem_erase_c,h.1]; simp
  have h₂ : erase (v.2.1ᶜ) = erase u.2.1 := by
    ext; rw [mem_erase_c,h.erase,Finset.mem_sdiff]
  have s : erase u.2.1 ⊆ v.1.1 := by rw [h.1]; exact Finset.subset_union_right
  have d : Disjoint (erase u.2.1) v.1.1ᶜ :=
    Finset.disjoint_left.mpr fun _ a b => Finset.mem_compl.mp b (s a)
  have h₃ : u.1.1ᶜ = erase u.2.1 ∪ v.1.1ᶜ := by
    ext i
    rw [← h₁, Finset.mem_union, Finset.mem_compl, mem_erase_c]
    have := @Finset.disjoint_left.mp (erase_disj u) i
    tauto
  rw [stripe_sub,stripe_sub,h₁,h₂,h.2]
  change box z u.1.1 u.1.1ᶜ * _ = box z v.1.1 v.1.1ᶜ * _
  have hf (J) : box z v.1.1 J = box z u.1.1 J * box z (erase u.2.1) J := by
    rw [h.1,box_fst z (erase_disj u)]
  rw [h₃,box_snd _ _ d,hf]
  ac_rfl

/-- Incidence indexing, with the Euler factor identity. -/
lemma switch : ∃ σ : FF ι a b ≃ BB ι a b, ∀ u,
    (∀ i ∈ (σ u).1.1, i ∈ u.1.1 ∨ ∃ h, (⟨i,h⟩ : {i // i ∉ u.1.1}) ∈ u.2.1) ∧
    (∀ i ∈ u.1.1, ∃ h, (⟨i,h⟩ : (σ u).1.1) ∈ (σ u).2.1) ∧
    stripe z u.1.1 * stripe (fun i => z i.val) u.2.1 =
      stripe z (σ u).1.1 * stripe (fun i => z i.val) (σ u).2.1 := by
  obtain ⟨σ,h⟩ := switch_exists (ι := ι) (a := a) (b := b)
  refine ⟨σ,fun u => ⟨?_,?_,stripes z (h u)⟩⟩
  · intro i hi
    rw [(h u).1, Finset.mem_union, mem_erase] at hi
    exact hi
  · intro i hi
    exact (mem_erase ..).mp (by rw [(h u).2]; exact hi)

end Pieces

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Grassmann expansion by induction

Via incidence and projective bundle expansions on both sides.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {K : Type 1} [Field K] {φ : A X →+* K}

namespace GrassExpansion

/-- Expansion for all split bundles with distinct weights; rank r quotient. -/
def AtRank (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] (r : ℕ) : Prop :=
  ∀ {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type 1} [Field K] {φ : A X →+* K}
    {s : Slices M ι} {z : ι → K}, s.Weight φ z → r ≤ Fintype.card ι →
    Op.Expansion φ (flatOp (Grass.π M r)) s.grass s.grass_π
      (fun I => (stripe z I.1)⁻¹)

open Pieces

variable {a b : ℕ} (s : Slices M ι)

private def rest (I : Pieces ι a) (J : Pieces {i // i ∉ I.1} b) :
    X ⟶ Grass (Grass.K M a) b :=
  (s.rest I).grass J ≫ Grass.pullback _ _ _

private def out (W : Pieces ι r) (T : Pieces W.1 a) :
    X ⟶ Grass (Grass.Q M r) a :=
  (s.out W).grass T ≫ Grass.pullback _ _ _

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype ι] [DecidableEq ι] [ChowBM k] [Biv (Space k)] [Orientation k] in
private lemma compat (u : FF ι a b) (v : BB ι a b)
    (h : ∀ i ∈ v.1.1, i ∈ u.1.1 ∨ ∃ t, (⟨i,t⟩ : {i // i ∉ u.1.1}) ∈ u.2.1)
    (h' : ∀ i ∈ u.1.1, ∃ t, (⟨i,t⟩ : v.1.1) ∈ v.2.1) :
    rest s u.1 u.2 ≫ Grass.incidence _ _ _ = out s v.1 v.2 := by
  ext R x : 1
  rw [Space.comp_app]
  refine Grass.ext_thinQ ?_ ?_
  · change Grass.wide _ = (s.grass v.1).app x
    refine congrArg (Grass.Point.mk x) (grass_eq ?_)
    rintro _ ⟨y,hy,rfl⟩
    refine (s.mem_pt ..).mpr fun i hi => ?_
    rcases h i hi with t|⟨_,t⟩
    · exact (s.mem_pt ..).mp y.2 i t
    · exact ((s.rest u.1).mem_pt u.2 x y).mp hy _ t
  · rw [Grass.incidence_thin]
    symm
    refine congrArg (Grass.Point.mk x) (grass_eq ?_)
    intro y hy
    refine (s.mem_pt ..).mpr fun i hi => ?_
    obtain ⟨_,t⟩ := h' i hi
    have := ((s.out v.1).mem_pt v.2 x ((s.pt v.1 x).kernel.mkQ y)).mp hy _ t
    rwa [s.out_proj] at this

variable {s} {z : ι → K}
variable [ProperCancel (Space k)] [FlatBasic k] [ProjChowAPI k]

section
attribute [local irreducible] stripe

private lemma expand_rest (hz : s.Weight φ z) (hr : b+a ≤ Fintype.card ι)
    (ha : AtRank k a) (hb : AtRank k b) :
    Op.Expansion φ (flatOp (Grass.π _ b ≫ Grass.π M a))
      (fun v : FF ι a b => rest s v.1 v.2) (fun _ => rfl)
      (fun v => (stripe z v.1.1)⁻¹ * (stripe (fun i => z i.val) v.2.1)⁻¹) := by
  have ga := (GrassChowAPI.grass_smooth s.hasRank a).flat
  have gb := (GrassChowAPI.grass_smooth (Grass.hasRank_K a s.hasRank) b).flat
  refine (ha hz (by omega)).flat_tower ga gb rfl
    (t := rest s) (d := fun _ _ => rfl)
    (b := fun I J => (stripe (fun i => z i.val) J.1)⁻¹)
    ?_
  intro I
  have hc : b ≤ Fintype.card {i // i ∉ I.1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, I.2]
    omega
  exact Op.Expansion.flat_fiber ga gb (Grass.isPullback ..)
      (hb (hz.rest I) hc) (fun _ => rfl)

private lemma expand_out (hz : s.Weight φ z) (hr : b+a ≤ Fintype.card ι)
    (ha : AtRank k a) (hb : AtRank k b) :
    Op.Expansion φ (flatOp (Grass.π _ a ≫ Grass.π M (b+a)))
      (fun v : BB ι a b => out s v.1 v.2) (fun _ => rfl)
      (fun v => (stripe z v.1.1)⁻¹ * (stripe (fun i => z i.val) v.2.1)⁻¹) := by
  have gg := (GrassChowAPI.grass_smooth s.hasRank (b+a)).flat
  have gf := (GrassChowAPI.grass_smooth (Grass.hasRank_Q M (b+a)) a).flat
  have h := expand_rest hz hr ha hb
  obtain ⟨σ,hσ⟩ := switch (a := a) (b := b) z
  refine (h.flat_iso (gf.comp gg) (Grass.incidence M a b) rfl).reindex σ
    (fun u => compat s _ _ (hσ u).1 (hσ u).2.1) ?_
  intro u
  rw [← mul_inv, ← mul_inv, (hσ u).2.2]

private lemma step (ha : AtRank k 1) (hb : AtRank k b) : AtRank k (b+1) := by
  intro X M ι _ _ K _ φ s z hz hr
  have g := (GrassChowAPI.grass_smooth s.hasRank (b+1)).flat
  have f := (GrassChowAPI.grass_smooth (Grass.hasRank_Q M (b+1)) 1).flat
  refine (ProjChowAPI.projLaw (Grass.hasRank_Q M (b+1))).descendExpansion g.rep rfl
    (t := out s) (q := fun _ _ => rfl)
    (d := fun W T => (stripe (fun i => z i.val) T.1)⁻¹) ?_ ?_
  · intro W
    have hc : 1 ≤ Fintype.card W.1 := by rw [Fintype.card_coe,W.2]; omega
    exact Op.Expansion.flat_fiber g f (Grass.isPullback ..)
      (ha (hz.out W) hc) (fun _ => rfl)
  · rw [FlatBasic.flatOp_thenAs g f]
    exact expand_out hz hr ha hb

end

omit [ProjChowAPI k] in
private lemma zero : AtRank k 0 := by
  intro X M ι _ _ K _ φ s z hz hr
  let : Unique (Pieces ι 0) :=
    { default := ⟨∅,rfl⟩, uniq := fun I => Subtype.ext (Finset.card_eq_zero.mp I.2) }
  have : IsIso (Grass.π M 0) := by
    rw [Space.isIso_iff_bijective]
    intro A
    refine ⟨?_, fun x => ⟨(s.grass default).app x,rfl⟩⟩
    rintro ⟨x,p⟩ ⟨y,q⟩ (rfl : x = y)
    have := q.hasRank.subsingleton
    congr 1
    refine grass_eq fun v _ => ?_
    rw [← q.kernel.ker_mkQ,LinearMap.mem_ker]
    exact Subsingleton.elim ..
  exact Op.Expansion.flat_unit _ _ (fun I => by simp [stripe,Finset.card_eq_zero.mp I.2])

lemma induction (h : AtRank k 1) : GrassExpansionAPI k := by
  have aux : ∀ r, AtRank k r := Nat.rec (motive := AtRank k) zero (fun _ => step h)
  constructor
  intros; exact aux _ ‹_› ‹_›

end GrassExpansion

end OAI.NumberTheory.Langlands.AG

end
end
