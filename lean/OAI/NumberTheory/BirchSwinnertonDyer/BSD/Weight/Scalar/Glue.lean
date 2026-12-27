module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas

/-!
# Gluing over punctures

Suppose we have patches with a common open as all pairwise intersections.
Models on patches with a common restriction glue; finiteness glues;
a finite puncture set giving the boundary on points glues too.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {I : Type} {X Y U V : Sch R} {W Z : I → Sch R}

/-- Missing points are given, without repetition in either fiber,
by the same finite set of sections. -/
def Punctures (a : R →+* S) (b : R →+* T) (j : U ⟶ X) : Prop :=
  ∃ E : Set (X.pts R), E.Finite ∧
    Set.BijOn (X.map a rfl) E (Set.range (j.app a))ᶜ ∧
    Set.BijOn (X.map b rfl) E (Set.range (j.app b))ᶜ

/-- Patches indexed by I, glued with a common overlap. -/
structure Panels (e : ∀ i, U ⟶ W i) (j : U ⟶ X) (s : ∀ i, W i ⟶ X) : Prop where
  inner : ∀ i, IsOpenImmersion (e i).scheme.left
  cover : IsCover s
  triangle : ∀ i, e i ≫ s i = j
  inter : ∀ i l, i ≠ l → PtPullback (e i) (e l) (s i) (s l)

namespace Panels

lemma make [Nonempty I] (e : ∀ i, U ⟶ W i)
    (h : ∀ i, IsOpenImmersion (e i).scheme.left) :
    ∃ (X : Sch R) (j : U ⟶ X) (s : ∀ i, W i ⟶ X), Panels e j s := by
  let A : AtlasRel W :=
   { rel := fun {i l _ _ a} x y =>
       (⟨i,x⟩ : Σ i, (W i).pt a) = ⟨l,y⟩ ∨
         ∃ z, (e i).app a z = x ∧ (e l).app a z = y
     same := ⟨by
       rintro (g|⟨_,rfl,rfl⟩)
       · simpa using g
       · rfl,fun g => .inl (by rw [g])⟩
     symm := by
       rintro _ _ _ _ _ _ _ (g|⟨z,rfl,rfl⟩)
       · exact .inl g.symm
       · exact .inr ⟨z,rfl,rfl⟩
     trans := by
       rintro i l m _ _ a x y z (hy|⟨p,rfl,rfl⟩)
       · cases hy; exact id
       rintro (g|⟨q,hq,rfl⟩)
       · cases g; exact .inr ⟨p,rfl,rfl⟩
       · obtain rfl := (e l).app_injective_of_mono a hq
         exact .inr ⟨_,rfl,rfl⟩
     map := by
       rintro _ _ _ _ _ _ _ _ _ _ (hy|⟨z,rfl,rfl⟩) f g
       · cases hy; exact .inl rfl
       · exact .inr ⟨U.map f g z,(e _).naturality ..,(e _).naturality ..⟩
     domain := by
       intro i l
       by_cases g : i = l
       · subst l; exact ⟨⊤,fun x => ⟨fun _ _ _ => trivial,fun _ => ⟨x,.inl rfl⟩⟩⟩
       refine ⟨(e i).scheme.left.opensRange, fun x => Iff.trans ?_ ((e i).range_app_of_open x)⟩
       constructor
       · rintro ⟨_,hy|⟨p,rfl,-⟩⟩
         · cases hy; contradiction
         · exact ⟨p,rfl⟩
       · rintro ⟨p,rfl⟩
         exact ⟨_,.inr ⟨p,rfl,rfl⟩⟩ }
  obtain ⟨X,s,c,f⟩ := A.exists_glue
  have eq (i l) : e i ≫ s i = e l ≫ s l :=
    hom_ext fun _ x => f.mp (.inr ⟨x,rfl,rfl⟩)
  refine ⟨X,_,s,h,c,fun i => eq i (Classical.arbitrary _), fun i l g =>
    ⟨eq i l, fun h _ => (e i).app_injective_of_mono _ h, fun _ _ h => ?_⟩⟩
  rcases f.mpr h with hy|w
  · cases hy; contradiction
  · exact w

variable {e : ∀ i, U ⟶ W i} {j : U ⟶ X} {s : ∀ i, W i ⟶ X}

lemma range_iff (h : Panels e j s) {a : R →+* S} {i : I} (x : (W i).pt a) :
    (s i).app a x ∈ Set.range (j.app a) ↔ x ∈ Set.range ((e i).app a) := by
  have := h.cover.openImmersion
  rw [← h.triangle i]
  exact exists_congr fun _ => ((s i).app_injective_of_mono _).eq_iff

private lemma fuse (h : Panels e j s) [IsLocalRing S]
    (E : ∀ i, Set ((W i).pts R)) (a : R →+* S)
    (w : ∀ i, Set.BijOn ((W i).map a rfl) (E i) (Set.range ((e i).app a))ᶜ) :
    Set.BijOn (X.map a rfl) (⋃ i, (s i).app _ '' E i) (Set.range (j.app a))ᶜ := by
  have := h.cover.openImmersion
  constructor
  · intro x hx
    obtain ⟨i,x,hX,rfl⟩ := Set.mem_iUnion.mp hx
    rw [← (s i).naturality]
    exact fun hy => (w i).mapsTo hX ((h.range_iff _).mp hy)
  constructor
  · intro x hx y hy t
    obtain ⟨i,x,hX,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨l,y,hY,rfl⟩ := Set.mem_iUnion.mp hy
    rw [← (s i).naturality, ← (s l).naturality] at t
    by_cases g : i = l
    · subst l
      rw [(w i).injOn hX hY ((s i).app_injective_of_mono _ t)]
    · obtain ⟨z,hz,-⟩ := (h.inter i l g).lift _ _ t
      exact ((w i).mapsTo hX ⟨z,hz⟩).elim
  · intro x hx
    obtain ⟨i,x,rfl⟩ := h.cover.exists_lift x
    obtain ⟨y,hy,rfl⟩ := (w i).surjOn (a := x) (fun t => hx ((h.range_iff _).mpr t))
    exact ⟨_, Set.mem_iUnion.mpr ⟨i,y,hy,rfl⟩, ((s i).naturality ..).symm⟩

lemma punctures [Finite I] [IsLocalRing S] [IsLocalRing T]
    (h : Panels e j s) (a : R →+* S) (b : R →+* T)
    (p : ∀ i, Punctures a b (e i)) : Punctures a b j := by
  choose E f u v using p
  exact ⟨_, Set.finite_iUnion (fun i => (f i).image _), h.fuse _ _ u, h.fuse _ _ v⟩

lemma pb_open (p : V ⟶ Y) (q : V ⟶ U) (u : Y ⟶ X) (v : U ⟶ X)
    [IsOpenImmersion p.scheme.left] [IsOpenImmersion v.scheme.left]
    (e : p ≫ u = q ≫ v)
    (h : ∀ {K : Type} [Field K] {a : R →+* K} (y : Y.pt a),
      u.app a y ∈ Set.range (v.app a) → y ∈ Set.range (p.app a)) :
    PtPullback p q u v where
  w := e
  ext := fun h _ => p.app_injective_of_mono _ h
  lift := by
    intro S _ a y x t
    have : (OpenSub.ofHom v).pull u ≤ OpenSub.ofHom p :=
      OpenSub.le_of_field (fun { _ _ _ z} => h z)
    obtain ⟨z,rfl⟩ := show y ∈ Set.range (p.app a) from
      OpenSub.contains_mono this (x := y) ⟨x,t.symm⟩
    exact ⟨z,rfl,v.app_injective_of_mono _ (congr(($e).app _ z).symm.trans t)⟩

variable [Nonempty I]

lemma innerOpen (h : Panels e j s) : IsOpenImmersion j.scheme.left := by
  let i : I := Classical.ofNonempty
  have := h.cover.openImmersion i
  have := h.inner i
  rw [← h.triangle i,scheme_comp,Over.comp_left]
  infer_instance

lemma relative (h : Panels e j s) (p : V ⟶ U)
    (f : ∀ i, V ⟶ Z i) (b : ∀ i, Z i ⟶ W i)
    (localPB : ∀ i, PtPullback (f i) p (b i) (e i)) :
    ∃ (Y : Sch R) (k : V ⟶ Y) (t : ∀ i, Z i ⟶ Y) (r : Y ⟶ X),
      Panels f k t ∧ PtPullback k p r j ∧
      ∀ i, PtPullback (t i) (b i) r (s i) := by
  obtain ⟨Y,k,t,g⟩ := make f (fun i => MorphismProperty.of_isPullback
    (localPB i).scheme.flip (P := @IsOpenImmersion) (h.inner i))
  have := g.cover.openImmersion
  have := h.cover.openImmersion
  have compat (i : I) : f i ≫ b i ≫ s i = p ≫ j := by
    rw [← Category.assoc,(localPB i).w,Category.assoc,h.triangle]
  obtain ⟨r,eq⟩ := g.cover.exists_glue (fun i => b i ≫ s i) (by
    intro i l S _ a x y e
    by_cases he : i = l
    · subst l
      rw [(t i).app_injective_of_mono _ e]
    obtain ⟨z,rfl,rfl⟩ := (g.inter i l he).lift x y e
    exact congr(($((compat i).trans (compat l).symm)).app a z))
  have pb (i : I) : PtPullback (t i) (b i) r (s i) := by
    apply pb_open _ _ _ _ (eq i)
    rintro K _ a y ⟨x,hx⟩
    obtain ⟨l,z,rfl⟩ := g.cover.exists_lift y
    by_cases he : i = l
    · subst l; exact ⟨z,rfl⟩
    obtain ⟨u,-,eu⟩ := (h.inter i l he).lift x ((b l).app a z)
      (hx.trans congr(($(eq l)).app a z))
    obtain ⟨v,rfl,-⟩ := (localPB l).lift z u eu.symm
    exact ⟨_,congr(($((g.inter i l he).w)).app a v)⟩
  refine ⟨Y,k,t,r,g,?_,pb⟩
  let i : I := Classical.ofNonempty
  rw [← h.triangle i, ← g.triangle i]
  exact PtPullback.of ((localPB i).pb.paste_horiz (pb i).pb)

end Panels

/-- The finite map extends as a finite map of punctured presentations
of smooth curves. -/
def Compactifies (a : R →+* S) (b : R →+* T) (j : U ⟶ X) (p : V ⟶ U) : Prop :=
  ∃ (Y : Sch R) (k : V ⟶ Y) (r : Y ⟶ X),
    PtPullback k p r j ∧ Punctures a b k ∧
      SmoothOfRelativeDimension 1 Y.scheme.hom ∧ IsFinite r.scheme.left

variable {a : R →+* S} {b : R →+* T}
variable {j : U ⟶ X} {p : V ⟶ U}

theorem Panels.compactifies [Finite I] [Nonempty I] [IsLocalRing S] [IsLocalRing T]
    {e : ∀ i, U ⟶ W i} {s : ∀ i, W i ⟶ X}
    (h : Panels e j s) (c : ∀ i, Compactifies a b (e i) p) :
    Compactifies a b j p := by
  choose Z f g pb punct dim finite using c
  obtain ⟨Y,k,t,r,q,u,v⟩ := h.relative p f g pb
  refine ⟨Y,k,r,u,q.punctures _ _ punct, ?_,?_⟩
  · apply IsZariskiLocalAtSource.of_openCover q.cover.cover
    intro i
    change SmoothOfRelativeDimension 1 ((t i).scheme.left ≫ _)
    rw [Over.w]
    exact dim i
  · apply IsZariskiLocalAtTarget.of_openCover h.cover.cover
    intro i
    change IsFinite (Limits.pullback.snd r.scheme.left (s i).scheme.left)
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite)
      (v i).scheme.isoPullback.hom, (v i).scheme.isoPullback_hom_snd]
    exact finite i

lemma Punctures.pre (h : Punctures a b j) (i : V ⟶ U) [IsIso i] :
    Punctures a b (i ≫ j) := by
  have e {A : Type} [CommRing A] (c : R →+* A) :
      Set.range ((i ≫ j).app c) = Set.range (j.app c) :=
    ((isIso_iff_app i).mp inferInstance c).2.range_comp _
  unfold Punctures
  rw [e a,e b]
  exact h

lemma Compactifies.pre (h : Compactifies a b j p) (i : Y ⟶ V) [IsIso i] :
    Compactifies a b j (i ≫ p) := by
  obtain ⟨C,k,r,pb,h,d,f⟩ := h
  have e : IsPullback i (i ≫ p) p (𝟙 U) := .of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have e := e.paste_horiz pb.pb
  rw [Category.id_comp] at e
  exact ⟨C,_,r,.of e,h.pre i,d,f⟩

lemma Punctures.iso (a : R →+* S) (b : R →+* T) (j : U ⟶ X) [IsIso j] :
    Punctures a b j := by
  refine ⟨∅, Set.finite_empty, ?_, ?_⟩ <;>
    rw [((isIso_iff_app j).mp inferInstance _).2.range_eq, Set.compl_univ] <;>
    simp

def MissesOne (a : R →+* S) (b : R →+* T) (j : U ⟶ X) (x : X.pts R) : Prop :=
  (Set.range (j.app a))ᶜ = {X.map a rfl x} ∧
    (Set.range (j.app b))ᶜ = {X.map b rfl x}

lemma punctures_lift {x : X.pts R} {k : V ⟶ Y} {r : Y ⟶ X}
    (pb : PtPullback k p r j) (h : MissesOne a b j x)
    (lift : ∃ E : Set (Y.pts R), E.Finite ∧
      Set.BijOn (Y.map a rfl) E {y | r.app a y = X.map a rfl x} ∧
      Set.BijOn (Y.map b rfl) E {y | r.app b y = X.map b rfl x}) :
    Punctures a b k := by
  have f {A : Type} [CommRing A] (c : R →+* A)
      (e : (Set.range (j.app c))ᶜ = {X.map c rfl x}) :
      (Set.range (k.app c))ᶜ = {y | r.app c y = X.map c rfl x} := by
    ext y
    change y ∉ Set.range (k.app c) ↔ r.app c y ∈ ({X.map c rfl x}:Set _)
    rw [← e]
    apply not_congr
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨p.app c v, congr(($(pb.w)).app c v).symm⟩
    · rintro ⟨u,hu⟩
      obtain ⟨v,hv,-⟩ := pb.lift y u hu.symm
      exact ⟨v,hv⟩
  unfold Punctures
  rw [f _ h.1, f _ h.2]
  exact lift

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
