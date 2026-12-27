module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image

/-!
# Gluing quotients

For a closed equivalence relation admitting a flat lfp parametrization,
with an open cover on each of whose charts the relation is induced by
a faithfully flat lfp quotient, we glue a global quotient scheme.

The relation induces a gluing relation on the chart quotients: identify
two points there if, after any further base change, any lifts of the two
points are related. One has to show that the overlap is open. We show
it is the image of a flat lfp map, using descent of points to identify
the overlap predicate with fpqc-local membership in a range.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

set_option backward.isDefEq.respectTransparency false

variable {a : R →+* S} {b : R →+* T}

lemma definesOpen_ff_range {X Y : Sch R} (u : X ⟶ Y)
    [Flat u.scheme.left] [LocallyOfFinitePresentation u.scheme.left] :
    DefinesOpen (X := Y) (fun {S} _ {a} y ↦
      ∃ (T : Type) (_ : CommRing T) (i : S →+* T),
        i.FaithfullyFlat ∧ Y.map i rfl y ∈ Set.range (u.app (i.comp a))) := by
  refine ⟨⟨_,u.scheme.left.isOpenMap.isOpen_range⟩,?_⟩
  intro S _ a y
  constructor
  · rintro ⟨T,_,i,hi,x,hx⟩ _ ⟨s,rfl⟩
    have : Surjective (spMap i) := ((fpqc_spMap_iff _).mpr hi).1.1
    obtain ⟨t,rfl⟩ := (spMap i).surjective s
    refine ⟨X.probe x t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← probe_app, hx, probe_map]
    rfl
  · intro h
    have : Surjective (pullback.snd u.scheme.left (Y.probe y)) := by
      constructor
      intro s
      obtain ⟨x,hx⟩ := h ⟨s,rfl⟩
      obtain ⟨z,-,hz⟩ := Scheme.Pullback.exists_preimage_pullback x s hx
      exact ⟨z,hz⟩
    obtain ⟨T,p,hp,hs⟩ := LocalLift.refine_affine (@Flat)
      (pullback.snd u.scheme.left (Y.probe y)) inferInstance (.inr (Scheme.Hom.isOpenMap _))
    obtain ⟨i,e⟩ : ∃ i, p ≫ pullback.snd _ _ = spMap i :=
      ⟨_,(spMap_spPreimage _).symm⟩
    rw [e] at hp hs
    exact ⟨_,_,i,(fpqc_spMap_iff _).mp ⟨⟨hs,hp⟩,inferInstance⟩,lift_probe u y p i e rfl⟩

namespace ClosedEquiv

variable {X : Sch R} (E : ClosedEquiv X)

/-- Parametrization of the relation, flat lfp over the first coordinate. -/
def FlatWitness : Prop :=
  ∃ (W : Sch R) (p r : W ⟶ X),
    Flat p.scheme.left ∧ LocallyOfFinitePresentation p.scheme.left ∧
    ∀ {S : Type} [CommRing S] {a : R →+* S} (x y : X.pt a),
      E.rel x y ↔ ∃ z, p.app a z = x ∧ r.app a z = y

variable {E}

lemma FlatWitness.pull {U V : Sch R} (h : E.FlatWitness)
    (i : U ⟶ X) (j : V ⟶ X)
    [Flat j.scheme.left] [LocallyOfFinitePresentation j.scheme.left] :
    ∃ (W : Sch R) (p : W ⟶ U) (r : W ⟶ V),
      Flat p.scheme.left ∧ LocallyOfFinitePresentation p.scheme.left ∧
      ∀ {S : Type} [CommRing S] {a : R →+* S} (x : U.pt a) (y : V.pt a),
        E.rel (i.app a x) (j.app a y) ↔ ∃ z, p.app a z = x ∧ r.app a z = y := by
  obtain ⟨W,p,r,hp,hp',hr⟩ := h
  let p' := fiberFst r j ≫ p
  have hcomp (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
      [P.IsStableUnderComposition] (hj : P j.scheme.left) (hp : P p.scheme.left) :
      P (fiberFst i p').scheme.left := by
    apply P.of_isPullback (fiberSquare i p').scheme.flip
    dsimp only [p']
    rw [scheme_comp, Over.comp_left]
    exact P.comp_mem _ _ (P.of_isPullback (fiberSquare r j).scheme.flip hj) hp
  refine ⟨_,fiberFst i p',fiberSnd i p' ≫ fiberSnd r j,
    hcomp _ inferInstance hp,hcomp _ inferInstance hp',?_⟩
  intro S _ a x y
  rw [hr]
  constructor
  · rintro ⟨z,hx,hy⟩
    exact ⟨⟨(x,⟨(z,y),hy⟩),hx.symm⟩,rfl,rfl⟩
  · rintro ⟨⟨⟨_,⟨⟨z,_⟩,hy⟩⟩,hx⟩,rfl,rfl⟩
    exact ⟨z,hx.symm,hy⟩

lemma IsChart.fpqc {V Y : Sch R} {i : V ⟶ X} {q : V ⟶ Y} (h : E.IsChart i q) :
    FpqcEpi q := by
  have := h.flat
  have := h.surj
  have := h.lfp
  intro S _ a y
  exact fpqcEpi_flat q (.inr inferInstance) y

variable {I : Type} {V Y : I → Sch R} {i j k : I}
variable (E) (v : ∀ i, V i ⟶ X) (q : ∀ i, V i ⟶ Y i)

/-- The induced gluing relation. -/
def Overlap (x : (Y i).pt a) (y : (Y j).pt a) : Prop :=
  ∀ {T : Type} [CommRing T] {b : R →+* T} (f : S →+* T) (hf : f.comp a = b)
    (u : (V i).pt b) (w : (V j).pt b),
      (q i).app b u = (Y i).map f hf x → (q j).app b w = (Y j).map f hf y →
      E.rel ((v i).app b u) ((v j).app b w)

variable {E v q}
variable {x : (Y i).pt a} {y : (Y j).pt a} {z : (Y k).pt a}

lemma overlap_symm (h : E.Overlap v q x y) : E.Overlap v q y x :=
  fun f hf _ _ hw hu ↦ E.symm (h f hf _ _ hu hw)

lemma overlap_map (h : E.Overlap v q x y) (f : S →+* T) (hf : f.comp a = b) :
    E.Overlap v q ((Y i).map f hf x) ((Y j).map f hf y) := by
  intro U _ c g hg _ _ hu hw
  rw [map_map] at hu hw
  exact h _ _ _ _ hu hw

lemma overlap_of_ff (f : S →+* T) (hff : f.FaithfullyFlat) (hf : f.comp a = b)
    (h : E.Overlap v q ((Y i).map f hf x) ((Y j).map f hf y)) :
    E.Overlap v q x y := by
  intro U _ c g hg u w hu hw
  obtain ⟨D,_,l,m,hl,e⟩ := ff_square hff g
  have eq : m.comp b = l.comp c := by
    rw [← hf, ← hg, ← RingHom.comp_assoc, ← e, RingHom.comp_assoc]
  apply E.of_injective l hl.injective rfl
  rw [← (v i).naturality, ← (v j).naturality]
  apply h m eq <;>
    rw [NatHom.naturality]
  · rw [hu]; exact map_square _ e _
  · rw [hw]; exact map_square _ e _

variable (hc : ∀ i, E.IsChart (v i) (q i))
include hc

lemma overlap_trans (h : E.Overlap v q x y) (h' : E.Overlap v q y z) :
    E.Overlap v q x z := by
  intro T _ b f hf u w hu hw
  obtain ⟨U,_,g,hg,t,ht⟩ := (hc j).fpqc ((Y j).map f hf y)
  apply E.of_injective g hg.injective rfl
  rw [← (v i).naturality, ← (v k).naturality]
  rw [map_map] at ht
  exact E.trans (h _ _ _ _ (by rw [NatHom.naturality, hu, map_map]) ht)
    (h' _ _ _ _ ht (by rw [NatHom.naturality, hw, map_map]))

lemma overlap_same {w : (Y i).pt a} :
    E.Overlap v q x w ↔ x = w := by
  constructor
  · intro h
    obtain ⟨T,_,f,hf,u,t,hu,ht⟩ := FpqcEpi.pair (u := q i) (hc i).fpqc x w
    apply (Y i).map_injective_ff hf (g := f.comp a) rfl
    rw [← hu, ← ht, ← (hc i).classifies]
    exact h f rfl u t hu ht
  · rintro rfl T _ b f hf u t hu ht
    exact ((hc i).classifies u t).mpr (hu.trans ht.symm)

lemma overlap_app (u : (V i).pt a) (w : (V j).pt a) :
    E.Overlap v q ((q i).app a u) ((q j).app a w) ↔
      E.rel ((v i).app a u) ((v j).app a w) := by
  constructor
  · exact fun h ↦ h (.id S) rfl u w (map_id _ _).symm (map_id _ _).symm
  · intro h T _ b f hf u' w' hu hw
    have hr := E.map h f hf
    rw [← (v i).naturality, ← (v j).naturality] at hr
    rw [← (q i).naturality, ← (hc i).classifies] at hu
    rw [← (q j).naturality, ← (hc j).classifies] at hw
    exact E.trans hu (E.trans hr (E.symm hw))

lemma overlap_descend (f : S →+* T) (hff : f.FaithfullyFlat) (hf : f.comp a = b)
    {w : (Y j).pt b} (h : E.Overlap v q ((Y i).map f hf x) w) :
    ∃ y, E.Overlap v q x (j := j) y := by
  obtain ⟨y,rfl⟩ := descend_ff hff hf w (by
    intro U _ c g l hg hl e
    refine (overlap_same hc).mp (overlap_trans hc (overlap_symm (overlap_map h g hg)) ?_)
    rw [map_square _ (hj := hf) (hb := hl) e]
    exact overlap_map h l hl)
  exact ⟨y,overlap_of_ff f hff hf h⟩

private lemma lifts (x : (Y i).pt a) (y : (Y j).pt a) :
    ∃ (T : Type) (_ : CommRing T) (f : S →+* T), f.FaithfullyFlat ∧
      ∃ u w, (q i).app (f.comp a) u = (Y i).map f rfl x ∧
        (q j).app (f.comp a) w = (Y j).map f rfl y := by
  obtain ⟨T,_,f,hf,u,hu⟩ := (hc i).fpqc x
  obtain ⟨U,_,g,hg,w,hw⟩ := (hc j).fpqc ((Y j).map f rfl y)
  rw [map_map] at hw
  exact ⟨_,_,_,ff_comp hf hg,(V i).map g rfl u,w,
    by rw [NatHom.naturality, hu, map_map],hw⟩

lemma overlap_open (h : E.FlatWitness) (i j : I) :
    DefinesOpen (X := Y i) (fun x ↦ ∃ y, E.Overlap v q (j := j) x y) := by
  have := (hc j).openImm
  obtain ⟨W,p,r,_,_,hr⟩ := h.pull (v i) (v j)
  have := (hc i).flat
  have := (hc i).lfp
  have : Flat (p ≫ q i).scheme.left := by
    rw [scheme_comp, Over.comp_left]; infer_instance
  have : LocallyOfFinitePresentation (p ≫ q i).scheme.left := by
    rw [scheme_comp, Over.comp_left]; infer_instance
  obtain ⟨D,hD⟩ := definesOpen_ff_range (p ≫ q i)
  refine ⟨D,?_⟩
  intro S _ a x
  rw [← hD]
  constructor
  · rintro ⟨y,hxy⟩
    obtain ⟨T,_,f,hf,u,w,hu,hw⟩ := lifts hc x y
    obtain ⟨z,rfl,rfl⟩ := (hr ..).mp (hxy f rfl u w hu hw)
    exact ⟨_,_,f,hf,z,hu⟩
  · rintro ⟨T,_,f,hf,z,hz⟩
    have he := (hr ..).mpr ⟨z,rfl,rfl⟩
    rw [← overlap_app hc, show (q i).app _ (p.app _ z) = _ from hz] at he
    exact overlap_descend hc f hf rfl he

lemma glue (h : E.FlatWitness) :
    ∃ (Z : Sch R) (j : ∀ i, Y i ⟶ Z),
      IsCover j ∧ ∀ i k {S : Type} [CommRing S] {a : R →+* S}
        (x : (V i).pt a) (y : (V k).pt a),
        (q i ≫ j i).app a x = (q k ≫ j k).app a y ↔
          E.rel ((v i).app a x) ((v k).app a y) := by
  let D : AtlasRel Y := {
    rel := E.Overlap v q
    same := overlap_same hc
    symm := overlap_symm
    trans := overlap_trans hc
    map := overlap_map
    domain := overlap_open hc h
  }
  obtain ⟨Z,j,hj,he⟩ := D.exists_glue
  refine ⟨Z,j,hj,?_⟩
  intro i k _ _ _ x y
  exact he.symm.trans (overlap_app hc x y)

/-- The global quotient. -/
lemma exists_quotient (h : E.FlatWitness) (hv : IsCover v) :
    ∃ (Z : Sch R) (f : X ⟶ Z), E.IsChart (𝟙 X) f := by
  obtain ⟨Z,j,hj,he⟩ := glue hc h
  obtain ⟨f,hf⟩ := hv.exists_glue (fun i ↦ q i ≫ j i) (by
    intro i k _ _ _ x y e
    rw [he, e]
    exact E.refl _)
  simp only [← hf] at he
  have fac (i) : (v i).scheme.left ≫ f.scheme.left =
      (q i).scheme.left ≫ (j i).scheme.left := by
    rw [← Over.comp_left, ← scheme_comp, hf, scheme_comp, Over.comp_left]
  refine ⟨Z,f,?_,?_,?_,?_,?_,?_⟩
  · rw [scheme_id, Over.id_left]
    infer_instance
  · apply (IsZariskiLocalAtSource.iff_of_openCover hv.cover).mpr
    intro i
    change Flat ((v i).scheme.left ≫ _)
    rw [fac]
    have := (hc i).flat
    have := hj.openImmersion i
    infer_instance
  · constructor
    intro z
    obtain ⟨i,y,rfl⟩ := hj.covers z
    have := (hc i).surj
    obtain ⟨x,rfl⟩ := (q i).scheme.left.surjective y
    rw [← Scheme.Hom.comp_apply, ← fac]
    exact ⟨_,rfl⟩
  · apply (IsZariskiLocalAtSource.iff_of_openCover hv.cover).mpr
    intro i
    change LocallyOfFinitePresentation ((v i).scheme.left ≫ _)
    rw [fac]
    have := (hc i).lfp
    have := hj.openImmersion i
    infer_instance
  · apply (IsZariskiLocalAtSource.iff_of_openCover hj.cover).mpr
    intro i
    change LocallyOfFiniteType ((j i).scheme.left ≫ _)
    rw [Over.w]
    exact (hc i).lft
  · have test {T : Type} [CommRing T] [IsLocalRing T] {a : R →+* T} (x y : X.pt a) :
        E.rel x y ↔ f.app a x = f.app a y := by
      obtain ⟨i,x,rfl⟩ := hv.exists_lift x
      obtain ⟨k,y,rfl⟩ := hv.exists_lift y
      exact (he i k x y).symm
    intro S _ a x y
    change E.rel x y ↔ _
    constructor
    · intro h
      apply pt_ext_local
      intro T _ _ g
      rw [← f.naturality, ← f.naturality, ← test]
      exact E.map h g rfl
    · intro he
      apply E.of_local
      intro T _ _ g
      rw [test, f.naturality, f.naturality, he]

end ClosedEquiv

end Sch

end BSD.Common

/-!
# Quotients over algebraically closed fields

Given a smooth group and a closed subgroup, apply the affine chart argument
for their equivalence relation. Over an algebraically closed field, translates
of the chart cover. Glue and descend group structure.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {a : R →+* S} {b : R →+* T}

namespace Sch

variable {X Y Z W : Sch R}

lemma FpqcEpi.cross {u : X ⟶ Y} {v : Z ⟶ W} (h : FpqcEpi u) (k : FpqcEpi v) :
    FpqcEpi (cross u v) := by
  intro S _ a p
  obtain ⟨T,_,i,hi,x,hx⟩ := h p.1
  obtain ⟨U,_,j,hj,z,hz⟩ := k (W.map i rfl p.2)
  rw [map_map] at hz
  exact ⟨_,_,_,ff_comp hi hj,(X.map j rfl x,z),
    Prod.ext ((u.naturality ..).trans (by rw [hx,map_map]; rfl)) hz⟩

namespace GroupLaw

variable {G : GS R} {L : GroupLaw Y}

lemma origin_map (L : GroupLaw Y) (i : S →+* T) (h : i.comp a = b) :
    Y.map i h (L.origin a) = L.origin b := (L.zero.naturality ..).symm

lemma plus_map (L : GroupLaw Y) (i : S →+* T) (h : i.comp a = b) (x y : Y.pt a) :
    Y.map i h (L.plus x y) = L.plus (Y.map i h x) (Y.map i h y) :=
  (L.add.naturality ..).symm

local instance (G : GS R) (a : R →+* S) : AddCommGroup (G.space.pt a) := G.group a

lemma valid_of_epi {q : G.space ⟶ Y} (h : FpqcEpi q)
    (hzero : ∀ {S : Type} [CommRing S] (a : R →+* S), L.origin a = q.app a 0)
    (hadd : ∀ {S : Type} [CommRing S] {a : R →+* S} (x y : G.space.pt a),
      L.plus (q.app a x) (q.app a y) = q.app a (x + y))
    (hneg : ∀ {S : Type} [CommRing S] {a : R →+* S} (x : G.space.pt a),
      L.neg.app a (q.app a x) = q.app a (-x)) :
    L.Valid where
  unit {S} _ {a} x := by
    obtain ⟨T,_,i,hi,z,hz⟩ := h x
    apply Y.map_injective_ff hi (g := i.comp a) rfl
    rw [plus_map, origin_map, ← hz, hzero, hadd, zero_add]
  inverse {S} _ {a} x := by
    obtain ⟨T,_,i,hi,z,hz⟩ := h x
    apply Y.map_injective_ff hi (g := i.comp a) rfl
    rw [plus_map, origin_map, ← L.neg.naturality, ← hz, hneg, hadd, neg_add_cancel, hzero]
  comm {S} _ {a} x y := by
    obtain ⟨T,_,i,hi,u,v,hu,hv⟩ := h.pair x y
    apply Y.map_injective_ff hi (g := i.comp a) rfl
    rw [plus_map,plus_map, ← hu, ← hv, hadd, hadd, add_comm]
  assoc {S} _ {a} x y z := by
    obtain ⟨T,_,i,hi,p,hp⟩ := (h.cross (h.cross h)) (x,y,z)
    have hu : q.app _ p.1 = Y.map i rfl x := congrArg Prod.fst hp
    have hv : q.app _ p.2.1 = Y.map i rfl y := congrArg (·.2.1) hp
    have hw : q.app _ p.2.2 = Y.map i rfl z := congrArg (·.2.2) hp
    apply Y.map_injective_ff hi (g := i.comp a) rfl
    simp only [plus_map, ← hu, ← hv, ← hw, hadd, add_assoc]

lemma exists_group_of_epi {q : G.space ⟶ Y} (h : FpqcEpi q)
    (hadd : ∀ {S : Type} [CommRing S] {a : R →+* S} (x y x' y' : G.pt a),
      q.app a x = q.app a x' → q.app a y = q.app a y' →
      q.app a (x + y) = q.app a (x' + y'))
    (hneg : ∀ {S : Type} [CommRing S] {a : R →+* S} (x y : G.pt a),
      q.app a x = q.app a y → q.app a (-x) = q.app a (-y)) :
    ∃ (Q : GS R) (p : G ⟶ Q),
      (⟨Q.space,p.space⟩ : Σ X : Sch R, G.space ⟶ X) = ⟨Y,q⟩ := by
  obtain ⟨n,hn⟩ := h.desc ((canonical G).neg ≫ q) (fun _ ↦ hneg)
  obtain ⟨m,hm⟩ := FpqcEpi.desc (u := cross q q) (h.cross h) ((canonical G).add ≫ q)
    (fun _ x y e ↦ hadd _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  let L : GroupLaw Y := ⟨(canonical G).zero ≫ q,m,n⟩
  have add {S : Type} [CommRing S] {a : R →+* S} (x y : G.space.pt a) :
      L.plus (q.app a x) (q.app a y) = q.app a (x + y) :=
    congrArg (fun f : G.space.prod G.space ⟶ Y ↦ f.app a (x,y)) hm
  have hv : L.Valid := valid_of_epi (q := q) h (fun _ ↦ rfl) add
    (fun x ↦ congrArg (fun f : G.space ⟶ Y ↦ NatHom.app f _ x) hn)
  exact ⟨hv.toGS,GS.homOfAdd q (fun _ x y ↦ (add x y).symm), rfl⟩

end GroupLaw
end Sch

namespace GS

section
variable {G H : GS R} (i : H ⟶ G) [IsClosedImmersion i.scheme.left]

@[instance_reducible]
def subgroupEquiv : G.space.ClosedEquiv where
  rel {_} _ {a} := fun x y : G.pt a ↦ x - y ∈ (i.app a).range
  equiv {_} _ {a} := by
    change Equivalence (fun x y : G.pt a ↦ x - y ∈ (i.app a).range)
    constructor
    · intro x; rw [sub_self]; exact zero_mem _
    · intro x y h; rw [← neg_sub]; exact neg_mem h
    · intro x y z h h'; simpa using add_mem h h'
  closed {_} _ {a} x y := by
    change G.pt a at x y
    obtain ⟨I,h⟩ := Sch.closed_ideal i.space ((x : G.pt a) - y)
    refine ⟨I,?_⟩
    intro T _ b f w
    change G.map f w x - G.map f w y ∈ (i.app b).range ↔ _
    rw [← map_sub]
    exact h f w

lemma subgroupEquiv_witness [Flat H.scheme.hom] [LocallyOfFinitePresentation H.scheme.hom] :
    (subgroupEquiv i).FlatWitness := by
  refine ⟨_,Sch.prodFst G.space H.space,
    (prodFst G H - prodSnd G H ≫ i).space,
    Sch.prodFst_prop _ inferInstance, Sch.prodFst_prop _ inferInstance,?_⟩
  intro S _ a x y
  change G.pt a at x y
  change x - y ∈ (i.app a).range ↔
    ∃ z : G.pt a × H.pt a, z.1 = x ∧ z.1 - i.app a z.2 = y
  constructor
  · rintro ⟨h,e⟩
    exact ⟨(x,h),rfl,by dsimp; rw [e,sub_sub_cancel]⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨z.2,(sub_sub_cancel ..).symm⟩

variable {i} {V Y : Sch R}

lemma subgroupEquiv_quotient {q : G.space ⟶ Y} (hq : (subgroupEquiv i).IsChart (𝟙 _) q) :
    ∃ (Q : GS R) (p : G ⟶ Q), Q.LocallyFiniteType ∧ FpqcExact i p := by
  have e {S : Type} [CommRing S] {a : R →+* S} (x y : G.pt a) :
      q.app a x = q.app a y ↔ x - y ∈ (i.app a).range :=
    (hq.classifies x y).symm
  obtain ⟨Q,p,h⟩ := Sch.GroupLaw.exists_group_of_epi (q := q) hq.fpqc (by
    intro S _ a x y u v
    rw [e,e,e,add_sub_add_comm]
    exact add_mem) (by
    intro S _ a x y
    rw [e,e,neg_sub_neg, ← neg_sub x y]
    exact neg_mem)
  cases h
  refine ⟨Q,p,⟨Q.model,hq.lft⟩, (mono_iff_app i).mp ((mono_scheme_iff i).mp inferInstance),
    ?_, hq.fpqc⟩
  intro S _ a x
  have h := e x 0
  change p.app a x = p.app a 0 ↔ _ at h
  rw [map_zero, sub_zero] at h
  exact h

lemma subgroupEquiv_translate {v : V ⟶ G.space} {q : V ⟶ Y}
    (h : (subgroupEquiv i).IsChart v q) (x : G.pts R) :
    (subgroupEquiv i).IsChart (v ≫ G.translate x) q := by
  refine { h with openImm := ?_, classifies := ?_ }
  · rw [Sch.scheme_comp, Over.comp_left]
    have := h.openImm
    infer_instance
  · intro S _ a y z
    rw [← h.classifies]
    let u : G.pt a := v.app a y
    let w : G.pt a := v.app a z
    let t := G.map a rfl x
    change u + t - (w + t) ∈ _ ↔ u - w ∈ (i.app a).range
    rw [add_sub_add_right_eq_sub]

end
section AC

variable {K : Type} [Field K] {G H : GS K} (i : H ⟶ G)
  [G.IsSmooth] [IsClosedImmersion i.scheme.left]

lemma subgroupEquiv_chart : (subgroupEquiv i).HasChart := by
  have := G.field_nonempty
  obtain ⟨A,_,u,_, -, _, -⟩ := SmoothIntegral.normalChart G.scheme.hom
    (Classical.arbitrary G.scheme.left)
  obtain ⟨a,x,rfl⟩ := G.space.exists_probe u
  have h : LocallyOfFiniteType (spMap a) := by
    rw [← Sch.probe_over x]
    infer_instance
  let := a.toAlgebra
  have : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom a)).mp h)
  exact (subgroupEquiv i).hasChart x inferInstance

/-- Quotient of a smooth group by any closed subgroup over an algebraically closed field. -/
lemma exists_quotient_ac [IsAlgClosed K] :
    ∃ (Q : GS K) (p : G ⟶ Q), Q.LocallyFiniteType ∧ FpqcExact i p := by
  obtain ⟨V,Y,v,q,_,h⟩ := subgroupEquiv_chart i
  let w := fun x : G.pts K ↦ v ≫ G.translate x
  have hc (x) : (subgroupEquiv i).IsChart (w x) q := subgroupEquiv_translate h _
  have hv : Sch.IsCover w := by
    refine ⟨fun x ↦ (hc x).openImm,fun x ↦ ?_⟩
    have := h.openImm
    obtain ⟨y,hy⟩ := G.exists_translate_range v.scheme.left x
    exact ⟨y,by dsimp only [w]; rwa [Sch.scheme_comp, Over.comp_left]⟩
  have : LocallyOfFiniteType H.scheme.hom := by
    rw [← Over.w i.scheme]
    infer_instance
  have : LocallyOfFinitePresentation H.scheme.hom := by infer_instance
  obtain ⟨Z,f,hf⟩ := Sch.ClosedEquiv.exists_quotient hc (subgroupEquiv_witness i) hv
  exact subgroupEquiv_quotient hf

end AC
namespace FpqcExact

lemma exists_iso {H G Q P : GS R} {i : H ⟶ G} {q : G ⟶ Q} {p : G ⟶ P}
    (h : FpqcExact i q) (h' : FpqcExact i p) :
    ∃ e : Q ≅ P, q ≫ e.hom = p := by
  obtain ⟨u,hu⟩ := h.desc p h'.comp
  obtain ⟨v,hv⟩ := h'.desc q h.comp
  have := h.epi
  have := h'.epi
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · rw [← cancel_epi q, ← Category.assoc, hu, hv, Category.comp_id]
  · rw [← cancel_epi p, ← Category.assoc, hv, hu, Category.comp_id]

variable {K : Type} [Field K] {H G Q : GS K} {i : H ⟶ G} {q : G ⟶ Q}
variable (h : FpqcExact i q)
include h

lemma closedImmersion : IsClosedImmersion i.scheme.left :=
  have : IsIso (trivial K).space.scheme.hom := Sch.trivial_isIso
  MorphismProperty.of_isPullback h.square.scheme.flip (Sch.closedImmersion_section _)

lemma geomConnected [G.GeomConnected] : Q.GeomConnected :=
  have := h.surjective
  GeomConnected.of_surj q

lemma finiteType [G.FiniteType] [Q.LocallyFiniteType] : Q.FiniteType :=
  have := h.surjective
  FiniteType.of_surj q

lemma isAV [G.IsAV] [Q.LocallyFiniteType] : Q.IsAV :=
  have := h.surjective
  have := h.isSmooth
  IsAV.of_surj q

end FpqcExact
end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
