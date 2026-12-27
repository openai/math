module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth

/-!
# Étale coordinates detecting crossings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T} {e : R →+* k}
variable {c d : Cut X} {C : I → Cut X}


open Sch Cut Function

namespace GeoOps


variable {A : X.AffChart} {x : X.pt e}

lemma etale_shrink [Smooth X.scheme.hom] [Finite I]
    (hx : A.contains x) (t : I → A.S) (hb : Bijective (A.dcoords (M := k) hx t)) :
    ∃ (B : X.AffChart) (h : B ≤ A), B.contains x ∧
      Etale (B.toAffine (fun i => A.res h (t i))).scheme.left := by
  obtain ⟨x,rfl⟩ := (A.contains_iff_range x).mp hx
  have hb' : Bijective ((A.toAffine t).tangent x) := by
    refine (Bijective.of_comp_iff' (AffineSpace.tangentEquiv _).bijective _).mp ?_
    have e : A.dcoords hx t ∘ A.hom.tangent x =
        AffineSpace.tangentEquiv _ ∘ (A.toAffine t).tangent x :=
      funext fun v => funext fun i => congrArg TrivSqZeroExt.snd (A.coord_app (t i) v.val)
    rw [← e]
    exact hb.comp (A.hom.bijective_tangent x)
  have : Smooth (spec A.a).scheme.hom := by rw [← Over.w A.hom.scheme]; infer_instance
  obtain ⟨C,hx',het⟩ := ((A.toAffine t).bijective_tangent_iff_chart x).mp hb'
  let B : X.AffChart := ⟨C.S,C.a,A.hom.app _ C.pt, by rw [probe_app]; infer_instance⟩
  have h : B ≤ A := AffChart.le_iff.mpr ((A.contains_iff_range _).mpr ⟨C.pt,rfl⟩)
  refine ⟨B,h,?_,?_⟩
  · have h₁ := B.contains_map_pt _ (C.lift_a hx')
    rw [show B.pt = _ from rfl, ← A.hom.naturality, C.map_lift] at h₁
    exact h₁


  · have e : A.res h = C.pt.val := A.lift_map_pt _ C.pt.property
    rw [e]; exact het

lemma augment_shrink [Smooth X.scheme.hom] [Finite I]
    (hx : A.contains x) (t : I → A.S) (hs : Surjective (A.dcoords (M := k) hx t)) :
    ∃ (B : X.AffChart) (h : B ≤ A) (n : ℕ) (u : Fin n → B.S), B.contains x ∧
      Etale (B.toAffine (Sum.elim (fun i => A.res h (t i)) u)).scheme.left := by
  have := X.tangent_finite_local x
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (LinearMap.finrank_le_finrank_of_surjective hs)
  obtain ⟨v,hv⟩ := augment_coordinates _ (A.dcoord hx) hs (fun w hw =>
    A.dsplit_ext hx (fun s => (hw s).trans (map_zero _).symm)) hn.symm
  have hb : Bijective (A.dcoords (M := k) hx (Sum.elim t v)) :=
    (Bijective.of_comp_iff' (Equiv.sumArrowEquivProdArrow I (Fin n) k).bijective _).mp hv
  obtain ⟨B,h,hx,het⟩ := etale_shrink hx _ hb
  refine ⟨B,h,n,A.res h ∘ v,hx,?_⟩
  have e : Sum.elim (fun i => A.res h (t i)) (A.res h ∘ v) =
      fun i => A.res h (Sum.elim t v i) := by funext i; cases i <;> rfl
  rwa [e]

end GeoOps


namespace Cut

abbrev Frame (c : Cut X) (A : X.AffChart) := (c.L.fiber A.pt).Frame

def equation (c : Cut X) {A : X.AffChart} (f : c.Frame A) : A.S :=
  f.coord (c.s.app A.pt)

variable {A B : X.AffChart} {x : X.pt a} (c : Cut X)

def evalFrame (f : c.Frame A) (hx : A.contains x) : (c.L.fiber x).Frame :=
  (c.L.map _ _ (A.map_lift hx)).frame f

lemma eval_coord (f : c.Frame A) (hx : A.contains x) :
    A.coord (c.equation f) x = (c.evalFrame f hx).coord (c.s.app x) := by
  rw [A.coord_of_contains hx, equation, (c.L.map _ _ (A.map_lift hx)).coord, c.s.naturality]
  rfl

lemma zero_coord (f : c.Frame A) (hx : A.contains x) :
    c.Zero x ↔ A.coord (c.equation f) x = 0 := by
  rw [c.eval_coord f hx, LinearEquiv.map_eq_zero_iff]; rfl

lemma good_coord (f : c.Frame A) (hx : A.contains x) :
    c.Good x ↔ IsUnit (A.coord (c.equation f) x) := by
  rw [c.eval_coord f hx]
  exact LineMod.Generates.iff_coord _

def resFrame (f : c.Frame A) (h : B ≤ A) : c.Frame B :=
  c.evalFrame f (AffChart.le_iff.mp h)

lemma res_equation (f : c.Frame A) (h : B ≤ A) :
    A.res h (c.equation f) = c.equation (c.resFrame f h) := by
  have := c.eval_coord f (AffChart.le_iff.mp h)
  rw [A.coord_of_contains (AffChart.le_iff.mp h)] at this
  exact this


lemma evalFrame_aux (f : c.Frame A) (hx : A.contains x) (i : A.S →+* S)
    (h : i.comp A.a = a) (e : X.map i h A.pt = x) :
    (c.L.map i h e).frame f = c.evalFrame f hx := by
  have : i = A.lift hx := by subst x; exact (A.lift_map_pt i h).symm
  subst i; rfl

lemma evalFrame_map (f : c.Frame A) (hx : A.contains x) {y : X.pt b} (hy : A.contains y)
    (i : S →+* T) (h : i.comp a = b) (e : X.map i h x = y) :
    (c.L.map i h e).frame (c.evalFrame f hx) = c.evalFrame f hy := by
  rw [← c.evalFrame_aux f hy _ _ (point_triangle (A.map_lift hx) e)]
  exact LineMod.Frame.ext (c.L.map_map _ _ (A.map_lift hx) _ _ e f.val)

variable {c}

lemma Zero.diff_dcoord (h : c.Zero x) (f : c.Frame A) (hx : A.contains x) (v : X.Tangent x) :
    (c.evalFrame f hx).coord (h.diff v) = A.dcoord hx (c.equation f) v := by
  rw [← c.evalFrame_map f (A.contains_split hx v) hx _ _ v.reduce,
    A.dcoord_apply, c.eval_coord f (A.contains_split hx v)]
  exact h.diff_coord v _

end Cut

namespace CrossAt


variable {A : X.AffChart} {x : X.pt a} (hx : A.contains x)

lemma iff_dcoords (f : ∀ i, (C i).Frame A) :
    CrossAt C x ↔
      Surjective (A.dcoords (M := S) hx fun i : active C x => (C i).equation (f i)) := by
  rw [iff_surjective]
  constructor
  · intro h w
    obtain ⟨v,hv⟩ := h (fun i => ((C i).evalFrame (f i) hx).coord.symm (w i))
    refine ⟨v,funext fun i => ?_⟩
    rw [AffChart.dcoords_apply, ← i.property.diff_dcoord]
    exact (LinearEquiv.symm_apply_eq _).mp (congrFun hv i).symm |>.symm
  · intro h w
    obtain ⟨v,hv⟩ := h (fun i => ((C i).evalFrame (f i) hx).coord (w i))
    refine ⟨v,funext fun i => ((C i).evalFrame (f i) hx).coord.injective ?_⟩
    exact (i.property.diff_dcoord _ hx v).trans (congrFun hv i)

lemma frames_aux (C : I → Cut X) {p : X.scheme.left} {V : X.scheme.left.Opens} (hp : p ∈ V)
    {s : Set I} (hs : s.Finite) :
    ∃ A : X.AffChart, p ∈ A.opens ∧ A.opens ≤ V ∧ ∀ i ∈ s, Nonempty ((C i).Frame A) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A,hA,h⟩ := exists_affChart_le hp
    exact ⟨A,hA,h,fun _ he => he.elim⟩
  | @insert i s _ _ ih =>

    obtain ⟨A,hA,h,hf⟩ := ih
    obtain ⟨B,hB,g,hi⟩ := (C i).L.exists_frame_chart_le hA
    refine ⟨B,hB,g.trans h,?_⟩
    rw [Set.forall_mem_insert]
    exact ⟨hi,fun j hj => (hf j hj).map (fun f => (C j).resFrame f g)⟩

lemma frames (C : I → Cut X) [Finite I] {p : X.scheme.left} {V : X.scheme.left.Opens}
    (hp : p ∈ V) :
    ∃ (A : X.AffChart) (_ : ∀ i, (C i).Frame A), p ∈ A.opens ∧ A.opens ≤ V := by
  obtain ⟨A,hA,h,hf⟩ := frames_aux C hp Set.finite_univ
  exact ⟨A,fun i => (hf i True.intro).some,hA,h⟩

end CrossAt

namespace Cut

abbrev chartCoords (C : I → Cut X) (s : Set I) {A : X.AffChart}
    (f : ∀ i, (C i).Frame A) {n : ℕ} (extra : Fin n → A.S) :=
  Sum.elim (fun i : s => (C i).equation (f i)) extra

structure Chart (C : I → Cut X) (s : Set I) where
  A : X.AffChart
  frame : ∀ i, (C i).Frame A
  n : ℕ
  extra : Fin n → A.S
  good : ∀ i ∉ s, (C i).Good A.pt
  etale : Etale (A.toAffine (chartCoords C s frame extra)).scheme.left


namespace Chart

variable {s : Set I} (c : Chart C s) {x : X.pt a}

abbrev t := chartCoords C s c.frame c.extra

lemma isUnit (i : I) (hi : i ∉ s) : IsUnit ((C i).equation (c.frame i)) := by
  have := ((C i).good_coord (c.frame i) c.A.contains_pt).mp (c.good i hi)
  rwa [AffChart.coord_pt] at this

lemma good_pt (hx : c.A.contains x) (i : I) (hi : i ∉ s) : (C i).Good x := by
  rw [← c.A.map_lift hx]
  exact (c.good i hi).map _ _

lemma mem [Nontrivial S] (hx : c.A.contains x) (i : I) (hi : (C i).Zero x) : i ∈ s := by
  by_contra h; exact (c.good_pt hx i h).not_zero hi

lemma crossAt [Nontrivial S] (hx : c.A.contains x) : CrossAt C x := by
  intro w
  obtain ⟨v,hv⟩ := (c.A.bijective_dcoords (M := S) hx c.t c.etale).surjective
    (Sum.elim (fun i => ((C i).evalFrame (c.frame i) hx).coord (w i)) 0)
  refine ⟨v,fun i hi => ((C i).evalFrame (c.frame i) hx).coord.injective ?_⟩
  rw [hi.diff_dcoord]
  exact congrFun hv (.inl ⟨i,c.mem hx i hi⟩)

end Chart

def through (C : I → Cut X) (x : X.pt a) : Set I := {i | (C i).Zero x}

end Cut


namespace CrossAt

variable [Smooth X.scheme.hom] [Finite I] {x : X.pt e}

lemma exists_etale_chart_le (hc : CrossAt C x) {V : X.scheme.left.Opens}
    (hx : X.support x ∈ V) :
    ∃ c : Chart C (through C x), c.A.contains x ∧ c.A.opens ≤ V := by
  let s := through C x
  let W := away (fun i : ↑(sᶜ) => C i)
  have hw : X.support x ∈ V ⊓ W.opens :=
    ⟨hx,(W.contains_local _).mp (fun i => ((C i).field x).mpr i.property)⟩
  obtain ⟨A,f,hx,hA⟩ := frames C hw
  rw [← A.contains_iff] at hx
  have hs := (iff_dcoords hx f).mp hc
  obtain ⟨B,h,n,u,hx,het⟩ := GeoOps.augment_shrink hx _ hs
  have h' : B.opens ≤ A.opens := h
  have hB : W.contains B.pt :=
    (W.contains_iff _).mpr fun p hp => (hA (h' (B.contains_pt hp))).2
  let g := fun i => (C i).resFrame (f i) h
  refine ⟨⟨B,g,n,u,fun i hi => hB ⟨i,hi⟩,?_⟩,hx,h'.trans (hA.trans inf_le_left)⟩
  simp only [res_equation] at het
  exact het

lemma exists_etale_chart (hc : CrossAt C x) :
    ∃ c : Chart C (through C x), c.A.contains x := by
  obtain ⟨c,h,_⟩ := hc.exists_etale_chart_le (V := ⊤) True.intro
  exact ⟨c,h⟩


variable {l : Type} [Field l] {g : R →+* l}

lemma map_iff (x : X.pt e) (i : k →+* l) (h : i.comp e = g) :
    CrossAt C (X.map i h x) ↔ CrossAt C x := by
  constructor
  · intro hc
    obtain ⟨c,hc⟩ := hc.exists_etale_chart
    exact c.crossAt ((c.A.contains_map_local_iff x i h).mp hc)
  · intro hc
    obtain ⟨c,hc⟩ := hc.exists_etale_chart
    exact c.crossAt ((c.A.contains_map_local_iff x i h).mpr hc)

lemma of_specializes (hc : CrossAt C x) {y : X.pt g}
    (hy : X.support y ⤳ X.support x) : CrossAt C y := by
  obtain ⟨c,hc⟩ := hc.exists_etale_chart
  exact c.crossAt ((c.A.contains_iff y).mpr
    (hy.mem_open c.A.opens.isOpen ((c.A.contains_iff x).mp hc)))

end CrossAt

namespace Cut

def crossLocus (C : I → Cut X) : X.scheme.left.Opens :=
  ⟨{p | ∃ (s : Set I) (c : Chart C s), p ∈ c.A.opens},
    isOpen_iff_forall_mem_open.mpr (by
      rintro p ⟨s,c,h⟩
      exact ⟨_,fun _ h => ⟨s,c,h⟩,c.A.opens.isOpen,h⟩)⟩

lemma mem_crossLocus [Smooth X.scheme.hom] [Finite I] (x : X.pt e) :
    X.support x ∈ crossLocus C ↔ CrossAt C x := by
  constructor
  · rintro ⟨_,c,h⟩; exact c.crossAt ((c.A.contains_iff x).mpr h)
  · intro h; obtain ⟨c,h⟩ := h.exists_etale_chart; exact ⟨_,c,(c.A.contains_iff x).mp h⟩


end Cut

namespace Cross

variable [Finite I]

lemma of_bc [Smooth X.scheme.hom] (a : R →+* S) [AlgebraicGeometry.Surjective (spMap a)]
    (h : Cross (fun i => (C i).bc a)) : Cross C where
  atPt x := by
    have : AlgebraicGeometry.Surjective (X.bcProj a) :=
      MorphismProperty.of_isPullback (X.isPullback_bc a).flip inferInstance
    obtain ⟨p,hp⟩ := (surjective_iff _).mp this (X.support x)
    obtain ⟨_,_,b,y,rfl⟩ := exists_support_field p
    rw [support_bc] at hp
    rw [← mem_crossLocus, ← hp, mem_crossLocus]
    exact h.atPt y

lemma of_ac [IsAlgClosed k] {X : Sch k} [Smooth X.scheme.hom] {C : I → Cut X}
    (h : ∀ x : X.pt (.id k), CrossAt C x) : Cross C where
  atPt x := by
    obtain ⟨y,hy⟩ := specializes_support_ac (X.support x)
    exact (h y).of_specializes hy

lemma iff_ac {K : Type} [Field K] [IsAlgClosed k]
    {X : Sch K} [Smooth X.scheme.hom] {C : I → Cut X} (e : K →+* k) :
    Cross C ↔ ∀ x : X.pt e, CrossAt C x := by
  refine ⟨fun h x => h.atPt x, fun h => ?_⟩
  have : AlgebraicGeometry.Surjective (spMap e) :=
    (surjective_iff _).mpr fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩
  have : Smooth (X.bc e).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc e) inferInstance
  exact of_bc e (of_ac (fun x => h x))

end Cross

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
