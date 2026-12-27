module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Codimension and transverse squares
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


open Sch

namespace QP

/-- Closed immersion of constant codimension. -/
structure ClosedCodim (i : X ⟶ Y) (d : ℕ) : Prop where
  closed : IsClosedImmersion i.hom.scheme.left
  rank {k : Type} [Field k] {e : R →+* k} (x : X.space.pt e) :
    Y.rank (i.hom.app e x) = X.rank x + d

namespace ClosedCodim

variable {i : X ⟶ Y} {d : ℕ}

lemma iff_dimAt [hi : IsClosedImmersion i.hom.scheme.left] :
    ClosedCodim i d ↔ ∀ p, Y.dimAt (i.hom.scheme.left p) = X.dimAt p + d := by
  constructor
  · intro h p
    obtain ⟨_,_,_,x,rfl⟩ := exists_support_field p
    rw [← support_app, dimAt_support, dimAt_support, h.rank]
  · intro h
    exact ⟨hi,fun x => by rw [← dimAt_support, support_app, h, dimAt_support]⟩

lemma dimAt (h : ClosedCodim i d) (p) :
    Y.dimAt (i.hom.scheme.left p) = X.dimAt p + d :=
  letI := h.closed; iff_dimAt.mp h p

lemma rank_local (h : ClosedCodim i d) [IsLocalRing S] (x : X.space.pt a) :
    Y.rank (i.hom.app a x) = X.rank x + d := by
  rw [← dimAt_support, support_app, h.dimAt, dimAt_support]

lemma of_dim {m n : ℕ} [hi : IsClosedImmersion i.hom.scheme.left]
    (hx : X.Dim m) (hy : Y.Dim n) (e : n = m + d) : ClosedCodim i d :=
  ⟨hi,fun x => by rw [hx.rank,hy.rank,e]⟩


lemma comp {j : Y ⟶ Z} {d' : ℕ} (h : ClosedCodim i d) (g : ClosedCodim j d') :
    ClosedCodim (i ≫ j) (d+d') where
  closed := by
    have := h.closed; have := g.closed
    rw [comp_hom, scheme_comp, Over.comp_left]; infer_instance
  rank x := (g.rank _).trans (by rw [h.rank,add_assoc])

lemma iso (i : X ⟶ Y) [IsIso i] : ClosedCodim i 0 :=
  ⟨inferInstance,fun x => by rw [i.rank_etale,add_zero]⟩

lemma bc (h : ClosedCodim i d) (a : R →+* S) : ClosedCodim (i.bc a) d where
  closed := i.prop_bc _ h.closed a
  rank {_} _ {b} x := h.rank (e := b.comp a) x

lemma of_ac [IsAlgClosed k] {X Y : QP k} {i : X ⟶ Y} [IsClosedImmersion i.hom.scheme.left]
    (h : ∀ x : X.space.pt (.id k), Y.rank (i.hom.app _ x) = X.rank x + d) :
    ClosedCodim i d := by
  apply iff_dimAt.mpr
  intro p
  obtain ⟨x,hx⟩ := specializes_support_ac p
  rw [X.dimAt_specializes hx, Y.dimAt_specializes (hx.map i.hom.scheme.left.continuous),
    ← support_app, dimAt_support, dimAt_support]
  exact h x

end ClosedCodim

/-- Transversality of two maps at a pair of points. -/
def TransverseAt (u : X ⟶ Z) (v : Y ⟶ Z) (x : X.space.pt a) (y : Y.space.pt a)
    (h : u.hom.app a x = v.hom.app a y) : Prop :=
  (u.hom.tangent x).range ⊔ (v.hom.tangentTo h.symm).range = ⊤


structure Transverse (u : X ⟶ Z) (v : Y ⟶ Z) : Prop where
  atPt {k : Type} [Field k] {e : R →+* k} (x : X.space.pt e) (y : Y.space.pt e)
    (h : u.hom.app e x = v.hom.app e y) : TransverseAt u v x y h

variable {u : X ⟶ Z} {v : Y ⟶ Z}

lemma Transverse.of_smooth_right (u : X ⟶ Z) (v : Y ⟶ Z) [Smooth v.hom.scheme.left] :
    Transverse u v where
  atPt x y h := by
    have H (z) (e : v.hom.app _ y = z) : (v.hom.tangentTo e).range = ⊤ := by
      subst z
      exact LinearMap.range_eq_top.mpr (GeoOps.surjective_tangent v.hom y)
    rw [TransverseAt,H,sup_top_eq]

lemma Transverse.of_smooth_left (u : X ⟶ Z) [Smooth u.hom.scheme.left] (v : Y ⟶ Z) :
    Transverse u v where
  atPt x y h := by
    rw [TransverseAt,LinearMap.range_eq_top.mpr (GeoOps.surjective_tangent u.hom x),top_sup_eq]

namespace PB

variable {p : W ⟶ X} {q : W ⟶ Y} (h : PB p q u v)

include h

lemma square (w : W.space.pt a) :
    u.hom.app a (p.hom.app a w) = v.hom.app a (q.hom.app a w) := congr($(h.w).app a w)

lemma tangent_injective (w : W.space.pt a) :
    Function.Injective ((p.hom.tangent w).prod (q.hom.tangent w)) :=
  fun _ _ e => Split.ext (h.ext (congrArg Split.val (congrArg Prod.fst e))
    (congrArg Split.val (congrArg Prod.snd e)))


lemma tangent_exact (w : W.space.pt a) :
    Function.Exact ((p.hom.tangent w).prod (q.hom.tangent w))
      ((u.hom.tangent _).coprod (-v.hom.tangentTo (h.square w).symm)) := by
  rintro ⟨x,y⟩
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro e
    obtain ⟨z,hz,hz'⟩ := h.lift x.val y.val (congrArg Split.val e)
    refine ⟨⟨z,h.ext ?_ ?_⟩,Prod.ext (Split.ext hz) (Split.ext hz')⟩
    · rw [p.hom.naturality,hz,x.reduce]
    · rw [q.hom.naturality,hz',y.reduce]
  · rintro ⟨z,hz⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    exact Split.ext (h.square z.val)


lemma transverseAt_iff (w : W.space.pt e) :
    TransverseAt u v _ _ (h.square w) ↔
      W.rank w + Z.rank (u.hom.app _ (p.hom.app _ w)) =
        X.rank (p.hom.app _ w) + Y.rank (q.hom.app _ w) := by
  let f := (u.hom.tangent _).coprod (-v.hom.tangentTo (h.square w).symm)
  have := X.space.tangent_finite_local (p.hom.app _ w)
  have := Y.space.tangent_finite_local (q.hom.app _ w)
  have := Z.space.tangent_finite_local (u.hom.app _ (p.hom.app _ w))
  have eq := f.finrank_range_add_finrank_ker
  have hk : f.ker = ((p.hom.tangent w).prod (q.hom.tangent w)).range :=
    Submodule.ext (h.tangent_exact w)
  rw [Module.finrank_prod,hk,
    ← (LinearEquiv.ofInjective _ (h.tangent_injective w)).finrank_eq] at eq
  unfold rank
  rw [TransverseAt, ← LinearMap.range_neg (v.hom.tangentTo _), ← LinearMap.range_coprod,
    Submodule.eq_top_iff_finrank_eq, ← eq, add_comm, add_left_inj]
  exact eq_comm

lemma transverse_iff :
    Transverse u v ↔
      ∀ {k} [Field k] {e : R →+* k} (w : W.space.pt e),
      W.rank w + Z.rank (u.hom.app _ (p.hom.app _ w)) =
        X.rank (p.hom.app _ w) + Y.rank (q.hom.app _ w) :=
  ⟨fun t => fun w => (h.transverseAt_iff w).mp (t.atPt ..), fun t =>
    ⟨fun x y e => by
      obtain ⟨w,rfl,rfl⟩ := h.lift x y e
      exact (h.transverseAt_iff w).mpr (t w)⟩⟩


lemma codim_iff {d : ℕ} (g : ClosedCodim u d) : ClosedCodim q d ↔ Transverse u v := by
  rw [h.transverse_iff]
  constructor
  · intro k _ _ _ w
    rw [g.rank,k.rank]
    omega
  · intro k
    refine ⟨h.prop _ g.closed, fun w => ?_⟩
    have := k w
    rw [g.rank] at this
    omega

lemma codim [Smooth v.hom.scheme.left] {d : ℕ} (g : ClosedCodim u d) :
    ClosedCodim q d := (h.codim_iff g).mpr (.of_smooth_right ..)

end PB

lemma rank_prod (x : X.space.pt e) (y : Y.space.pt e) :
    (X.prod Y).rank (a := e) (x,y) = X.rank x + Y.rank y := by
  have h : PB (prodFst X Y) (prodSnd X Y) X.toTrivial Y.toTrivial :=
    ⟨rfl,fun h g => Prod.ext h g, fun x y _ => ⟨(x,y),rfl,rfl⟩⟩
  have : Smooth X.toTrivial.hom.scheme.left := (prop_toTrivial _ X).mpr X.smooth
  have := h.transverse_iff.mp (.of_smooth_left ..) (e := e) (x,y)
  rw [(trivial_dim R).rank, add_zero] at this
  exact this


lemma ClosedCodim.prod {i : X ⟶ Y} {j : Z ⟶ W} {d d' : ℕ}
    (h : ClosedCodim i d) (g : ClosedCodim j d') : ClosedCodim (i.prod j) (d+d') where
  closed := i.prop_prod j _ h.closed g.closed
  rank := by
    rintro _ _ e ⟨x,y⟩
    change (Y.prod W).rank (a := e) (i.hom.app _ x,j.hom.app _ y) = _
    rw [rank_prod,h.rank,g.rank,rank_prod]; omega

lemma diagonal_codim {n : ℕ} (h : X.Dim n) : ClosedCodim X.diagonal n :=
  .of_dim h (h.prod h) rfl



lemma Hom.rel_dim (i : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n i.hom.scheme.left]
    (x : X.space.pt e) : X.rank x = Y.rank (i.hom.app e x) + n := by
  obtain ⟨A,v,hx,het⟩ := i.hom.exists_etale_chart_dim n x
  let f : X.chart A ⟶ Y.prod (affine R (Fin n)) := ⟨A.toRelative i.hom v⟩
  have : Etale f.hom.scheme.left := het
  obtain ⟨x,rfl⟩ := (A.contains_iff_range _).mp hx
  change X.rank ((X.chartι A).hom.app e x) = _
  rw [(X.chartι A).rank_etale, ← f.rank_etale]
  refine (rank_prod (f.hom.app _ x).1 (f.hom.app _ x).2).trans ?_
  rw [(affine_dim _ _).rank, Nat.card_fin]
  rfl

lemma section_codim (i : X ⟶ Y) (j : Y ⟶ X) (w : i ≫ j = 𝟙 X) (n : ℕ)
    [SmoothOfRelativeDimension n j.hom.scheme.left] : ClosedCodim i n where
  closed := by
    have : IsClosedImmersion (i.hom.scheme.left ≫ j.hom.scheme.left) := by
      rw [← Over.comp_left, ← scheme_comp, ← comp_hom, w, id_hom, scheme_id, Over.id_left]
      infer_instance
    exact IsClosedImmersion.of_comp _ j.hom.scheme.left
  rank x := by
    have e : j.hom.app _ (i.hom.app _ x) = x := congr($(w).hom.app _ x)
    rw [j.rel_dim n, e]



lemma codim_of_cross {I : Type} [Finite I] {C : I → Cut Y.space} {i : X ⟶ Y}
    (h : Cut.CutBy C i.hom) (hc : Cross C) : ClosedCodim i (Nat.card I) :=
  ⟨h.closed, fun x => (h.crossAt_iff x).mp (hc.atPt _)⟩

lemma codim_one_iff {c : Cut Y.space} {i : X ⟶ Y} (h : Cut.CutBy c.single i.hom) :
    ClosedCodim i 1 ↔ c.Regular := by
  constructor
  · intro g
    constructor
    intro k _ e y hy
    obtain ⟨x,rfl⟩ := (h.range y).mpr (fun _ => hy)
    have hx := (h.crossAt_iff x).mpr (by simpa [rank] using g.rank x)
    exact (Cut.single_at ..).mp hx hy
  · intro g
    simpa using codim_of_cross h (Cut.single_cross.mpr g)

lemma complement_cut {c : Cut Y.space} {i : X ⟶ Y} (h : Cut.CutBy c.single i.hom) :
    Complement i (Y.basicι c) where
  closed := h.closed
  opened := inferInstance
  field y := by
    rw [h.range]
    exact (realizes_incl (X := Y) c.basic inferInstance).range y |>.trans <|
      (c.field y).trans (not_congr ⟨fun h _ => h, fun h => h ()⟩)

lemma zero_codim (X : QP R) (c : Cut X.space) (h : c.Regular) :
    ClosedCodim (X.zeroι c h) 1 := (codim_one_iff (Cut.cutBy_ι c)).mpr h

lemma zero_complement (X : QP R) (c : Cut X.space) (h : c.Regular) :
    Complement (X.zeroι c h) (X.basicι c) := complement_cut (Cut.cutBy_ι c)


lemma Hom.injective_tangent (i : X ⟶ Y) [Mono i.hom.scheme.left] (x : X.space.pt a) :
    Function.Injective (i.hom.tangent x) := fun _ _ h =>
  Split.ext (i.hom.app_injective_of_mono _ (congrArg Split.val h))

lemma Hom.rank_le (i : X ⟶ Y) [Mono i.hom.scheme.left] (x : X.space.pt e) :
    X.rank x ≤ Y.rank (i.hom.app _ x) := by
  have := Y.space.tangent_finite_local (i.hom.app _ x)
  exact LinearMap.finrank_le_finrank_of_injective (i.injective_tangent x)

lemma Hom.bijective_tangent (i : X ⟶ Y) [Mono i.hom.scheme.left] {x : X.space.pt e}
    (h : X.rank x = Y.rank (i.hom.app _ x)) : Function.Bijective (i.hom.tangent x) := by
  have := X.space.tangent_finite_local x
  have := Y.space.tangent_finite_local (i.hom.app _ x)
  exact ⟨i.injective_tangent x,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (i.injective_tangent x)⟩

lemma ClosedCodim.open_zero {i : X ⟶ Y} (h : ClosedCodim i 0) :
    IsOpenImmersion i.hom.scheme.left := by
  have := h.closed
  have : Etale i.hom.scheme.left :=
    i.hom.etale_iff_tangent.mpr (fun x => i.bijective_tangent (by rw [h.rank,add_zero]))
  exact IsOpenImmersion.of_flat_of_mono _

end QP

lemma Boundary.codim (D : Boundary X) : QP.ClosedCodim D.meetι (Nat.card D.I) :=
  QP.codim_of_cross D.cutBy D.cross

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
