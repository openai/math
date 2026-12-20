module
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Links of places across arithmetic functors

A bare place link asks for transport of the twists on bundles,
keeping the link of the generic fibers fixed. To verify this,
it suffices to choose *one* partner bundle and link per bundle in source.
Similarly for the spec compatibility of extended places.
These tests conveniently give the composition properties.

For reductions, we use the explicit links `h.red` supplied at definitions.
We provide composition laws, naturality, etc. here.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} {F : Map A A'} {F' : Map A' A''}
  {B D : A.Bundle} {B' D' : A'.Bundle}

private theorem rel_of_fiber {l : F.Link B B'} {m : F.Link D D'}
    {f : B ⟶ᵦ D} {g : B' ⟶ᵦ D'}
    (h : l.fiber.relHom m.fiber f.fiber g.fiber) :
    l.relHom m f g := by
  have e : l.map m f = g := Bundle.Hom.ext_fiber h
  rw [← e]
  exact l.rel_map m f

variable {v : A.BarePlace} {w : A'.BarePlace} {u : A''.BarePlace}

/-! ## Testing bare links -/

/-- Constructor: we deduce the ideal clause via bundle covers. -/
theorem barePlaceLink_of_twist (F : Map A A') (v : A.BarePlace) (w : A'.BarePlace)
    (n_eq : w.n = v.n)
    (twist : ∀ t {B B'} (l : F.Link B B'),
      ∃ l' : F.Link (v.tw t B) (w.tw t B'), l'.fiber = l.fiber) :
    F.BarePlaceLink v w := by
  refine ⟨n_eq, twist, fun t X x k => ?_⟩
  obtain ⟨Y, hY, f, hf⟩ := A.exists_cover X
  let B := Bundle.mkObj A Y hY
  let B' := F.bundle B
  let l : F.Link B B' := F.root B
  let s := -(max t 0)
  have hs : s ≤ 0 := neg_nonpos.mpr (le_max_right _ _)
  obtain ⟨l', hl⟩ := twist s l
  have h : l'.relHom l (v.enterHom hs B) (w.enterHom hs B') := by
    apply rel_of_fiber
    rw [hl]
    exact l.fiber.rel_id
  have hy : l.obj.relCut (v.ideal t B.obj) (w.ideal t B'.obj) := h.obj.range
  have r := l.obj.rel_map k f
  rw [← v.map_ideal t hf, ← w.map_ideal t (r.surjective hf)]
  exact r.map hy

theorem barePlaceLink_of_test (F : Map A A') (v : A.BarePlace) (w : A'.BarePlace)
    (n_eq : w.n = v.n)
    (test : ∀ t B, ∃ (B' : A'.Bundle) (l : F.Link B B') (l' : F.Link (v.tw t B) (w.tw t B')),
      l'.fiber = l.fiber) :
    F.BarePlaceLink v w := by
  apply F.barePlaceLink_of_twist v w n_eq
  intro t B B' l
  obtain ⟨D', m, m', hm⟩ := test t B
  refine ⟨m'.relink (w.twIso t (m.change l)), ?_⟩
  change m'.fiber.relink (m.fiber.change l.fiber) = l.fiber
  rw [hm, AddFun.Link.relink_change]

namespace BarePlaceLink

theorem id (v : A.BarePlace) : (Map.id A).BarePlaceLink v v :=
  (Map.id A).barePlaceLink_of_test _ _ rfl (fun t B => ⟨B, .id B, .id (v.tw t B), rfl⟩)

theorem comp (h' : F'.BarePlaceLink w u) (h : F.BarePlaceLink v w) :
    (F'.comp F).BarePlaceLink v u :=
  (F'.comp F).barePlaceLink_of_test _ _ (h'.n_eq.trans h.n_eq) fun t B =>
    let l := F.root B
    let m := F'.root (F.bundle B)
    ⟨_, m.comp l, (m.tw h' t).comp (l.tw h t), rfl⟩

/-! ## Arrows -/

variable (h : F.BarePlaceLink v w)

theorem twHom (t) {l : F.Link B B'} {m : F.Link D D'} {f : B ⟶ᵦ D} {g : B' ⟶ᵦ D'}
    (r : l.relHom m f g) :
    (l.tw h t).relHom (m.tw h t) (v.twHom t f) (w.twHom t g) :=
  rel_of_fiber r.fiber

theorem enterHom {t : ℝ} (ht : t ≤ 0) (l : F.Link B B') :
    (l.tw h t).relHom l (v.enterHom ht B) (w.enterHom ht B') :=
  rel_of_fiber l.fiber.rel_id

variable {X Y : A.C.Obj} {x y : A'.C.Obj}

theorem red_map (t) {l : F.C.Link X x} {m : F.C.Link Y y}
    {f : X ⟶ₒ Y} {g : x ⟶ₒ y} (r : l.relHom m f g) :
    (h.red t l).relHom (h.red t m) ((v.red t).map f) ((w.red t).map g) :=
  (h.proj t l).cancel_right (w.proj_surjective t x) ((h.proj t m).comp r)

theorem shorter {s t : ℝ} (hst : s ≤ t) (l : F.C.Link X x) :
    (h.red t l).relHom (h.red s l) (v.shorter hst X) (w.shorter hst x) :=
  (h.proj t l).cancel_right (w.proj_surjective t x) (h.proj s l)

theorem red_cut (t) {l : F.C.Link X x} {U : X.Cut} {U' : x.Cut} (r : l.relCut U U') :
    (h.red t l).relCut ((v.red t).cut U) ((w.red t).cut U') := by
  rw [BarePlace.red_cut, BarePlace.red_cut]
  exact (h.proj t l).map r

theorem sp (t) (l : F.Link B B') {U : B.Cut} {U' : B'.Cut}
    (hu : B.Good U) (r : l.fiber.relCut U U') :
    (l.red h t).relCut (v.sp t B U) (w.sp t B' U') := by
  let m := F.root (B.sub U hu)
  let f := B.incl U hu
  let f' := m.map l f
  have rf : m.relHom l f f' := m.rel_map l f
  let q := B.proj U hu
  let n := F.root (B.quot U hu)
  let q' := l.map n q
  have rq : l.relHom n q q' := l.rel_map n q
  have ex : f.obj.Exact q.obj := (B.sat U).short.exact
  have hs := f'.isStrict_of_exact (rf.obj.exact rq.obj ex)
  have e : f.fiber.range = U := U.range_incl
  have e' : f'.fiber.range = U' := rf.fiber.range.congr_eq r e
  calc
    _ = (l.red h t).cut ((v.red t).map f.obj).range := rfl
    _ = ((w.red t).map f'.obj).range := (h.red_map t rf.obj).range
    _ = w.sp t B' U' := by rw [← w.sp_range t f' hs, e']

include h in
theorem killed (t) (l : F.C.Link X x) (hx : v.Killed t X) : w.Killed t x :=
  (h.ideal t l).congr_eq l.rel_bot hx

include h in
theorem isLocal (l : F.C.Link X x) (hx : v.IsLocal X) : w.IsLocal x := by
  obtain ⟨t, hX⟩ := hx
  exact (h.killed t l hX).isLocal

/-! ## Coherence -/

theorem red_unique (t) (l : F.C.Link X x)
    (m : F.C.Link ((v.red t).obj X) ((w.red t).obj x))
    (hm : l.relHom m (v.proj t X) (w.proj t x)) :
    h.red t l = m :=
  AddFun.Link.eq_of_rel_id ((h.proj t l).cancel_right (w.proj_surjective _ _) hm)

theorem red_id (v : A.BarePlace) (t) (X : A.C.Obj) :
    (id v).red t (.id X) = .id _ :=
  (id v).red_unique t _ _ (AddFun.Link.id_map _)

theorem red_comp (h' : F'.BarePlaceLink w u) (h : F.BarePlaceLink v w)
    (t) {a : A''.C.Obj} (m : F'.C.Link x a) (l : F.C.Link X x) :
    (h'.comp h).red t (m.comp l) = (h'.red t m).comp (h.red t l) :=
  (h'.comp h).red_unique t _ _ ((h.proj t l).trans (h'.proj t m))

theorem tw_unique (t) (l : F.Link B B')
    (m : F.Link (v.tw t B) (w.tw t B')) (hm : m.fiber = l.fiber) :
    l.tw h t = m := by
  have r : (l.tw h t).relHom m (v.tw t B).id (w.tw t B').id := by
    apply rel_of_fiber
    rw [hm]; exact l.fiber.rel_id
  exact Link.ext (AddFun.Link.eq_of_rel_id r.obj)

theorem tw_id (v : A.BarePlace) (t) (B : A.Bundle) :
    (Link.id B).tw (id v) t = .id _ :=
  (id v).tw_unique t _ _ rfl

theorem tw_comp (h' : F'.BarePlaceLink w u) (h : F.BarePlaceLink v w)
    (t) {B'' : A''.Bundle} (m : F'.Link B' B'') (l : F.Link B B') :
    (m.comp l).tw (h'.comp h) t = (m.tw h' t).comp (l.tw h t) :=
  (h'.comp h).tw_unique t _ _ rfl

end BarePlaceLink

/-! ## Testing place links -/

section
variable [A.Tensor] [A'.Tensor] [A''.Tensor]

theorem placeLink_of_test (F : Map A A') (v : A.Place) (w : A'.Place)
    (h : F.BarePlaceLink v w)
    (test : ∀ t B (U : B.Cut), ∃ (B' : A'.Bundle) (l : F.Link B B') (U' : B'.Cut),
      l.fiber.relCut U U' ∧ (l.red h t).relCut (v.spec t B U) (w.spec t B' U')) :
    F.PlaceLink v w := by
  refine ⟨h, fun t B B' l U U' r => ?_⟩
  obtain ⟨D', m, V', rv, rs⟩ := test t B U
  let e := m.change l
  have E : e.fiber.hom.map V' = U' := by
    rw [← r.eq, ← rv.eq]
    exact m.fiber.change_cut l.fiber U
  rw [← E, w.spec_map_iso]
  have p := (h.red_map t (m.rel_change l).obj.hom).map rs
  erw [Iso.refl_hom, AddFun.map_id, Hom.id_map] at p
  exact p

namespace PlaceLink

variable {v : A.Place} {w : A'.Place} {u : A''.Place}

theorem id (v : A.Place) : (Map.id A).PlaceLink v v := by
  apply (Map.id A).placeLink_of_test v v (.id v.toBarePlace)
  intro t B U
  refine ⟨B, .id B, U, AddFun.Link.id_cut _, ?_⟩
  change ((BarePlaceLink.id v.toBarePlace).red t (.id _)).relCut _ _
  rw [BarePlaceLink.red_id]
  exact AddFun.Link.id_cut _

theorem comp (h' : F'.PlaceLink w u) (h : F.PlaceLink v w) :
    (F'.comp F).PlaceLink v u := by
  apply (F'.comp F).placeLink_of_test v u (h'.bare.comp h.bare)
  intro t B U
  let l := F.root B
  let m := F'.root (F.bundle B)
  have r := l.fiber.rel_cut U
  have s := m.fiber.rel_cut (l.fiber.cut U)
  refine ⟨_, m.comp l, _, r.trans s, ?_⟩
  change ((h'.bare.comp h.bare).red t (m.obj.comp l.obj)).relCut _ _
  rw [BarePlaceLink.red_comp h'.bare h.bare]
  exact (h.spec t l r).trans (h'.spec t m s)

end PlaceLink
end

end OAI.NumberTheory.BSD.AC.Map
