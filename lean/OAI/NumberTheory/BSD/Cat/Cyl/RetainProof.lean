module
public import OAI.NumberTheory.BSD.Cat.Cyl.Retain
public import OAI.NumberTheory.BSD.Cat.Cyl.API
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.Cyl.Gen
import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic
import OAI.NumberTheory.BSD.Cat.Retain
import OAI.NumberTheory.BSD.Cat.SeedBounded
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Proof of retained tensor reconstruction

The retained additive category has generators `N` and a comparison
to the ambient category; on the generators, subobjects correspond
exactly to retained cuts. In particular old cuts have representatives.
So we can lift the transport of cuts along the action to transport
between `M` and `N`. Hence an exact functor extending from
`M` to `N`, and a natural comparison isomorphism.

Next we can dispense with the original `N`. Work instead with
the new generators given directly by this exact functor. On them,
lift ambient cylinders and use cylinder reconstruction; vanishing
discrepancy gives the required rank property. Finally the exact
functor picks up a monoidal structure by the generator API.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat.Ambient
open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {S : AddSeed.{2,1}} {G : Stage} [G.Tensor] {M : S.Model G}
variable {A : Ambient M} {ret : ∀ x, (A.obj x).Cut → Prop} {D : Stage}
variable {x y : S.Obj}

/-- Presentation of retained cuts over a choice of generators. -/
structure Display (A : Ambient M) (ret : ∀ x, (A.obj x).Cut → Prop)
    (N : S.Model D) (R : AddFun D A.H) where
  gen : N.Generates
  link (x : S.Obj) : R.Link (N.obj x) (A.obj x)
  rel {x y : S.Obj} (f : x ⟶ₚ y) :
    (link x).relHom (link y) (N.map f) (A.model.map f)
  ret_iff (x : S.Obj) (U : (A.obj x).Cut) : ret x U ↔ ∃ P, (link x).cut P = U

/-- A comparison covering all objects in the old stage. -/
structure Lift (A : Ambient M) (ret : ∀ x, (A.obj x).Cut → Prop)
    (J : AddFun G D) (R : AddFun D A.H) where
  gen : (M.post J).Generates
  link (X : G.Obj) : R.Link (J.obj X) (A.act.obj X)
  rel {X Y : G.Obj} (f : X ⟶ₒ Y) :
    (link X).relHom (link Y) (J.map f) (A.act.map f)
  ret_iff (x : S.Obj) (U : (A.obj x).Cut) : ret x U ↔ ∃ P, (link (M.obj x)).cut P = U

variable {R : AddFun D A.H} {N : S.Model D} {J : AddFun G D}

namespace Lift
variable (p : Lift A ret J R)

def display : Display A ret (M.post J) R where
  gen := p.gen
  link x := p.link (M.obj x)
  rel f := p.rel (M.map f)
  ret_iff := p.ret_iff

theorem cut [R.Exact] {X : G.Obj} (U : X.Cut) :
    (p.link X).cut (J.cut U) = A.act.cut U :=
  (p.rel U.incl).range.eq

include p in
theorem vol [R.Vol] (hb : A.b.vol = 1) : J.Vol :=
  ⟨fun X => by rw [← (p.link X).vol, A.vol_act, hb, one_mul]⟩
end Lift

namespace Display
variable (p : Display A ret N R)

def pickCut {U : (A.obj x).Cut} (h : ret x U) : (N.obj x).Cut :=
  ((p.ret_iff x U).mp h).choose

theorem cut_pick {U : (A.obj x).Cut} (h : ret x U) :
    (p.link x).cut (p.pickCut h) = U :=
  ((p.ret_iff x U).mp h).choose_spec

theorem retained (P : (N.obj x).Cut) : ret x ((p.link x).cut P) :=
  (p.ret_iff ..).mpr ⟨P,rfl⟩

theorem cut_map [R.Exact] (f : x ⟶ₚ y) (P : (N.obj x).Cut) :
    (p.link y).cut ((N.map f).map P) = (A.model.map f).map ((p.link x).cut P) :=
  (p.rel f).map ((p.link x).rel_cut P)

theorem cut_comap [R.Exact] (f : x ⟶ₚ y) (Q : (N.obj y).Cut) :
    (p.link x).cut ((N.map f).comap Q) = (A.model.map f).comap ((p.link y).cut Q) :=
  (p.rel f).comap ((p.link y).rel_cut Q)

/-! ## Lifting the old stage -/

/-- Transport along the action, lifted to representatives. -/
def transport [S.Tensor] [M.Monoidal] [R.Exact] [R.Faithful]
    (h : A.IsRetained ret) : M.Transport N where
  map U := p.pickCut (h.old U)
  bot x := (p.link x).injective_cut (by rw [cut_pick, old_bot, AddFun.Link.cut_bot])
  top x := (p.link x).injective_cut (by rw [cut_pick, old_top, AddFun.Link.cut_top])
  inf U V := (p.link _).injective_cut (by
    rw [cut_pick, old_inf, AddFun.Link.cut_inf, cut_pick, cut_pick])
  sup U V := (p.link _).injective_cut (by
    rw [cut_pick, old_sup, AddFun.Link.cut_sup, cut_pick, cut_pick])
  image f U := (p.link _).injective_cut (by rw [cut_pick, cut_map, cut_pick, old_map]; rfl)
  pre f V := (p.link _).injective_cut (by rw [cut_pick, cut_comap, cut_pick, old_comap]; rfl)

include p in
theorem gen_post (E : M.Extension N) : (M.post E.F).Generates := by
  apply AddSeed.Model.generates_of_span
  intro X
  obtain ⟨x,Z,i,f,hi,hf⟩ := p.gen.span X
  let e := (E.link x).iso.symm
  exact ⟨x,Z,e.hom ∘ₒ i,f,e.injective.comp hi,hf⟩

def seedIso (E : M.Extension N) : (M.post (R.comp E.F)).NatIso (M.post A.act) where
  app x := ((p.link x).comp (E.link x)).iso
  naturality f := ((E.rel f).trans (p.rel f)).comm

def ofIso [R.Exact] (E : M.Extension N) (t : (R.comp E.F).NatIso A.act)
    (ht : ∀ x, t.app (M.obj x) = (p.seedIso E).app x) : Lift A ret E.F R where
  gen := p.gen_post E
  link X := ⟨t.app X⟩
  rel f := (AddFun.Link.relHom_iff ..).mpr (t.naturality f)
  ret_iff x U := by
    let l : R.Link (E.F.obj (M.obj x)) (A.obj x) := ⟨t.app (M.obj x)⟩
    have he : l.relHom (p.link x) (E.link x).iso.hom (A.obj x).id := by
      apply (AddFun.Link.relHom_iff ..).mpr
      change _ = _ ∘ₒ (t.app (M.obj x)).hom
      rw [ht]
      rfl
    have hh P : (p.link x).cut ((E.link x).iso.hom.map P) = l.cut P :=
      (he.map (l.rel_cut P)).eq.trans (Hom.id_map _)
    change ret x U ↔ ∃ P, l.cut P = U
    constructor
    · intro h
      obtain ⟨Q,hQ⟩ := (p.ret_iff x U).mp h
      refine ⟨(E.link x).iso.symm.hom.map Q, ?_⟩
      rw [← hh, Iso.hom_symm_map, hQ]
    · rintro ⟨P,rfl⟩
      rw [← hh]
      exact p.retained _

include p in
theorem lift_exists [Generators] [S.Tensor] [M.Monoidal] [R.Exact] [R.Faithful]
    (gen : M.Generates) (h : A.IsRetained ret) :
    ∃ J : AddFun G D, J.Exact ∧ Nonempty (Lift A ret J R) := by
  obtain ⟨E,hE,he⟩ := (p.transport h).extend gen
  obtain ⟨t,ht⟩ := M.extend_natIso (R.comp E.F) A.act
    (.inr ⟨gen, inferInstance, inferInstance⟩) (p.seedIso E) (.inr fun x U => by
      change ((p.link x).comp (E.link x)).cut U = A.old U
      rw [AddFun.Link.comp_cut, (he x U).eq]
      exact p.cut_pick (h.old U))
  exact ⟨E.F,hE, ⟨p.ofIso E t ht⟩⟩

/-! ## Cylinders on the presentation -/

variable [S.Tensor] [M.Monoidal] (h : A.IsRetained ret)

def right (y : S.Obj) {x : S.Obj} (U : (N.obj x).Cut) : (N.obj (x ⊗ₚ y)).Cut :=
  p.pickCut (h.right y (p.retained U))

theorem cut_right (y : S.Obj) (U : (N.obj x).Cut) :
    (p.link (x ⊗ₚ y)).cut (p.right h y U) = A.right y ((p.link x).cut U) :=
  p.cut_pick (h.right y (p.retained U))

def cyl [G.TensorVol] [R.Exact] [R.Vol] [R.Faithful]
    (indep : A.Independent ret) (hb : A.b.vol = 1) : N.Cyl where
  right := p.right h
  bot y x := by
    apply (p.link _).injective_cut
    rw [cut_right, AddFun.Link.cut_bot, AddFun.Link.cut_bot, right_bot]
  top y x := by
    apply (p.link _).injective_cut
    rw [cut_right, AddFun.Link.cut_top, AddFun.Link.cut_top, right_top]
  inf y _ U V := by
    apply (p.link _).injective_cut
    rw [cut_right, AddFun.Link.cut_inf, right_inf, AddFun.Link.cut_inf, cut_right, cut_right]
  pre y _ _ f U := by
    apply (p.link _).injective_cut
    rw [cut_right, cut_comap, cut_comap, cut_right, right_comap_model]
  natural g _ U := by
    rw [← (p.link _).cut_le_cut, cut_map, cut_right, cut_right]
    exact A.model_map_right_le ..
  assoc y z _ U := by
    apply (p.link _).injective_cut
    rw [cut_map, cut_right, cut_right, cut_right, right_assoc]
  right_unit U := by
    apply (p.link _).injective_cut
    rw [cut_map, cut_right, right_unit]
  vol_unit := by
    rw [← (p.link S.unit).vol, A.vol_obj, hb, one_mul, M.unitIso.vol_eq, TensorVol.vol_unit]
  rectangle := fun {x y} U V => by
    rw [← (p.link (x ⊗ₚ y)).len_cut, ← (p.link x).len_cut U, ← (p.link y).len_cut V,
      AddFun.Link.cut_inf, cut_map, cut_right, cut_right]
    exact sub_eq_zero.mp (indep (p.retained U) (p.retained V))

structure Compatible [D.Tensor] [N.Monoidal] : Prop where
  right (y : S.Obj) {x : S.Obj} (U : (N.obj x).Cut) :
    (p.link (x ⊗ₚ y)).cut (N.rightCut y U) = A.right y ((p.link x).cut U)
  left (x : S.Obj) {y : S.Obj} (V : (N.obj y).Cut) :
    (p.link (x ⊗ₚ y)).cut (N.leftCut x V) = A.left x ((p.link y).cut V)

include h in
theorem tensor_exists [Cylinders] [G.TensorVol] [D.Strict] [R.Exact] [R.Vol] [R.Faithful]
    (indep : A.Independent ret) (hb : A.b.vol = 1) :
    ∃ (_ : D.Tensor) (_ : N.Monoidal), D.TensorFlat ∧ D.TensorVol ∧ p.Compatible := by
  obtain ⟨t,m,hf,hv,he⟩ := (p.cyl h indep hb).reconstruct p.gen
  refine ⟨t,m,hf,hv,⟨fun y _ U => ?_,fun x _ V => ?_⟩⟩
  · rw [he.right]
    exact p.cut_right h ..
  · rw [he.left, AddSeed.Model.Cyl.left, cut_map, Ambient.left, ← p.cut_right h]
    rfl

end Display

variable [S.Tensor] [M.Monoidal]

namespace Lift

@[implicit_reducible] def taut (J : AddFun G D) : M.Extension (M.post J) where
  F := J
  link x := J.root (M.obj x)
  rel f := J.root_rel_map (M.map f)

section
variable [D.Tensor] [(M.post J).Monoidal]

theorem cyl [R.Exact] [R.Faithful] (p : Lift A ret J R) (hc : p.display.Compatible) :
    (taut (M := M) J).Cyl := by
  intro y x U
  change (J.root _).cut _ = (M.post J).rightCut y ((J.root _).cut U)
  rw [AddFun.root_cut, AddFun.root_cut]
  apply (p.display.link _).injective_cut
  rw [hc.right]
  exact (p.cut _).trans ((A.right_old y U).symm.trans (congrArg _ (p.cut U).symm))

theorem monoidal_exists [Generators] [G.TensorFlat] [D.TensorFlat]
    [J.Exact] [R.Exact] [R.Faithful]
    (p : Lift A ret J R) (gen : M.Generates) (hc : p.display.Compatible) :
    ∃ _ : J.Monoidal, ∀ x y, postIso M J x y = (M.post J).tensIso x y := by
  let E := taut (M := M) J
  let : E.F.Exact := ‹J.Exact›
  obtain ⟨m,hm⟩ := E.monoidal_exists
    (.inr ⟨gen, inferInstance, inferInstance, inferInstance⟩) (.inr (p.cyl hc))
  let : J.Monoidal := m
  refine ⟨m,fun x y => Iso.ext_hom ?_⟩
  have e := (hm.tens x y).hom.comm
  rw [AddFun.Link.tens_iso_hom] at e
  change ((J.obj (M.obj x)).id ⊗ₕ (J.obj (M.obj y)).id ∘ₒ (J.tensIso _ _).hom) ∘ₒ
    J.map (M.tensIso x y).hom = _ at e
  rw [id_tens_id] at e
  exact e

end

theorem finish [Generators] [Cylinders] [G.TensorVol] [G.TensorFlat]
    [D.Full] [D.Bounded] [J.Exact] [R.Exact] [R.Vol] [R.Faithful]
    (p : Lift A ret J R) (gen : M.Generates) (hb : A.b.vol = 1)
    (h : A.IsRetained ret) (indep : A.Independent ret) :
    Nonempty (A.Reconstruction ret) := by
  obtain ⟨t,m,hf,hv,hc⟩ := p.display.tensor_exists h indep hb
  obtain ⟨mj,he⟩ := p.monoidal_exists gen hc
  exact ⟨{
    D := D
    J := J
    volJ := p.vol hb
    gen := p.gen
    R := R
    α := p.link
    natural := p.rel
    cut := p.cut
    ret_iff := p.ret_iff
    right := fun y _ U => by rw [he]; exact hc.right y U
    left := fun x _ V => by rw [he]; exact hc.left x V
  }⟩
end Lift

/-! ## Instantiate with the retained stage -/

def retention (h : A.IsRetained ret) : A.model.Retain where
  ok := ret
  top x := by rw [← A.old_top]; exact h.old _
  bot x := by rw [← A.old_bot]; exact h.old _
  inf := h.inf
  map := h.map
  comap := h.comap

def display (r : A.model.Retain) : Display A r.ok r.model r.forget where
  gen := r.generates
  link x := r.forget.root (r.model.obj x)
  rel f := r.forget.root_rel_map (r.model.map f)
  ret_iff x U := by
    have h (P : (r.model.obj x).Cut) :
        (r.forget.root (r.model.obj x)).cut P = r.cut P :=
      (r.forget.root_cut P).trans (r.forget_cut P)
    exact (r.ok_iff U).trans (exists_congr fun P => by rw [h P])

theorem retained [Generators] [Cylinders] [G.TensorVol] [G.TensorFlat]
    (small : S.EssSmall) (gen : M.Generates) (hb : A.b.vol = 1)
    (r : A.model.Retain) (h : A.IsRetained r.ok) (indep : A.Independent r.ok) :
    Nonempty (A.Reconstruction r.ok) := by
  have := r.full h.closed
  have := r.bounded small
  have : r.forget.Vol := ⟨fun _ => rfl⟩
  obtain ⟨J,hJ,⟨p⟩⟩ := (display r).lift_exists gen h
  exact p.finish gen hb h indep

end OAI.NumberTheory.BSD.Cat.Ambient

namespace OAI.NumberTheory.BSD.Cat

public theorem retainedTensors [Generators] [Cylinders] : RetainedTensors where
  reconstruct _ small gen hb _ h indep :=
    Ambient.retained small gen hb (Ambient.retention h) h indep

end OAI.NumberTheory.BSD.Cat
