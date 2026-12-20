module

public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
import OAI.NumberTheory.BSD.Cat.Henkin.Realize

/-!
# Abelian envelope of an additive regular category

Use actual mono subobjects in the generator category as predicates.
Images are supplied by factorization, regularity by stability of
covers. Apply doctrine realization. Show fullness by testing the
graph of any arrow between the realized generators: the graph itself
is a realized predicate and projects isomorphically to the first
factor, giving a section in the generator category.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Regular

variable {S : AddSeed} (R : S.Regular) {A B X Y Z : S.Obj}

/-! ## Mono subobjects -/

structure Pred (R : S.Regular) (X : S.Obj) where
  src : S.Obj
  m : src ⟶ₚ X
  mono : S.Mono m

namespace Pred

variable {R}

def has (U : R.Pred X) (x : A ⟶ₚ X) : Prop :=
  ∃ t, U.m ∘ₚ t = x

theorem self (U : R.Pred X) : U.has U.m := ⟨_, S.comp_id _⟩

theorem pre {U : R.Pred X} {x : A ⟶ₚ X} (h : U.has x) (t : B ⟶ₚ A) :
    U.has (x ∘ₚ t) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨_, (S.assoc ..).symm⟩

theorem zero (U : R.Pred X) : U.has (0 : A ⟶ₚ X) :=
  ⟨_, S.comp_zero _⟩

theorem sub {U : R.Pred X} {x y : A ⟶ₚ X} (hx : U.has x) (hy : U.has y) :
    U.has (x - y) := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  exact ⟨_, S.comp_sub ..⟩

local instance order : Preorder (R.Pred X) where
  le U V := V.has U.m
  le_refl := self
  le_trans := by
    rintro U V W ⟨t,h⟩ k
    exact h ▸ pre k t

theorem le_def {U V : R.Pred X} : U ≤ V ↔ V.has U.m := Iff.rfl

def wt (U : R.Pred X) := R.wt U.src

theorem wt_mono : Monotone (wt (R := R) (X := X)) := by
  rintro U V ⟨t,h⟩
  apply R.mono_wt (i := t)
  intro Z g f e
  apply U.mono
  rw [← h, S.assoc, S.assoc, e]

def comp (U : R.Pred X) (V : R.Pred U.src) : R.Pred X where
  src := V.src
  m := U.m ∘ₚ V.m
  mono := by
    intro Z f g h
    rw [S.assoc, S.assoc] at h
    exact V.mono (U.mono h)

theorem has_comp (U : R.Pred X) (V : R.Pred U.src) (x : A ⟶ₚ X) :
    (U.comp V).has x ↔ ∃ t, V.has t ∧ U.m ∘ₚ t = x := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨t,rfl⟩,(S.assoc ..).symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,S.assoc ..⟩

theorem exists_bot (R : S.Regular) (X) : ∃ U : R.Pred X, U.m = 0 := by
  obtain ⟨K,i,hi⟩ := R.exists_kernel (S.id X)
  exact ⟨⟨K,i,hi.mono⟩, (S.id_comp i).symm.trans hi.zero⟩

local instance bounds : BoundedOrder (R.Pred X) where
  top := ⟨X, S.id X, fun _ _ _ h => by simpa using h⟩
  le_top U := ⟨_, S.id_comp U.m⟩
  bot := (exists_bot R X).choose
  bot_le U := le_def.mpr (by rw [(exists_bot R X).choose_spec]; exact U.zero)

theorem bot_m : (⊥ : R.Pred X).m = 0 := (exists_bot R X).choose_spec

theorem has_bot (R : S.Regular) (x : A ⟶ₚ X) :
    (⊥ : R.Pred X).has x ↔ x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [bot_m, S.zero_comp]
  · rintro rfl; exact zero _

theorem desc {U : R.Pred X} {x : A ⟶ₚ X} {e : B ⟶ₚ A}
    (he : R.cover e) (h : U.has (x ∘ₚ e)) : U.has x := by
  obtain ⟨t,k⟩ := h
  obtain ⟨K,i,hi⟩ := R.exists_kernel e
  have z : t ∘ₚ i = 0 := by
    apply U.mono
    rw [← S.assoc, k, S.assoc, hi.zero, S.comp_zero, S.comp_zero]
  obtain ⟨s,rfl⟩ := R.desc_of_cover t hi he z
  exact ⟨s,R.epi_of_cover he ((S.assoc ..).trans k)⟩

/-! ### Images -/

theorem image_exists (R : S.Regular) (x : A ⟶ₚ X) :
    ∃ U : R.Pred X, ∃ e, R.cover e ∧ U.m ∘ₚ e = x := by
  obtain ⟨Z,e,m,he,hm,h⟩ := R.exists_factor x
  exact ⟨⟨Z,m,hm⟩,e,he,h⟩

def image (R : S.Regular) (x : A ⟶ₚ X) := (image_exists R x).choose

theorem factor (R : S.Regular) (x : A ⟶ₚ X) :
    ∃ e, R.cover e ∧ (image R x).m ∘ₚ e = x := (image_exists R x).choose_spec

theorem image_le (x : A ⟶ₚ X) (U : R.Pred X) :
    image R x ≤ U ↔ U.has x := by
  obtain ⟨e,he,h⟩ := factor R x
  exact ⟨fun k => h ▸ pre k e, fun k => desc he (by rw [h]; exact k)⟩

def push (f : X ⟶ₚ Y) (U : R.Pred X) := image R (f ∘ₚ U.m)

theorem push_le (f : X ⟶ₚ Y) (U : R.Pred X) (V : R.Pred Y) :
    push f U ≤ V ↔ V.has (f ∘ₚ U.m) := image_le _ _

/-! ### Preimages -/

theorem pull_exists (f : X ⟶ₚ Y) (V : R.Pred Y) :
    ∃ U : R.Pred X, ∀ ⦃A : S.Obj⦄ (x : A ⟶ₚ X), U.has x ↔ V.has (f ∘ₚ x) := by
  let p := S.fst X V.src
  let q := S.snd X V.src
  obtain ⟨K,i,hi⟩ := R.exists_kernel (f ∘ₚ p - V.m ∘ₚ q)
  have z := hi.zero
  rw [S.sub_comp, S.assoc, S.assoc, sub_eq_zero] at z
  let U := image R (p ∘ₚ i)
  obtain ⟨e,he,h⟩ := factor R (p ∘ₚ i)
  have a : V.has (f ∘ₚ U.m) := desc he (by
    rw [S.assoc, h]
    exact ⟨_,z.symm⟩)
  refine ⟨U, fun _ x => ?_⟩
  constructor
  · rintro ⟨t,rfl⟩
    rw [← S.assoc]
    exact pre a t
  · rintro ⟨t,k⟩
    obtain ⟨w,hw⟩ := hi.lift (S.pair x t) (by
      rw [S.sub_comp, S.assoc, S.assoc, S.fst_pair, S.snd_pair, k, sub_self])
    exact ⟨e ∘ₚ w, by rw [← S.assoc, h, S.assoc, hw, S.fst_pair]⟩

def pull (f : X ⟶ₚ Y) (V : R.Pred Y) := (pull_exists f V).choose

theorem has_pull (f : X ⟶ₚ Y) (V : R.Pred Y) (x : A ⟶ₚ X) :
    (pull f V).has x ↔ V.has (f ∘ₚ x) :=
  (pull_exists f V).choose_spec x

theorem gc (f : X ⟶ₚ Y) :
    GaloisConnection (push (R := R) f) (pull f) :=
  fun U V => (push_le ..).trans (has_pull f V U.m).symm

theorem push_image_le (f : X ⟶ₚ Y) (x : A ⟶ₚ X) (V : R.Pred Y) :
    push f (image R x) ≤ V ↔ V.has (f ∘ₚ x) := by
  rw [gc, image_le, has_pull]

local instance min : Min (R.Pred X) :=
  ⟨fun U V => U.comp (pull U.m V)⟩

theorem has_inf (U V : R.Pred X) (x : A ⟶ₚ X) :
    (U ⊓ V).has x ↔ U.has x ∧ V.has x := by
  rw [show U ⊓ V = U.comp (pull U.m V) from rfl, has_comp]
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨⟨t,rfl⟩,(has_pull ..).mp h⟩
  · rintro ⟨⟨t,rfl⟩,h⟩
    exact ⟨t,(has_pull ..).mpr h,rfl⟩

theorem wt_push (f : X ⟶ₚ Y) (U : R.Pred X) :
    wt (push f U) + wt (U ⊓ pull f ⊥) = wt U := by
  obtain ⟨e,he,h⟩ := factor R (f ∘ₚ U.m)
  let V := push f U
  let K := pull U.m (pull (R := R) f ⊥)
  have k {A : S.Obj} (x : A ⟶ₚ U.src) :
      K.has x ↔ e ∘ₚ x = 0 := by
    unfold K
    rw [has_pull, has_pull, has_bot, ← S.assoc, ← congrArg (· ∘ₚ x) h, S.assoc]
    exact ⟨fun hx => V.mono (hx.trans (S.comp_zero _).symm),
      fun hx => by rw [hx, S.comp_zero]⟩
  have hk : S.Kernel K.m e := ⟨K.mono, (k _).mp K.self, fun x => (k x).mpr⟩
  rw [add_comm]
  exact R.wt_cover hk he

theorem wt_bot (R : S.Regular) (X : S.Obj) : wt (⊥ : R.Pred X) = 0 := by
  let U : R.Pred X := ⊥
  have same (V : R.Pred X) (h : V ≤ ⊥) : wt V = wt U :=
    le_antisymm (wt_mono h) (wt_mono bot_le)
  have l : push (S.id X) U ≤ ⊥ := (gc ..).mpr bot_le
  have r : U ⊓ pull (S.id X) ⊥ ≤ ⊥ := ((has_inf ..).mp (self _)).1
  have h := wt_push (S.id X) U
  rw [same _ l, same _ r, add_eq_left] at h
  exact h

/-! ### The subobject doctrine -/

@[implicit_reducible] def doctrine (R : S.Regular) : Doctrine S where
  Cut := R.Pred
  le_inf := has_inf _ _ _
  pull := pull
  push := push
  gc := gc
  pull_id U V := by rw [le_def, has_pull, S.id_comp]; rfl
  pull_comp g f U W := by rw [le_def, le_def, has_pull, has_pull, has_pull, S.assoc]
  pull_zero U V := by rw [le_def, has_pull, S.zero_comp]; exact V.zero
  pull_sub f g V := by
    rw [le_def, has_pull, S.sub_comp]
    have h := (has_inf ..).mp (self (pull f V ⊓ pull g V))
    exact sub ((has_pull ..).mp h.1) ((has_pull ..).mp h.2)
  wt := wt
  wt_mono := fun h => wt_mono h
  wt_bot := wt_bot R
  wt_push := wt_push

set_option backward.isDefEq.respectTransparency false in
theorem witness (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z)
    (U : R.Pred X) (V : R.Pred Y) (h : push f U ≤ push g V) :
    ∃ W : R.Pred (S.prod X Y),
      U ≤ push (S.fst X Y) W ∧ push (S.fst X Y) W ≤ U ∧
      push (S.snd X Y) W ≤ V ∧ push (f ∘ₚ S.fst X Y - g ∘ₚ S.snd X Y) W ≤ ⊥ := by
  obtain ⟨t,ht⟩ := (push_le ..).mp h
  obtain ⟨e,he,eq⟩ := factor R (g ∘ₚ V.m)
  obtain ⟨T,q,p,hp,k⟩ := R.stable_cover t he
  let z := S.pair (U.m ∘ₚ p) (V.m ∘ₚ q)
  have l : S.fst X Y ∘ₚ z = U.m ∘ₚ p := S.fst_pair ..
  have r : S.snd X Y ∘ₚ z = V.m ∘ₚ q := S.snd_pair ..
  refine ⟨image R z, desc hp ?_, ?_, ?_, ?_⟩
  · rw [← l]
    exact (push_image_le ..).mp le_rfl
  · rw [push_image_le, l]; exact ⟨_,rfl⟩
  · rw [push_image_le, r]; exact ⟨_,rfl⟩
  · rw [push_image_le, has_bot, S.sub_comp, sub_eq_zero, S.assoc, S.assoc,
      l, r, ← S.assoc, ← ht, S.assoc, k, ← S.assoc]
    exact (congrArg (· ∘ₚ q) eq).trans (S.assoc ..)

theorem regular : (doctrine R).Regular :=
  fun f g U V h => witness f g U V h

theorem small (hs : S.EssSmall) (hh : ∀ X Y, Small.{1} (S.Hom X Y)) :
    (doctrine R).Small := by
  intro X
  obtain ⟨I,A,ha⟩ := hs
  let a := toAntisymmetrization (α := R.Pred X) (· ≤ ·)
  let f (t : Σ i, A i ⟶ₚ X) := a (image R t.2)
  apply small_of_surjective (f := f)
  intro V
  induction V using Antisymmetrization.ind with
  | _ U =>
    obtain ⟨i,⟨e⟩⟩ := ha U.src
    let m := U.m ∘ₚ e.inv
    refine ⟨⟨i,m⟩, le_antisymm ?_ ?_⟩
    · exact (image_le m U).mpr ⟨_,rfl⟩
    · change (image R m).has U.m
      have h : (image R m).has (m ∘ₚ e.hom) :=
        pre ((image_le ..).mp le_rfl) _
      rwa [show m ∘ₚ e.hom = U.m from e.comp_inv_hom U.m] at h

/-! ## Analysis of realized generators -/

open Function
open Stage.Obj (Cut)
open Stage.Obj.Hom

variable {C : Stage} (M : (doctrine R).Realization C)

theorem range_le (x : A ⟶ₚ X) (U : R.Pred X) :
    (M.map x).range ≤ M.cut U ↔ U.has x := by
  rw [← (M.map x).map_top, ← M.cut_top, ← M.cut_push, M.cut_le]
  exact (push_le x ⊤ U).trans (by
    change U.has (x ∘ₚ S.id A) ↔ _
    rw [S.comp_id])

theorem faithful : M.toModel.Faithful := by
  intro X Y f g h
  rw [← sub_eq_zero, ← has_bot R, ← range_le M, M.cut_bot, M.toModel.map_sub, h, sub_self]
  exact map_le.mpr (fun _ _ => Cut.zero_mem _)

theorem range_eq (U : R.Pred X) : (M.map U.m).range = M.cut U := by
  apply eq_of_forall_ge_iff
  intro V
  obtain ⟨W,rfl⟩ := M.surj X V
  exact (range_le M U.m W).trans M.cut_le.symm

theorem exists_mono (U : (M.obj X).Cut) :
    ∃ (Y : S.Obj) (i : Y ⟶ₚ X), S.Mono i ∧ (M.map i).range = U := by
  obtain ⟨V,rfl⟩ := M.surj X U
  exact ⟨_,_,mono V,range_eq M V⟩

theorem cut_ker (f : X ⟶ₚ Y) (U : R.Pred X) :
    M.cut U ≤ (M.map f).ker ↔ f ∘ₚ U.m = 0 := by
  rw [← (M.map f).comap_bot, ← M.cut_bot, ← M.cut_pull, M.cut_le]
  exact (has_pull f ⊥ U.m).trans (has_bot R _)

theorem injective {f : X ⟶ₚ Y} (hf : S.Mono f) :
    Injective (M.map f) := by
  rw [← ker_eq_bot, ← le_bot_iff]
  obtain ⟨U,h⟩ := M.surj X (M.map f).ker
  rw [← h, ← M.cut_bot, M.cut_le]
  exact (has_bot R (m U)).mpr (hf (((cut_ker M f U).mp h.le).trans (S.comp_zero _).symm))

theorem kernel {i : A ⟶ₚ X} {f : X ⟶ₚ Y} (hi : S.Kernel i f) :
    (M.map i).range = (M.map f).ker := by
  let U : R.Pred X := ⟨A,i,hi.mono⟩
  refine (range_eq M U).trans (le_antisymm ((cut_ker M f U).mpr hi.zero) ?_)
  obtain ⟨V,h⟩ := M.surj X (M.map f).ker
  rw [← h, M.cut_le]
  exact hi.lift _ ((cut_ker M f V).mp h.le)

theorem surj_of_cover {e : X ⟶ₚ Y} (he : R.cover e) :
    Surjective (M.map e) := by
  rw [← range_eq_top, ← top_le_iff]
  obtain ⟨U,h⟩ := M.surj Y (M.map e).range
  rw [← h, ← M.cut_top, M.cut_le]
  apply desc (x := S.id Y) (U := U) he
  rw [S.id_comp, ← range_le M]
  exact h.ge

theorem covers : M.toModel.Covers := by
  intro Z
  obtain ⟨X,D,N,_,⟨e⟩⟩ := M.gen Z
  obtain ⟨Y,i,_,hi⟩ := exists_mono M N
  let p := (M.map i).restrict N hi.le
  have hp : Surjective p := by
    intro x
    obtain ⟨y,h⟩ := mem_range.mp (hi.ge (N.incl_mem x))
    exact ⟨y, N.incl_injective h⟩
  exact ⟨Y,e.hom.comp ((D.cls N).comp p),
    e.surjective.comp ((D.cls_surjective N).comp hp)⟩

theorem split (f : X ⟶ₚ Y) (h : Bijective (M.map f)) : ∃ g, f ∘ₚ g = S.id Y := by
  have hf : S.Mono f := by
    intro Z g k e
    apply faithful M
    have a := congrArg M.map e
    rw [M.map_comp, M.map_comp] at a
    exact Stage.Obj.Hom.ext (fun x => h.1 (DFunLike.congr_fun a x))
  let U : R.Pred Y := ⟨X,f,hf⟩
  apply (range_le M (S.id Y) U).mp
  rw [← range_eq M U, range_eq_top.mpr h.2]
  exact le_top

/-- Fullness by the graph test. -/
theorem full : M.toModel.Full := by
  intro X Y f
  let e := M.toModel.prodIso X Y
  obtain ⟨Z,i,hi,h⟩ := exists_mono M (e.hom.comap f.graph)
  let p := S.fst X Y ∘ₚ i
  let q := S.snd X Y ∘ₚ i
  have pair (z) : e (M.map i z) = (M.map p z, M.map q z) := by
    unfold p q
    rw [M.map_comp, M.map_comp]
    rfl
  have eq (z) : f (M.map p z) = M.map q z := by
    have m : e (M.map i z) ∈ f.graph := h.le ((M.map i).range_mem z)
    rw [pair] at m; exact m

  have hp : Bijective (M.map p) := by
    constructor
    · intro a b k
      apply injective M hi
      apply e.injective
      rw [pair, pair, ← eq, ← eq, k]
    · intro x
      obtain ⟨y,hy⟩ := e.surjective (x,f x)
      obtain ⟨z,rfl⟩ := mem_range.mp (h.ge (x := y) (by
        change e y ∈ f.graph; rw [hy]; rfl))
      rw [pair] at hy
      exact ⟨z,congrArg Prod.fst hy⟩

  obtain ⟨s,hs⟩ := split M p hp
  refine ⟨q ∘ₚ s, Stage.Obj.Hom.ext (fun x => ?_)⟩
  rw [M.map_comp, (M.map q).comp_apply, ← eq, ← (M.map p).comp_apply, ← M.map_comp, hs, M.map_id]
  rfl

def toEnvelope : R.Envelope C where
  toModel := M.toModel
  full := full M
  faithful := faithful M
  mono := injective M
  cut := exists_mono M
  kernel := kernel M
  surj := surj_of_cover M
  vol _ := M.vol_obj
  covers := covers M
  gen := M.gen

end Pred

/-- Abelian envelope generated by quotients. -/
public theorem envelope (hs : S.EssSmall)
    (hh : ∀ X Y, Small.{1} (S.Hom X Y)) :
    ∃ C : Stage, C.Bounded ∧ C.Generic ∧ Nonempty (R.Envelope C) := by
  obtain ⟨C,b,g,⟨M⟩⟩ :=
    (Pred.doctrine R).realize Pred.regular hs (Pred.small hs hh)
  exact ⟨C,b,g,⟨Pred.toEnvelope M⟩⟩

end OAI.NumberTheory.ShaFiniteness.AddSeed.Regular
