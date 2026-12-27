module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
## Exactness and colimits

We show the coefficient functor preserves all colimits directly:
`S.group q M` is copower-like, i.e., represents additive families
indexed by `M` of morphisms out of `S.group q ℤ`.

Preservation of monos follows by checking the kernel on labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.Stone.Privacy

universe u
variable {P : Probe.{u}} {B : P.Stone}
variable (S q : B.Privacy) (M : Type u) [AddCommGroup M]

/- Present the group by readable labels. -/

@[instance_reducible] def raw : P.PreAb where
  val U := S.readGroup M U
  res a x := ⟨B.pull a x.val,read.pull x.property a⟩
  res_id _ := Subtype.ext (B.pull_id _)
  res_comp _ _ _ := Subtype.ext (B.pull_comp ..)
  res_add _ _ _ := rfl

def rawKernel : (S.raw M).Kernel where
  sub U := (q.readGroup M U).comap (S.readGroup M U).subtype
  res a _ hx := read.pull hx a
  quiet hu _ := q.read_quiet hu _

variable {M} {N : Type u} [AddCommGroup N] {Y : P.RAb}
variable {U V : P.C}

@[simp]
theorem raw_res_val (a : V ⟶ U) (x : S.raw M U) :
    ((S.raw M).res a x).val = B.pull a x.val := rfl

def gcls (x : S.raw M U) : (S.group q M : P.RAb) U :=
  ((Subobject.part_apply ..).mp (q.cls_group x.property)).choose

@[simp]
theorem arrow_gcls (x : S.raw M U) :
    (S.group q M).arrow (S.gcls q x) = q.cls x.val :=
  ((Subobject.part_apply ..).mp (q.cls_group x.property)).choose_spec

def rawπ (M : Type u) [AddCommGroup M] :
    PreAb.Hom (S.raw M) (S.group q M : P.RAb).toPreAb where
  app := S.gcls q
  natural a x := by
    rw [← RAb.app_eq_iff (S.group q M).arrow]
    rw [← PreAb.Hom.natural, arrow_gcls, arrow_gcls, raw_res_val, res_cls]
  app_add x y := by
    rw [← RAb.app_eq_iff (S.group q M).arrow]
    rw [PreAb.Hom.app_add, arrow_gcls, arrow_gcls, arrow_gcls, ← map_add]; rfl

@[simp]
theorem arrow_rawπ (x : S.raw M U) :
    (S.group q M).arrow (S.rawπ q M x) = q.cls x.val :=
  S.arrow_gcls q x

@[simp]
theorem rawπ_eq_zero (x : S.raw M U) : S.rawπ q M x = 0 ↔ q.read x.val := by
  rw [← RAb.app_eq_iff (S.group q M).arrow]
  simp

theorem isProjection_rawπ (M : Type u) [AddCommGroup M] :
    (S.rawKernel q M).IsProjection (S.rawπ q M) where
  surj := by
    intro U z
    apply ((group_apply _).mp ((S.group q M).arrow_part z)).mono
    rintro V a ⟨x,hx,he⟩
    refine ⟨⟨x,hx⟩, RAb.injective (S.group q M).arrow ?_⟩
    dsimp only
    rw [arrow_rawπ, ← PreAb.Hom.natural]
    exact he
  kills _ x hx := (S.rawπ_eq_zero q x).mpr hx
  reflects _ x hx := Loc.pure fun a => ((S.rawπ_eq_zero q x).mp hx).pull a

def relabelRaw (f : M → N) (x : S.raw M U) : S.raw N U :=
  ⟨x.val.map f, read.map x.property f⟩

@[simp] theorem relabelRaw_val (f : M → N) (x : S.raw M U) :
    (S.relabelRaw f x).val = x.val.map f := rfl

@[simp]
theorem groupMap_rawπ (φ : M →+ N) (x : S.raw M U) :
    S.groupMap q φ (S.rawπ q M x) = S.rawπ q N (S.relabelRaw φ x) := by
  rw [← RAb.app_eq_iff (S.group q N).arrow]
  rw [← RAb.comp_apply, groupMap_arrow, RAb.comp_apply, arrow_rawπ, arrow_rawπ, push_cls,
    relabelRaw_val]

namespace Integral

/-! Interpolation -/

open Classical

variable {S q}

private def eval (u : B.X U) : S.raw M U →+ M where
  toFun x := x.val u
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem raw_ext {x y : S.raw M U} (h : ∀ u, eval u x = eval u y) : x = y :=
  Subtype.ext (LocallyConstant.ext h)


abbrev Z := ULift.{u} ℤ

private def mult (m : M) : Z →+ M where
  toFun k := k.down • m
  map_zero' := zero_zsmul _
  map_add' _ _ := add_smul ..

private def letters (x : S.raw M U) : Finset M := x.val.range_finite.toFinset

private theorem letter_mem (x : S.raw M U) (u) : eval u x ∈ letters x :=
  (x.val.range_finite.mem_toFinset).mpr ⟨_,rfl⟩

private def tag (x : S.raw M U) (m : M) : S.raw Z U :=
  S.relabelRaw (fun a => if m = a then ⟨1⟩ else 0) x

private theorem eval_tag (u) (x : S.raw M U) (m : M) :
    eval u (tag x m) = if m = eval u x then ⟨1⟩ else 0 := rfl

private theorem expand (x : S.raw M U) :
    ∑ m ∈ letters x, S.relabelRaw (mult m) (tag x m) = x := by
  refine raw_ext fun u => ?_
  rw [map_sum, Finset.sum_eq_single_of_mem _ (letter_mem x u)]
  · change mult (eval u x) (eval u (tag x (eval u x))) = _
    rw [eval_tag, _root_.ite_eq_left rfl]
    exact one_smul ℤ _
  · intro m _ h
    change mult m (eval u (tag x m)) = _
    rw [eval_tag, _root_.ite_eq_right h, map_zero]

private theorem tag_zero (x : S.raw M U) {m} (hm : m ∉ letters x) : tag x m = 0 :=
  raw_ext fun u => by
    rw [eval_tag, map_zero, _root_.ite_eq_right]
    rintro rfl
    exact hm (letter_mem x u)

private theorem tag_map (x : S.raw N U) (f : N → M) (m : M) :
    tag (S.relabelRaw f x) m = ∑ a ∈ letters x with f a = m, tag x a := by
  refine raw_ext fun u => ?_
  rw [eval_tag, map_sum]
  simp only [eval_tag, Finset.sum_ite_eq', Finset.mem_filter, letter_mem, true_and]
  simp only [show eval u (S.relabelRaw f x) = f (eval u x) from rfl, eq_comm]

private theorem rawπ_sum {ι : Type*} (s : Finset ι) (x : ι → S.raw M U) :
    S.rawπ q M (∑ i ∈ s, x i) = ∑ i ∈ s, S.rawπ q M (x i) :=
  map_sum ((S.rawπ q M).appAdd U) x s

variable (φ : M →+ ((S.group q Z : P.RAb) ⟶ Y))

private def integral (x : S.raw M U) : Y U :=
  ∑ m ∈ letters x, φ m (S.rawπ q Z (tag x m))

private theorem integral_map (x : S.raw N U) (f : N → M) :
    integral φ (S.relabelRaw f x) =
      ∑ a ∈ letters x, φ (f a) (S.rawπ q Z (tag x a)) := by
  have hs : ∀ a ∈ letters x, f a ∈ letters (S.relabelRaw f x) := by
    intro a ha
    obtain ⟨u,rfl⟩ := x.val.range_finite.mem_toFinset.mp ha
    exact letter_mem (S.relabelRaw f x) u
  rw [integral, ← Finset.sum_fiberwise_of_maps_to hs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tag_map, rawπ_sum, RAb.apply_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

private theorem integral_res (x : S.raw M U) (a : V ⟶ U) :
    Y.res a (integral φ x) = integral φ ((S.raw M).res a x) := by
  let y := (S.raw M).res a x
  have hs : letters y ⊆ letters x := by
    intro m hm
    obtain ⟨u,rfl⟩ := y.val.range_finite.mem_toFinset.mp hm
    exact letter_mem x (B.fwd a u)
  have ht (m) : (S.raw Z).res a (tag x m) = tag y m := rfl
  simp only [integral, PreAb.res_sum, PreAb.Hom.natural, ht]
  exact (Finset.sum_subset hs (fun m _ hm => by rw [tag_zero y hm]; simp)).symm

private def integrator : PreAb.Hom (S.raw M) Y.toPreAb where
  app := integral φ
  natural a x := integral_res φ x a
  app_add x y := by
    let z : S.raw (M × M) _ :=
      ⟨B.pair x.val y.val,read.pair x.property y.property⟩
    change integral φ (S.relabelRaw (fun p => p.1 + p.2) z) =
      integral φ (S.relabelRaw Prod.fst z) + integral φ (S.relabelRaw Prod.snd z)
    simp only [integral_map, map_add, RAb.add_apply, Finset.sum_add_distrib]

private theorem kills : (S.rawKernel q M).Kills (integrator φ) := by
  intro U x hx
  refine Finset.sum_eq_zero fun m _ => ?_
  have : q.read (tag x m).val := read.map hx _
  rw [(S.rawπ_eq_zero q _).mpr this]
  simp

private def interp : (S.group q M : P.RAb) ⟶ Y :=
  (S.isProjection_rawπ q M).desc (integrator φ) (kills φ)

private theorem interp_raw (x : S.raw M U) :
    interp φ (S.rawπ q M x) = integral φ x :=
  (S.isProjection_rawπ q M).desc_apply _ (kills φ) x

private theorem rawπ_mult (k : Z) (x : S.raw Z U) :
    S.rawπ q Z (S.relabelRaw (mult k) x) = k.down • S.rawπ q Z x := by
  rw [← PreAb.Hom.app_zsmul]
  congr 1
  refine raw_ext fun u => ?_
  rw [map_zsmul]
  change (eval u x).down • k = _
  apply ULift.ext
  exact Int.mul_comm ..

private theorem interp_mult (m : M) :
    S.groupMap q (mult m) ≫ interp φ = φ m := by
  refine (S.isProjection_rawπ q Z).ext fun _ x => ?_
  rw [RAb.comp_apply, groupMap_rawπ, interp_raw, integral_map]
  conv_rhs => rw [← expand x, rawπ_sum, RAb.apply_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [rawπ_mult, PreAb.Hom.app_zsmul, show mult m k = k.down • m from rfl,
      map_zsmul, RAb.zsmul_apply]

private theorem interp_unique (f g : (S.group q M : P.RAb) ⟶ Y)
    (h : ∀ m, S.groupMap q (mult m) ≫ f = S.groupMap q (mult m) ≫ g) : f = g := by
  refine (S.isProjection_rawπ q M).ext fun _ x => ?_
  rw [← expand x, rawπ_sum, RAb.apply_sum, RAb.apply_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [← groupMap_rawπ, ← RAb.comp_apply, ← RAb.comp_apply, h]

private def restrict (f : (S.group q M : P.RAb) ⟶ Y) :
    M →+ ((S.group q Z : P.RAb) ⟶ Y) :=
  AddMonoidHom.mk' (fun m => S.groupMap q (mult m) ≫ f) fun x y => by
    have e : mult (x+y) = mult x + mult y := AddMonoidHom.ext fun _ => smul_add ..
    rw [e, groupMap_add, Preadditive.add_comp]

variable (S q)

private def homEquiv (M : AddCommGrpCat.{u}) (Y : P.RAb) :
    ((S.groupCoeff q).obj M ⟶ Y) ≃ (M ⟶ AddCommGrpCat.of ((S.group q Z : P.RAb) ⟶ Y)) where
  toFun f := AddCommGrpCat.ofHom (restrict f)
  invFun g := interp g.hom
  left_inv f := interp_unique _ _ fun m => interp_mult (restrict f) m
  right_inv g := AddCommGrpCat.ext fun m => interp_mult g.hom m

private theorem homEquiv_natural (X X' : AddCommGrpCat.{u}) (Y : P.RAb)
    (φ : X ⟶ X') (g : (S.groupCoeff q).obj X' ⟶ Y) :
    homEquiv S q X Y ((S.groupCoeff q).map φ ≫ g) = φ ≫ homEquiv S q X' Y g := by
  refine AddCommGrpCat.ext fun m => ?_
  change S.groupMap q (mult m) ≫ S.groupMap q φ.hom ≫ g =
    S.groupMap q (mult (φ.hom m)) ≫ g
  have e : φ.hom.comp (mult m) = mult (φ.hom m) :=
    AddMonoidHom.ext fun _ => map_zsmul φ.hom _ _
  rw [← Category.assoc, ← groupMap_comp, e]

instance : (S.groupCoeff q).IsLeftAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivRight _ (homEquiv_natural S q)⟩⟩

end Integral

instance : q.coeff.IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (asIso ((⊤ : B.Privacy).groupIncl q))

theorem mono_push {φ : M →+ N} (hφ : Function.Injective φ) : Mono (q.push φ) := by
  rw [RAb.mono_iff]
  intro U x y he
  rw [← sub_eq_zero]
  apply (⊤ : B.Privacy).push_zero_on_box (A := Set.univ) hφ.injOn
  · rw [box_top_univ]
    trivial
  · rw [PreAb.Hom.app_sub, sub_eq_zero]
    exact he

private theorem mono_groupIncl (X : AddCommGrpCat.{u}) : Mono ((S.groupIncl q).app X) := by
  change Mono (S.group q X).arrow
  infer_instance

instance : PreservesFiniteLimits (S.groupCoeff q) := by
  have : q.coeff.PreservesMonomorphisms :=
    ⟨fun f _ => q.mono_push ((AddCommGrpCat.mono_iff_injective f).mp ‹_›)⟩
  have := mono_groupIncl S q
  have := _root_.CategoryTheory.Functor.PreservesMonomorphisms.of_natTrans (S.groupIncl q)
  have := (S.groupCoeff q).preservesHomology_of_preservesMonos_and_cokernels
  exact (S.groupCoeff q).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteLimits q.coeff :=
  preservesFiniteLimits_of_natIso (asIso ((⊤ : B.Privacy).groupIncl q))

theorem epi_push {φ : M →+ N} (hφ : Function.Surjective φ) : Epi (q.push φ) := by
  have := (AddCommGrpCat.epi_iff_surjective (AddCommGrpCat.ofHom φ)).mpr hφ
  change Epi (q.coeff.map (AddCommGrpCat.ofHom φ))
  infer_instance

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
