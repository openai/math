module
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.Henkin.Realize
import OAI.NumberTheory.BSD.Cat.Henkin.Strict

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage}

namespace Admission
variable (A : Admission C)

/-- Additive category of admissible families. -/
@[implicit_reducible]
def seed : AddSeed where
  Obj := {X // A.adm X}
  nonempty := ⟨⟨fun _ => 0, A.adm_zero (fun _ => inferInstance)⟩⟩
  Hom X Y := ∀ i, X.1 i ⟶ₒ Y.1 i
  id X i := (X.1 i).id
  comp g f i := g i ∘ₒ f i
  prod X Y := ⟨fun i => X.1 i ×ₒ Y.1 i, A.adm_prod X.2 Y.2⟩
  fst X Y i := (X.1 i).fst (Y.1 i)
  snd X Y i := (X.1 i).snd (Y.1 i)
  inl X Y i := (X.1 i).inl (Y.1 i)
  inr X Y i := (X.1 i).inr (Y.1 i)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  add_comp _ _ _ := rfl
  comp_add g f f' := funext fun i => (C i).toAddSeed.comp_add (g i) (f i) (f' i)
  fst_inl _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  snd_inr _ _ := rfl
  total X Y := funext fun i => (C i).toAddSeed.total (X.1 i) (Y.1 i)

def seedIso (X Y : A.seed.Obj) (e : ∀ i, X.1 i ≅ₒ Y.1 i) :
    A.seed.Iso X Y where
  hom i := (e i).hom
  inv i := (e i).symm.hom
  hom_inv := funext fun i => (e i).toSeed.hom_inv
  inv_hom := funext fun i => (e i).toSeed.inv_hom

theorem essSmall [Small.{1} ι] [∀ i, (C i).Bounded] : A.seed.EssSmall := by
  choose I W g using fun i => Bounded.skeleton (C := C i)
  let J := {a : ∀ i, I i // A.adm (fun i => W i (a i))}
  let b : Shrink.{1} J ≃ J := (equivShrink J).symm
  let V (j : J) : A.seed.Obj := ⟨_, j.property⟩
  refine ⟨_, (fun j => V (b j)), fun X => ?_⟩
  choose a ha using fun i => g i (X.1 i)
  let e i := (ha i).some
  let j : J := ⟨a, A.adm_iso X.2 e⟩
  refine ⟨b.symm j, ?_⟩
  beta_reduce
  rw [b.apply_symm_apply]
  exact ⟨A.seedIso X (V j) e⟩

@[implicit_reducible]
def transport (M : A.seed.Model D) : Transport C D where
  toAdmission := A
  obj h := M.obj ⟨_, h⟩
  map h k f := M.map (X := ⟨_, h⟩) (Y := ⟨_, k⟩) f
  map_id h := M.map_id ⟨_, h⟩
  map_add h k f g := M.map_add (X := ⟨_, h⟩) (Y := ⟨_, k⟩) f g
  map_comp h k d g f := M.map_comp (X := ⟨_, h⟩) (Y := ⟨_, k⟩) (Z := ⟨_, d⟩) g f

end Admission

namespace Transport.Construction

open HeckeWeil.AR Filter
open scoped Topology

variable (C)

/-- Parameters for a rank ultraproduct. -/
structure Setup (C : ι → Stage) where
  u : Ultrafilter ι
  s : ι → ℝ
  pos (i : ι) : 0 < s i

namespace Setup
variable {C} (p : Setup C)
variable {X Y : ∀ i, (C i).Obj}

def admission : Admission C where
  adm X := ∃ r : ℝ, ∀ᶠ i in (p.u : Filter ι), p.s i * (X i).vol ≤ r
  adm_prod := by
    rintro X Y ⟨r, hr⟩ ⟨t, ht⟩
    refine ⟨r+t, (hr.and ht).mono fun i h => ?_⟩
    rw [vol_prod, mul_add]
    exact add_le_add h.1 h.2
  adm_zero h := ⟨0, .of_forall fun i => by rw [vol_eq_zero_of_subsingleton (h i), mul_zero]⟩
  adm_iso := by
    rintro X Y ⟨r, hr⟩ e
    exact ⟨r, hr.mono fun i h => by rwa [← (e i).vol_eq]⟩

lemma adm_of_le (h : p.admission.adm X) (hle : ∀ i, (Y i).vol ≤ (X i).vol) :
    p.admission.adm Y := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.mono fun i hi => (mul_le_mul_of_nonneg_left (hle i) (p.pos i).le).trans hi⟩

lemma adm_sub (h : p.admission.adm X) (U : ∀ i, (X i).Cut) :
    p.admission.adm fun i => (U i).sub :=
  p.adm_of_le h fun i => by rw [Cut.vol_sub]; exact (U i).len_le_vol

lemma adm_quot (h : p.admission.adm X) (U : ∀ i, (X i).Cut) :
    p.admission.adm fun i => (U i).quot :=
  p.adm_of_le h fun i => by rw [Cut.vol_quot]; exact sub_le_self _ (U i).len_nonneg

abbrev seed := p.admission.seed

@[ext] structure Pred (X : p.seed.Obj) where
  atIndex (i : ι) : (X.1 i).Cut

variable {p} {X Y : p.seed.Obj}

namespace Pred

instance : LE (p.Pred X) where
  le U V := Tendsto (fun i => p.s i * gap (U.atIndex i) (V.atIndex i)) p.u (𝓝 0)

lemma tendsto {U V : p.Pred X} (h : U ≤ V) :
    Tendsto (fun i => p.s i * gap (U.atIndex i) (V.atIndex i)) p.u (𝓝 0) := h

lemma le_of_le {U V : p.Pred X} (h : ∀ i, U.atIndex i ≤ V.atIndex i) :
    U ≤ V := by
  refine tendsto_const_nhds.congr (fun i => ?_)
  rw [gap_of_le (h i), mul_zero]

lemma le_of_add {U V A B E F : p.Pred X} (h : A ≤ B) (k : E ≤ F)
    (b : ∀ i, gap (U.atIndex i) (V.atIndex i) ≤ gap (A.atIndex i) (B.atIndex i) +
      gap (E.atIndex i) (F.atIndex i)) : U ≤ V := by
  have t := (tendsto h).add (tendsto k)
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · exact fun i => mul_nonneg (p.pos i).le (gap_nonneg ..)
  · intro i
    beta_reduce
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (b i) (p.pos i).le

instance : Preorder (p.Pred X) where
  le_refl _ := le_of_le fun _ => le_rfl
  le_trans _ _ _ h k := le_of_add h k fun _ => gap_triangle ..

instance : BoundedOrder (p.Pred X) where
  top := ⟨fun _ => ⊤⟩
  le_top _ := le_of_le fun _ => le_top
  bot := ⟨fun _ => ⊥⟩
  bot_le _ := le_of_le fun _ => bot_le

instance : Min (p.Pred X) := ⟨fun U V => ⟨fun i => U.atIndex i ⊓ V.atIndex i⟩⟩

lemma le_inf {U V W : p.Pred X} : U ≤ V ⊓ W ↔ U ≤ V ∧ U ≤ W := by
  refine ⟨fun h => ⟨h.trans (le_of_le fun _ => inf_le_left),
    h.trans (le_of_le fun _ => inf_le_right)⟩, fun ⟨h, k⟩ => le_of_add h k fun i => ?_⟩
  simpa only [inf_idem] using!
    gap_inf_le (U.atIndex i) (U.atIndex i) (V.atIndex i) (W.atIndex i)

lemma exists_wt (U : p.Pred X) :
    ∃ t : ℝ, Tendsto (fun i => p.s i * len (U.atIndex i)) p.u (𝓝 t) := by
  obtain ⟨r, hr⟩ := X.2
  let v := p.u.map (fun i => p.s i * len (U.atIndex i))
  have h : (v : Filter ℝ) ≤ 𝓟 (Set.Icc 0 r) := by
    apply le_principal_iff.mpr
    exact hr.mono fun i hi => ⟨mul_nonneg (p.pos i).le (U.atIndex i).len_nonneg,
      (mul_le_mul_of_nonneg_left (U.atIndex i).len_le_vol (p.pos i).le).trans hi⟩
  obtain ⟨t, _, ht⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc v h
  exact ⟨t, ht⟩

def wt (U : p.Pred X) : ℝ := U.exists_wt.choose

lemma tendsto_wt (U : p.Pred X) :
    Tendsto (fun i => p.s i * len (U.atIndex i)) p.u (𝓝 U.wt) := U.exists_wt.choose_spec

lemma le_iff {U V : p.Pred X} : U ≤ V ↔ U.wt = (U ⊓ V).wt := by
  have t : Tendsto (fun i => p.s i * gap (U.atIndex i) (V.atIndex i)) p.u
      (𝓝 (U.wt - (U ⊓ V).wt)) :=
    (U.tendsto_wt.sub (U ⊓ V).tendsto_wt).congr (fun i => by rw [gap, mul_sub]; rfl)
  rw [← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique t (tendsto h), fun h => by rw [h] at t; exact t⟩

lemma wt_mono {U V : p.Pred X} (h : U ≤ V) : U.wt ≤ V.wt := by
  rw [le_iff.mp h]
  exact le_of_tendsto_of_tendsto' (U ⊓ V).tendsto_wt V.tendsto_wt fun i =>
    mul_le_mul_of_nonneg_left (len_mono inf_le_right) (p.pos i).le

lemma strict {U V : p.Pred X} (h : U ≤ V) (e : U.wt = V.wt) : V ≤ U := by
  have c : V ⊓ U = U ⊓ V := Pred.ext (funext fun _ => inf_comm ..)
  rw [le_iff, c, ← e]
  exact le_iff.mp h

lemma wt_bot : (⊥ : p.Pred X).wt = 0 :=
  tendsto_nhds_unique (tendsto_wt _)
    (tendsto_const_nhds.congr fun i => by
      change 0 = p.s i * len (⊥ : (X.1 i).Cut)
      rw [Cut.len_bot, mul_zero])

def push (f : p.seed.Hom X Y) (U : p.Pred X) : p.Pred Y :=
  ⟨fun i => (f i).map (U.atIndex i)⟩

def pull (f : p.seed.Hom X Y) (V : p.Pred Y) : p.Pred X :=
  ⟨fun i => (f i).comap (V.atIndex i)⟩

lemma gc (f : p.seed.Hom X Y) : GaloisConnection (push f) (pull f) := by
  intro U V
  change Tendsto (fun i => p.s i * gap ((f i).map (U.atIndex i)) (V.atIndex i)) _ _ ↔ _
  simp only [Hom.gap_map]
  rfl

lemma wt_push (f : p.seed.Hom X Y) (U : p.Pred X) :
    (push f U).wt + (U ⊓ pull f ⊥).wt = U.wt := by
  refine tendsto_nhds_unique ((tendsto_wt _).add (tendsto_wt _)) (U.tendsto_wt.congr fun i => ?_)
  rw [← mul_add]
  congr 1
  change _ = len ((f i).map (U.atIndex i)) + len (U.atIndex i ⊓ (f i).ker)
  rw [Hom.len_map, gap, sub_add_cancel]

instance [Small.{1} ι] : Small.{1} (p.Pred X) :=
  small_of_surjective (f := Pred.mk) (fun U => ⟨U.atIndex, rfl⟩)

end Pred

variable (p)

/-- The doctrine defined by negligible gaps. -/
@[implicit_reducible]
def doctrine : Doctrine p.seed where
  Cut := p.Pred
  le_inf := Pred.le_inf
  pull := Pred.pull
  push := Pred.push
  gc := Pred.gc
  pull_id _ _ := Iff.rfl
  pull_comp _ _ _ _ := Iff.rfl
  pull_zero _ V := Pred.le_of_le fun i _ _ => (V.atIndex i).zero_mem
  pull_sub f g V := Pred.le_of_le fun i x h =>
    (V.atIndex i).sub_mem (x := f i x) (y := g i x) h.1 h.2
  wt := Pred.wt
  wt_mono := fun h => Pred.wt_mono h
  wt_bot _ := Pred.wt_bot
  wt_push := Pred.wt_push

lemma strict : p.doctrine.Strict := fun _ _ _ => Pred.strict

lemma small [Small.{1} ι] : p.doctrine.Small := by
  intro X
  change Small (Antisymmetrization (p.Pred X) (· ≤ ·))
  exact small_of_surjective Quotient.mk_surjective

/-! ### Realizations give ultraproducts -/

variable (R : p.doctrine.Realization D)

def transport : Transport C D :=
  p.admission.transport R.toModel

lemma cut_range (f : p.seed.Hom X Y) :
    R.cut (X := Y) ⟨fun i => (f i).range⟩ = (R.map f).range := by
  rw [← Hom.map_top, ← R.cut_top (X := X), ← R.cut_push]
  rfl

lemma cut_ker (f : p.seed.Hom X Y) :
    R.cut (X := X) ⟨fun i => (f i).ker⟩ = (R.map f).ker := by
  rw [← Hom.comap_bot, ← R.cut_bot (X := Y), ← R.cut_pull]
  rfl

lemma map_exact {Z : p.seed.Obj} (f : p.seed.Hom X Y) (g : p.seed.Hom Y Z)
    (h : ∀ i, (f i).range = (g i).ker) :
    (R.map f).range = (R.map g).ker := by
  rw [← p.cut_range, ← p.cut_ker, funext h]

instance : (p.transport R).Exact where
  adm_sub := p.adm_sub
  adm_quot := p.adm_quot
  map_exact h k d := p.map_exact R (X := ⟨_, h⟩) (Y := ⟨_, k⟩) (Z := ⟨_, d⟩)

lemma cut_eq (X : p.seed.Obj) (U : ∀ i, (X.1 i).Cut) :
    (p.transport R).cut X.2 U = R.cut (X := X) ⟨U⟩ := by
  let Y : p.seed.Obj := ⟨_, p.adm_sub X.2 U⟩
  let f : p.seed.Hom Y X := fun i => (U i).incl
  change (R.map f).range = _
  have h : (fun i => (f i).range) = U := funext fun i => (U i).range_incl
  rw [← p.cut_range, h]

lemma cut_surj {X : ∀ i, (C i).Obj} {x : D.Obj} (l : (p.transport R).Link X x) :
    Function.Surjective l.cut := by
  intro a
  obtain ⟨⟨U⟩, h⟩ := R.surj ⟨X, l.adm⟩ (l.iso.hom.comap a)
  have k := (p.cut_eq R ⟨X, l.adm⟩ U).trans h
  exact ⟨U, (congrArg l.iso.hom.map k).trans
    (Hom.map_comap_of_surjective l.iso.surjective a)⟩

lemma lift (x : D.Obj) : ∃ X, Nonempty ((p.transport R).Link X x) := by
  obtain ⟨X, a, b, _, ⟨e⟩⟩ := R.gen x
  let l : (p.transport R).Link X.1 (R.obj X) := (p.transport R).root X.2
  obtain ⟨U, hU⟩ := p.cut_surj R l a
  obtain ⟨V, hV⟩ := p.cut_surj R l b
  exact ⟨_, ⟨(l.interval hU hV).relink e⟩⟩

lemma strict_seed (X : p.seed.Obj) {a b : (R.obj X).Cut} (h : a < b) :
    len a < len b := by
  obtain ⟨U, rfl⟩ := R.surj X a
  obtain ⟨V, rfl⟩ := R.surj X b
  refine (len_mono h.le).lt_of_ne fun k => h.not_ge (R.cut_le.mpr ?_)
  rw [R.len_cut, R.len_cut] at k
  exact p.strict (R.cut_le.mp h.le) k

include R in
lemma strict_stage : D.Strict := by
  constructor
  intro x
  constructor
  intro a b h
  obtain ⟨X, ⟨l⟩⟩ := p.lift R x
  let e := l.iso.symm
  rw [← Hom.len_map_of_injective e.injective a, ← Hom.len_map_of_injective e.injective b]
  apply p.strict_seed R ⟨X, l.adm⟩
  refine (e.hom.map_mono h.le).lt_of_not_ge fun k => h.not_ge ?_
  rwa [e.hom.gc, Hom.comap_map_of_injective e.injective] at k

lemma tendsto (X : p.seed.Obj) :
    Tendsto (fun i => p.s i * (X.1 i).vol) p.u (𝓝 (R.obj X).vol) := by
  rw [R.vol_obj]
  exact Pred.tendsto_wt (⊤ : p.Pred X)

lemma ultra : (p.transport R).Ultra p.u p.s where
  scale_pos := p.pos
  tendsto_vol l := by rw [← l.iso.vol_eq]; exact p.tendsto R ⟨_, l.adm⟩
  strict := p.strict_stage R
  adm h := h
  lift := p.lift R
  cut_surj := p.cut_surj R

end Transport.Construction.Setup

namespace Transport

variable [Small.{1} ι] (C) [∀ i, (C i).Bounded]

/-- Existence of a rank ultraproduct (with rescaling). -/
public theorem exists_ultra_scaled (u : Ultrafilter ι) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    ∃ D : Stage, D.Bounded ∧ D.Generic ∧
      ∃ (P : Transport C D) (_ : P.Exact), P.Ultra u s := by
  let p : Construction.Setup C := ⟨u, s, hs⟩
  obtain ⟨D, hb, hg, ⟨R⟩⟩ := p.doctrine.realize
    (p.doctrine.regular_of_strict p.strict) p.admission.essSmall p.small
  exact ⟨D, hb, hg, p.transport R, inferInstance, p.ultra R⟩

/-- Existence of a rank ultraproduct. -/
public theorem exists_ultra (u : Ultrafilter ι) :
    ∃ D : Stage, D.Bounded ∧ D.Generic ∧
      ∃ (P : Transport C D) (_ : P.Exact), P.Ultra u :=
  exists_ultra_scaled C u (fun _ => zero_lt_one)

end ShaFiniteness.Stage.Transport
