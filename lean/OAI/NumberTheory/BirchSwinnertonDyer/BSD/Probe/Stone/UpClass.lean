module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.StarPart

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped NNReal

namespace BSD.Probe.Stone

universe u

variable {P : Probe.{u}} {B : P.Stone}
variable {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0} {U V : (P.upScale F w).C}

section

variable {A D E : Type*}

theorem Rep.const (a : A) :
    Rep (B := B) (U := U) (.const _ a) (fun _ => .const _ a) :=
  fun _ => Eventually.of_forall fun _ => rfl

theorem Rep.zipWith {x : (B.upScale F w).L U A} {y : ∀ i, B.L (U i) A}
    {x' : (B.upScale F w).L U D} {y' : ∀ i, B.L (U i) D}
    (h : Rep x y) (h' : Rep x' y') (f : A → D → E) :
    Rep ((B.upScale F w).zipWith f x x') (fun i => B.zipWith f (y i) (y' i)) :=
  fun u => ((h u).and (h' u)).mono fun _ hh => congrArg₂ f hh.1 hh.2

theorem exists_of_finite_set (y : ∀ i, B.L (U i) A) {S : Set A} (hs : S.Finite)
    (h : ∀ᶠ i in F, ∀ u, y i u ∈ S) :
    ∃ x : (B.upScale F w).L U A, Rep x y := by
  obtain ⟨i,hi⟩ := h.exists
  have : Nonempty S := ⟨_,hi Classical.ofNonempty⟩
  let : Finite S := hs
  let f : A → S := Function.invFun Subtype.val
  obtain ⟨x,hx⟩ := exists_of_finite (U := U) (fun j => (y j).map f)
  refine ⟨_, (hx.map Subtype.val).congr ?_⟩
  exact h.mono fun j hj => LocallyConstant.ext fun u => congrArg Subtype.val
    (Function.leftInverse_invFun Subtype.val_injective (⟨_,hj u⟩ : S))

end

namespace Privacy
open RAb

variable (q : ℕ → B.Privacy) {M N : Type u} [AddCommGroup M] [AddCommGroup N]

theorem read_star_pack_zero {x : (B.upScale F w).L U M} {y : ∀ i, B.L (U i) M} (h : Rep x y) :
    (star F w q).read x ↔ pack (fun i => (q i).W M) U (fun i => (q i).cls (y i)) = 0 := by
  rw [h.read, pack_eq_zero]
  simp only [res_cls, cls_eq_zero]

private def starCls (x : (B.upScale F w).L U M) : RAb.star F w (fun i => (q i).W M) U :=
  pack (fun i => (q i).W M) U (fun i => (q i).cls ((exists_rep x).choose i))

private theorem starCls_eq {x : (B.upScale F w).L U M} {y : ∀ i, B.L (U i) M} (h : Rep x y) :
    starCls q x = pack (fun i => (q i).W M) U (fun i => (q i).cls (y i)) :=
  pack_congr ((((exists_rep x).choose_spec.eq_iff h).mp rfl).mono fun _ hi => by rw [hi])

private def starClsAdd (U : (P.upScale F w).C) :
    (B.upScale F w).L U M →+ RAb.star F w (fun i => (q i).W M) U where
  toFun := starCls q
  map_zero' := by
    have h : Rep (B := B) (U := U) (A := M) 0 (fun _ => 0) := Rep.const 0
    simp [starCls_eq q h]
  map_add' x x' := by
    obtain ⟨y,h⟩ := exists_rep x
    obtain ⟨y',h'⟩ := exists_rep x'
    have ha : Rep (x+x') (fun i => y i + y' i) := h.zipWith h' (·+·)
    simp [starCls_eq q h, starCls_eq q h', starCls_eq q ha]

noncomputable def intoStar (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (q : ℕ → B.Privacy)
    (M : Type u) [AddCommGroup M] :
    (star F w q).W M ⟶ RAb.star F w (fun i => (q i).W M) :=
  (star F w q).desc (starClsAdd q)
    (fun _ _ a x => by
      obtain ⟨y,h⟩ := exists_rep x
      change (RAb.star F w (fun i => (q i).W M)).res a (starCls q x) = starCls q _
      simp [starCls_eq q h, res_pack, starCls_eq q (h.pull a)])
    (fun _ x hx => by
      obtain ⟨y,h⟩ := exists_rep x
      exact (starCls_eq q h).trans ((read_star_pack_zero q h).mp hx))

theorem intoStar_cls {x : (B.upScale F w).L U M} {y : ∀ i, B.L (U i) M} (h : Rep x y) :
    intoStar F w q M ((star F w q).cls x) = pack (fun i => (q i).W M) U (fun i => (q i).cls (y i)) := by
  rw [intoStar, desc_cls]
  exact starCls_eq q h

variable (F w)

instance mono_intoStar : Mono (intoStar F w q M) := by
  rw [RAb.mono_iff_preimage_bot]
  refine bot_unique (part_le_of_cls ?_)
  intro U x
  obtain ⟨y,h⟩ := exists_rep x
  rw [Part.preimage_apply, Part.bot_apply, Part.bot_apply, cls_eq_zero,
      read_star_pack_zero q h, intoStar_cls q h]
  exact id

@[reassoc]
theorem intoStar_push (φ : M →+ N) :
    intoStar F w q M ≫ starMap F w (fun i => (q i).push φ) =
    (star F w q).push φ ≫ intoStar F w q N := by
  apply W_ext
  intro U x
  obtain ⟨y,h⟩ := exists_rep x
  simp [intoStar_cls q h, intoStar_cls q (h.map φ)]

variable {q} {S : ℕ → B.Privacy}

@[reassoc]
theorem intoStar_modulo (h : ∀ i, q i ≤ S i) :
    intoStar F w q M ≫ starMap F w (fun i => B.modulo (h i) M) =
    (B.upScale F w).modulo (star_mono (Eventually.of_forall h)) M ≫ intoStar F w S M := by
  apply W_ext
  intro U x
  obtain ⟨y,h⟩ := exists_rep x
  simp [intoStar_cls q h, intoStar_cls S h]

theorem group_star_preimage (h : ∀ᶠ i in F, q i ≤ S i) (M : Type u) [AddCommGroup M] :
    (Part.star F w (fun i => ((S i).group (q i) M).part)).preimage (intoStar F w q M) =
    ((star F w S).group (star F w q) M).part := by
  have key (U) (x : (B.upScale F w).L U M) :
      Part.star F w (fun i => ((S i).group (q i) M).part)
        (intoStar F w q M ((star F w q).cls x)) ↔
      ((star F w S).group (star F w q) M).part ((star F w q).cls x) := by
    obtain ⟨y,hy⟩ := exists_rep x
    rw [intoStar_cls q hy, Part.star_pack, cls_group_iff (star_mono h), hy.read]
    simp only [res_cls]
    exact ⟨fun hx => hx.mono fun _ ha => (h.and ha).mono fun _ hi => (cls_group_iff hi.1 _).mp hi.2,
      fun hx => hx.mono fun _ ha => ha.mono fun _ hi => cls_group _ hi⟩
  exact le_antisymm (part_le_of_cls fun _ _ => (key ..).mp)
    (part_le_of_cls fun _ _ => (key ..).mpr)

variable (S q)

theorem box_image_intoStar_le (A : Set M) :
    ((star F w S).box (star F w q) A).image (intoStar F w q M) ≤
    Part.star F w (fun i => (S i).box (q i) A) := by
  rw [Part.image_le_iff_le_preimage]
  refine box_le ?_
  intro U x hx ha
  obtain ⟨y,hy⟩ := exists_rep x
  rw [Part.preimage_apply, intoStar_cls q hy, Part.star_pack]
  simp only [res_cls]
  exact ((hy.read S).mp hx).mono fun a hr =>
    (hr.and ((hy.forall_iff (· ∈ A)).mp ha)).mono fun _ hi =>
      cls_box _ hi.1 fun _ => hi.2 _

theorem box_image_intoStar {A : Set M} (ha : A.Finite) :
    ((star F w S).box (star F w q) A).image (intoStar F w q M) =
    Part.star F w (fun i => (S i).box (q i) A) := by
  refine le_antisymm (box_image_intoStar_le ..) ?_
  unfold box classes
  apply Part.star_localize_le
  · intros; exact Or.inl rfl
  intro U z hz
  rcases Ultrafilter.eventually_or.mp hz with hz | hz
  · rw [pack_congr hz, pack_zero]
    exact Part.zero _
  obtain ⟨y,hy⟩ := Up.eventually_choose (fun _ => 0) hz
  have hya := hy.mono fun _ hi => hi.1.2
  obtain ⟨x,hx⟩ := exists_of_finite_set y ha hya
  rw [← pack_congr (hy.mono fun _ hi => hi.2), ← intoStar_cls q hx]
  exact Part.mem_image _ (cls_box _ (hx.read_of S (hy.mono fun _ hi => hi.1.1))
    ((hx.forall_iff _).mpr hya))

theorem box_star_preimage {A : Set M} (ha : A.Finite) :
    (Part.star F w (fun i => (S i).box (q i) A)).preimage (intoStar F w q M) =
    (star F w S).box (star F w q) A := by
  rw [← box_image_intoStar _ _ _ _ ha, Part.preimage_image_of_mono]

theorem group_image_intoStar (M : Type u) [AddCommGroup M] [Finite M] :
    ((star F w S).group (star F w q) M).part.image (intoStar F w q M) =
    Part.star F w (fun i => ((S i).group (q i) M).part) := by
  simp only [part_group]
  exact box_image_intoStar _ _ _ _ Set.finite_univ

instance isIso_intoStar [Finite M] : IsIso (intoStar F w q M) := by
  rw [isIso_iff_mono_and_epi]
  refine ⟨inferInstance,(epi_iff_image_top _).mpr ?_⟩
  simpa only [star_top, group_top, Subobject.part_top, Part.star_top] using
    group_image_intoStar F w q (fun _ => ⊤) M

abbrev intoUp (q : B.Privacy) (M : Type u) [AddCommGroup M] :
    q.up.W M ⟶ RAb.star (hyperfilter ℕ) (fun _ => 1) (fun _ => q.W M) :=
  intoStar _ _ _ M

end Privacy

end BSD.Probe.Stone

end OAI.NumberTheory.BirchSwinnertonDyer
