module
public import OAI.NumberTheory.BSD.Central.Nearest.Basic
public import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.CutPi
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

/-!
# Exact-functor rules for defect

These don't require length preservation. `defect_split` treats adding a
direct summand; `defect_pi` gives additivity on finite direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj HeckeWeil.AR Function

variable {C D : Stage} [D.Strict] {F : AddFun C D}
variable {X Y : C.Obj} {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y)

@[simp] theorem defect_bot : l.defect ⊥ = 0 := l.rel_bot.defect
@[simp] theorem defect_top : l.defect ⊤ = 0 := l.rel_top.defect

@[simp] theorem defect_pull {G : AddFun C D} (e : G.NatIso F) (u : x.Cut) :
    (l.pull e).defect u = l.defect u := by simp only [defect, pull_cut]

variable [F.Exact]

theorem defect_submod (u v : x.Cut) :
    l.defect (u ⊓ v) + l.defect (u ⊔ v) ≤ l.defect u + l.defect v := by
  rw [← sub_le_iff_le_add]
  refine l.le_defect fun U => ?_
  rw [sub_le_comm]
  refine l.le_defect fun V => ?_
  rw [sub_le_iff_le_add']
  apply (add_le_add (l.defect_le (U ⊓ V) _) (l.defect_le (U ⊔ V) _)).trans
  rw [cut_inf, cut_sup]
  exact d1_sort _ _ _ _

theorem defect_inf_le (u v : x.Cut) :
    l.defect (u ⊓ v) ≤ l.defect u + l.defect v :=
  (le_add_of_nonneg_right (l.defect_nonneg _)).trans (l.defect_submod u v)

theorem defect_sup_le (u v : x.Cut) :
    l.defect (u ⊔ v) ≤ l.defect u + l.defect v :=
  (le_add_of_nonneg_left (l.defect_nonneg _)).trans (l.defect_submod u v)

namespace relHom
variable {l m} {f : X ⟶ₒ Y} {g : x ⟶ₒ y}

theorem defect_map_le (h : l.relHom m f g) (u : x.Cut) :
    m.defect (g.map u) ≤ l.defect u := by
  refine l.le_defect fun U => (m.defect_le (f.map U) _).trans ?_
  rw [(h.map (l.rel_cut U)).eq]
  exact add_le_add (g.gap_map_le_map ..) (g.gap_map_le_map ..)

theorem defect_comap_le (h : l.relHom m f g) (v : y.Cut) :
    l.defect (g.comap v) ≤ m.defect v := by
  refine m.le_defect fun V => (l.defect_le (f.comap V) _).trans ?_
  rw [(h.comap (m.rel_cut V)).eq]
  exact add_le_add (g.gap_comap_le_comap ..) (g.gap_comap_le_comap ..)

theorem defect_of_injective (h : l.relHom m f g) (hg : Injective g) (u : x.Cut) :
    m.defect (g.map u) = l.defect u :=
  le_antisymm (h.defect_map_le _) (by
    simpa only [Hom.comap_map_of_injective hg] using h.defect_comap_le (g.map u))

theorem defect_of_surjective (h : l.relHom m f g) (hg : Surjective g) (v : y.Cut) :
    l.defect (g.comap v) = m.defect v :=
  le_antisymm (h.defect_comap_le _) (by
    simpa only [Hom.map_comap_of_surjective hg] using h.defect_map_le (g.comap v))

/-- Filtering by a source morphism. -/
theorem add_defect_map_le (h : l.relHom m f g) (u : x.Cut) :
    l.defect (u ⊓ g.ker) + m.defect (g.map u) ≤ l.defect u := by
  have hi := l.defect_submod u g.ker
  rw [h.ker.defect, add_zero] at hi
  apply le_trans (add_le_add le_rfl _) hi
  have he : g.map g.ker = ⊥ := bot_unique (Hom.map_le.mpr fun _ hi => hi)
  simpa only [Hom.map_sup, he, sup_bot_eq] using h.defect_map_le (u ⊔ g.ker)

end relHom

theorem relIso.defect {l : F.Link X x} {m : F.Link Y y} {e : X ≅ₒ Y} {e' : x ≅ₒ y}
    (h : l.relIso m e e') (u : x.Cut) :
    m.defect (e'.hom.map u) = l.defect u :=
  h.hom.defect_of_injective e'.bijective.injective u

@[simp] theorem defect_change (m : F.Link X y) (u : x.Cut) :
    m.defect ((l.change m).hom.map u) = l.defect u := (l.rel_change m).defect u

theorem defect_iso (u : (F.obj X).Cut) :
    l.defect (l.iso.hom.map u) = (F.root X).defect u := by
  simpa only [root_change] using defect_change (F.root X) l u

variable {l m}

/-- Adding a direct summand: the joint defect splits exactly. -/
theorem defect_split {p : X ⟶ₒ Y} {p' : x ⟶ₒ y}
    {j : Y ⟶ₒ X} {j' : y ⟶ₒ x}
    (hp : l.relHom m p p') (hj : m.relHom l j j') (hs : p' ∘ₒ j' = y.id)
    {u : x.Cut} (hu : u ≤ p'.ker) (v : y.Cut) :
    l.defect (j'.map v ⊔ u) = m.defect v + l.defect u := by
  apply le_antisymm ((l.defect_sup_le ..).trans (add_le_add (hj.defect_map_le _) le_rfl))
  have he : p'.map u = ⊥ := bot_unique (Hom.map_le.mpr hu)
  have hi : j'.map v ⊓ p'.ker = ⊥ := by
    rw [← Hom.map_inf_comap, ← Hom.comap_bot, ← Hom.comp_comap, hs, Hom.id_comap,
      inf_bot_eq, Hom.map_bot]
  have h := hp.add_defect_map_le (u ⊔ j'.map v)
  rw [sup_inf_assoc_of_le _ hu, hi, sup_bot_eq, Hom.map_sup, he, bot_sup_eq,
    ← Hom.comp_map, hs, Hom.id_map, sup_comm, add_comm] at h
  exact h

theorem defect_prod (l : F.Link X x) (m : F.Link Y y) (u : x.Cut) (v : y.Cut) :
    (l.prod m).defect (u.prod v) = l.defect u + m.defect v := by
  have e : u.prod v = (inl x y).map u ⊔ (inr x y).map v := by
    apply le_antisymm
    · rintro ⟨a,b⟩ ⟨ha,hb⟩
      exact Cut.mem_sup.mpr ⟨_, Hom.map_mem _ ha, _, Hom.map_mem _ hb,
        Prod.ext (add_zero a) (zero_add b)⟩
    · exact sup_le (Hom.map_le.mpr fun _ h => ⟨h,v.zero_mem⟩)
        (Hom.map_le.mpr fun _ h => ⟨u.zero_mem,h⟩)
  rw [e, defect_split (l.rel_fst m) (l.rel_inl m) rfl (Hom.map_le.mpr fun _ _ => rfl),
    (l.rel_inr m).defect_of_injective (inr_injective ..)]

theorem defect_pi {ι : Type} [Fintype ι] {X : ι → C.Obj} {x : ι → D.Obj}
    (l : ∀ i, F.Link (X i) (x i)) (u : ∀ i, (x i).Cut) :
    (pi l).defect (Cut.pi u) = ∑ i, (l i).defect (u i) := by
  classical
  rw [Cut.pi_eq_sup]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, defect_split (rel_eval l i) (rel_single l i), ih]
    · ext; simp
    · exact Finset.sup_le fun j hj => Hom.map_le.mpr fun _ _ =>
        Hom.mem_ker.mpr (single_apply_of_ne (ne_of_mem_of_not_mem hj hi).symm _)

section Interval
variable (l) {M N : X.Cut} {a b : x.Cut} (ha : l.relCut M a) (hb : l.relCut N b)

theorem defect_pre (v : (a.interval b).Cut) :
    l.defect (a.pre b v) = (l.interval ha hb).defect v := by
  rw [Cut.pre, (l.rel_incl hb).defect_of_injective b.incl_injective,
    (rel_cls ha hb).defect_of_surjective (a.cls_surjective b)]

theorem defect_part_le (u : x.Cut) :
    (l.interval ha hb).defect (a.part b u) ≤ l.defect u :=
  ((rel_cls ha hb).defect_map_le _).trans ((l.rel_incl hb).defect_comap_le _)

theorem defect_part_of_le {u : x.Cut} (hl : a ≤ u) (hr : u ≤ b) :
    (l.interval ha hb).defect (a.part b u) = l.defect u := by
  rw [← defect_pre, Cut.pre_part_of_le _ _ hl hr]

end Interval

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
