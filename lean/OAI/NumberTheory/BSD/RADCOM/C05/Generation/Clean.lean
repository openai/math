module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Domain
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Universal
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows

/-!
# Clean grids

For grids with freezing on insertion of one wall, restriction to empty face
is fully faithful.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ} [C.Linear KB]

structure Clean (k : Kinds) (s : Finset ℕ) (X : Grid T C) : Prop
    extends X.Regular (gd k s) where
  freeze {F p} : (wd k s).IsFace (insert p F) → p ∉ F →
    (X.wall F).Freeze (wd k s) p (X.wall (insert p F)) (X.res F (insert p F))

namespace Clean

open Arr

variable {X Y : Grid T C} {F G : Face} (x : Clean k s X)
include x

theorem resHom (u : (wd k s).IsFace F) (v : (wd k s).IsFace G) (r : G.Refines F) :
    (X.wall F).Hom (wd k s) (X.wall G) (X.res F G) :=
  ⟨x.res_on u v r, x.res_d u v r⟩

theorem rootMark (u : (wd k s).IsFace F) :
    MarkMap.Intertwine (T := T) (X.mark ∅) (wd k s) (k.Allows s) (X.mark F) (X.res ∅ F) :=
  fun _ _ _ => x.res_mark empty u (F.refines_empty)

theorem kills (u : (wd k s).IsFace F) :
    (X.wall F).KillsFace (wd k s) F :=
  fun _ h => ⟨fun a => x.mem u a (u.step h) h,
    fun q v _ a => x.alt u a (u.step h) h q v⟩

variable [WallFreezeTheory]

theorem universal (u : (wd k s).IsFace F) :
    (X.wall ∅).Universal (wd k s) F (X.wall F) (X.res ∅ F) := by
  induction F using Finset.induction_on with
  | empty =>
    exact (WallRep.Universal.empty (x.wall empty)).congr wd_closed
      (fun _ a => (x.res_self empty a).symm)
  | @insert p F h ih =>
    have v := u.of_insert
    exact ((ih v).insert wd_closed (u.step (Finset.mem_insert_self ..))
        (x.freeze u h) (x.wall u) ((x.kills u).subset (Finset.subset_insert ..))).congr
      wd_closed (fun _ => x.res_trans empty v u (Face.refines_empty F) (Face.refines_insert ..))

variable (y : Clean k s Y) {f g : Face → HMat ℕ → C.Arr}
include y

theorem faithful (hf : X.Hom (gd k s) Y f) (hg : X.Hom (gd k s) Y g)
    (e : ∀ ⦃A⦄, k.Valid s true A → f ∅ A = g ∅ A)
    (u : (wd k s).IsFace F) :
    ∀ ⦃A⦄, k.Valid s true A → f F A = g F A :=
  (x.universal u).uniq (y.wall u) (y.kills u)
    ⟨hf.on u, fun a p => hf.comm (.wall u a p)⟩
    ⟨hg.on u, fun a p => hg.comm (.wall u a p)⟩
    (fun _ a => calc
      _ = Y.res ∅ F _ ⊚ f ∅ _ := hf.comm (.res empty u F.refines_empty a)
      _ = Y.res ∅ F _ ⊚ g ∅ _ := congrArg _ (e a)
      _ = _ := (hg.comm (.res empty u F.refines_empty a)).symm)

/-- Lift to all faces, with literal preservation at the empty face. -/
theorem full (h : X.Hom (floorD k s) Y f) :
    ∃ g, X.Hom (gd k s) Y g ∧ g ∅ = f ∅ := by
  have m : (X.wall ∅).Hom (wd k s) (Y.wall ∅) (f ∅) :=
    ⟨h.on rfl, fun a p => h.comm (.wall rfl a p)⟩
  have j : MarkMap.Intertwine (T := T) (X.mark ∅) (wd k s) (k.Allows s) (Y.mark ∅) (f ∅) :=
    fun _ _ _ a v t => h.comm (.mark rfl a v t)
  have ex (F : Face) : ∃ g, (F = ∅ → g = f ∅) ∧ ((wd k s).IsFace F →
      (X.wall F).Hom (wd k s) (Y.wall F) g ∧
      ∀ ⦃A⦄, k.Valid s true A → g A ⊚ X.res ∅ F A = Y.res ∅ F A ⊚ f ∅ A) := by
    by_cases v : (wd k s).IsFace F
    · by_cases r : F = ∅
      · subst F
        exact ⟨_, fun _ => rfl, fun _ => ⟨m, fun _ a => by
          rw [x.res_self v a, y.res_self v a, comp_id (m.on a).src, id_comp (m.on a).tgt]⟩⟩
      · obtain ⟨g, hg⟩ := (x.universal v).lift (y.wall v) (y.kills v)
          (m.trans (y.universal v).toHom)
        exact ⟨g, fun hf => (r hf).elim, fun _ => hg⟩
    · exact ⟨_, fun _ => rfl, fun p => (v p).elim⟩
  choose g e hg using ex
  refine ⟨g, ⟨fun u => (hg _ u).1.on, ?_⟩, e _ rfl⟩
  intro _ q
  cases q with
  | wall u a p => exact (hg _ u).1.comm a p
  | mark u a v t =>
    exact (x.universal u).intertwine marked (y.wall u) (y.kills u)
      (x.mark u) (y.mark u) (x.rootMark u) (j.trans (y.rootMark u))
      (hg _ u).1 (hg _ u).2 a v t
  | res u v r a =>
    exact (x.universal u).uniq (y.wall v) ((y.kills v).refines wd_closed (y.wall v) u v r)
      ((x.resHom u v r).trans (hg _ v).1)
      ((hg _ u).1.trans (y.resHom u v r))
      (fun _ b => by
        rw [comp_assoc, x.res_trans empty u v (Face.refines_empty _) r b, (hg _ v).2 b,
          comp_assoc, (hg _ u).2 b, ← comp_assoc,
          y.res_trans empty u v (Face.refines_empty _) r b]) a

theorem fullIso (h : X.Iso (floorD k s) Y f) :
    ∃ g, X.Iso (gd k s) Y g ∧ g ∅ = f ∅ := by
  obtain ⟨g, hg, eg⟩ := x.full y h.toHom
  obtain ⟨i, hi, ei⟩ := y.full x (h.symm floor_closed
    (x.typed.restrict floor_le) (y.typed.restrict floor_le)).toHom
  refine ⟨g, ⟨hg, ?_⟩, eg⟩
  intro F A u a
  have l := x.faithful x (hi.comp hg) (.id x.typed)
    (fun _ b => by rw [ei, eg, (h.iso rfl b).inv_comp, (h.on rfl b).src]) u a
  have r := y.faithful y (hg.comp hi) (.id y.typed)
    (fun _ b => by rw [ei, eg, (h.iso rfl b).comp_inv, (h.on rfl b).tgt]) u a
  exact ⟨mono_of_left_inv ((hg.on u a).src.symm ▸ l),
    epi_of_right_inv ((hg.on u a).tgt.symm ▸ r)⟩

end Clean
end OAI.NumberTheory.BSD.RADCOM.C05.Generation
