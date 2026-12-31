module

public import OAI.NumberTheory.Langlands.AG.Lyn.Graph
import OAI.NumberTheory.Langlands.AG.QC.LocalTest

/-! # Pencil of two stamps -/

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type}

namespace Lyn

lemma span (L : Line X) (s : ι → L.sheaf.Sec)
    (h : ∀ p : X.Pt, ∃ i, p ∈ (s i).nonvanishing) :
    ∀ ⦃A⦄ (x : X A), Submodule.span A (Set.range fun i => (s i).eval x) = ⊤ := by
  refine (surjective_freeLift _).mp (Surjective.of_local ?_)
  intro A _ x
  obtain ⟨i,hi⟩ := h (point x (IsLocalRing.closedPoint A))
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  have hu : IsUnit (e.coeff ((s i).eval x)) :=
    IsLocalRing.notMem_maximalIdeal.mp (((s i).point_mem_nonvanishing_frame e _).mp hi)
  change Function.Surjective ((freeLift s).appL x)
  rw [← LinearMap.range_eq_top, freeLift_range]
  refine top_unique fun m _ => ?_
  obtain ⟨c,hc⟩ := (hu.dvd : _ ∣ e.coeff m)
  have hm : m = c • (s i).eval x :=
    e.coeff_injective (by rw [Line.Frame.coeff_smul, hc, mul_comm])
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end Lyn

public section

namespace QIdeal.Stamp

lemma ideal_congr_bot {I J : QIdeal X}
    (h : ∀ {A} (x : X A), I.val x = ⊥ ↔ J.val x = ⊥) : I = J := by
  have e : I.zeros = J.zeros := Subsp.ext @h
  exact le_antisymm (zeros_le_iff.mp e.ge) (zeros_le_iff.mp e.le)

lemma ideal_ofSec_iso {L M : Line X} (s : L.sheaf.Sec) (e : L.sheaf ≅ M.sheaf) :
    (ofSec M (s.map e.hom)).ideal = (ofSec L s).ideal :=
  ideal_congr_bot fun x => by
    rw [val_ofSec_bot, val_ofSec_bot, Sec.eval_map]
    constructor
    · intro h
      rw [← QC.inv_hom_app e x (s.eval x), h, QC.Hom.app_zero]
    · intro h
      rw [h, QC.Hom.app_zero]

lemma ideal_ofSec_sec (w : Stamp X) : (ofSec w.L.dual w.sec).ideal = w.ideal :=
  ideal_congr_bot fun _ => (val_ofSec_bot _ _).trans (val_bot _).symm

lemma exists_ofSec (w : Stamp X) (L : Line X) (h : L.cls = -w.L.cls) :
    ∃ s : L.sheaf.Sec, (ofSec L s).ideal = w.ideal := by
  obtain ⟨e⟩ := (Line.cls_eq_iff w.L.dual L).mp h.symm
  exact ⟨_, (ideal_ofSec_iso w.sec e).trans (ideal_ofSec_sec w)⟩

end QIdeal.Stamp

namespace Lyn

/-- Two disjoint stamps with equal line class yield a map to the projective
line with fiber ideals the given ones. -/
lemma linearSystem (f : X ⟶ Y) (w : Fin 2 → QIdeal.Stamp X)
    (h : (w 0).L.cls = (w 1).L.cls)
    (hd : ∀ p : X.Pt, ∃ i, p ∈ (w i).ideal.good) :
    ∃ g : X ⟶ Lyn Y, g ≫ π Y = f ∧ Pic.pull g (O1 Y).cls = -(w 0).L.cls ∧
      ∀ i, (imIdeal (pole Y i)).pull g = (w i).ideal := by
  let L := (w 0).L.dual
  have e (i : Fin 2) : L.cls = -(w i).L.cls := by
    by_cases he : i = 0
    · subst i; rfl
    rw [show i = 1 from eq_rev he, ← h]
    rfl
  choose s hs using fun (i : Fin 2) => (w i.rev).exists_ofSec L (e _)
  have hs' (p : X.Pt) : ∃ i, p ∈ (s i).nonvanishing := by
    obtain ⟨i,hi⟩ := hd p
    refine ⟨i.rev, ?_⟩
    rwa [← QIdeal.Stamp.good_ofSec, hs, Fin.rev_rev]
  let g := ProjSpace.lift f L s (span L s hs')
  let t := ProjSpace.liftIso f L s (span L s hs')
  refine ⟨g, rfl, Line.cls_eq (L := (O1 Y).pull g) (M := L) t, fun i => ?_⟩
  have coeff : ((Xc Y i.rev).pull g).map t.hom = s i.rev :=
    ProjSpace.liftIso_hom_coord ..
  erw [pole_ideal, ← QIdeal.Stamp.ideal_pull, QIdeal.Stamp.pull_ofSec,
    ← QIdeal.Stamp.ideal_ofSec_iso (M := L) _ t]
  refine (congrArg (fun a => (QIdeal.Stamp.ofSec L a).ideal) coeff).trans ?_
  rw [hs, Fin.rev_rev]

open QIdeal QIdeal.Stamp

/-- Pencil with prescribed fibers at zero and one. -/
lemma shifted (f : X ⟶ Y) (w v : Stamp X)
    (h : w.L.cls = v.L.cls)
    (hd : ∀ p : X.Pt, p ∈ w.ideal.good ∨ p ∈ v.ideal.good) :
    ∃ g : X ⟶ Lyn Y, g ≫ π Y = f ∧
      (imIdeal (graph (X := Y) 0 0)).pull g = w.ideal ∧
      (imIdeal (graph (X := Y) 0 (Sec.ofHom (𝟙 _)))).pull g = v.ideal := by
  let L := w.L.dual
  obtain ⟨s,hs⟩ := w.exists_ofSec L rfl
  obtain ⟨t,ht⟩ := v.exists_ofSec L (h ▸ rfl)
  rw [← hs, ← ht, good_ofSec, good_ofSec] at hd
  let r : Fin 2 → L.sheaf.Sec := fun i => if i = 0 then s-t else s
  have hrs := span L (fun b : Bool => cond b s t) (fun p =>
    (hd p).elim (fun hp => ⟨true,hp⟩) (fun hp => ⟨false,hp⟩))
  have hr : ∀ ⦃A⦄ (x : X A), Submodule.span A (Set.range fun i => (r i).eval x) = ⊤ := by
    intro A x
    apply top_unique
    rw [← hrs x, Submodule.span_le]
    rintro _ ⟨(_|_),rfl⟩ <;> beta_reduce
    · rw [show cond false s t = r 1 - r 0 by exact (sub_sub_cancel ..).symm]
      rw [Sec.eval_sub]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨1,rfl⟩)
        (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.subset_span ⟨1,rfl⟩
  let g := ProjSpace.lift f L r hr
  let u := ProjSpace.liftIso f L r hr
  have eu (i : Fin 2) : ((Xc Y i).pull g).map u.hom = r i :=
    ProjSpace.liftIso_hom_coord ..
  refine ⟨g,rfl,?_,?_⟩ <;>
    erw [graph_ideal, ← ideal_pull, pull_ofSec, ← ideal_ofSec_iso (M := L) _ u]
  · rw [cut_zero]
    exact (congrArg (fun a => (ofSec L a).ideal) (eu 1)).trans hs
  · refine (congrArg (fun a => (ofSec L a).ideal) ?_).trans ht
    refine Eq.trans ?_ (show r 1 - r 0 = t from sub_sub_cancel ..)
    rw [← eu, ← eu]
    ext A x
    erw [Sec.eval_map, Sec.eval_pull, eval_cut]
    simp
    exact map_sub (u.hom.appL x) _ _

end Lyn
end
end OAI.NumberTheory.Langlands.AG
