module

public import OAI.NumberTheory.BSD.Central.Arith.Split

/-!
# Sector selectors
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} {v x y : A.BarePlace} {X Y : A.C.Obj}

namespace Selector
variable {e : X ⟶ₒ X} {e' : Y ⟶ₒ Y}

theorem apply_of_mem (h : x.Selector e) {a} (ha : a ∈ e.range) : e a = a :=
  DFunLike.congr_fun (h.left h.isLocal e.range.incl) ⟨a, ha⟩

theorem unique {d : X ⟶ₒ X} (h : x.Selector e) (k : x.Selector d) : e = d := by
  ext a
  have hd : d (e a) = e a :=
    DFunLike.congr_fun (k.left h.isLocal e.range.incl) (e.toRange a)
  have he : d.toRange (e a) = d.toRange a :=
    DFunLike.congr_fun (h.right k.isLocal d.toRange) a
  exact hd.symm.trans (congrArg Subtype.val he)

theorem eq_sel (h : x.Selector e) : e = x.sel X :=
  h.unique (x.sel_of_exists ⟨e, h⟩)

theorem natural (h : x.Selector e) (k : x.Selector e') (f : X ⟶ₒ Y) :
    f ∘ₒ e = e' ∘ₒ f := by
  ext a
  have hd : e' (f (e a)) = f (e a) :=
    DFunLike.congr_fun (k.left h.isLocal (f ∘ₒ e.range.incl)) (e.toRange a)
  have he : e'.toRange (f (e a)) = e'.toRange (f a) :=
    DFunLike.congr_fun (h.right k.isLocal (e'.toRange ∘ₒ f)) a
  exact hd.symm.trans (congrArg Subtype.val he)
end Selector

private theorem disjoint_vanish (h : x.coprime y) (hx : x.IsLocal X) (hy : y.IsLocal Y)
    (f : X ⟶ₒ Y) (a : X) : f a = 0 :=
  congrArg Subtype.val
    ((h.disjoint _ (hx.of_surjective f.toRange f.toRange_surjective)
      (hy.sub f.range)).elim (f.toRange a) 0)

theorem selector_iso_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → A.BarePlace) {Z : ι → A.C.Obj}
    (hw : Pairwise (fun i j => (w i).coprime (w j)))
    (hz : ∀ i, (w i).IsLocal (Z i))
    (e : X ≅ₒ A.C.pi Z) (i : ι) :
    (w i).Selector ((e.symm.hom ∘ₒ single Z i) ∘ₒ eval Z i ∘ₒ e.hom) := by
  constructor
  · let f := e.symm.hom ∘ₒ single Z i
    have : Surjective (eval Z i ∘ₒ e.hom) := by
      intro a
      refine ⟨e.symm (single Z i a), ?_⟩
      simp
    rw [Hom.range_comp, Hom.range_eq_top.mpr this, Hom.map_top]
    exact (hz i).of_surjective f.toRange f.toRange_surjective
  · intro U hu f
    ext a
    change e.symm (single Z i (e (f a) i)) = f a
    apply e.injective
    rw [e.apply_symm_apply]
    funext j
    by_cases h : j = i
    · rw [h, single_apply_same]
    rw [single_apply_of_ne h]
    exact (disjoint_vanish (hw (Ne.symm h)) hu (hz j) (eval Z j ∘ₒ e.hom ∘ₒ f) a).symm
  · intro U hu f
    ext a
    have eq := congrArg (f ∘ₒ e.symm.hom) (sum_single (e a))
    rw [map_sum, Finset.sum_eq_single i] at eq
    · simpa only [Hom.comp_apply, Iso.hom_apply, e.symm_apply_apply] using! eq
    · intro j _ h
      exact disjoint_vanish (hw h) (hz j) hu (f ∘ₒ e.symm.hom ∘ₒ single Z j) (e a j)
    · simp

namespace Branch
variable (h : v.Branch x)
include h

theorem selector (hx : v.IsLocal X) : x.Selector (x.sel X) := by
  classical
  obtain ⟨_, _, w, i, s, rfl⟩ := h
  obtain ⟨t, ht⟩ := hx
  apply sel_of_exists
  exact ⟨_, selector_iso_pi w s.pairwise (fun j => (w j).isLocal_red t X)
    (ht.projIso.trans (s.iso t X)) i⟩

theorem sel_natural (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : X ⟶ₒ Y) :
    f ∘ₒ x.sel X = x.sel Y ∘ₒ f :=
  (h.selector hx).natural (h.selector hy) f

theorem sel_mem (hx : v.IsLocal X) {U : X.Cut} {a} (ha : a ∈ U) : x.sel X a ∈ U := by
  have e := DFunLike.congr_fun (h.sel_natural (hx.sub U) hx U.incl) ⟨a, ha⟩
  rw [Hom.comp_apply, Hom.comp_apply, Cut.incl_mk] at e
  exact e ▸ U.incl_mem _

theorem part_isLocal (hx : v.IsLocal X) : x.IsLocal (x.part X).sub :=
  (h.selector hx).isLocal

theorem sel_map (hx : v.IsLocal X) (U : X.Cut) : (x.sel X).map U = x.piece U := by
  apply le_antisymm
  · exact Hom.map_le.mpr fun a ha => ⟨h.sel_mem hx ha, Hom.range_mem _ a⟩
  · intro a ha
    exact Hom.mem_map.mpr ⟨a, ha.1, (h.selector hx).apply_of_mem ha.2⟩

theorem map_piece (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : X ⟶ₒ Y) (U : X.Cut) :
    f.map (x.piece U) = x.piece (f.map U) := by
  rw [← h.sel_map hx, ← h.sel_map hy, ← Hom.comp_map, h.sel_natural hx hy, Hom.comp_map]

theorem down_sel (t : ℝ) (X : A.C.Obj) :
    v.down x t X ∘ₒ x.sel _ = v.down x t X :=
  (h.selector (v.isLocal_red t X)).right (x.isLocal_red t X) _

theorem into_down (t : ℝ) (X : A.C.Obj) :
    v.into x t X ∘ₒ v.down x t X = x.sel _ := by
  classical
  obtain ⟨_, _, w, i, s, rfl⟩ := h
  apply into_of_exists
  exact ⟨_, (selector_iso_pi w s.pairwise (fun j => (w j).isLocal_red t X)
    (s.iso t X) i).eq_sel⟩

theorem down_into (t : ℝ) (X : A.C.Obj) :
    v.down x t X ∘ₒ v.into x t X = ((x.red t).obj X).id := by
  rw [← Hom.cancel_right (h.each.down_surjective t X), Hom.assoc, h.into_down, h.down_sel]
  rfl

theorem into_injective (t : ℝ) (X : A.C.Obj) : Injective (v.into x t X) :=
  have hleft : LeftInverse (v.down x t X) (v.into x t X) :=
    fun a => DFunLike.congr_fun (h.down_into t X) a
  hleft.injective

theorem into_range (t : ℝ) (X : A.C.Obj) : (v.into x t X).range = x.part _ := by
  rw [part, ← h.into_down, Hom.range_comp,
      Hom.range_eq_top.mpr (h.each.down_surjective t X), Hom.map_top]

theorem into_map_down_map (t : ℝ) (X : A.C.Obj) (U : ((v.red t).obj X).Cut) :
    (v.into x t X).map ((v.down x t X).map U) = x.piece U := by
  rw [← Hom.comp_map, h.into_down, h.sel_map (v.isLocal_red t X)]

theorem down_map_eq (t : ℝ) (X : A.C.Obj) (U : ((v.red t).obj X).Cut) :
    (v.down x t X).map U = (v.into x t X).comap U := by
  rw [← Hom.comap_map_of_injective (h.into_injective t X) ((v.down x t X).map U),
    h.into_map_down_map, piece, ← h.into_range]
  exact Cut.ext fun a => and_iff_left (Hom.range_mem _ a)

end Branch

/-- Sector component of an arbitrary arrow between reductions. -/
@[expose] noncomputable def block (v x : A.BarePlace) {s t : ℝ}
    (f : (v.red s).obj X ⟶ₒ (v.red t).obj Y) :
    (x.red s).obj X ⟶ₒ (x.red t).obj Y :=
  v.down x t Y ∘ₒ f ∘ₒ v.into x s X

namespace Branch
variable (h : v.Branch x) {s t : ℝ}
    (f : (v.red s).obj X ⟶ₒ (v.red t).obj Y)
include h

theorem block_down :
    v.block x f ∘ₒ v.down x s X = v.down x t Y ∘ₒ f := by
  rw [block, Hom.assoc, Hom.assoc, h.into_down,
    h.sel_natural (v.isLocal_red s X) (v.isLocal_red t Y), ← Hom.assoc, h.down_sel]

theorem into_block :
    v.into x t Y ∘ₒ v.block x f = f ∘ₒ v.into x s X := by
  rw [← Hom.cancel_right (h.each.down_surjective s X), Hom.assoc,
    h.block_down, ← Hom.assoc, h.into_down, Hom.assoc, h.into_down,
    h.sel_natural (v.isLocal_red s X) (v.isLocal_red t Y)]

theorem block_eq_iff (g : (x.red s).obj X ⟶ₒ (x.red t).obj Y) :
    v.block x f = g ↔ v.down x t Y ∘ₒ f = g ∘ₒ v.down x s X := by
  rw [← h.block_down, Hom.cancel_right (h.each.down_surjective s X)]

theorem block_id (t : ℝ) (X : A.C.Obj) :
    v.block x ((v.red t).obj X).id = ((x.red t).obj X).id :=
  (h.block_eq_iff _ _).mpr rfl

theorem block_comp {r : ℝ} {Z : A.C.Obj} (g : (v.red r).obj Z ⟶ₒ (v.red s).obj X) :
    v.block x (f ∘ₒ g) = v.block x f ∘ₒ v.block x g := by
  rw [h.block_eq_iff, Hom.assoc, h.block_down, ← Hom.assoc, ← Hom.assoc, h.block_down]

theorem block_red (t : ℝ) (g : X ⟶ₒ Y) :
    v.block x ((v.red t).map g) = (x.red t).map g :=
  (h.block_eq_iff _ _).mpr (h.each.down_natural _ _)

theorem block_shorter (hst : s ≤ t) (X : A.C.Obj) :
    v.block x (v.shorter hst X) = x.shorter hst X :=
  (h.block_eq_iff _ _).mpr (h.each.down_shorter hst X)

theorem down_map_map (U : ((v.red s).obj X).Cut) :
    (v.down x t Y).map (f.map U) = (v.block x f).map ((v.down x s X).map U) := by
  rw [← Hom.comp_map, ← Hom.comp_map, h.block_down]

theorem down_map_comap (U : ((v.red t).obj Y).Cut) :
    (v.down x s X).map (f.comap U) = (v.block x f).comap ((v.down x t Y).map U) := by
  rw [h.down_map_eq, h.down_map_eq, ← Hom.comp_comap, ← Hom.comp_comap, h.into_block]

theorem down_map_ker :
    (v.down x s X).map f.ker = (v.block x f).ker := by
  rw [← Hom.comap_bot, h.down_map_comap, Hom.map_bot, Hom.comap_bot]

theorem down_map_range :
    (v.down x t Y).map f.range = (v.block x f).range := by
  rw [← Hom.range_comp, ← h.block_down, Hom.range_comp,
    Hom.range_eq_top.mpr (h.each.down_surjective s X), Hom.map_top]

variable {f}

theorem block_injective (hf : Injective f) : Injective (v.block x f) := by
  rw [← Hom.ker_eq_bot, ← h.down_map_ker, Hom.ker_eq_bot.mpr hf, Hom.map_bot]

theorem block_surjective (hf : Surjective f) : Surjective (v.block x f) := by
  rw [← Hom.range_eq_top, ← h.down_map_range, Hom.range_eq_top.mpr hf,
    Hom.map_top, Hom.range_eq_top]
  exact h.each.down_surjective t Y

end Branch

end OAI.NumberTheory.BSD.AC.BarePlace
