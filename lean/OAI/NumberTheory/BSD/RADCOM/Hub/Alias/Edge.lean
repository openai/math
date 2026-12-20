module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Square
public import Mathlib.Order.Filter.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias

open Ob Arr Filter

variable {C D : Sheet} [C.Ab] [C.Tensor] [C.Tag] [D.Ab] [D.Tensor] [D.Tag]
variable {I : Type 1} (l : Filter I) {F : I → C.Map D} (H : C.Map D)

/-- Link families. -/
abbrev Links (F : I → C.Map D) := ∀ i, (F i).Link

/-- Linking F-images to H-image eventually. -/
structure Row (X : C.Ob) (r : Links F) : Prop where
  src (i) : (r i).src = X
  tgt : ∀ᶠ i in l, (r i).tgt = H.ob X

/-- An arrow eventually transported to its H-image. -/
structure Edge (X : C.Ob) (r : Links F) (Y : C.Ob) (s : Links F) (f : C.Arr) : Prop where
  left : Row l H X r
  right : Row l H Y s
  on : f :ₒ X ⟶ Y
  arr : ∀ᶠ i in l, (r i).arr (s i) f = H.arr f

-- Keep hypotheses uniform for this application.
set_option linter.unusedSectionVars false
variable [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).Sym]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

structure Pass (X : C.Ob) (r : Links F) : Prop extends Row l H X r where
  cut {U} : U ≤ X.full → ∀ᶠ i in l, (r i).cut U = H.cut U

variable {l H} {X Y X' Y' : C.Ob} {r s r' s' : Links F} {f g : C.Arr}

theorem Row.plus (a : Row l H X r) (b : Row l H Y s) :
    Row l H (X ⊞ Y) (fun i => r i ⊞ s i) where
  src i := by rw [Link.src_plus, a.src, b.src]
  tgt := by
    filter_upwards [a.tgt, b.tgt] with i p q
    rwₒ [Link.tgt_plus, p, q, ob_plus]

theorem Row.mul (a : Row l H X r) (b : Row l H Y s) :
    Row l H (X * Y) (fun i => r i * s i) where
  src i := by rw [Link.src_mul, a.src, b.src]
  tgt := by
    filter_upwards [a.tgt, b.tgt] with i p q
    rwₒ [Link.tgt_mul, p, q, ob_mul]

theorem Edge.refl (a : Row l H X r) : Edge l H X r X r X.id where
  left := a
  right := a
  on := by wt
  arr := by
    filter_upwards [a.tgt] with i h
    rwₒ [arr_id, ← h, ← Link.arr_id, a.src]

theorem Edge.plus (a : Edge l H X r Y s f) (b : Edge l H X' r' Y' s' g) :
    Edge l H (X ⊞ X') (fun i => r i ⊞ r' i) (Y ⊞ Y') (fun i => s i ⊞ s' i) (f ⊞ g) where
  left := a.left.plus b.left
  right := a.right.plus b.right
  on := by have := a.on; have := b.on; wt
  arr := by
    filter_upwards [a.arr, b.arr] with i p q
    have := a.left.src i; have := a.right.src i; have := a.on
    have := b.left.src i; have := b.right.src i; have := b.on
    rwₒ [Link.arr_plus, p, q, Map.arr_plus]

theorem Edge.mul (a : Edge l H X r Y s f) (b : Edge l H X' r' Y' s' g) :
    Edge l H (X * X') (fun i => r i * r' i) (Y * Y') (fun i => s i * s' i) (f * g) where
  left := a.left.mul b.left
  right := a.right.mul b.right
  on := by have := a.on; have := b.on; wt
  arr := by
    filter_upwards [a.arr, b.arr] with i p q
    have := a.left.src i; have := a.right.src i; have := a.on
    have := b.left.src i; have := b.right.src i; have := b.on
    rwₒ [Link.arr_mul, p, q, Map.arr_mul]

theorem Edge.pass_left (a : Edge l H X r Y s f) (m : f.Mono)
    (b : Pass l H Y s) : Pass l H X r where
  toRow := a.left
  cut {U} u := by
    have := a.on
    filter_upwards [a.left.tgt, a.arr, b.cut (U := f.map U) (by wt)] with i t h k
    have := a.left.src i; have := a.right.src i
    rwₒ [Link.cut_map (r i), cut_map, h] at k
    exact ((H.mono_arr m (by wt) (by wt)).map_inj (by wt) (by wt)).mp k

theorem Edge.pass_right (a : Edge l H X r Y s f) (m : f.Epi)
    (b : Pass l H X r) : Pass l H Y s where
  toRow := a.right
  cut {U} u := by
    have := a.on
    filter_upwards [a.right.tgt, a.arr, b.cut (U := f.comap U) (by wt)] with i t h k
    have := a.left.src i; have := a.right.src i
    rwₒ [Link.cut_comap _ (s i), cut_comap, h] at k
    exact ((H.epi_arr m (by wt) (by wt)).comap_inj (by wt) (by wt)).mp k

/-- Extending choices of links on a large set, with prescribed source. -/
theorem exists_family {P : ∀ i, (F i).Link → Prop}
    (h : ∀ᶠ i in l, ∃ b : (F i).Link, b.src = X ∧ P i b) :
    ∃ r : Links F, (∀ i, (r i).src = X) ∧ ∀ᶠ i in l, P i (r i) := by
  classical
  have Hall (i) : ∃ b : (F i).Link, b.src = X ∧
      ((∃ c : (F i).Link, c.src = X ∧ P i c) → P i b) := by
    by_cases ok : ∃ c : (F i).Link, c.src = X ∧ P i c
    · obtain ⟨b, p, q⟩ := ok
      exact ⟨b, p, fun _ => q⟩
    · exact ⟨(F i).link X, by wt, fun a => (ok a).elim⟩
  choose b p q using Hall
  exact ⟨b, p, h.mono q⟩

theorem Pass.exists_left (b : Pass l H Y s) (hf : f :ₒ X ⟶ Y) (m : f.Mono) :
    ∃ r, Edge l H X r Y s f := by
  have h : ∀ᶠ i in l, ∃ x : (F i).Link, x.src = X ∧ x.tgt = H.ob X ∧ x.arr (s i) f = H.arr f := by
    filter_upwards [b.tgt, b.cut (U := f.im) (by wt)] with i p q
    have := b.src i
    obtain ⟨x, u, v, w⟩ := (s i).exists_link_mono (j := H.arr f)
      (by wt) (by wt) m (by wt) (by rwₒ [q, cut_im]) (by wt)
    exact ⟨x, by wt, by wt, w⟩
  obtain ⟨_, u, v⟩ := exists_family h
  exact ⟨_, ⟨u, v.mono (fun _ k => k.1)⟩, b.toRow, hf, v.mono (fun _ k => k.2)⟩

theorem Pass.exists_right (b : Pass l H X r) (hf : f :ₒ X ⟶ Y) (m : f.Epi) :
    ∃ s, Edge l H X r Y s f := by
  have h : ∀ᶠ i in l, ∃ x : (F i).Link, x.src = Y ∧ x.tgt = H.ob Y ∧ (r i).arr x f = H.arr f := by
    filter_upwards [b.tgt, b.cut (U := f.ker) (by wt)] with i p q
    have := b.src i
    obtain ⟨x, u, v, w⟩ := (r i).exists_link_epi (j := H.arr f)
      (by wt) (by wt) m (by wt) (by rwₒ [q, cut_ker]) (by wt)
    exact ⟨x, by wt, by wt, w⟩
  obtain ⟨_, u, v⟩ := exists_family h
  exact ⟨_, b.toRow, ⟨u, v.mono (fun _ k => k.1)⟩, hf, v.mono (fun _ k => k.2)⟩

theorem edge_of_pass_plus (a : Row l H X r) (b : Row l H Y s)
    (p : Pass l H (X ⊞ Y) (fun i => r i ⊞ s i))
    (hf : f :ₒ X ⟶ Y) : Edge l H X r Y s f where
  left := a
  right := b
  on := hf
  arr := by
    filter_upwards [a.tgt, b.tgt, p.cut (U := f.graph) (by wt)] with i u v h
    have := a.src i; have := b.src i
    rwₒ [Link.cut_graph, cut_graph] at h
    exact (graph_inj (by wt)).mp h

theorem Row.congr (a : Row l H X r)
    (h : ∀ i, (r' i).src = X) (e : ∀ᶠ i in l, r i = r' i) :
    Row l H X r' where
  src := h
  tgt := by filter_upwards [a.tgt, e] with i t p; rwa [← p]

theorem Edge.congr_right (a : Edge l H X r Y s f)
    (h : ∀ i, (s' i).src = Y) (e : ∀ᶠ i in l, s i = s' i) :
    Edge l H X r Y s' f where
  left := a.left
  right := a.right.congr h e
  on := a.on
  arr := by filter_upwards [a.arr, e] with i t p; rwa [← p]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias
