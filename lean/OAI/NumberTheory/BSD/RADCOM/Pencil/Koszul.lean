module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# The pencil complex: rows, columns, element formulations

* `col_mono_iff`, `row_epi_iff`, `lexAt_iff`, `LexAt.lift`,
  `Act.lexAt_of_el`, ...
* `HomOn.col`, `HomOn.row`: naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {T : Tower} {C : Sheet}

lemma Tower.Pencil.left_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    s ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.left

lemma Tower.Pencil.right_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    t ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.right

namespace Pen

open Sheet

variable (F : Pen T C) (u d : HMat ℕ) (s t : T.A)

attribute [wt] src_map tgt_map

@[simp, wt] theorem src_id : (F.id u).src = F.obj u := rfl
@[simp, wt] theorem tgt_id : (F.id u).tgt = F.obj u := rfl

@[simp] theorem map_mem (u v s) (x : C.El) :
    F.map u v s x ∈ (F.obj v).full := by wt

@[simp, wt] theorem src_col : (F.col u d s t).src = F.obj u := by unfold col; wt

@[simp, wt] theorem tgt_col :
    (F.col u d s t).tgt = F.obj (u+d) ⊞ F.obj (u+d) := by unfold col; wt

@[simp, wt] theorem src_row :
    (F.row u d s t).src = F.obj (u+d) ⊞ F.obj (u+d) := by unfold row; wt

@[simp, wt] theorem tgt_row :
    (F.row u d s t).tgt = F.obj (u+d+d) := by unfold row; wt

theorem col_on :
    F.col u d s t :ₒ F.obj u ⟶ (F.obj (u+d) ⊞ F.obj (u+d)) := by wt

theorem row_on :
    F.row u d s t :ₒ (F.obj (u+d) ⊞ F.obj (u+d)) ⟶ F.obj (u+d+d) := by wt

theorem col_apply (x : C.El) :
    F.col u d s t x =
    (F.obj (u+d)).zip (F.obj (u+d)) (F.map u (u+d) s x) (F.map u (u+d) t x) :=
  (F.map_on ..).pair_apply (F.map_on ..) x

theorem col_apply_eq_zero (x : C.El) :
    F.col u d s t x = 0 ↔ F.map u (u+d) s x = 0 ∧ F.map u (u+d) t x = 0 := by
  rw [col_apply]
  conv => lhs; rhs; rw [← (F.obj (u+d)).zip_zero_zero (F.obj (u+d))]
  rwₒ [Ob.zip_eq_iff]

@[simp] theorem fst_col :
    (F.obj (u+d)).fst (F.obj (u+d)) ⊚ F.col u d s t = F.map u (u+d) s :=
  Arr.fst_comp_pair (by wt) (by wt)

@[simp] theorem snd_col :
    (F.obj (u+d)).snd (F.obj (u+d)) ⊚ F.col u d s t = F.map u (u+d) t :=
  Arr.snd_comp_pair (by wt) (by wt) (by wt)

@[simp] theorem row_inl :
    F.row u d s t ⊚ (F.obj (u+d)).inl (F.obj (u+d)) = -F.map (u+d) (u+d+d) t :=
  Arr.copair_inl (by wt) (by wt)

@[simp] theorem row_inr :
    F.row u d s t ⊚ (F.obj (u+d)).inr (F.obj (u+d)) = F.map (u+d) (u+d+d) s :=
  Arr.copair_inr (by wt) (by wt) (by wt)

@[simp] theorem row_zip (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) =
    -F.map (u+d) (u+d+d) t x + F.map (u+d) (u+d+d) s y := by
  rwₒ [row, Arr.copair_zip, Arr.neg_apply]

theorem row_zip_eq_zero (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) = 0 ↔
    F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y := by
  rw [row_zip, neg_add_eq_zero]

variable {F u d s t}

theorem col_mono_iff :
    (F.col u d s t).Mono ↔
    ∀ x ∈ (F.obj u).full, F.map u (u+d) s x = 0 → F.map u (u+d) t x = 0 → x = 0 := by
  rw [Arr.mono_iff]
  simp only [src_col, col_apply_eq_zero, and_imp]

theorem row_epi_iff :
    (F.row u d s t).Epi ↔
    ∀ z ∈ (F.obj (u+d+d)).full,
      ∃ x ∈ (F.obj (u+d)).full, ∃ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) s x + F.map (u+d) (u+d+d) t y = z := by
  rw [Arr.epi_iff, tgt_row, src_row]
  constructor
  · intro h z hz
    obtain ⟨p, hp, rfl⟩ := h hz
    obtain ⟨y, hy, x, hx, rfl⟩ := Ob.exists_zip hp
    exact ⟨x, hx, -y, Cut.neg_mem _ hy, by rw [map_neg, row_zip, add_comm]⟩
  · intro h z hz
    obtain ⟨x, _, y, _, rfl⟩ := h z hz
    exact ⟨_, Ob.zip_mem _ _ (-y) x, by rw [row_zip, map_neg, neg_neg, add_comm]⟩

theorem ExAt.surj (h : F.ExAt u d s t) {z : C.El} (hz : z ∈ (F.obj (u+d+d)).full) :
    ∃ x ∈ (F.obj (u+d)).full, ∃ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) s x + F.map (u+d) (u+d+d) t y = z :=
  row_epi_iff.mp h.epi z hz

theorem LexAt.inj (h : F.LexAt u d s t) {x x' : C.El}
    (hx : x ∈ (F.obj u).full) (hx' : x' ∈ (F.obj u).full)
    (hs : F.map u (u+d) s x = F.map u (u+d) s x')
    (ht : F.map u (u+d) t x = F.map u (u+d) t x') : x = x' :=
  h.mono.inj (by rwa [src_col]) (by rwa [src_col]) (by rw [col_apply, col_apply, hs, ht])

theorem LexAt.eq_zero (h : F.LexAt u d s t) {x : C.El}
    (hx : x ∈ (F.obj u).full)
    (hs : F.map u (u+d) s x = 0) (ht : F.map u (u+d) t x = 0) : x = 0 :=
  col_mono_iff.mp h.mono x hx hs ht

theorem LexAt.comm (h : F.LexAt u d s t) (x : C.El) :
    F.map (u+d) (u+d+d) t (F.map u (u+d) s x) =
    F.map (u+d) (u+d+d) s (F.map u (u+d) t x) := by
  have p := h.exact.apply_apply x
  rwa [col_apply, row_zip_eq_zero] at p

theorem LexAt.lift (h : F.LexAt u d s t) {x y : C.El}
    (hx : x ∈ (F.obj (u+d)).full) (hy : y ∈ (F.obj (u+d)).full)
    (he : F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y) :
    ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y := by
  obtain ⟨z, hz, eq⟩ := h.exact.lift
    (by rw [src_row]; exact Ob.zip_mem _ _ x y)
    ((row_zip_eq_zero ..).mpr he)
  rw [src_col] at hz
  rw [col_apply, Ob.zip_eq_iff (map_mem ..) (map_mem ..) hx hy] at eq
  exact ⟨z, hz, eq⟩

theorem lexAt_iff :
    F.LexAt u d s t ↔
    (∀ x ∈ (F.obj u).full, F.map u (u+d) s x = 0 → F.map u (u+d) t x = 0 → x = 0) ∧
    (∀ x ∈ (F.obj u).full, F.map (u+d) (u+d+d) t (F.map u (u+d) s x) =
      F.map (u+d) (u+d+d) s (F.map u (u+d) t x)) ∧
    (∀ x ∈ (F.obj (u+d)).full, ∀ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y →
      ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y) := by
  refine ⟨fun h => ⟨fun _ => h.eq_zero, fun x _ => h.comm x,
    fun _ hx _ hy => h.lift hx hy⟩, ?_⟩
  rintro ⟨hi, hc, hl⟩
  refine ⟨col_mono_iff.mpr hi, Exact.of_el (by wt) ?_ ?_⟩
  · rw [src_col]
    exact fun x hx => by rw [col_apply, row_zip_eq_zero]; exact hc x hx
  · rw [src_row, src_col]
    intro v hv e
    obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip hv
    rw [row_zip_eq_zero] at e
    obtain ⟨z, hz, rfl, rfl⟩ := hl x hx y hy e
    exact ⟨z, hz, col_apply ..⟩

theorem Act.map_comp_apply (h : F.Act) {u v w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) (x : C.El) :
    F.map v w t (F.map u v s x) = F.map u w (t*s) x :=
  Arr.congr_apply (h.map_comp hu hv hw hs ht) x

theorem Act.map_square (h : F.Act) {u v v' w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hv' : v' ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v'-u)) (par : w-v = v'-u) :
    F.map v w t ⊚ F.map u v s = F.map v' w s ⊚ F.map u v' t := by
  have par' : w-v' = v-u :=
    sub_eq_iff_eq_add.mpr (by calc
      w = (w-v)+v := (sub_add_cancel ..).symm
      _ = (v-u)+v' := by rw [par]; abel)
  rw [h.map_comp hu hv hw hs (par.symm ▸ ht),
      h.map_comp hu hv' hw ht (par'.symm ▸ hs), mul_comm]

theorem Act.map_square_apply (h : F.Act) {u v v' w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hv' : v' ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v'-u)) (par : w-v = v'-u) (x : C.El) :
    F.map v w t (F.map u v s x) = F.map v' w s (F.map u v' t x) :=
  Arr.congr_apply (h.map_square hu hv hv' hw hs ht par) x

theorem Act.lexAt_of_el (h : F.Act) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (p : T.Pencil d s t)
    (hi : ∀ x ∈ (F.obj u).full, F.map u (u+d) s x = 0 → F.map u (u+d) t x = 0 → x = 0)
    (hl : ∀ x ∈ (F.obj (u+d)).full, ∀ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y →
      ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y) :
    F.LexAt u d s t :=
  lexAt_iff.mpr ⟨hi, fun x _ =>
    h.map_square_apply hu hv hv hw (p.left_at u) (p.right_at u) (by simp) x, hl⟩

theorem ExAt.lexAt (h : F.ExAt u d s t) : F.LexAt u d s t :=
  ⟨h.mono, h.toExact⟩

theorem LexAt.exAt (h : F.LexAt u d s t) (he : (F.row u d s t).Epi) : F.ExAt u d s t :=
  ⟨h.exact, h.mono, he⟩

theorem exAt_iff : F.ExAt u d s t ↔ F.LexAt u d s t ∧ (F.row u d s t).Epi :=
  ⟨fun h => ⟨h.lexAt, h.epi⟩, fun h => h.1.exAt h.2⟩

theorem Ex.exAt (h : F.Ex) (hu : u ∈ F.dom) (hd : d.On F.supp) (hs : d.Step)
    (p : T.Pencil d s t) : F.ExAt u d s t :=
  (h.lexAt hu hd hs p).exAt (h.epi hu hd hs p)

theorem ex_iff :
    F.Ex ↔ Domain F.supp F.dom ∧ F.Act ∧
      ∀ ⦃u d s t⦄, u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → F.ExAt u d s t := by
  refine ⟨fun h => ⟨h.toDomain, h.toAct, fun _ _ _ _ => h.exAt⟩, ?_⟩
  rintro ⟨hd, ha, he⟩
  exact { hd, ha with
    lexAt := fun hu hon hs p => (he hu hon hs p).lexAt
    epi := fun hu hon hs p => (he hu hon hs p).epi }

theorem RawEx.rawLex (h : F.RawEx) : F.RawLex := by
  refine { h with exists_lex := ?_ }
  intro i hi
  obtain ⟨q, s, t, hq, hp, he⟩ := h.exists_ex hi
  exact ⟨q, s, t, hq, hp, fun u hu => (he u hu).lexAt⟩

namespace HomOn
variable {G : Pen T C} {a D}

theorem natural_apply (h : F.HomOn G a D) {u v s}
    (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) (x : C.El) :
    G.map u v s (a u x) = a v (F.map u v s x) :=
  Arr.congr_apply (h.natural hu hv hs) x

theorem col (h : F.HomOn G a D) (hu : u ∈ D) (hv : u+d ∈ D) (p : T.Pencil d s t) :
    G.col u d s t ⊚ a u = (a (u+d) ⊞ a (u+d)) ⊚ F.col u d s t := by
  have := h.on hv
  rwₒ [Pen.col, Arr.pair_comp, Pen.col, Arr.plus_pair,
    h.natural hu hv (p.left_at u), h.natural hu hv (p.right_at u)]

theorem row (h : F.HomOn G a D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (p : T.Pencil d s t) :
    G.row u d s t ⊚ (a (u+d) ⊞ a (u+d)) = a (u+d+d) ⊚ F.row u d s t := by
  have := h.on hv
  rwₒ [Pen.row, Arr.copair_plus, Pen.row, Arr.comp_copair, Arr.neg_comp, Arr.comp_neg,
    h.natural hv hw (p.left_at (u+d)), h.natural hv hw (p.right_at (u+d))]

end HomOn

end Pen
end OAI.NumberTheory.BSD.RADCOM
