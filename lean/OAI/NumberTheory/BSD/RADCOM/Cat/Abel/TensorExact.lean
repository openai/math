module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.TensorLaws
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic

/-!
# Exactness and strict preservation
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book.Compatible
open Ob Arr

variable {C D : Sheet} {I J K I' J' K' T S : Tile C} {a b c a' b' c' : C.Arr}
variable {j : C.Map D} [j.PP] [j.Total]
variable {f g f' g' : D.Arr}
variable [C.Tensor] [C.Rectangle]
variable [D.Tensor] {w : Book j} (p : w.Compatible)
include p

section
variable [j.Embeds] [D.Reg]

lemma epi_whisker (e : f.Epi) (K : Tile C) : (f * (w.idx K).id).Epi := by
  obtain ⟨I, hi⟩ := w.idx.surjective f.src
  obtain ⟨J, hj⟩ := w.idx.surjective f.tgt
  obtain ⟨T,a,b,t,cov⟩ := has_test (w.page I) (w.page J) (f := f) ⟨hi.symm,hj.symm⟩
  have u := p.checks t (w.acts_id K).check
  rw [u.epi_iff (t.left.mul_cover (.id K) cov K.cover_id), imCore_mul t.right,
    (t.epi_iff cov).mp e, Tile.mul_hi]
  exact sup_eq_left.mpr (mul_le_mul' le_rfl K.led)

variable [C.FlatRects]

lemma exact_whisker (ex : Exact f g) (cond : g.Epi ∨ Clean K) :
    Exact (f * (w.idx K).id) (g * (w.idx K).id) := by
  have hf := w.on_idx f
  rw [ex.mid] at hf
  obtain ⟨_,_,_,t,cov⟩ := has_test (w.page _) (w.page _) hf
  obtain ⟨_,_,_,u,cov'⟩ := has_test (w.page _) (w.page _) (w.on_idx g)
  apply (p.checks t (w.acts_id K).check).of_exact_core
    (t.left.mul_cover (.id K) cov K.cover_id)
    (p.checks u (w.acts_id K).check)
    (u.left.mul_cover (.id K) cov' K.cover_id)
  rw [u.epi_iff cov'] at cond
  rw [imCore_mul t.right, kerCore_mul u.left u.right cov' cond, t.exact_core cov u cov' ex]

lemma flat (h : Clean K) : (w.idx K).Flat := fun _ _ ex => p.exact_whisker ex (.inr h)

lemma rightExact : D.RightExact where
  epi X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ e => p.epi_whisker e K
  exact X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact fun _ _ ex e => p.exact_whisker ex (.inl e)

lemma biexact (h : C.PureRects) : D.Biexact where
  flat X := by
    obtain ⟨K,rfl⟩ := w.idx.surjective X
    exact p.flat (.inr h)

lemma flatImage : j.FlatImage where
  flat_sub {X P i} d hi mi := by
    obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj X d _ (hi.tgt ▸ i.im_le_full)
    let s : D.Slice := { host := j.ob X, obj := P, mid := P, i := i, p := P.id }
    have hs : s.Valid := ⟨hi, on_self _, mi, epi_id _⟩
    let I := Tile.sub X U hu
    let A := w.page I
    have lo : A.lo = s.lo := by
      rw [A.eq_lo, s.lo_eq]
      change j.cut ⊥ = i.map P.id.ker
      rw [ker_id, map_bot, j.cut_bot]
    obtain ⟨r, hr, iso⟩ := A.valid.exists_over_iso hs A.eq_host lo (A.eq_hi.trans e)
    exact (p.flat (K := I) (.inl rfl)).iso hr.obj iso

end

lemma acts_mul (h : w.Acts I J f a) (k : w.Acts I' J' g b) :
    w.Acts (I*I') (J*J') (f*g) (a*b) := by
  unfold Acts
  rw [Tile.mul_X, Ob.id_mul]
  exact p.checks h.check k.check

lemma ob_one : j.ob 1 = 1 := (w.idx_all 1).symm.trans p.one

lemma ob_mul (X Y) : j.ob (X*Y) = j.ob X * j.ob Y := by
  rw [← w.idx_all, Tile.all_mul, p.prod, w.idx_all, w.idx_all]

lemma arr_mul (a b : C.Arr) : j.arr (a*b) = j.arr a * j.arr b := by
  have h := w.acts_arr (a.on_self.mul b.on_self)
  rw [Tile.all_mul, Tile.all_mul] at h
  exact h.unique (p.acts_mul (w.acts_arr a.on_self) (w.acts_arr b.on_self))

lemma arr_swap (X Y : C.Ob) : j.arr (X.swap Y) = (j.ob X).swap (j.ob Y) := by
  have h := w.acts_arr (swap_on X Y)
  rw [Tile.all_mul, Tile.all_mul] at h
  rw [← w.idx_all, ← w.idx_all]
  exact h.unique (p.swap _ _)

omit [C.Tensor] [C.Rectangle] [D.Tensor] p in
private lemma im_inc {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full)
    (h : w.Acts (.sub X U hu) (.all X) f X.id) :
    f.im = j.cut U := by
  have e := h.check.pull_im (Tile.cover_id _)
  have tgt := h.on.tgt.trans (w.idx_all X)
  rw [w.page_all, Window.full_pull _ (tgt ▸ f.im_le_full)] at e
  change f.im = j.cut (X.id.map U ⊔ ⊥) at e
  rwa [sup_bot_eq, map_id, inf_eq_left.mpr hu] at e

omit p in
private lemma sub_mul {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Tile.sub X U hu * Tile.sub Y V hv =
      Tile.sub (X*Y) (U*V) (Cut.mul_le_full hu hv) := by
  apply Tile.ext
  · rfl
  · rfl
  · change ⊥ * V ⊔ U * ⊥ = ⊥
    simp

lemma cut_mul [D.Reg] [D.Rectangle] {X Y : C.Ob} {U V : C.Cut}
    (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    j.cut (U*V) = j.cut U * j.cut V := by
  have c : Carries (.sub X U hu) (.all X) X.id := .byId rfl hu le_rfl
  have c' : Carries (.sub Y V hv) (.all Y) Y.id := .byId rfl hv le_rfl
  obtain ⟨f,h⟩ := w.has_act c
  obtain ⟨g,k⟩ := w.has_act c'
  have t := p.acts_mul h k
  rw [sub_mul, ← Tile.all_mul, ← Ob.id_mul] at t
  rw [← im_inc _ t, im_mul, im_inc hu h, im_inc hv k]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel.Book.Compatible
