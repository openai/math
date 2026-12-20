module
public import OAI.NumberTheory.BSD.AG.VB.Subquot
public import OAI.NumberTheory.BSD.AG.VB.Prod

/-!
# Bicartesian squares of vector bundles

Bicartesian is in the fiberwise sense. Such squares are both pushouts and
pullbacks. Pushing out an injection along any morphism (or pulling back a
surjection) yields such a square.

Also composition of cokernels and splitting lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
variable {X Y : Space} {A B C D E F G : VB X} {p : Point X}

/-- The square
```
   f
 A → B
g↓   ↓i
 C → D
   j
```
is bicartesian. -/
structure Bicart (f : A ⟶ᵥ B) (g : A ⟶ᵥ C) (i : B ⟶ᵥ D) (j : C ⟶ᵥ D) : Prop where
  ses : SES (f.prod g) (i.coprod (-j))

variable {f : A ⟶ᵥ B} {g : A ⟶ᵥ C} {i : B ⟶ᵥ D} {j : C ⟶ᵥ D}

namespace Bicart
variable (h : Bicart f g i j)
include h

theorem w : i.comp f = j.comp g := by
  have hh := h.ses.comp_zero
  rwa [Hom.coprod_prod, Hom.neg_comp, add_neg_eq_zero] at hh

theorem pull (k : AG.Hom Y X) : Bicart (f.pull k) (g.pull k) (i.pull k) (j.pull k) :=
  ⟨h.ses.pull k⟩

theorem twist (L : Line X) : Bicart (f.twist L) (g.twist L) (i.twist L) (j.twist L) :=
  ⟨ses_iff.mpr fun p => h.ses.fiber p⟩

theorem flip : Bicart g f j i := by
  let sw : B.prod C ≃ᵥ C.prod B := {
    hom := (snd _ _).prod (fst _ _)
    inv := (snd _ _).prod (fst _ _)
    inv_hom := prod_fst_snd B C
    hom_inv := prod_fst_snd C B }
  let neg : D ≃ᵥ D := ⟨-D.id, -D.id, by simp, by simp⟩
  refine ⟨h.ses.transfer (.refl _) sw neg rfl (Hom.ext_apply fun p v => ?_)⟩
  simp [sw, neg]

theorem rank_eq (p : Point X) : B.rank + C.rank = A.rank + D.rank := by
  simpa using h.ses.rank_eq p

theorem ext_to {u v : E ⟶ᵥ A} (hf : f.comp u = f.comp v) (hg : g.comp u = g.comp v) :
    u = v := h.ses.inj.cancel (by rw [Hom.prod_comp, Hom.prod_comp, hf, hg])

theorem ext_from {u v : D ⟶ᵥ E} (hi : u.comp i = v.comp i) (hj : u.comp j = v.comp j) :
    u = v := h.ses.surj.cancel (by simp [Hom.comp_coprod, hi, hj])

section
variable (a : E ⟶ᵥ B) (b : E ⟶ᵥ C) (e : i.comp a = j.comp b)
include e

theorem exists_lift : ∃ u, f.comp u = a ∧ g.comp u = b := by
  obtain ⟨u, hu⟩ := h.ses.exists_lift (a.prod b)
    (by rw [Hom.coprod_prod, Hom.neg_comp, add_neg_eq_zero, e])
  exact ⟨u, congrArg ((fst B C).comp ·) hu, congrArg ((snd B C).comp ·) hu⟩

def lift : E ⟶ᵥ A := (h.exists_lift a b e).choose

@[simp] theorem f_lift : f.comp (h.lift a b e) = a := (h.exists_lift a b e).choose_spec.1
@[simp] theorem g_lift : g.comp (h.lift a b e) = b := (h.exists_lift a b e).choose_spec.2
end

section
variable (a : B ⟶ᵥ E) (b : C ⟶ᵥ E) (e : a.comp f = b.comp g)
include e

theorem exists_desc : ∃ u : D ⟶ᵥ E, u.comp i = a ∧ u.comp j = b := by
  obtain ⟨u, hu⟩ := h.ses.exists_desc (a.coprod (-b))
    (by rw [Hom.coprod_prod, Hom.neg_comp, add_neg_eq_zero, e])
  refine ⟨u, ?_, ?_⟩
  · simpa [Hom.assoc] using congrArg (·.comp (inl B C)) hu
  · simpa [Hom.assoc] using congrArg (·.comp (inr B C)) hu

def desc : D ⟶ᵥ E := (h.exists_desc a b e).choose

@[simp] theorem desc_i : (h.desc a b e).comp i = a := (h.exists_desc a b e).choose_spec.1
@[simp] theorem desc_j : (h.desc a b e).comp j = b := (h.exists_desc a b e).choose_spec.2
end

theorem fiber_w (p : Point X) (a) :
    i.fiber p (f.fiber p a) = j.fiber p (g.fiber p a) :=
  congrArg (fun k => k.fiber p a) h.w

theorem fiber_lift (b c) (e : i.fiber p b = j.fiber p c) :
    ∃ a, f.fiber p a = b ∧ g.fiber p a = c := by
  obtain ⟨a, ha⟩ := (h.ses.exact p ((prodFiber B C p).symm (b, c))).mp (by simp [e])
  exact ⟨a, by simpa using ha⟩

theorem fiber_span (d : D.Fiber p) : ∃ b c, i.fiber p b - j.fiber p c = d := by
  obtain ⟨v, rfl⟩ := h.ses.surj p d
  use (prodFiber B C p v).1, (prodFiber B C p v).2
  rw [sub_eq_add_neg]; rfl

theorem inj (hf : f.Inj) : j.Inj := by
  intro p
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨a, ha, rfl⟩ := h.fiber_lift 0 c (by rw [hc, map_zero])
  rw [hf p (ha.trans (map_zero _).symm), map_zero]

theorem surj (hi : i.Surj) : g.Surj := by
  intro p c
  obtain ⟨b, hb⟩ := hi p (j.fiber p c)
  exact (h.fiber_lift b c hb).imp fun _ => And.right

theorem inj_iff : f.Inj ↔ j.Inj := by
  refine ⟨h.inj, ?_⟩
  intro hj p a a' he
  have hg : g.fiber p a = g.fiber p a' := hj p (by rw [← h.fiber_w, ← h.fiber_w, he])
  exact h.ses.inj p (by rw [Hom.prod_fiber, Hom.prod_fiber, he, hg])

theorem surj_iff : i.Surj ↔ g.Surj := by
  refine ⟨h.surj, ?_⟩
  intro hg p d
  obtain ⟨b, c, rfl⟩ := h.fiber_span d
  obtain ⟨a, rfl⟩ := hg p c
  exact ⟨b - f.fiber p a, by rw [map_sub, h.fiber_w]⟩

theorem coker {k : B ⟶ᵥ E} (hf : SES f k) :
    ∃ q : D ⟶ᵥ E, SES j q ∧ q.comp i = k := by
  obtain ⟨q, rfl, he⟩ := h.exists_desc k 0 (by rw [Hom.zero_comp, hf.comp_zero])
  refine ⟨q, ses_iff.mpr fun p => split_ses (congrArg (fun m => m.fiber p) he)
    ((h.inj hf.inj).split p) (hf.surj.of_comp p) ?_, rfl⟩
  have := h.rank_eq p
  have := hf.rank_eq p
  omega

theorem ker {r : E ⟶ᵥ B} (hi : SES r i) :
    ∃ s : E ⟶ᵥ A, SES s g ∧ f.comp s = r := by
  obtain ⟨s, rfl, he⟩ := h.exists_lift r 0 (by rw [Hom.comp_zero, hi.comp_zero])
  refine ⟨s, ses_iff.mpr fun p => split_ses (congrArg (fun m => m.fiber p) he)
    (hi.inj.of_comp.split p) (h.surj hi.surj p) ?_, rfl⟩
  have := h.rank_eq p
  have := hi.rank_eq p
  omega

theorem ses_top {q : D ⟶ᵥ E} (hj : SES j q) :
    SES f (q.comp i) := by
  have h0 : (q.comp i).comp f = 0 := by
    rw [Hom.assoc, h.w, ← Hom.assoc, hj.comp_zero, Hom.zero_comp]
  refine ⟨h.inj_iff.mpr hj.inj, ?_, ?_⟩
  · intro p b
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := (hj.exact p _).mp hb
      obtain ⟨a, ha, -⟩ := h.fiber_lift b c hc.symm
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact congrArg (fun k => k.fiber p a) h0
  · intro p x
    obtain ⟨d, rfl⟩ := hj.surj p x
    obtain ⟨b, c, rfl⟩ := h.fiber_span d
    exact ⟨b, by rw [map_sub, (hj.exact p).apply_apply_eq_zero, sub_zero]; rfl⟩

theorem ses_right {s : E ⟶ᵥ A} (hg : SES s g) :
    SES (f.comp s) i := by
  have h0 : i.comp (f.comp s) = 0 := by
    rw [← Hom.assoc, h.w, Hom.assoc, hg.comp_zero, Hom.comp_zero]
  refine ⟨?_, ?_, h.surj_iff.mpr hg.surj⟩
  · intro p x y he
    apply hg.inj p
    apply h.ses.inj p
    rw [Hom.prod_fiber, Hom.prod_fiber,
      (hg.exact p).apply_apply_eq_zero, (hg.exact p).apply_apply_eq_zero]
    exact congrArg (fun b => (prodFiber B C p).symm (b, 0)) he
  · intro p b
    constructor
    · intro hb
      obtain ⟨a, ha, ha'⟩ := h.fiber_lift b 0 (by rw [hb, map_zero])
      obtain ⟨x, rfl⟩ := (hg.exact p _).mp ha'
      exact ⟨x, ha⟩
    · rintro ⟨x, rfl⟩
      exact congrArg (fun k => k.fiber p x) h0

end Bicart

namespace Hom

theorem exists_pushout (h : (f.prod g).Inj) :
    ∃ (D : VB X) (i : B ⟶ᵥ D) (j : C ⟶ᵥ D), Bicart f g i j := by
  obtain ⟨D, q, hq⟩ := h.coker
  refine ⟨D, q.comp (inl B C), -q.comp (inr B C), ⟨?_⟩⟩
  have he : (q.comp (inl B C)).coprod (q.comp (inr B C)) = q :=
    coprod_ext (by rw [coprod_inl]) (by rw [coprod_inr])
  rwa [neg_neg, he]

theorem exists_pullback (h : (i.coprod (-j)).Surj) :
    ∃ (A : VB X) (f : A ⟶ᵥ B) (g : A ⟶ᵥ C), Bicart f g i j := by
  obtain ⟨A, s, hs⟩ := h.ker
  refine ⟨A, (fst B C).comp s, (snd B C).comp s, ⟨?_⟩⟩
  rwa [← prod_comp, prod_fst_snd, id_comp]

theorem Inj.pushout (hf : f.Inj) (g : A ⟶ᵥ C) :
    ∃ (D : VB X) (i : B ⟶ᵥ D) (j : C ⟶ᵥ D), Bicart f g i j :=
  exists_pushout (Inj.of_comp (g := fst B C) hf)

theorem Surj.pullback (hi : i.Surj) (j : C ⟶ᵥ D) :
    ∃ (A : VB X) (f : A ⟶ᵥ B) (g : A ⟶ᵥ C), Bicart f g i j :=
  exists_pullback (Surj.of_comp (f := inl B C) (by rwa [coprod_inl]))

end Hom

namespace SES

theorem pushout {k : B ⟶ᵥ E} (hf : SES f k) (g : A ⟶ᵥ C) :
    ∃ (D : VB X) (i : B ⟶ᵥ D) (j : C ⟶ᵥ D) (q : D ⟶ᵥ E),
      Bicart f g i j ∧ SES j q ∧ q.comp i = k := by
  obtain ⟨D, i, j, h⟩ := hf.inj.pushout g
  obtain ⟨q, hq⟩ := h.coker hf
  exact ⟨D, i, j, q, h, hq⟩

theorem pullback {r : E ⟶ᵥ B} (hi : SES r i) (j : C ⟶ᵥ D) :
    ∃ (A : VB X) (f : A ⟶ᵥ B) (g : A ⟶ᵥ C) (s : E ⟶ᵥ A),
      Bicart f g i j ∧ SES s g ∧ f.comp s = r := by
  obtain ⟨A, f, g, h⟩ := hi.surj.pullback j
  obtain ⟨s, hs⟩ := h.ker hi
  exact ⟨A, f, g, s, h, hs⟩

theorem comp_coker {k : B ⟶ᵥ C} {l : D ⟶ᵥ E} (hf : SES f k) (hi : SES i l) :
    ∃ (F : VB X) (q : D ⟶ᵥ F) (a : C ⟶ᵥ F) (b : F ⟶ᵥ E),
      SES (i.comp f) q ∧ SES a b ∧ a.comp k = q.comp i ∧ b.comp q = l := by
  obtain ⟨F, q, a, b, h, hh, he⟩ := hi.pushout k
  exact ⟨F, q, a, b, h.ses_right hf, hh, h.w.symm, he⟩

theorem comp_ker {r : C ⟶ᵥ A} {s : E ⟶ᵥ B} (hf : SES r f) (hi : SES s i) :
    ∃ (F : VB X) (u : F ⟶ᵥ A) (a : C ⟶ᵥ F) (b : F ⟶ᵥ E),
      SES u (i.comp f) ∧ SES a b ∧ u.comp a = r ∧ f.comp u = s.comp b := by
  obtain ⟨F, u, b, a, h, hh, he⟩ := hf.pullback s
  exact ⟨F, u, a, b, h.ses_top hi, hh, he, h.w⟩

/-! ### Splitting lemma -/

variable {k : B ⟶ᵥ C} (h : SES f k)
include h

theorem leftInverse_of_rightInverse {s : C ⟶ᵥ B} (hs : k.comp s = C.id) :
    ∃ r : B ⟶ᵥ A, r.comp f = A.id ∧ r.comp s = 0 ∧ f.comp r + s.comp k = B.id := by
  obtain ⟨r, hr⟩ := h.exists_lift (B.id - s.comp k)
    (by simp [← Hom.assoc, hs])
  refine ⟨r, h.inj.cancel ?_, h.inj.cancel ?_, by rw [hr, sub_add_cancel]⟩
  · rw [← Hom.assoc, hr]
    simp [Hom.assoc, h.comp_zero]
  · rw [← Hom.assoc, hr]
    simp [Hom.assoc, hs]

theorem rightInverse_of_leftInverse {r : B ⟶ᵥ A} (hr : r.comp f = A.id) :
    ∃ s : C ⟶ᵥ B, k.comp s = C.id ∧ r.comp s = 0 ∧ f.comp r + s.comp k = B.id := by
  obtain ⟨s, hs⟩ := h.exists_desc (B.id - f.comp r)
    (by simp [Hom.assoc, hr])
  refine ⟨s, h.surj.cancel ?_, h.surj.cancel ?_, by rw [hs, add_sub_cancel]⟩
  · rw [Hom.assoc, hs]
    simp [← Hom.assoc, h.comp_zero]
  · rw [Hom.assoc, hs]
    simp [← Hom.assoc, hr]

theorem split_iff :
    (∃ r : B ⟶ᵥ A, r.comp f = A.id) ↔ ∃ s : C ⟶ᵥ B, k.comp s = C.id := by
  constructor
  · rintro ⟨r, hr⟩
    exact (h.rightInverse_of_leftInverse hr).imp fun _ => And.left
  · rintro ⟨s, hs⟩
    exact (h.leftInverse_of_rightInverse hs).imp fun _ => And.left

theorem bij_prod {r : B ⟶ᵥ A} (hr : r.comp f = A.id) :
    (r.prod k).Bij :=
  h.bij_middle (ses_inl_snd A C)
    (by rw [Hom.prod_comp, hr, h.comp_zero]; rfl)
    rfl (bij_id A) (bij_id C)

theorem bij_coprod {s : C ⟶ᵥ B} (hs : k.comp s = C.id) :
    (f.coprod s).Bij :=
  (ses_inl_snd A C).bij_middle h (by simp)
    (coprod_ext (by simp [Hom.assoc, h.comp_zero]) (by simp [Hom.assoc, hs]))
    (bij_id A) (bij_id C)

end SES
end OAI.NumberTheory.BSD.AG.VB
