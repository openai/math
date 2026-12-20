module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Replace
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.LinkComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.ShapeClosed
public import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Strictifying a map, optionally in commuting squares

For total PP Sym G : C → D, with C having free shape, we can
replace G up to isomorphism by a strict map. We can furthermore
ensure predicates on the resulting links which are satisfiable
pointwise and closed under constructors.

In particular suppose we have a family of constraints

    C ---G---> D
     \         |
    H \   η    | F
       \       |
        +----> E

i.e. monoidal natural isomorphisms η : FG → H for F,H strict.
We want to replace G with strict G' (with comparison ε : G → G')
such that FG' = H and Fε = η simultaneously for the whole family.

It's enough that pointwise there are possible objects for G' with
comparisons satisfying all these constraints: apply the preceding
principle for the predicate generated as conjunction of constraints.
See `Trans.Constraint`, `constraint_closed`, `square`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr

variable {C D E : Sheet}

section
variable [C.Ab] [D.Ab]

namespace Link

section
variable {G : C.Map D} [G.PP]

omit [C.Ab] in
theorem eq_zero_of_src [D.StrictZero] {l : G.Link} (h : l.src = 0) : l = 0 := by
  apply eq_zero h
  rw [← full_eq_bot, ← l.cut_full, h, full_zero, l.cut_bot]

variable [C.StrictZero] [D.StrictZero]

theorem sub_full (l : G.Link) : l.sub l.src.full = l := by
  symm
  apply eq_sub
  · rw [Ob.sub_full]
  · rw [incl_full, arr_id, cut_full, incl_full]

theorem quot_bot (l : G.Link) : l.quot ⊥ = l := by
  symm
  apply eq_quot
  · rw [Ob.quot_bot]
  · rw [proj_bot, arr_id, cut_bot, proj_bot]

end
end Link

variable [C.Tensor] [D.Tensor] [C.Tag] [D.Tag] [C.StrictZero] [D.StrictZero]
variable (G : C.Map D) [G.Total] [G.PP] [G.Sym]

/-- Shape of links over the source. -/
def linkShape : C.Shape where
  Lab := G.Link
  obj := Link.src
  zero := 0
  plus a b := a ⊞ b
  tag := Link.tag
  sub := Link.sub
  quot := Link.quot
  obj_one := by wt
  obj_mul _ _ := by wt
  obj_zero := by wt
  obj_plus _ _ := by wt
  obj_tag _ _ := by wt
  obj_sub _ _ := by wt
  obj_quot _ _ := by wt
  eq_zero _ := Link.eq_zero_of_src
  commute_tag a b := Link.tag_commute a b
  sub_inf := Link.sub_inf
  quot_inf := Link.quot_inf
  sub_full := Link.sub_full
  quot_bot := Link.quot_bot

/-- Constructor closure for a predicate on links. -/
abbrev LinkClosed (P : G.Link → Prop) : Prop := G.linkShape.Closed P

theorem linkClosed_of (P : G.Link → Prop)
    (zero : P 0) (one : P 1)
    (plus : ∀ l k, P l → P k → P (l ⊞ k))
    (mul : ∀ l k, P l → P k → P (l * k))
    (tag : ∀ l r, P l → P (l.tag r))
    (sub : ∀ l U, P l → U ≤ l.src.full → P (l.sub U))
    (quot : ∀ l U, P l → U ≤ l.src.full → P (l.quot U)) :
    G.LinkClosed P where
  zero := zero
  one := one
  plus := plus _ _
  mul := mul _ _
  tag p _ := tag _ _ p
  sub {l} p U := by
    have h := sub _ (U ⊓ _) p inf_le_right
    rw [Link.sub_inf] at h
    exact h
  quot {l} p U := by
    have h := quot _ (U ⊓ _) p inf_le_right
    rw [Link.quot_inf] at h
    exact h

theorem isStrict_of_shape {l : C.Ob → G.Link} (h : G.linkShape.IsSection l) :
    Section.IsStrict (F := G) ⟨l, fun _ => h.obj _⟩ where
  zero := h.zero
  one := h.one
  plus X Y _ _ := h.plus X Y
  mul X Y _ _ := h.mul X Y
  tag X r _ := h.tag X r
  sub X u _ _ _ := h.sub X u
  quot X u _ _ _ := h.quot X u

section
variable [C.FreeShape]

theorem exists_strict_section (P : G.Link → Prop) (closed : G.LinkClosed P)
    (surj : ∀ X, ∃ l : G.Link, l.src = X ∧ P l) :
    ∃ s : G.Section, s.IsStrict ∧ ∀ X, P (s.l X) := by
  obtain ⟨l, h, p⟩ := Shape.Closed.exists_section closed surj
  exact ⟨_, G.isStrict_of_shape h, p⟩

theorem strictify (P : G.Link → Prop) (closed : G.LinkClosed P)
    (surj : ∀ X, ∃ l : G.Link, l.src = X ∧ P l) :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'),
      ε.IsIso ∧ ε.Monoidal ∧ ∀ X, P (ε.link X) := by
  obtain ⟨s, hs, p⟩ := G.exists_strict_section P closed surj
  refine ⟨s.replace, inferInstance, inferInstance, inferInstance, s.strict hs,
    s.compare, s.isIso_compare, s.monoidal_compare, fun X => ?_⟩
  rwₒ [Section.compare_link]
  exact p X

theorem strictify_simple :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'), ε.IsIso ∧ ε.Monoidal := by
  obtain ⟨G', t, p, s, k, ε, i, m, _⟩ := G.strictify (fun _ => True) (Shape.Closed.top _)
    (fun X => ⟨G.link X, by wt, trivial⟩)
  exact ⟨G', t, p, s, k, ε, i, m⟩
end

end

namespace Trans

variable {G : C.Map D} {F : D.Map E} {H : C.Map E}

/-- Condition on the links that will ensure one commuting square. -/
def Constraint (η : (F.comp G).Trans H) (l : G.Link) : Prop :=
  F.arr l.iso = η.app l.src

section
variable [G.Total] [F.Total] [H.Total]

theorem square {G' : C.Map D} [G'.Total] (η : (F.comp G).Trans H)
    {ε : G.Trans G'} (i : ε.IsIso) (h : ∀ X, η.Constraint (ε.link X)) :
    F.comp G' = H ∧ ∀ X, F.arr (ε.app X) = η.app X := by
  have app (X) : F.arr (ε.app X) = η.app X := by
    have p := h X
    rwₒ [Constraint, iso_link, src_link] at p
    exact p
  refine ⟨ext_total (fun f => ?_), app⟩
  have k : (F.arr (ε.app f.src)).Iso := by wt
  apply k.epi.cancel (by wt) (by rw [app]; wt)
  rwₒ [comp_arr, ← arr_comp, ε.natural, arr_comp, app, app, η.natural, comp_arr]
end

section
variable [F.Total] [H.Total] (η : (F.comp G).Trans H)

theorem constraint_iff (l : G.Link) :
    η.Constraint l ↔ η.Rel ((F.link l.tgt).comp l) (H.link l.src) := by
  constructor
  · intro h
    refine ⟨by wt, ?_⟩
    rwₒ [Link.iso_comp, Map.iso_link, id_comp, Map.iso_link,
      Link.src_comp, id_comp]
    exact h
  · intro h
    have e := h.iso
    rwₒ [Link.iso_comp, Map.iso_link, id_comp, Map.iso_link,
      Link.src_comp, id_comp] at e
    exact e

end

variable [C.Ab] [D.Ab] [E.Ab] [C.Tensor] [D.Tensor] [E.Tensor]
  [C.Tag] [D.Tag] [E.Tag] [C.StrictZero] [D.StrictZero]
  [G.Total] [G.PP] [G.Sym]
  [F.Total] [F.PP] [F.Sym] [F.Strict]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

theorem constraint_closed (η : (F.comp G).Trans H) (i : η.IsIso) (m : η.Monoidal) :
    G.LinkClosed η.Constraint := by
  apply linkClosed_of
  · rw [constraint_iff, Link.src_zero, Link.tgt_zero, link_zero, link_zero, Link.comp_zero]
    exact Rel.zero η
  · rw [constraint_iff, Link.src_one, Link.tgt_one, link_one, link_one, Link.comp_one]
    exact Rel.one m
  · intro l k a b
    rw [constraint_iff] at a b ⊢
    rwₒ [Link.src_plus, Link.tgt_plus, link_plus, link_plus, Link.comp_plus]
    exact a.plus b
  · intro l k a b
    rw [constraint_iff] at a b ⊢
    rwₒ [Link.src_mul, Link.tgt_mul, link_mul, link_mul, Link.comp_mul]
    exact a.mul b m
  · intro l r a
    rw [constraint_iff] at a ⊢
    rwₒ [Link.src_tag, Link.tgt_tag, link_tag, link_tag, Link.comp_tag]
    exact a.tag r
  · intro l U a u
    rw [constraint_iff] at a ⊢
    rwₒ [Link.src_sub, Link.tgt_sub, link_sub, link_sub, ← Link.comp_sub]
    exact a.sub i.respects (by wt)
  · intro l U a u
    rw [constraint_iff] at a ⊢
    rwₒ [Link.src_quot, Link.tgt_quot, link_quot, link_quot, ← Link.comp_quot]
    exact a.quot i.respects (by wt)

/-- Single-square strictification. The lift hypothesis holds for
instance if F is an isofibration. -/
theorem strictify_square [C.FreeShape] (η : (F.comp G).Trans H)
    (i : η.IsIso) (m : η.Monoidal)
    (liftable : ∀ X, ∃ a : D.Arr, a.src = G.ob X ∧ a.Iso ∧ F.arr a = η.app X) :
    ∃ (G' : C.Map D) (_ : G'.Total) (_ : G'.PP) (_ : G'.Sym)
      (_ : G'.Strict) (ε : G.Trans G'),
      ε.IsIso ∧ ε.Monoidal ∧
      F.comp G' = H ∧ ∀ X, F.arr (ε.app X) = η.app X := by
  have p (X) : ∃ l : G.Link, l.src = X ∧ η.Constraint l := by
    obtain ⟨a, h, j, e⟩ := liftable X
    exact ⟨⟨X, a.tgt, by wt, a, by wt, j⟩, rfl, e⟩
  obtain ⟨G', t, pp, s, k, ε, ei, em, e⟩ :=
    G.strictify _ (η.constraint_closed i m) p
  exact ⟨G', t, pp, s, k, ε, ei, em, η.square ei e⟩
end Trans

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
