module

public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C12.Division.Zoom
public import OAI.NumberTheory.BSD.C12.Recipe.API

public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge

import OAI.NumberTheory.BSD.C12.BLex.WidthRaw
import OAI.NumberTheory.BSD.C12.BLex.Split
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C03.TensPi
import OAI.NumberTheory.BSD.C06.Decor.Basic
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.C06.Decor.StrictOps

noncomputable section

namespace OAI.NumberTheory.BSD.C12.Recipe

open AC AC.Bundle

variable {A : AC} (B : A.Bundle)

/-- Two copies (as a product). -/
public abbrev twice := B ×ᵦ B

/-- Inclusions. -/
@[expose] public def inc : Bool → (B ⟶ᵦ twice B)
  | false => B.inl B
  | true => B.inr B

/-- Projections. -/
@[expose] public def pr : Bool → (twice B ⟶ᵦ B)
  | false => B.fst B
  | true => B.snd B

lemma pr_inc (i j : Bool) :
    pr B i ∘ᵦ inc B j = if i = j then B.id else 0 := by
  cases i <;> cases j <;> simp [pr, inc]

variable {B} {C : A.Bundle}

@[expose] public def mat (y : Bool → Bool → (B ⟶ᵦ C)) : twice B ⟶ᵦ twice C :=
  ∑ i, ∑ j, inc C i ∘ᵦ y i j ∘ᵦ pr B j

lemma mat_entry (y : Bool → Bool → (B ⟶ᵦ C)) (i j : Bool) :
    pr C i ∘ᵦ mat y ∘ᵦ inc B j = y i j := by
  simp_rw [mat, Hom.sum_comp, Hom.comp_sum, Hom.comp_assoc, pr_inc]
  simp_rw [← Hom.comp_assoc, pr_inc]
  cases i <;> cases j <;> simp

lemma iso_inc (e : B ≅ᵦ C) (i : Bool) :
    (e.prod e).hom ∘ᵦ inc B i = inc C i ∘ᵦ e.hom := by
  cases i <;> apply prod_ext <;> simp [inc, Hom.prodMap, ← Hom.comp_assoc] <;>
    simp [Hom.comp_assoc]

lemma iso_pr (e : B ≅ᵦ C) (i : Bool) :
    pr C i ∘ᵦ (e.prod e).hom = e.hom ∘ᵦ pr B i := by
  cases i <;> simp [pr, Hom.prodMap]

lemma allows_mat {D : A.Decor} [D.Lawful]
    {b : D.Mark B.fiber} {c : D.Mark C.fiber}
    {y : Bool → Bool → (B ⟶ᵦ C)}
    (h : ∀ i j, b.Allows c (y i j).fiber) :
    (b.prod b).Allows (c.prod c) (mat y).fiber := by
  have hi (i) : c.Allows (c.prod c) (inc C i).fiber := by
    cases i
    · exact c.allows_inl c
    · exact c.allows_inr c
  have hp (j) : (b.prod b).Allows b (pr B j).fiber := by
    cases j
    · exact b.allows_fst b
    · exact b.allows_snd b
  simp only [mat, Hom.sum_fiber, Hom.comp_fiber]
  exact .sum fun i _ => .sum fun j _ => (hi i).comp ((h i j).comp (hp j))

open ShaFiniteness Stage HeckeWeil.AR

variable {K : A.Bundle}

lemma Cert.iso {w : B ⟶ᵦ C} (h : Cert K w) {K' : A.Bundle} (e : K ≅ᵦ K') : Cert K' w :=
  ⟨h.strict, h.length.trans e.rank_eq, h.price.trans e.mass_eq⟩

lemma Cert.square {w : B ⟶ᵦ C} (h : Cert K w)
    {B' C' : A.Bundle} {w' : B' ⟶ᵦ C'}
    (e : B ≅ᵦ B') (f : C ≅ᵦ C') (sq : f.hom ∘ᵦ w = w' ∘ᵦ e.hom) :
    Cert K w' := by
  have m : e.fiber.hom.map w.fiber.ker = w'.fiber.ker := by
    have p := congrArg (fun g => g.fiber.ker) sq
    simp only [Hom.comp_fiber, Obj.Hom.ker_comp, Iso.hom_fiber,
      Obj.Iso.ker_hom, Obj.Hom.comap_bot] at p
    rw [p, Obj.Hom.map_comap_of_surjective e.fiber.bijective.2]
  constructor
  · rw [← e.isStrict_comp, ← sq, f.isStrict_comp_left]
    exact h.strict
  · rw [← m, Obj.Hom.len_map_of_injective e.fiber.bijective.1, h.length]
  · rw [← m, e.price_map, h.price]

lemma Cert.of_short {P Q : A.Bundle}
    {f : K ⟶ᵦ B} {g : B ⟶ᵦ P} {h : P ⟶ᵦ C} {j : C ⟶ᵦ Q}
    (h₁ : f.obj.Short g.obj) (h₂ : h.obj.Short j.obj) :
    Cert K (h ∘ᵦ g) := by
  have h₁' := f.short_fiber h₁
  have h₂' := h.short_fiber h₂
  have k : (h ∘ᵦ g).fiber.ker = f.fiber.map ⊤ := by
    rw [Hom.comp_fiber, Obj.Hom.ker_comp, Obj.Hom.ker_eq_bot.mpr h₂'.injective,
      Obj.Hom.comap_bot, Obj.Hom.map_top, h₁'.exact.range]
  constructor
  · exact (g.isStrict_comp_of_surjective h₁.surjective h).mpr
      (h.isStrict_of_exact h₂.exact)
  · rw [k, Obj.Hom.len_map_of_injective h₁'.injective]
    rfl
  · rw [k, f.price_map (f.isStrict_of_exact h₁.exact) h₁.injective, K.price_top]

variable [A.Tensor] {X X' Y Y' D D' : A.Bundle} {n : ℕ}

def twiceIso (e : D ≅ᵦ X ⊗ᵦ Y) : twice D ≅ᵦ X ⊗ᵦ twice Y :=
  (e.prod e).trans (tensProd X Y Y).symm

lemma twiceIso_inc (e : D ≅ᵦ X ⊗ᵦ Y) (j : Bool) :
    (twiceIso e).hom ∘ᵦ inc D j = X.id ⊗ₕᵦ inc Y j ∘ᵦ e.hom := by
  rw [twiceIso, Iso.trans_hom, Hom.comp_assoc, iso_inc, ← Hom.comp_assoc]
  cases j <;> simp only [inc, tensProd_symm_inl, tensProd_symm_inr]

lemma twiceIso_pr (e : D ≅ᵦ X ⊗ᵦ Y) (i : Bool) :
    X.id ⊗ₕᵦ pr Y i ∘ᵦ (twiceIso e).hom = e.hom ∘ᵦ pr D i := by
  rw [twiceIso, Iso.trans_hom, ← Hom.comp_assoc, ← iso_pr]
  cases i <;> simp only [pr, fst_tensProd_symm, snd_tensProd_symm]

variable (x : Fin n → X ⟶ᵦ X') (y : Fin n → Bool → Bool → Y ⟶ᵦ Y')

@[expose] public def stencil : X ⊗ᵦ twice Y ⟶ᵦ X' ⊗ᵦ twice Y' :=
  ∑ k, x k ⊗ₕᵦ mat (y k)

lemma stencil_entry (i j : Bool) :
    X'.id ⊗ₕᵦ pr Y' i ∘ᵦ stencil x y ∘ᵦ X.id ⊗ₕᵦ inc Y j =
    ∑ k, x k ⊗ₕᵦ y k i j := by
  simp only [stencil, Hom.sum_comp, Hom.comp_sum, ← Hom.tens_comp,
    Hom.id_comp, Hom.comp_id, mat_entry]

lemma stencil_square (e : D ≅ᵦ X ⊗ᵦ Y) (e' : D' ≅ᵦ X' ⊗ᵦ Y')
    (w : twice D ⟶ᵦ twice D')
    (h : ∀ i j, e'.hom ∘ᵦ pr D' i ∘ᵦ w ∘ᵦ inc D j =
      (∑ k, x k ⊗ₕᵦ y k i j) ∘ᵦ e.hom) :
    (twiceIso e').hom ∘ᵦ w = stencil x y ∘ᵦ (twiceIso e).hom := by
  have h' (i j : Bool) :
      X'.id ⊗ₕᵦ pr Y' i ∘ᵦ ((twiceIso e').hom ∘ᵦ w) ∘ᵦ inc D j =
      X'.id ⊗ₕᵦ pr Y' i ∘ᵦ (stencil x y ∘ᵦ (twiceIso e).hom) ∘ᵦ inc D j := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc, twiceIso_pr, Hom.comp_assoc, h,
      Hom.comp_assoc (stencil x y), twiceIso_inc, ← stencil_entry]
    simp only [Hom.comp_assoc]
  exact from_prod_ext
    (tensProd_ext (h' false false) (h' true false))
    (tensProd_ext (h' false true) (h' true true))

lemma stencil_cert (e : D ≅ᵦ X ⊗ᵦ Y) (e' : D' ≅ᵦ X' ⊗ᵦ Y') {P Q : A.Bundle}
    {f : K ⟶ᵦ twice D} {g : twice D ⟶ᵦ P}
    {h : P ⟶ᵦ twice D'} {k : twice D' ⟶ᵦ Q}
    (h₁ : f.obj.Short g.obj) (h₂ : h.obj.Short k.obj)
    (entries : ∀ i j, e'.hom ∘ᵦ pr D' i ∘ᵦ (h ∘ᵦ g) ∘ᵦ inc D j =
      (∑ t, x t ⊗ₕᵦ y t i j) ∘ᵦ e.hom) :
    Cert K (stencil x y) :=
  (Cert.of_short h₁ h₂).square _ _ (stencil_square x y e e' _ entries)

end OAI.NumberTheory.BSD.C12.Recipe

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C12.Recipe

open AC AC.Bundle AG
open RankCircuits.EC (Geo)

variable {A : AC} {E : Geo} {J : Scope} {i j : Axis} {s : Shape} {t : Tile}

section Pencil

variable (H : BLex (widthChart E J) A)
variable (U V : Width) (p : Bool → MarkVal)

def col : H.rawEval U ⟶ᵦ twice (H.rawEval V) :=
  (H.rawAct U V (p false)).prod (H.rawAct U V (p true))

def hor : twice (H.rawEval U) ⟶ᵦ H.rawEval V :=
  (H.rawAct U V (row p false)).desc (H.rawAct U V (row p true))

lemma pr_col (b : Bool) : pr _ b ∘ᵦ col H U V p = H.rawAct U V (p b) := by
  cases b <;> simp only [pr, col, fst_prod, snd_prod]

lemma hor_inc (b : Bool) : hor H U V p ∘ᵦ inc _ b = H.rawAct U V (row p b) := by
  cases b <;> simp only [hor, inc, Bundle.Hom.desc_inl, Bundle.Hom.desc_inr]

end Pencil

variable [EncodeAPI] [stage.GradeAPI]

lemma short_pencil
    (H : BLex (widthChart E J) A) (hh : H.Exact)
    (p : Bool → MarkVal) (hn : NoBase (p false) (p true))
    {U V W P : Width} (hp : ∀ b, p b ∈ marks E P)
    (hu : RawWidth true U) (iu : U.In J)
    (pp : RawWidth true P) (ip : P.In J)
    (e : V = U + P) (f : W = V + P) :
    (col H U V p).obj.Short (hor H V W p).obj := by
  subst V W
  exact H.short_rawPencil (hh.acyclic _) hu pp pp iu ip ip (hp false) (hp true) hn

lemma comp_zero
    (H : BLex (widthChart E J) A)
    {U V : Width}
    (hu : RawWidth true U) (iu : U.In J)
    (hv : RawWidth true V) (iv : V.In J)
    {x y : MarkVal} (hx : x ∈ marks E U) (hy : y ∈ marks E V) :
    H.rawAct U (U + V) y ∘ᵦ H.rawAct 0 U x = H.rawAct 0 (U + V) (y * x) :=
  (H.rawAct_mul .zero hu (hu.add hv) .zero iu (iu.add iv)
    (by simpa using hy) (by simpa using hx)).symm

variable [LexCogenAPI] [LexMod.XPAPI] [LexMod.XPStageAPI]

lemma split_zero [A.Tensor]
    (F : BLex (widthChart E {i}) A) (G : BLex (widthChart E {j}) A)
    (k : A.KLin Kalg) (hf : F.Exact) (hf' : F.IsLinear k)
    (hg : G.Exact) (hg' : G.IsLinear k) (hne : i ≠ j)
    {U V W : Width} (hu : GoodWidthIn {i} U) (hv : GoodWidthIn {j} V)
    (e : W = U + V) :
    let H := F.box ({i} ∪ {j}) G
    H.Exact ∧
    ∃ (a : H.rawEval 0 ≅ᵦ F.eval 0 ⊗ᵦ G.eval 0)
      (b : H.rawEval W ≅ᵦ F.eval U ⊗ᵦ G.eval V),
      ∀ x ∈ marks E U, ∀ y ∈ marks E V,
        b.hom ∘ᵦ H.rawAct 0 W (x*y) = F.act 0 U x ⊗ₕᵦ G.act 0 V y ∘ᵦ a.hom := by
  intro H
  have p : FParts₂ {i} {j} ({i} ∪ {j}) := .of_disjoint (by simpa using hne)
  let X : BLex.IsBox₂ F G H := (p.canBBox k hf' hg').isBox
  have hw : GoodWidthIn ({i} ∪ {j}) W := e.symm ▸ (hu.mono p.left).add (hv.mono p.right)
  have e₀ := (zero_add (0 : Width)).symm
  refine ⟨X.exact (p.boxOK E) hf hg,
    (H.evalIso .zero).symm.trans (X.splitTo p 0 0 0 .zero .zero e₀),
    (H.evalIso hw).symm.trans (X.splitTo p U V W hu hv e), ?_⟩
  intro x hx y hy
  rw [Iso.trans_hom, Iso.trans_hom, Bundle.Hom.comp_assoc, H.evalIso_symm_rawAct .zero hw,
    ← Bundle.Hom.comp_assoc,
    X.splitTo_naturality p 0 0 0 .zero .zero e₀ U V W hu hv e x y
      (by simpa using hx) (by simpa using hy),
    Bundle.Hom.comp_assoc]

variable [A.Tensor] (F : BLex (widthChart E {i}) A) (G : BLex (widthChart E {j}) A)

@[expose] public def arrow (s : Shape) (t : Tile) :
    F.eval 0 ⊗ᵦ twice (G.eval 0) ⟶ᵦ F.eval s.x ⊗ᵦ twice (G.eval s.y) :=
  stencil (fun k => F.act 0 s.x (t.x k)) (fun k i j => G.act 0 s.y (t.y k i j))

variable {F G} {κ : A.KLin Kalg}

public theorem cert (hf : F.Exact) (hf' : F.IsLinear κ) (hg : G.Exact) (hg' : G.IsLinear κ)
    (hs : s.Valid i j) (ht : t.On E s) :
    Cert ((F.box ({i} ∪ {j}) G).rawEval (-s.p)) (arrow F G s t) := by
  let H := F.box ({i} ∪ {j}) G
  obtain ⟨hh, a, b, e⟩ := split_zero F G κ hf hf' hg hg' hs.ne hs.x hs.y hs.eq
  apply stencil_cert _ _ a b
    (short_pencil H hh t.p t.nb_p ht.p hs.p.neg hs.p_in.neg hs.p hs.p_in
      (neg_add_cancel _).symm (zero_add _).symm)
    (short_pencil H hh t.q t.nb_q ht.q hs.p hs.p_in hs.q hs.q_in rfl rfl)
  intro i j
  rw [Bundle.Hom.comp_assoc (col ..), hor_inc, ← Bundle.Hom.comp_assoc (pr ..), pr_col,
    comp_zero H hs.p hs.p_in hs.q hs.q_in (ht.row j) (ht.q i), ← t.identity i j,
    BLex.rawAct_sum, Hom.comp_sum, Hom.sum_comp]
  exact Finset.sum_congr rfl fun k _ => e _ (ht.x k) _ (ht.y k i j)

public theorem recipeAPI [MarkAPI] : RecipeAPI where
  mixed {E A} _ κ D _ i j hne hc di dj r hr G hg hg' d₀ d₄ h₀ h₄ ha := by
    let S (q : Width) : Shape := ⟨2 • FMat.outer r, q, 4 • i.sq, 4 • j.sq⟩
    obtain ⟨q, hs, t, ht⟩ : ∃ q, (S q).Valid i j ∧ ∃ t : Tile, t.On E (S q) := by
      rcases hr with rfl | rfl
      · exact ⟨_, Shape.standard_valid hne hc, Shape.standard_tile E hne hc⟩
      · exact ⟨_, (Shape.standard_valid hne hc).flip, Shape.flip_standard_tile E hne hc⟩
    refine ⟨twice (G.eval 0), twice (G.eval (4 • j.sq)), d₀.prod d₀, d₄.prod d₄,
      t.n, t.x, fun k => mat fun b c => G.act 0 (4 • j.sq) (t.y k b c),
      ?_, ?_, ht.x, ?_, ?_⟩
    · rw [Decor.Mark.form_prod, h₀]
      exact (Bundle.prod_form ..).symm
    · rw [Decor.Mark.form_prod, h₄]
      exact (Bundle.prod_form ..).symm
    · exact fun k => allows_mat (fun b c => ha _ (ht.y k b c))
    · intro F hf hf'
      exact (cert hf hf' hg hg' hs ht).iso
        ((F.box ({i} ∪ {j}) G).evalIso (hs.good_p di dj).neg).symm


end OAI.NumberTheory.BSD.C12.Recipe
