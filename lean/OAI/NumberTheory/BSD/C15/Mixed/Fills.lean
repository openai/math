module

public import OAI.NumberTheory.BSD.C15.Mixed.Transfer
public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.C07.Horiz.Linear
public import OAI.NumberTheory.BSD.C07.Horiz.WallAPI
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.C06.LexCut.FiniteJoin
public import OAI.NumberTheory.BSD.C06.Lex.Length

import OAI.NumberTheory.BSD.C13.Light.Join
import OAI.NumberTheory.BSD.C07.OK.Nonzero
import OAI.NumberTheory.BSD.C15.Mixed.Attachments
import OAI.NumberTheory.BSD.C15.Mixed.Pattern
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C12.BLex.Split
import OAI.NumberTheory.BSD.C12.BLex.WidthMove
import OAI.NumberTheory.BSD.C12.BLex.Tensor
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C13.Frame.Positive
import OAI.NumberTheory.BSD.C03.Form.TwistMaps
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Building the mixed system

* Pure splitting and goodness
* Literal multiplier
* Binary splitting
* Injectivity of shortening; triangle
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage.Obj Filter
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed

open Horiz AC FMat

/-!
## Pure splitting and goodness

The mixed module is an external product of a plain marker
module and a Gram auxiliary line module (itself an external
product over individual axes). Its mixed-width evaluation is
good as soon as the marker block is positive (and the shape valid).
-/

section

variable {X : Case} {S : ArithSys}
variable {z u : Scope}

section Aux

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]

namespace Seed

variable (F : Seed X S)

private theorem auxBox (hu : Uniform u .E) :
    BLex.CanBox (s := fun i : u => {i.val}) S.k u (fun i : u => F.atom i.val) :=
  (FParts.singletons u).canBBox S.k fun i =>
    F.atom_linear (hu.mono (Finset.singleton_subset_iff.mpr i.property))

private theorem exact_aux (hu : Uniform u .E) :
    (F.aux u).Exact :=
  (F.auxBox hu).isBox.exact ((FParts.singletons u).boxOK X.E) fun i =>
    F.atom_exact (hu.mono (Finset.singleton_subset_iff.mpr i.property))

end Seed
end Aux

namespace Bank

variable (F : Bank X S)

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI] [PlainLinear]

private theorem xp (h : Frame z u) :
    Nonempty (BLex.IsBox₂ (plain S.coord X.E z) (F.aux u) (F.moduleOn z u)) := by
  rw [moduleOn_def]
  exact ⟨(h.parts.canBBox S.k (plain_isLinear S X.E ⟨_, h.unif_z⟩)
    (F.auxBox h.unif_u).isLinear).isBox⟩

variable [AG.stage.GradeAPI]

private theorem pure [AG.EncodeAPI] : F.PureLaw F.pureSplit := by
  classical
  let x z u h := (F.xp (z := z) (u := u) h).some
  let i (s : Shape) (m n : Width) (h : s.Pure m n) :=
    (x s.z s.u h.toFrame).splitTo h.parts m n s.w h.mz h.nu h.eq
  apply F.pureSplit_spec
  refine ⟨(fun s m n => if h : s.Pure m n then (i s m n h).hom else 0), ?_⟩
  constructor
  · intro s m n h
    rw [dite_eq_left h]
    exact (i s m n h).obj.bijective
  · intro z u w w' m n m' n' a b h h' ha hb
    rw [dite_eq_left h', dite_eq_left h, F.act_mk]
    exact (x z u h.toFrame).splitTo_naturality h.parts
      m n w h.mz h.nu h.eq m' n' w' h'.mz h'.nu h'.eq a b ha hb

variable [LexSiteAPI] [AG.stage.PDDAPI] [PlainAPI]

private theorem goodModule {s : Shape} (hs : s.Good) :
    (F.moduleOn s.z s.u).Good s.w := by
  obtain ⟨n, low, npos⟩ := (hs.split_pos.lower_sandwich.and (eventually_gt_atTop 0)).exists
  rw [hs.split_m, hs.split_u] at low
  let m := (1 / (n : ℚ)) • projW s.z
  let k := -(n • projW s.u)
  have hm : Pos s.z m := (Pos.proj ⟨_, hs.unif_z⟩).smul (by positivity)
  have hk : GoodWidthIn s.u k := ((GoodWidthIn.proj hs.unif_u.2).nsmul n).neg
  have g := (F.xp hs.toFrame).some.over.good hs.parts
      ((plainLaws ..).good hm) ((F.exact_aux hs.unif_u).good hk)
  exact g.of_pd hs.valid (show (s.w - (m + k)).PD (s.z ∪ s.u) from
    by simpa only [m, k, ← sub_eq_add_neg] using low)

public theorem pureAPI [AG.EncodeAPI] : PureAPI := by
  exact {
    aux_linear F _ hu := (F.auxBox hu).isLinear
    aux_exact F _ hu := F.exact_aux hu
    linear F _ _ h := (F.xp h).some.isLinear_right (h.parts.boxOK _) (F.auxBox h.unif_u).isLinear
    good F _ hs := F.goodModule hs
    pureLaw F := F.pure
  }

end Bank
end

/-!
## The literal multiplier on the mixed family

Integral external product on pure widths, grid extension.
Thus actual models for all valid widths. This finishes the proof
of the multiplier laws.
-/

private lemma ext_tw {A : AC} [A.Tensor] {L : A.Form A.G.unit}
    {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
    (h : B.Integral (L.tw D) f) (Z : A.Bundle) :
    (B ⊗ᵦ Z).Integral (L.tw (D ⊗ᵦ Z)) (f ⊗ₕ Z.fiber.id) := by
  have t := h.tens Z.id.integral
  rw [← Bundle.form_integral, Bundle.tens_form, Bundle.tens_form, Form.form_tw] at t
  rw [← Bundle.form_integral, Form.form_tw, Bundle.tens_form, Bundle.tens_form, Form.twist_tens]
  exact t

section
variable [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]

/-- Extend generic maps integral up to twisting, naturally on a grid.
    Note the action equation on the extension can use arbitrary indices (encoding
    and rounding built in). -/
private lemma extend
    {A : AC} [A.Tensor] {J : Scope} {E : RankCircuits.EC.Geo}
    (G : BLex (widthChart E J) A)
    (L : A.Form A.G.unit) {d : Width} (hd : GoodWidthIn J d)
    {D : Set Width} (hD : IsGrid J D)
    (p : ∀ w ∈ D, (G.eval w).fiber ⟶ₒ (G.eval (w + d)).fiber)
    (hi : ∀ w hw, (G.eval w).Integral (L.tw (G.eval (w + d))) (p w hw))
    (hn : ∀ v hv w hw, ∀ x ∈ marks E (w - v),
      (G.act (v + d) (w + d) x).fiber ∘ₒ p v hv = p w hw ∘ₒ (G.act v w x).fiber) :
    ∃ k : ∀ w, (G.eval w).fiber ⟶ₒ (G.eval (w + d)).fiber,
      (∀ w hw, k w = p w hw) ∧
      (∀ w, (G.eval w).Integral (L.tw (G.eval (w + d))) (k w)) ∧
      (∀ v w x, (G.act (v + d) (w + d) x).fiber ∘ₒ k v = k w ∘ₒ (G.act v w x).fiber) := by
  let H := (G.shift hd).tw L
  have ha v w x : (H.act v w x).fiber = (G.act (v + d) (w + d) x).fiber :=
    G.gen.shift_act hd v w x
  let q : ∀ w ∈ D, G.eval w ⟶ᵦ H.eval w := fun w hw => (hi w hw).lift
  have h v hv w hw x (hx : x ∈ marks E (w - v)) :
      q w hw ∘ᵦ G.act v w x = H.act v w x ∘ᵦ q v hv := by
    refine Bundle.Hom.ext_fiber ?_
    rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, ha]
    exact (hn v hv w hw x hx).symm
  let k := BLex.Hom.ofGrid hD q h
  have hk w hw : k.eval w = q w hw := BLex.Hom.ofGrid_eval hD q h hw
  refine ⟨fun w => (k.eval w).fiber, ?_, fun w => (k.eval w).integral, ?_⟩
  · intro w hw
    exact congrArg Bundle.Hom.fiber (hk w hw)
  · intro v w x
    rw [← ha, ← Bundle.Hom.comp_fiber, ← k.naturality_act]
    rfl

end

namespace Bank

variable {X : Case} {S : ArithSys} (F : Bank X S) {z u : Scope}
variable {m p n v w d : Width} {f : ℕ+ → MarkVal} {b : Lit.Budget ⊤}

/-! ### Existence on pure widths -/

variable [PlainAPI] [OKAPI]

private lemma plain_comm {m' p' : Width}
    (h : Step z m p d) (h' : Step z m' p' d)
    (hf : OK X.E d f b) {x} (hx : x ∈ marks X.E (m' - m)) :
    (plain S.coord X.E z).gen.act p p' x ∘ₒ Horiz.mul S.coord X.E z m p f =
      Horiz.mul S.coord X.E z m' p' f ∘ₒ (plain S.coord X.E z).gen.act m m' x := by
  have g : Step z m m' (m' - m) := ⟨h.src, h'.src, rfl⟩
  have g' : Step z p p' (m' - m) :=
    ⟨h.tgt, h'.tgt, (sub_eq_sub_iff_sub_eq_sub).mpr (h'.diff.trans h.diff.symm)⟩
  have hx' := ok_pluck (h'.src.good.sub h.src.good).1.toRawWidth hx
  rw [← (plainLaws ..).mul_pluck g hx, ← (plainLaws ..).mul_pluck g' hx,
    (plainLaws ..).mul_comp h g' hf hx', (plainLaws ..).mul_comp g h' hx' hf, mul_comm f]

omit [PlainAPI] [OKAPI] in
private lemma poster_mul [PureAPI] {m' n' x y}
    (h : Shape.Pure ⟨z, u, w⟩ m n)
    (h' : Shape.Pure ⟨z, u, m' + n'⟩ m' n')
    (hx : x ∈ marks X.E (m' - m)) (hy : y ∈ marks X.E (n' - n)) :
    F.poster ⟨z, u, w⟩ z u m' n' (x * y) =
      (plain S.coord X.E z).gen.act m m' x ⊗ₕ (F.aux u).gen.act n n' y ∘ₒ
        (F.pureSplit ⟨z, u, w⟩ m n).fiber :=
  congrArg Bundle.Hom.fiber (F.pureLaw.act h h' hx hy)

variable [PureAPI] [MarkAPI]

private lemma models_of_pure
    (hs : Shape.Pure ⟨z, u, v⟩ m n)
    (ht : Shape.Pure ⟨z, u, w⟩ p n)
    (hf : OK X.E (p - m) f b)
    {k : (F.obj ⟨z, u, v⟩).fiber ⟶ₒ (F.obj ⟨z, u, w⟩).fiber}
    (hk : (F.pureSplit ⟨z, u, w⟩ p n).fiber ∘ₒ k =
      Horiz.mul S.coord X.E z m p f ⊗ₕ ((F.aux u).eval n).fiber.id ∘ₒ
        (F.pureSplit ⟨z, u, v⟩ m n).fiber) :
    F.Models ⟨z, u, v⟩ ⟨z, u, w⟩ f k := by
  intro z' u' m' p' n' d h g x hx
  have hz : z = z' := h.same.1
  have hu : u = u' := h.same.2
  subst z' u'
  have step := Shape.Step.pureMk hs ht
  have l := hs.ray.step ht.ray step
  have l' := h.step g step
  have e : p' - p = m' - m := (sub_eq_sub_iff_sub_eq_sub).mpr l'.diff
  obtain rfl := h.diff
  refine hs.section_induction h.pure hx ?_ ?_
  · intro x hx y hy
    have hx' : x ∈ marks X.E (p' - p) := by rw [e]; exact hx
    rw [F.poster_mul ht g.pure hx' hy, F.poster_mul hs h.pure hx hy, Hom.assoc, hk,
      Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc, Hom.id_comp, Hom.comp_id,
      plain_comm l l' hf hx]
  · intro x y a b
    unfold poster at *
    rw [F.act_add, F.act_add, Bundle.Hom.add_fiber, Bundle.Hom.add_fiber, Hom.comp_add,
      Hom.add_comp, a, b, Hom.comp_add, Hom.comp_add]

private lemma exists_models_pure
    (hs : Shape.Pure ⟨z, u, v⟩ m n)
    (ht : Shape.Pure ⟨z, u, w⟩ p n)
    (hf : OK X.E (p - m) f b) :
    ∃ k, F.Models ⟨z, u, v⟩ ⟨z, u, w⟩ f k ∧
      (F.obj ⟨z, u, v⟩).Integral (S.coord.tw b (F.obj ⟨z, u, w⟩)) k := by
  have h := hs.ray.step ht.ray (.pureMk hs ht)
  have g := ext_tw ((plainLaws S.coord X.E).mul_integral h hf) ((F.aux u).eval n)
  refine ⟨_, ?_, ((F.pureIso ht).symm.hom.integral.tw _).comp
    (g.comp (F.pureSplit _ _ _).integral)⟩
  apply F.models_of_pure hs ht hf
  rw [← Hom.assoc, ← F.pureIso_fiber_hom ht]
  simp [-pureIso_fiber_hom]

variable [LexPSD] [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]

private lemma exists_models
    (fr : Frame z u) (hv : GoodWidthIn (z ∪ u) v) (hd : GoodWidthIn z d)
    (hf : OK X.E d f b) :
    ∃ k, F.Models ⟨z, u, v⟩ ⟨z, u, v + d⟩ f k ∧
      (F.obj ⟨z, u, v⟩).Integral (S.coord.tw b (F.obj ⟨z, u, v + d⟩)) k := by
  let D := {w | ∃ m n, Shape.Pure ⟨z, u, w⟩ m n}
  have grid : IsGrid (z ∪ u) D := Shape.pure_grid fr
  have st w (hw : GoodWidthIn (z ∪ u) w) : Shape.Step ⟨z, u, w⟩ ⟨z, u, w + d⟩ d :=
    .inc ⟨fr, hw⟩ hd
  have h w (hw : w ∈ D) : ∃ k, F.Models ⟨z, u, w⟩ ⟨z, u, w + d⟩ f k ∧
      (F.obj ⟨z, u, w⟩).Integral (S.coord.tw b (F.obj ⟨z, u, w + d⟩)) k := by
    obtain ⟨m, n, g⟩ := hw
    exact F.exists_models_pure g (g.inc_z hd) (by simpa using hf)
  choose p mp ip using h
  have np v hv w hw x (hx : x ∈ marks X.E (w - v)) :
      ((F.moduleOn z u).act (v + d) (w + d) x).fiber ∘ₒ p v hv =
        p w hw ∘ₒ ((F.moduleOn z u).act v w x).fiber := by
    rw [← F.act_mk, ← F.act_mk]
    exact (mp v hv).act (st _ (grid.valid hv)) (st _ (grid.valid hw))
      (.make fr (grid.valid hv) (grid.valid hw)) hx (mp w hw)
  obtain ⟨k, e, ik, nk⟩ := extend (F.moduleOn z u) (S.coord.line b)
    (hd.mono Finset.subset_union_left) grid p ip np
  refine ⟨k v, ?_, ik v⟩
  intro z' u' m p' n c h g x _
  have hz : z = z' := h.same.1
  have hu : u = u' := h.same.2
  subst z' u'
  have eq : p' + n = (m + n) + d := by
    rw [← (h.step g (st v hv)).diff, add_right_comm m, add_sub_cancel]
  have hw : m + n ∈ D := ⟨m, n, h.pure⟩
  have ht : Shape.Pure ⟨z, u, m + n + d⟩ p' n := by rw [← eq]; exact g.pure
  rw [poster, poster, eq, Hom.assoc, F.act_mk, F.act_mk, nk, e _ hw,
    ← Hom.assoc, (mp _ hw).pure h.pure ht, Hom.assoc]

public theorem mulAPI : MulAPI := by
  constructor
  intro X S F
  apply F.mulLaw_of_models
  intro s t d f b h hf
  rw [← h.inc_eq]
  exact F.exists_models h.left.toFrame h.left.valid h.mark hf

end Bank

/-!
## Binary splitting

Here we obtain
* loose splitting via an atomization pattern;
* binary splitting by its extension.

For the last, work on fixed frames with widths loose, a grid.
On those grids we have splitting isos, natural on products of
sections, from the atomization pattern. Upgrade to an external
product, getting splitting isos on all valid widths agreeing with the
given ones on the grids. As proved in Ascent, this suffices:
we have verified needed coherence on the grids and can test there.
-/

namespace Bank

variable {X : Case} {S : ArithSys}
variable (F : Bank X S)
variable {z u : Scope}

/-! ### Atomization -/

open Stage

private theorem paste
    {A : AC} [A.Tensor] {X M N P X' M' N' P' : A.Bundle}
    (i : X ≅ᵦ M ⊗ᵦ N) (i' : X' ≅ᵦ M' ⊗ᵦ N')
    (j : N ≅ᵦ P) (j' : N' ≅ᵦ P')
    {x : X.fiber ⟶ₒ X'.fiber} {m : M.fiber ⟶ₒ M'.fiber}
    {n : N.fiber ⟶ₒ N'.fiber} {p : P.fiber ⟶ₒ P'.fiber}
    (h : i'.fiber.hom ∘ₒ x = m ⊗ₕ n ∘ₒ i.fiber.hom)
    (k : Sq n p j.fiber.hom j'.fiber.hom) :
    Sq x (m ⊗ₕ p)
      (i.trans ((Bundle.Iso.refl _).tens j)).fiber.hom
      (i'.trans ((Bundle.Iso.refl _).tens j')).fiber.hom :=
  (Sq.mk h.symm).horiz ((Sq.hid m).tens k)

section

variable [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI] [AG.stage.GradeAPI]

variable {a a' : Axis → Width}

private def panelIso (hu : Uniform u .E) (ha : ∀ i ∈ u, GoodWidthIn {i} (a i)) :
    (F.aux u).eval (∑ i ∈ u, a i) ≅ᵦ F.panel a u :=
  (F.auxBox hu).isBox.splitTo (FParts.singletons u) (fun i => a i.val) _
    (fun i => ha _ i.property) (Finset.sum_attach u a).symm

variable [AG.EncodeAPI]

private theorem panelIso_nat (hu : Uniform u .E)
    (ha : ∀ i ∈ u, GoodWidthIn {i} (a i))
    (ha' : ∀ i ∈ u, GoodWidthIn {i} (a' i))
    {y : Axis → MarkVal} (hy : ∀ i ∈ u, y i ∈ marks X.E (a' i - a i)) :
    Sq ((F.aux u).act (∑ i ∈ u, a i) (∑ i ∈ u, a' i) (∏ i ∈ u, y i)).fiber
      (F.panelAct a a' u y).fiber
      (F.panelIso hu ha).fiber.hom (F.panelIso hu ha').fiber.hom := by
  rw [← Finset.prod_attach u y]
  constructor
  exact congrArg Bundle.Hom.fiber
    ((F.auxBox hu).isBox.splitTo_naturality (FParts.singletons u)
      (fun i => a i.val) _ (fun i => ha _ i.property) (Finset.sum_attach u a).symm
      (fun i => a' i.val) _ (fun i => ha' _ i.property) (Finset.sum_attach u a').symm
      (fun i => y i.val) (fun i => hy _ i.property)).symm

private theorem patternExists [PureAPI] [MulAPI] [MarkAPI] :
    Nonempty F.Pattern := by
  refine ⟨{
    iso := fun hs => (F.pureIso hs.toPure).trans
      ((Bundle.Iso.refl _).tens (F.panelIso hs.unif_u hs.atom))
    mul := ?_
    nat := ?_
  }⟩
  · intro s a w f b hs hs' hf
    exact paste _ _ _ _
      (F.mulLaw.pure (z := s.z) (w := s.w) (w' := w) hs.toPure hs'.toPure hf) (.vid _)
  · intro s a a' w x y hs hs' hx hy
    have hp : (∏ i ∈ s.u, y i) ∈ marks X.E ((∑ i ∈ s.u, a' i) - ∑ i ∈ s.u, a i) := by
      rw [← Finset.sum_sub_distrib]
      exact prod_mem_sections hy
    exact paste _ _ _ _
      (congrArg Bundle.Hom.fiber
        (F.pureLaw.act (z := s.z) (w := s.w) (w' := w) hs.toPure hs'.toPure hx hp))
      (F.panelIso_nat hs.unif_u hs.atom hs'.atom hy)

end

/-! ### Upgrading the patch -/

variable [AG.stage.GradeAPI] [AG.stage.SetupAPI] [AG.EncodeAPI] [MarkAPI]
variable [LexMod.XPUpgradeAPI]

private abbrev LooseSet (z u : Scope) : Set Width :=
  {w | ∃ m a, Shape.Loose ⟨z, u, w⟩ m a}

/-- On fixed frames, the patch on loose widths extends to an
external product. -/
private theorem up {F : Bank X S} (P : F.Patch)
    (z₁ u₁ z₂ u₂ : Scope) (hs : Frame z₁ u₁) (ht : Frame z₂ u₂)
    (p : FParts₂ (z₁ ∪ u₁) (z₂ ∪ u₂) ((z₁ ∪ z₂) ∪ (u₁ ∪ u₂))) :
    ∃ x : BLex.IsBox₂ (F.moduleOn z₁ u₁) (F.moduleOn z₂ u₂)
        (F.moduleOn (z₁ ∪ z₂) (u₁ ∪ u₂)),
    ∀ w v a (hs : Shape.Free ⟨z₁, u₁, w⟩ a) (ht : Shape.Free ⟨z₂, u₂, v⟩ a),
      x.split p w v hs.valid.valid ht.valid.valid =
        P.iso (hs.valid.join ht.valid p.disj) hs ht := by
  have g := Shape.loose_grid hs
  have g' := Shape.loose_grid ht
  have r (w : LooseSet z₁ u₁) (v : LooseSet z₂ u₂) :
      ∃ a, Shape.Free ⟨z₁, u₁, w.val⟩ a ∧ Shape.Free ⟨z₂, u₂, v.val⟩ a := by
    obtain ⟨_, _, h⟩ := w.property
    obtain ⟨_, _, h'⟩ := v.property
    exact h.free.amalgamate h'.free p.disj
  choose a l r using r
  have j := fun w v => (l w v).valid.join (r w v).valid p.disj
  obtain ⟨x, h⟩ := BLex.XP₂.splitUpgrade
    (F₁ := F.moduleOn z₁ u₁) (F₂ := F.moduleOn z₂ u₂)
    (G := F.moduleOn (z₁ ∪ z₂) (u₁ ∪ u₂)) p
    (fun w : LooseSet z₁ u₁ => w.val) (fun v : LooseSet z₂ u₂ => v.val)
    (fun w => g.valid w.property) (fun v => g'.valid v.property) (g.cogen X.E) (g'.cogen X.E)
    (fun w v => w.val + v.val) (fun _ _ => rfl)
    (fun w v => P.iso (j w v) (l w v) (r w v))
    (by
      intro w v w' v' x y hx hy
      rw [← F.act_mk, ← F.act_mk, ← F.act_mk]
      refine Bundle.Hom.ext_fiber ?_
      exact (P.nat (j w v) (j w' v')
        (.make hs (g.valid w.property) (g.valid w'.property))
        (.make ht (g'.valid v.property) (g'.valid v'.property))
        (l w v) (r w v) (l w' v') (r w' v') hx hy).w.symm)
  refine ⟨x, fun w v _ hl hr => ?_⟩
  exact (h ⟨w, _, _, hl⟩ ⟨v, _, _, hr⟩).trans (P.uniq _ _ _ hl hr)

private theorem covered {F : Bank X S} (P : F.Patch) :
    Nonempty (Cover P) := by
  choose x hx using up P
  let xp (s t : Shape) (j : s.Join t (s + t)) :=
    x s.z s.u t.z t.u j.left.toFrame j.right.toFrame j.parts
  let i (s t : Shape) (j : s.Join t (s + t)) :
      F.obj (s + t) ≅ᵦ F.obj s ⊗ᵦ F.obj t :=
    (xp s t j).split j.parts s.w t.w j.left.valid j.right.valid
  refine ⟨{
    iso := fun {s t _} j => j.sum ▸ i s t (j.left.join j.right j.apart)
    localEq := ?_
    nat := ?_
  }⟩
  · intro s t r a j hs ht
    obtain rfl := j.sum
    exact hx s.z s.u t.z t.u j.left.toFrame j.right.toFrame j.parts s.w t.w a hs ht
  · intro s t r s' t' r' d e f g j j' ds dt hf hg
    obtain rfl := j.sum
    obtain rfl := j'.sum
    obtain ⟨z, u, w⟩ := s
    obtain ⟨z₂, u₂, v⟩ := t
    obtain ⟨w', rfl⟩ := ds.same.build
    obtain ⟨v', rfl⟩ := dt.same.build
    obtain rfl := ds.diff
    obtain rfl := dt.diff
    constructor
    rw [F.act_mk, F.act_mk]
    have total := F.act_mk (z ∪ z₂) (u ∪ u₂) (w + v) (w' + v') (f * g)
    change F.act (⟨z, u, w⟩ + ⟨z₂, u₂, v⟩) (⟨z, u, w'⟩ + ⟨z₂, u₂, v'⟩) _ = _ at total
    rw [total]
    exact congrArg Bundle.Hom.fiber
      ((xp _ _ j).split_naturality j.parts
        w v j.left.valid j.right.valid w' v' j'.left.valid j'.right.valid f g hf hg).symm

public theorem splitAPI [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]
    [PureAPI] [MulAPI] [LexPSD] [PlainAPI] [OKAPI] :
    SplitAPI := by
  constructor
  intro X S F
  obtain ⟨a⟩ := F.patternExists
  obtain ⟨p⟩ := a.patch
  obtain ⟨c⟩ := covered p
  exact c.splitLaw

end Bank

open OrderDual

variable [PureAPI] [MulAPI] [TorsAPI]

public theorem shortAPI [LexPSD] [PlainAPI] [PMarkAPI] [MarkAPI] :
    ShortAPI := by
  constructor
  intro X S F s t v h st hv P hh
  have g := ok_tors X.E hv.row P.isOfFinAddOrder hh
  exact (F.models_mul st g).injective st fun _ _ hstep =>
    (plainLaws ..).mul_injective hstep g
      (eventually_tors_ne_zero X.E hv.row.toRatRow hv.ne P.isOfFinAddOrder hh)

namespace Bank

variable [ShortAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]
variable [LexLength] [LexJoin]
variable {X : Case} {S : ArithSys} (F : Bank X S)

private lemma transfer_triangle
    {s : Shape} (hs : s.Valid) {v w x}
    (hv : WallRow s.z .E v) (hw : WallRow s.z .E w) (hx : WallRow s.z .E x)
    {P Q R : Dyad} {h k l : ℚ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (H : wall S.coord X.E s.z s.marker .E v P h ⊓ wall S.coord X.E s.z s.marker .E w Q k ≤
      wall S.coord X.E s.z s.marker .E x R l) :
    F.j s v P h ⊓ F.j s w Q k ≤ F.j s x R l := by
  have blind := (F.moduleOn s.z s.u).gen.blind_of_good hs.split (fun {W} hW =>
    BLex.Good.gen (F.good ((hs.split_pos (s := ⟨s.z, s.u, W⟩)).mp hW)))
  have e : hs.split.mm s.marker = hs.split.mm s.w :=
    (hs.split.mm_of_m s.marker_in).trans hs.split_mm.symm
  let t : Shape := ⟨s.z, s.u, s.marker⟩
  have ht : t.Pure s.marker 0 := ⟨hs.toFrame, hs.mark, .zero, (add_zero _).symm⟩
  have r := ht.valid.valid
  obtain ⟨A, ha⟩ := F.lex_j hs.toFrame hv P h
  obtain ⟨B, hb⟩ := F.lex_j hs.toFrame hw Q k
  obtain ⟨C, hc⟩ := F.lex_j hs.toFrame hx R l
  have at_t : F.j t v P h ⊓ F.j t w Q k ≤ F.j t x R l := by
    rw [← F.pureSplit_j ht hv P hh, ← F.pureSplit_j ht hw Q hk, ← F.pureSplit_j ht hx R hl,
      ← F.pureIso_fiber_hom ht, ← Hom.dmap_inf_of_injective (F.pureIso ht).fiber.injective_dapply,
      ← DCut.inf_tens]
    exact Hom.dmap_mono _ (DCut.tens_mono H le_rfl)
  have h' : C.eval s.marker ≤ A.eval s.marker ⊔ B.eval s.marker := by
    rw [ha _ r, hb _ r, hc _ r]
    exact at_t
  have le := C.le_sup_eval_of_blind A B blind r hs.valid e h'
  rw [ha _ hs.valid, hb _ hs.valid, hc _ hs.valid] at le
  exact le

public theorem triangleAPI [WallAPI] : TriangleAPI := by
  constructor
  · intro X S F s hs v w hv hw P Q m n hne h k hh hk pd
    have hx : WallRow s.z .E (m • v + n • w) :=
      ⟨(hv.row.zsmul m).add (hw.row.zsmul n),
        Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans hv.support) (Finsupp.support_smul.trans hw.support)), hne⟩
    apply F.transfer_triangle hs hv hw hx hh hk (add_nonneg hh hk)
    apply wall_triangle _ _ ⟨⟨_, hs.unif_z⟩, hs.mark⟩ hv hw hx m n rfl rfl hh hk le_rfl
    have he := (hv.smul hs.unif_z.2 h).add (hw.smul hs.unif_z.2 k)
    rw [sub_sub, ← Shape.dec_z_marker he.2]
    exact pd.pd
  · intro X S F s hs v hv P m hm h
    rcases lt_or_ge h 0 with hh | hh
    · rw [F.j_neg hh]
      exact bot_le
    · rw [← inf_idem (F.j s v P h)]
      exact F.transfer_triangle hs hv hv (hv.zsmul hm) hh hh hh
        (inf_le_left.trans (wall_scaling _ _ ⟨⟨_, hs.unif_z⟩, hs.mark⟩ hv hm P hh))

end Bank
end OAI.NumberTheory.BSD.Mixed
