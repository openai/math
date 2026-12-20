module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.C15.Correction.Positive
import OAI.NumberTheory.BSD.Cat.JointTensor
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Testing arrows at split widths

Using monic families of section actions in the mixed module
and tensor products thereof.
Used in constructing and proving properties of multipliers,
external splitting and rotation.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open OAI.NumberTheory.ShaFiniteness Filter
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {s t r s' t' r' : Shape} {a b c : Width}

lemma Shape.Valid.eventually_rise (hs : s.Valid) :
    ∀ᶠ k in atTop, 0 ≤ s.rise k := by
  filter_upwards [eventually_add_nsmul_pd hs.valid.neg FMat.PD.proj] with k hk
  change 0 ≤ _ - _
  rw [sub_eq_neg_add]
  exact hk.nonneg

namespace Bank

variable [LexPSD] {C : S.A.G.Obj}

lemma jointMono_act (h : s.Diff s' a) (ha : 0 ≤ a) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → MarkVal),
      (∀ i, x i ∈ marks X.E a) ∧
      Stage.JointMono (fun i => (F.act s s' (x i)).fiber) := by
  obtain ⟨z, u, w⟩ := s
  obtain ⟨w', rfl⟩ := h.same.build
  obtain rfl := h.diff
  obtain ⟨ι, hf, _, x, hx, p⟩ := LexPSD.monoWitness X.E h.left.unif.2
    h.left.valid h.right.valid (sub_nonneg.mp ha)
  refine ⟨ι, hf, x, hx, ?_⟩
  simp only [F.act_mk]
  exact p _ (F.moduleOn z u).gen

lemma test_value (h : s.Diff s' a) (ha : 0 ≤ a) {x y : (F.obj s).fiber}
    (e : ∀ f ∈ marks X.E a, (F.act s s' f).fiber x = (F.act s s' f).fiber y) : x = y := by
  obtain ⟨_, _, _, hf, m⟩ := F.jointMono_act h ha
  exact m.apply_ext fun i => e _ (hf i)

lemma test₁ (h : s.Diff s' a) (ha : 0 ≤ a)
    {p q : C ⟶ₒ (F.obj s).fiber}
    (e : ∀ f ∈ marks X.E a,
      (F.act s s' f).fiber ∘ₒ p = (F.act s s' f).fiber ∘ₒ q) :
    p = q := by
  obtain ⟨_, _, _, hf, m⟩ := F.jointMono_act h ha
  exact m.ext fun i => e _ (hf i)

lemma test₂ (h : s.Diff s' a) (k : t.Diff t' b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p q : C ⟶ₒ (F.obj s).fiber ⊗ₒ (F.obj t).fiber}
    (e : ∀ f ∈ marks X.E a, ∀ g ∈ marks X.E b,
      (F.act s s' f).fiber ⊗ₕ (F.act t t' g).fiber ∘ₒ p =
      (F.act s s' f).fiber ⊗ₕ (F.act t t' g).fiber ∘ₒ q) :
    p = q := by
  obtain ⟨_, _, _, hf, m⟩ := F.jointMono_act h ha
  obtain ⟨_, _, _, hg, n⟩ := F.jointMono_act k hb
  exact (m.tens n).ext fun i => e _ (hf i.1) _ (hg i.2)

lemma test₃ (h : s.Diff s' a) (k : t.Diff t' b) (l : r.Diff r' c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {p q : C ⟶ₒ (F.obj s).fiber ⊗ₒ (F.obj t).fiber ⊗ₒ (F.obj r).fiber}
    (e : ∀ f ∈ marks X.E a, ∀ g ∈ marks X.E b, ∀ h ∈ marks X.E c,
      (F.act s s' f).fiber ⊗ₕ (F.act t t' g).fiber ⊗ₕ (F.act r r' h).fiber ∘ₒ p =
      (F.act s s' f).fiber ⊗ₕ (F.act t t' g).fiber ⊗ₕ (F.act r r' h).fiber ∘ₒ q) :
    p = q := by
  obtain ⟨_, _, _, hf, m⟩ := F.jointMono_act h ha
  obtain ⟨_, _, _, hg, n⟩ := F.jointMono_act k hb
  obtain ⟨_, _, _, hh, o⟩ := F.jointMono_act l hc
  exact (m.tens (n.tens o)).ext fun i => e _ (hf i.1) _ (hg i.2.1) _ (hh i.2.2)

lemma test_pure (hs : s.Valid)
    {p q : C ⟶ₒ (F.obj s).fiber}
    (e : ∀ (t : Shape) (m n : Width), t.Pure m n →
      ∀ d, s.Diff t d → ∀ x ∈ marks X.E d,
        (F.act s t x).fiber ∘ₒ p = (F.act s t x).fiber ∘ₒ q) :
    p = q := by
  obtain ⟨k, hk⟩ := hs.eventually_rise.exists
  exact F.test₁ (hs.diff_high k) hk (e _ _ _ (hs.high_loose k).toPure _ (hs.diff_high k))

end Bank

/-! ## Ray readings

Follow a section from a given width to a pure width.
Evaluate there on the external product.
-/
variable {z u : Scope} {m p n d e : Width}

namespace Shape

structure Ray (s : Shape) (z u : Scope) (m n d : Width) : Prop
    extends s.Diff ⟨z, u, m + n⟩ d where
  mz : GoodWidthIn z m
  nu : GoodWidthIn u n

lemma Ray.pure (h : s.Ray z u m n d) : Pure ⟨z, u, m + n⟩ m n :=
  .make h.right.toFrame h.mz h.nu

lemma Ray.pre (h : t.Ray z u m n d) (g : s.Diff t e) : s.Ray z u m n (e + d) :=
  ⟨g.trans h.toDiff, h.mz, h.nu⟩

lemma Ray.next (h : s.Ray z u m n d) (st : s.Step t e) : t.Ray z u (m + e) n d := by
  have mp : GoodWidthIn z (m+e) := h.mz.add ((show s.z = z from h.same.1) ▸ st.mark)
  have ht := Pure.make h.pure.toFrame mp h.nu
  refine ⟨⟨st.right, ht.valid, st.same.symm.trans h.same, ?_⟩, mp, h.nu⟩
  change m + e + n - t.w = d
  rw [add_right_comm, ← st.diff, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  exact h.diff

lemma Ray.prev (h : t.Ray z u p n d) (st : s.Step t e) : s.Ray z u (p - e) n d := by
  rw [sub_eq_add_neg]
  exact h.next st.symm

lemma Ray.plain (h : s.Ray z u m n d) : Horiz.Valid z m :=
  ⟨⟨_, h.pure.unif_z⟩, h.mz⟩

lemma Ray.step (h : s.Ray z u m n d) (g : t.Ray z u p n d)
    (st : s.Step t e) : Horiz.Step z m p e :=
  have t' := h.toDiff.complete st.toDiff g.toDiff
  ⟨h.plain, g.plain, (add_sub_add_right_eq_sub p m n).symm.trans t'.diff⟩

lemma Pure.ray (h : s.Pure m n) : s.Ray s.z s.u m n 0 :=
  ⟨⟨h.valid, (Pure.make h.toFrame h.mz h.nu).valid, ⟨rfl, rfl⟩,
    sub_eq_zero.mpr h.eq.symm⟩, h.mz, h.nu⟩

/-- Künneth testing helper for sections between pure widths. -/
@[elab_as_elim] lemma Pure.section_induction [MarkAPI] {E : RankCircuits.EC.Geo}
    {z u : Scope} {w w' m n m' n' : Width}
    (h : Pure ⟨z, u, w⟩ m n) (h' : Pure ⟨z, u, w'⟩ m' n') {P : MarkVal → Prop}
    {x} (hx : x ∈ marks E (w' - w))
    (mul : ∀ f ∈ marks E (m' - m), ∀ g ∈ marks E (n' - n), P (f*g))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  have a := h'.mz.sub h.mz
  have b := h'.nu.sub h.nu
  have e : w' - w = (m' - m) + (n' - n) := by
    rw [show w' = _ from h'.eq, show w = _ from h.eq, add_sub_add_comm]
  rw [e, marks,
    sections_add_of_disjoint E a.1.toRawWidth b.1.toRawWidth a.2 b.2 h.disj] at hx
  exact Submodule.mul_induction_on hx mul add

end Shape

namespace Bank

open Horiz Stage.Obj

/-- Read a mixed element along a ray to the plain and auxiliary modules.
Here on generic fibers, sufficient for testing arrows.
Use with `s.Ray z u m n d`, `x ∈ marks X.E d`. -/
@[expose] def poster (s : Shape) (z u : Scope) (m n : Width) (x : MarkVal) :
    (F.obj s).fiber ⟶ₒ (Horiz.obj S.coord X.E z m).fiber ⊗ₒ ((F.aux u).eval n).fiber :=
  (F.pureSplit ⟨z, u, m + n⟩ m n).fiber ∘ₒ (F.act s ⟨z, u, m + n⟩ x).fiber

lemma poster_one [AG.EncodeAPI] (h : s.Pure m n) :
    F.poster s s.z s.u m n 1 = (F.pureSplit s m n).fiber := by
  obtain ⟨z, u, W⟩ := s
  obtain rfl : W = m+n := h.eq
  rw [poster, F.act_one, AC.Bundle.id_fiber, Hom.comp_id]

lemma poster_act [AG.EncodeAPI] [AG.stage.GradeAPI] (st : s.Diff t e)
    (g : t.Ray z u m n d) {x y}
    (hx : x ∈ marks X.E e) (hy : y ∈ marks X.E d) :
    F.poster t z u m n y ∘ₒ (F.act s t x).fiber = F.poster s z u m n (x*y) := by
  rw [poster, poster, Hom.assoc, ← AC.Bundle.Hom.comp_fiber, F.act_comp st g.toDiff hx hy]

lemma poster_ext [LexPSD] [PureAPI]
    (hs : s.Valid) {x y : (F.obj s).fiber}
    (e : ∀ (z u : Scope) (m n d : Width), s.Ray z u m n d →
      ∀ f ∈ marks X.E d, F.poster s z u m n f x = F.poster s z u m n f y) :
    x = y := by
  have H {z u m n d} (h : s.Ray z u m n d) (hd : 0 ≤ d) : x = y :=
    F.test_value h.toDiff hd fun _ hf => (F.pureIso h.pure).fiber.injective (e _ _ _ _ _ h _ hf)
  obtain ⟨k, hk⟩ := hs.eventually_rise.exists
  have g := (hs.high_loose k).toPure.ray.pre (hs.diff_high k)
  rw [add_zero] at g
  exact H g hk

lemma poster_hom_ext [LexPSD] [PureAPI]
    (hs : s.Valid) {C : S.A.G.Obj} {x y : C ⟶ₒ (F.obj s).fiber}
    (e : ∀ (z u : Scope) (m n d : Width), s.Ray z u m n d →
      ∀ f ∈ marks X.E d, F.poster s z u m n f ∘ₒ x = F.poster s z u m n f ∘ₒ y) :
    x = y :=
  Hom.ext fun _ => F.poster_ext hs fun _ _ _ _ _ h _ hf =>
    DFunLike.congr_fun (e _ _ _ _ _ h _ hf) _

/-- A generic arrow that models plain literal multiplication, by
agreeing with it after ray readings. -/
@[expose] def Models (s t : Shape) (f : ℕ+ → MarkVal)
    (k : (F.obj s).fiber ⟶ₒ (F.obj t).fiber) : Prop :=
  ∀ ⦃z u m p n d⦄, s.Ray z u m n d → t.Ray z u p n d →
  ∀ ⦃x⦄, x ∈ marks X.E d →
  F.poster t z u p n x ∘ₒ k =
    Horiz.mul S.coord X.E z m p f ⊗ₕ ((F.aux u).eval n).fiber.id ∘ₒ F.poster s z u m n x

section
variable {f : ℕ+ → MarkVal} {budget : Lit.Budget ⊤}

lemma models_mul [MulAPI] (st : s.Step t e) (hf : OK X.E e f budget) :
    F.Models s t f (F.mul s t f) := by
  intro z u m p n d h g x hx
  have h' := h.toDiff.complete_step st g.toDiff
  have hv : OK X.E (p-m) f budget := by rw [(h.step g st).diff]; exact hf
  rw [poster, Hom.assoc, F.mulLaw.act st h' h.toDiff hf hx, ← Hom.assoc,
    F.mulLaw.pure h.pure g.pure hv, Hom.assoc]
  rfl

variable [LexPSD] [PureAPI] {F}

lemma Models.unique (st : s.Step t e)
    {k l} (hk : F.Models s t f k) (hl : F.Models s t f l) : k = l :=
  F.poster_hom_ext st.right fun _ _ _ _ _ g _ hx =>
    (hk (g.prev st) g hx).trans (hl (g.prev st) g hx).symm

lemma Models.injective (st : s.Step t e)
    {k} (hk : F.Models s t f k)
    (hi : ∀ ⦃m p⦄, Horiz.Step s.z m p e →
      Function.Injective (Horiz.mul S.coord X.E s.z m p f)) :
    Function.Injective k := by
  intro x y eq
  apply F.poster_ext st.left
  intro z u m n d h v hv
  obtain rfl : s.z = z := h.same.1
  have g := h.next st
  apply Hom.tens_id_injective (hi (h.step g st)) (((F.aux u).eval n).fiber.flat)
  simp only [← Hom.comp_apply, ← hk h g hv]
  rw [Hom.comp_apply, Hom.comp_apply, eq]

end

/-! ## Algebra of literal multiplier models -/

variable {f g : ℕ+ → MarkVal} {b₁ b₂ : Lit.Budget ⊤}

section

variable [PlainAPI]

lemma models_zero : F.Models s t 0 0 := by
  intro z u m p n d h h' x hx
  rw [(plainLaws ..).mul_zero h.plain h'.plain, Hom.zero_tens, Hom.comp_zero, Hom.zero_comp]

lemma models_id : F.Models s s 1 (F.obj s).fiber.id := by
  intro z u m p n d h h' x hx
  obtain rfl := sub_eq_zero.mp (h.step h' (.refl h.left)).diff
  rw [(plainLaws ..).mul_one h.plain, id_tens_id, Hom.id_comp, Hom.comp_id]

variable {F}

lemma Models.congr (st : s.Step t a)
    {k} (hk : F.Models s t f k)
    (hf : OK X.E a f b₁) (he : f =ᶠ[Lit.dlarge] g) :
    F.Models s t g k := by
  intro z u m p n d h h' x hx
  rw [hk h h' hx, (plainLaws ..).mul_congr (h.step h' st) hf he]

lemma Models.add (st : s.Step t a)
    {k l} (hk : F.Models s t f k) (hl : F.Models s t g l)
    (hf : OK X.E a f b₁) (hg : OK X.E a g b₂) :
    F.Models s t (f+g) (k+l) := by
  intro z u m p n d h h' x hx
  rw [Hom.comp_add, hk h h' hx, hl h h' hx,
    (plainLaws ..).mul_add (h.step h' st) hf hg, Hom.add_tens, Hom.add_comp]

lemma Models.mul (st : s.Step t a) (tr : t.Step r b)
    {k l} (hk : F.Models s t f k) (hl : F.Models t r g l)
    (hf : OK X.E a f b₁) (hg : OK X.E b g b₂) :
    F.Models s r (f*g) (l ∘ₒ k) := by
  intro z u m p n d h h' x hx
  have t' := h.next st
  rw [← Hom.assoc, hl t' h' hx, Hom.assoc, hk h t' hx, Hom.tens_comp_tens_assoc,
    Hom.id_comp, (plainLaws ..).mul_comp (h.step t' st) (t'.step h' tr) hf hg]

end

section
variable [AG.EncodeAPI] [MarkAPI]

lemma Models.pure {F : Bank X S} {k}
    (hs : Shape.Pure ⟨z, u, a⟩ m n) (ht : Shape.Pure ⟨z, u, b⟩ p n)
    (hk : F.Models ⟨z, u, a⟩ ⟨z, u, b⟩ f k) :
    (F.pureSplit ⟨z, u, b⟩ p n).fiber ∘ₒ k =
      Horiz.mul S.coord X.E z m p f ⊗ₕ ((F.aux u).eval n).fiber.id ∘ₒ
        (F.pureSplit ⟨z, u, a⟩ m n).fiber := by
  rw [← F.poster_one ht, ← F.poster_one hs]
  exact hk hs.ray ht.ray (one_mem_sections ..)

variable [AG.stage.GradeAPI]

lemma Models.act [LexPSD] [PureAPI] {F : Bank X S}
    (st : s.Step t a) (st' : s'.Step t' a) (ds : s.Diff s' d) {x} (hx : x ∈ marks X.E d)
    {k k'} (hk : F.Models s t f k) (hk' : F.Models s' t' f k') :
    (F.act t t' x).fiber ∘ₒ k = k' ∘ₒ (F.act s s' x).fiber := by
  have dt := st.toDiff.complete ds st'.toDiff
  apply F.poster_hom_ext st'.right
  intro z u p n e ht' y hy
  have hs' := ht'.prev st'
  rw [← Hom.assoc, F.poster_act dt ht' hx hy,
    hk (hs'.pre ds) (ht'.pre dt) (mul_mem_sections hx hy),
    ← Hom.assoc _ k', hk' hs' ht' hy, Hom.assoc, F.poster_act ds hs' hx hy]

lemma models_act [PureAPI] [PlainAPI]
    (st : s.Step t a) {x} (hx : x ∈ marks X.E a) :
    F.Models s t (pluck x) (F.act s t x).fiber := by
  intro z u m p n d h g y hy
  have hstep := h.step g st
  have htop := h.toDiff.complete st.toDiff g.toDiff
  have hx' : x ∈ marks X.E (p-m) := by rw [hstep.diff]; exact hx
  have h1 : (1 : MarkVal) ∈ marks X.E (n-n) := by
    rw [sub_self]
    exact one_mem_sections ..
  have hp := congrArg AC.Bundle.Hom.fiber (F.pureLaw.act h.pure g.pure hx' h1)
  simp only [mul_one, AC.Bundle.Hom.comp_fiber, AC.Bundle.Hom.tens_fiber, BLex.act_fiber,
    LexMod.act_one] at hp
  rw [poster, poster, Hom.assoc, ← AC.Bundle.Hom.comp_fiber,
    F.act_comp st.toDiff g.toDiff hx hy, mul_comm x y,
    ← F.act_comp h.toDiff htop hy hx, AC.Bundle.Hom.comp_fiber,
    ← Hom.assoc, hp, Hom.assoc, (plainLaws ..).mul_pluck hstep hx]
  rfl

end

/-!
The law follows formally from existence of integral models.
-/

lemma mulLaw_of_models [LexPSD] [AG.EncodeAPI] [AG.stage.GradeAPI] [MarkAPI]
    [PureAPI] [PlainAPI] [OKAPI]
    (H : ∀ {s t : Shape} {d f b}, s.Step t d → OK X.E d f b →
      ∃ k, F.Models s t f k ∧ (F.obj s).Integral (S.coord.tw b (F.obj t)) k) :
    F.MulLaw F.mul := by
  let p (s t : Shape) (f : ℕ+ → MarkVal) := Classical.epsilon (F.Models s t f)
  have m {s t : Shape} {d f b} (st : s.Step t d) (hf : OK X.E d f b) :
      F.Models s t f (p s t f) :=
    Classical.epsilon_spec (by obtain ⟨k, hk, _⟩ := H st hf; exact ⟨k, hk⟩)
  have ze {s t : Shape} {d} (st : s.Step t d) : p s t 0 = 0 :=
    (m st (OK.zero (b := 0) st.width.1.toRawWidth)).unique st F.models_zero
  have ad {s t : Shape} {d f b g c} (st : s.Step t d)
      (hf : OK X.E d f b) (hg : OK X.E d g c) :
      p s t (f+g) = p s t f + p s t g := by
    have both : OK X.E d (f+g) (b ⊔ c) := (hf.mono le_sup_left).add (hg.mono le_sup_right)
    exact (m st both).unique st ((m st hf).add st (m st hg) hf hg)
  refine F.mul_spec ⟨p, {
    integral st hf := by
      obtain ⟨k, hk, g⟩ := H st hf
      rwa [(m st hf).unique st hk]
    act h h' hd hf hx := (m h hf).act h h' hd hx (m h' hf)
    pure h h' hf := (m (.pureMk h h') hf).pure h h'
    congr st hf e := ((m st hf).congr st hf e).unique st (m st (hf.congr e))
    zero := ze
    add := ad
    neg st hf := by
      symm
      apply neg_eq_of_add_eq_zero_left
      rw [← ad st hf.neg hf, neg_add_cancel, ze st]
    one hs := (m (.refl hs) (ok_one X.E)).unique (.refl hs) F.models_id
    comp st tr hf hg :=
      ((m st hf).mul st tr (m tr hg) hf hg).unique (st.trans tr)
        (m (st.trans tr) (hf.mul hg))
    pluck st hx := (m st (ok_pluck st.width.1.toRawWidth hx)).unique st (F.models_act st hx)
  }⟩
end Bank
end OAI.NumberTheory.BSD.Mixed
