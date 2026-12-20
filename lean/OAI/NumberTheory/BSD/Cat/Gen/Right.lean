module
public import OAI.NumberTheory.BSD.Cat.Gen.API
public import OAI.NumberTheory.BSD.Cat.Gen.Unary

/-!
# Right exact extension from full covering generators

For A in C, let a *cocone* into T assign to each p : M(X) → A
a map N(X) → T, homogeneously under precomposition by wires.

If p is epic, a cocone amounts to just the map at p, which should
kill all wires killed by p. This is a descent calculation using
the given preservation of right exact sequences. We get a universal
cocone by taking a cokernel. This is our extension on objects.
The presentation property gets us right exactness as well.

Finally a separate argument tests exactness by joint kernel presentations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.GenProof

open Stage Stage.Obj
open scoped AddSeed

variable {S : AddSeed} {C D : Stage}
variable {M : S.Model C} {N : S.Model D}
variable {X Y Z : S.Obj} {A B : C.Obj}

structure Basis (M : S.Model C) : Prop where
  full : M.Full
  covers : M.Covers

namespace Basis
variable (b : Basis M)
include b

theorem lift_range (f : M.obj X ⟶ₒ A) (g : B ⟶ₒ A) (h : f.range ≤ g.range) :
    ∃ (Z : S.Obj) (w : Z ⟶ₚ X) (q : M.obj Z ⟶ₒ B),
      Function.Surjective (M.map w) ∧ f ∘ₒ M.map w = g ∘ₒ q := by
  obtain ⟨P, p, q, e, hp, -⟩ :=
    span_epi (f.restrict _ h) g.toRange g.toRange_surjective
  obtain ⟨Z, t, ht⟩ := b.covers P
  obtain ⟨w, hw⟩ := b.full (p ∘ₒ t)
  refine ⟨Z, w, q ∘ₒ t, hw.symm ▸ ?_, ?_⟩
  · exact hp.comp ht
  · rw [hw]
    exact congrArg (fun s => g.range.incl ∘ₒ s ∘ₒ t) e

theorem lift (f : M.obj X ⟶ₒ A) (g : M.obj Y ⟶ₒ A) (h : f.range ≤ g.range) :
    ∃ (Z : S.Obj) (w : Z ⟶ₚ X) (t : Z ⟶ₚ Y),
      Function.Surjective (M.map w) ∧ f ∘ₒ M.map w = g ∘ₒ M.map t := by
  obtain ⟨Z, w, q, hw, e⟩ := b.lift_range f g h
  obtain ⟨t, rfl⟩ := b.full q
  exact ⟨Z, w, t, hw, e⟩

theorem lift_epi (f : M.obj X ⟶ₒ A) {g : M.obj Y ⟶ₒ A} (hg : Function.Surjective g) :
    ∃ (Z : S.Obj) (w : Z ⟶ₚ X) (t : Z ⟶ₚ Y),
      Function.Surjective (M.map w) ∧ f ∘ₒ M.map w = g ∘ₒ M.map t :=
  b.lift f g (by rw [Hom.range_eq_top.mpr hg]; exact le_top)

theorem kernel (g : M.obj Y ⟶ₒ A) :
    ∃ (X : S.Obj) (f : X ⟶ₚ Y), (M.map f).Exact g := by
  obtain ⟨X, p, hp⟩ := b.covers g.ker.sub
  obtain ⟨f, hf⟩ := b.full (g.ker.incl ∘ₒ p)
  exact ⟨X, f, by rw [hf, Hom.exact_comp_right hp]; exact g.lexact_ker.exact⟩

end Basis

structure Input (M : S.Model C) (N : S.Model D) : Prop extends Basis M where
  zero {X Y : S.Obj} (f : X ⟶ₚ Y) : M.map f = 0 → N.map f = 0
  joint {Y Z : S.Obj} (g : Y ⟶ₚ Z) : Function.Surjective (M.map g) →
    ∃ (X : S.Obj) (f : X ⟶ₚ Y),
      (M.map f).RExact (M.map g) ∧ (N.map f).RExact (N.map g)

namespace Input

theorem of_preserves (b : Basis M) (h : M.PreservesRExact N) : Input M N where
  toBasis := b
  zero {X Y} f e := by
    have t := (h f (S.id _)
      ⟨by rw [e, M.map_id, Hom.Exact, Hom.range_zero, Hom.ker_id],
       by rw [M.map_id]; exact Function.surjective_id⟩).exact.comp_zero
    rw [N.map_id] at t
    exact t
  joint g hg :=
    let ⟨X, f, hf⟩ := b.kernel (M.map g)
    ⟨X, f, ⟨hf, hg⟩, h f g ⟨hf, hg⟩⟩

variable (h : Input M N)
include h

theorem epi {f : X ⟶ₚ Y} (hf : Function.Surjective (M.map f)) :
    Function.Surjective (N.map f) :=
  let ⟨_, _, _, t⟩ := h.joint f hf
  t.surjective

theorem eq {f g : X ⟶ₚ Y} (e : M.map f = M.map g) : N.map f = N.map g := by
  rw [← sub_eq_zero, ← N.map_sub]
  exact h.zero _ (by rw [M.map_sub, e, sub_self])

theorem sq {f : X ⟶ₚ Z} {g : Y ⟶ₚ Z} {W : S.Obj} {w : W ⟶ₚ X} {t : W ⟶ₚ Y}
    (e : M.map f ∘ₒ M.map w = M.map g ∘ₒ M.map t) :
    N.map f ∘ₒ N.map w = N.map g ∘ₒ N.map t := by
  rw [← N.map_comp, ← N.map_comp]
  exact h.eq (by rw [M.map_comp, M.map_comp, e])

theorem range_le {f : X ⟶ₚ Z} {g : Y ⟶ₚ Z} (u : (M.map f).range ≤ (M.map g).range) :
    (N.map f).range ≤ (N.map g).range := by
  obtain ⟨W, w, t, hw, e⟩ := h.lift _ _ u
  intro x hx
  obtain ⟨x, rfl⟩ := Hom.mem_range.mp hx
  obtain ⟨x, rfl⟩ := h.epi hw x
  exact Hom.mem_range.mpr ⟨N.map t x, DFunLike.congr_fun (h.sq e).symm x⟩

theorem preserves : M.PreservesRExact N := by
  intro X Y Z f g hf
  obtain ⟨W, w, hw, hw'⟩ := h.joint g hf.surjective
  have e := hf.exact.range.trans hw.exact.range.symm
  exact ⟨(le_antisymm (h.range_le e.le) (h.range_le e.ge)).trans hw'.exact.range,
    hw'.surjective⟩

end Input

theorem preservesRExact_of (M : S.Model C) (N : S.Model D) (hf : M.Full) (hc : M.Covers)
    (hz : ∀ {X Y : S.Obj} (f : X ⟶ₚ Y), M.map f = 0 → N.map f = 0)
    (hk : ∀ {Y Z : S.Obj} (g : Y ⟶ₚ Z), Function.Surjective (M.map g) →
      ∃ (X : S.Obj) (f : X ⟶ₚ Y),
        (M.map f).RExact (M.map g) ∧ (N.map f).RExact (N.map g)) :
    M.PreservesRExact N :=
  Input.preserves ⟨⟨hf, hc⟩, hz, hk⟩

structure Cocone (M : S.Model C) (N : S.Model D) (A : C.Obj) (T : D.Obj) where
  eval {X : S.Obj} : (M.obj X ⟶ₒ A) → (N.obj X ⟶ₒ T)
  natural {X Y : S.Obj} (p : M.obj X ⟶ₒ A) (w : Y ⟶ₚ X) :
    eval (p ∘ₒ M.map w) = eval p ∘ₒ N.map w

variable {T : D.Obj}

/-- Kill all wires killed by p. -/
def Kills (p : M.obj X ⟶ₒ A) (x : N.obj X ⟶ₒ T) : Prop :=
  ∀ {Y : S.Obj} (w : Y ⟶ₚ X), p ∘ₒ M.map w = 0 → x ∘ₒ N.map w = 0

namespace Cocone
variable (c : Cocone M N A T)

theorem add (p q : M.obj X ⟶ₒ A) : c.eval (p+q) = c.eval p + c.eval q := by
  let u := p ∘ₒ M.map (S.fst X X) + q ∘ₒ M.map (S.snd X X)
  have l : u ∘ₒ M.map (S.inl X X) = p := by
    rw [show u = _ + _ from rfl, Hom.add_comp, Hom.assoc, Hom.assoc,
      ← M.map_comp, ← M.map_comp, S.fst_inl, S.snd_inl]
    simp
  have r : u ∘ₒ M.map (S.inr X X) = q := by
    rw [show u = _ + _ from rfl, Hom.add_comp, Hom.assoc, Hom.assoc,
      ← M.map_comp, ← M.map_comp, S.fst_inr, S.snd_inr]
    simp
  rw [← l, ← r, ← Hom.comp_add, ← M.map_add, c.natural,
    N.map_add, Hom.comp_add, c.natural, c.natural]

theorem zero : c.eval (X := X) 0 = 0 := by
  simpa using c.natural (X := X) (Y := X) 0 0

theorem kills (p : M.obj X ⟶ₒ A) : Kills p (c.eval p) :=
  fun w e => by rw [← c.natural, e, c.zero]

def pre (f : B ⟶ₒ A) : Cocone M N B T where
  eval q := c.eval (f ∘ₒ q)
  natural q w := c.natural (f ∘ₒ q) w

end Cocone

namespace Input
variable (h : Input M N)
variable {p : M.obj X ⟶ₒ A} {x : N.obj X ⟶ₒ T}

private theorem agree (hx : Kills p x) {t s : Y ⟶ₚ X} (e : p ∘ₒ M.map t = p ∘ₒ M.map s) :
    x ∘ₒ N.map t = x ∘ₒ N.map s := by
  rw [← sub_eq_zero, ← Hom.comp_sub, ← N.map_sub]
  exact hx _ (by rw [M.map_sub, Hom.comp_sub, e, sub_self])

/-- Value at q compatible on local lifts. -/
private def Compat (p : M.obj X ⟶ₒ A) (x : N.obj X ⟶ₒ T)
    (q : M.obj Y ⟶ₒ A) (y : N.obj Y ⟶ₒ T) : Prop :=
  ∀ {Z : S.Obj} (w : Z ⟶ₚ Y) (t : Z ⟶ₚ X),
    q ∘ₒ M.map w = p ∘ₒ M.map t →
    y ∘ₒ N.map w = x ∘ₒ N.map t

include h

private theorem compat_exists (hp : Function.Surjective p) (hx : Kills p x)
    (q : M.obj Y ⟶ₒ A) :
    ∃ y, Compat p x q y := by
  obtain ⟨Z, w, t, hw, e⟩ := h.lift_epi q hp
  obtain ⟨W, v, hv, hv'⟩ := h.joint _ hw
  have ker : (x ∘ₒ N.map t) ∘ₒ N.map v = 0 := by
    rw [Hom.assoc, ← N.map_comp]
    apply hx
    rw [M.map_comp, ← Hom.assoc, ← e, Hom.assoc, hv.exact.comp_zero, Hom.comp_zero]
  let y := hv'.desc _ ker
  have he : y ∘ₒ N.map w = x ∘ₒ N.map t := hv'.desc_comp _ ker
  refine ⟨y, ?_⟩
  intro Z' w' t' e'
  obtain ⟨U, a, b, ha, ea⟩ := h.lift_epi (M.map w') hw
  apply (Hom.cancel_right (h.epi ha)).mp
  rw [Hom.assoc, h.sq ea, ← Hom.assoc, he, Hom.assoc, Hom.assoc,
    ← N.map_comp, ← N.map_comp]
  apply agree hx
  rw [M.map_comp, M.map_comp, ← Hom.assoc, ← e, Hom.assoc,
    ← ea, ← Hom.assoc, e', Hom.assoc]

theorem cocone_exists (hp : Function.Surjective p) (hx : Kills p x) :
    ∃ c : Cocone M N A T, c.eval p = x := by
  choose y hy using fun (Y : S.Obj) (q : M.obj Y ⟶ₒ A) => h.compat_exists hp hx q
  refine ⟨⟨y _, ?_⟩, ?_⟩
  · intro Y Z q v
    obtain ⟨W, w, t, hw, e⟩ := h.lift_epi (q ∘ₒ M.map v) hp
    apply (Hom.cancel_right (h.epi hw)).mp
    rw [hy Z _ _ _ e, Hom.assoc, ← N.map_comp]
    exact (hy Y q _ t (by rw [M.map_comp]; exact e)).symm
  · have r := hy X p (S.id X) (S.id X) rfl
    rw [N.map_id] at r
    exact r

end Input

structure Kan (M : S.Model C) (N : S.Model D) (A : C.Obj) where
  obj : D.Obj
  c : Cocone M N A obj
  epi {X : S.Obj} {p : M.obj X ⟶ₒ A} :
    Function.Surjective p → Function.Surjective (c.eval p)
  factor {T : D.Obj} (d : Cocone M N A T) :
    ∃ f : obj ⟶ₒ T, ∀ {X : S.Obj} (p : M.obj X ⟶ₒ A), f ∘ₒ c.eval p = d.eval p

theorem Input.kan (h : Input M N) (A : C.Obj) :
    Nonempty (Kan M N A) := by
  obtain ⟨X, p, hp⟩ := h.covers A
  obtain ⟨W, v, hv⟩ := h.kernel p
  let U := (N.map v).range
  have kill : Kills p U.proj := by
    intro Y w e
    rw [← Hom.range_le_ker, U.ker_proj]
    exact h.range_le ((Hom.range_le_ker.mpr e).trans hv.range.ge)
  obtain ⟨c, hc⟩ := h.cocone_exists hp kill
  have cp : Function.Surjective (c.eval p) := by rw [hc]; exact U.proj_surjective
  refine ⟨⟨_, c, ?_, ?_⟩⟩
  · intro Y q hq
    obtain ⟨Z, w, t, hw, e⟩ := h.lift_epi p hq
    have eq : c.eval p ∘ₒ N.map w = c.eval q ∘ₒ N.map t := by
      rw [← c.natural, ← c.natural, e]
    intro x
    obtain ⟨x, rfl⟩ := cp x
    obtain ⟨x, rfl⟩ := h.epi hw x
    exact ⟨N.map t x, DFunLike.congr_fun eq.symm x⟩
  · intro T d
    have re : (N.map v).RExact (c.eval p) := by rw [hc]; exact (N.map v).rexact_range
    refine ⟨re.desc (d.eval p) (d.kills p v hv.comp_zero), ?_⟩
    intro Y q
    obtain ⟨Z, w, t, hw, e⟩ := h.lift_epi q hp
    apply (Hom.cancel_right (h.epi hw)).mp
    rw [Hom.assoc, ← c.natural, ← d.natural, e, c.natural,
      ← Hom.assoc, re.desc_comp, d.natural]

namespace Input
variable (h : Input M N)

def obj (A : C.Obj) := (h.kan A).some.obj

def cocone (A : C.Obj) : Cocone M N A (h.obj A) := (h.kan A).some.c

def eval (p : M.obj X ⟶ₒ A) : N.obj X ⟶ₒ h.obj A := (h.cocone A).eval p

theorem surj {p : M.obj X ⟶ₒ A} (hp : Function.Surjective p) :
    Function.Surjective (h.eval p) :=
  (h.kan A).some.epi hp

theorem natural (p : M.obj X ⟶ₒ A) (w : Y ⟶ₚ X) :
    h.eval (p ∘ₒ M.map w) = h.eval p ∘ₒ N.map w :=
  (h.cocone A).natural p w

theorem factor (d : Cocone M N A T) :
    ∃ f : h.obj A ⟶ₒ T, ∀ {X : S.Obj} (p : M.obj X ⟶ₒ A), f ∘ₒ h.eval p = d.eval p :=
  (h.kan A).some.factor d

theorem descend {p : M.obj X ⟶ₒ A} (hp : Function.Surjective p)
    (x : N.obj X ⟶ₒ T) (hx : Kills p x) :
    ∃ g : h.obj A ⟶ₒ T, g ∘ₒ h.eval p = x := by
  obtain ⟨d, hd⟩ := h.cocone_exists hp hx
  obtain ⟨g, hg⟩ := h.factor d
  exact ⟨g, (hg p).trans hd⟩

def arr (f : A ⟶ₒ B) : h.obj A ⟶ₒ h.obj B :=
  (h.factor ((h.cocone B).pre f)).choose

theorem arr_eval (f : A ⟶ₒ B) (p : M.obj X ⟶ₒ A) :
    h.arr f ∘ₒ h.eval p = h.eval (f ∘ₒ p) :=
  (h.factor ((h.cocone B).pre f)).choose_spec p

def functor : AddFun C D where
  obj := h.obj
  map := h.arr
  map_id A := by
    obtain ⟨X, p, hp⟩ := h.covers A
    exact (Hom.cancel_right (h.surj hp)).mp (h.arr_eval A.id p)
  map_comp {A _ _} g f := by
    obtain ⟨X, p, hp⟩ := h.covers A
    apply (Hom.cancel_right (h.surj hp)).mp
    rw [h.arr_eval, Hom.assoc, Hom.assoc, h.arr_eval, h.arr_eval]
  map_add {A B} f g := by
    obtain ⟨X, p, hp⟩ := h.covers A
    apply (Hom.cancel_right (h.surj hp)).mp
    rw [h.arr_eval, Hom.add_comp, Hom.add_comp, h.arr_eval, h.arr_eval]
    exact (h.cocone B).add _ _

def iso : N.NatIso (M.post h.functor) where
  app X := {
    hom := h.eval (M.obj X).id
    bijective := by
      have epi : Function.Surjective (M.obj X).id := Function.surjective_id
      obtain ⟨g, hg⟩ := h.descend epi (N.obj X).id (fun w hw => h.zero w hw)
      have left : Function.LeftInverse g (h.eval (M.obj X).id) :=
        DFunLike.congr_fun hg
      exact ⟨left.injective, h.surj epi⟩ }
  naturality {X Y} f :=
    (h.natural (M.obj Y).id f).symm.trans (h.arr_eval (M.map f) (M.obj X).id).symm

variable {R : C.Obj} {f : A ⟶ₒ B} {g : B ⟶ₒ R}

private theorem cokernel (hf : f.RExact g) (x : h.obj B ⟶ₒ T)
    (hx : x ∘ₒ h.arr f = 0) :
    ∃ y : h.obj R ⟶ₒ T, y ∘ₒ h.arr g = x := by
  obtain ⟨X, p, hp⟩ := h.covers B
  have kill : Kills (g ∘ₒ p) (x ∘ₒ h.eval p) := by
    intro Y v e
    have le : (p ∘ₒ M.map v).range ≤ f.range :=
      (Hom.range_le_ker.mpr (show g ∘ₒ p ∘ₒ M.map v = 0 from e)).trans hf.exact.range.ge
    obtain ⟨Z, w, q, hw, hq⟩ := h.lift_range _ _ le
    apply (Hom.cancel_right (h.epi hw)).mp
    change x ∘ₒ (h.eval p ∘ₒ N.map v) ∘ₒ N.map w = _
    rw [← h.natural, ← h.natural, hq, ← h.arr_eval, ← Hom.assoc,
      hx, Hom.zero_comp, Hom.zero_comp]
  have epi : Function.Surjective (g ∘ₒ p) := hf.surjective.comp hp
  obtain ⟨y, hy⟩ := h.descend epi _ kill
  refine ⟨y, (Hom.cancel_right (h.surj hp)).mp ?_⟩
  rw [Hom.assoc, h.arr_eval, hy]

theorem rexact : h.functor.RExact where
  map_rexact {A B R f g} hf := by
    have z : h.functor.map g ∘ₒ h.functor.map f = 0 := by
      rw [← h.functor.map_comp, hf.exact.comp_zero, h.functor.map_zero]
    change (h.arr f).RExact (h.arr g)
    refine ⟨le_antisymm (Hom.range_le_ker.mpr z) ?_, ?_⟩
    · have k := (h.arr f).rexact_range.exact
      obtain ⟨y, hy⟩ := h.cokernel hf _ k.comp_zero
      rw [k.range, ← hy]
      intro x hx
      rw [Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]
    · obtain ⟨X, p, hp⟩ := h.covers B
      intro x
      obtain ⟨w, rfl⟩ := h.surj (p := g ∘ₒ p) (hf.surjective.comp hp) x
      exact ⟨h.eval p w, DFunLike.congr_fun (h.arr_eval g p) w⟩

end Input

theorem extend_rexact (M : S.Model C) (N : S.Model D) (hf : M.Full) (hc : M.Covers)
    (t : M.PreservesRExact N) :
    ∃ E : M.Extension N, E.F.RExact :=
  have h := Input.of_preserves ⟨hf, hc⟩ t
  ⟨.ofIso h.iso.symm, h.rexact⟩

section ExactTest

variable (E : M.Extension N) [E.F.RExact] (hf : M.Full) (hc : M.Covers)
variable (h : M.CommonKernels N)
include hf hc h

/-- Monos into generators stay monic. -/
private theorem inject_gen {i : A ⟶ₒ M.obj X} (hi : Function.Injective i) :
    Function.Injective (E.F.map i) := by
  obtain ⟨Y, p, hp⟩ := hc A
  obtain ⟨g, hg⟩ := hf (i ∘ₒ p)
  obtain ⟨Z, f, k, k'⟩ := h g
  rw [hg, Hom.exact_comp_left hi] at k
  have k'' := ((E.rel f).map_exact_iff (E.rel g)).mpr k'
  rw [hg, E.F.map_comp] at k''
  have kt := E.F.map_rexact (show (M.map f).RExact p from ⟨k, hp⟩)
  apply Hom.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, rfl⟩ := kt.surjective x
  have hy : y ∈ (E.F.map i ∘ₒ E.F.map p).ker := hx
  rw [← k''.range, kt.exact.range] at hy
  exact Cut.mem_bot.mpr (Hom.mem_ker.mp hy)

theorem exact_of : E.F.Exact := by
  apply AddFun.Exact.of_cut
  intro B U
  refine ⟨?_, E.F.map_rexact U.short.rexact⟩
  obtain ⟨X, p, hp⟩ := hc B
  let V := p.comap U
  let q := p.subMap V U (p.gc.l_u_le U)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨y, hy⟩ := hp (U.incl x)
    have : y ∈ V := show p y ∈ U from hy.symm ▸ U.incl_mem x
    exact ⟨⟨y, this⟩, U.incl_injective hy⟩
  let j := p.ker.incl.restrict V (by
    rw [Cut.range_incl]
    intro y hy
    change p y ∈ U
    rw [Hom.mem_ker.mp hy]
    exact U.zero_mem)
  have z : q ∘ₒ j = 0 :=
    (Hom.cancel_left U.incl_injective).mp (by rw [Hom.comp_zero]; exact p.lexact_ker.exact.comp_zero)
  have re : (V.incl ∘ₒ j).RExact p := ⟨p.lexact_ker.exact, hp⟩
  have k := (E.F.map_rexact re).exact
  rw [E.F.map_comp] at k
  apply Hom.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, rfl⟩ := E.F.map_surjective hq x
  -- chase y ∈ F(V)
  have e : p ∘ₒ V.incl = U.incl ∘ₒ q := rfl
  have ey : E.F.map p (E.F.map V.incl y) = 0 := by
    rw [← Hom.comp_apply, ← E.F.map_comp, e, E.F.map_comp]
    exact hx
  obtain ⟨t, ht⟩ := k.exists_eq ey
  have yt : E.F.map j t = y := inject_gen E hf hc h V.incl_injective ht
  apply Cut.mem_bot.mpr
  rw [← yt, ← Hom.comp_apply, ← E.F.map_comp, z, E.F.map_zero]
  rfl

end ExactTest

end OAI.NumberTheory.ShaFiniteness.GenProof
