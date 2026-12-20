module

public import OAI.NumberTheory.BSD.C06.Frame.Window
import OAI.NumberTheory.BSD.C06.XP.MarkInduction

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame
open AG

variable {E : Geo} {C : Stage} {s t u : Scope} {U V W : Width}
variable {L N : LexMod (widthChart E s) C}
variable {f : L.eval U ⟶ₒ N.eval U} {g : L.eval V ⟶ₒ N.eval V}
  {j : L.eval W ⟶ₒ N.eval W}

lemma diag_inc {D} (d : DiagonalWidthIn t D) : Inc t D := ⟨d.valid,d.nonneg⟩

private lemma diag_split (d : Disjoint t u) (h : DiagonalWidthIn (t ∪ u) (V - U)) :
    ∃ W, DiagonalWidthIn u (W - U) ∧ DiagonalWidthIn t (V - W) := by
  let D := V - U
  have eq : D.restrict t t + D.restrict u u = D := by
    calc
      _ = D.restrict (t ∪ u) (t ∪ u) := by
        ext1 i k
        by_cases ne : i = k
        · subst k
          by_cases hit : i ∈ t
          · simp [FMat.restrict_apply, hit, Finset.disjoint_left.mp d hit]
          · simp [FMat.restrict_apply, hit]
        · simp [FMat.restrict_apply, show D i k = 0 from h.off ne]
      _ = D := h.2.restrict_eq
  exact ⟨U + D.restrict u u, by rw [add_sub_cancel_left]; exact h.restrict u, by
    rw [← sub_sub, show V-U-D.restrict u u = D.restrict t t from
      (sub_eq_iff_eq_add.mpr eq.symm)]
    exact h.restrict t⟩

private lemma diag_empty (h : DiagonalWidthIn ∅ (V - U)) : V = U := by
  rw [← sub_eq_zero, ← h.2.restrict_eq]
  ext1; simp [FMat.restrict_apply]

lemma act_smul {k : C.Scalars Kalg} (h : L.IsLinear k) (U V a) (c : Kalg) :
    L.act U V (c • a) = k.act c (L.act U V a) := by
  unfold LexMod.act
  rw [map_smul, h.map_smul]

namespace Square

variable [EncodeAPI] [MarkAPI]

lemma self {k : C.Scalars Kalg} (lin : L.IsLinear k) (lin' : N.IsLinear k)
    (f : L.eval U ⟶ₒ N.eval U) : Square L N f f := by
  intro a ha
  rw [sub_self] at ha
  obtain ⟨c,rfl⟩ := mem_sections_zero.mp ha
  rw [Algebra.algebraMap_eq_smul_one, act_smul lin, act_smul lin', L.act_one, N.act_one]
  exact k.comm f c

lemma at_self {f' : L.eval U ⟶ₒ N.eval U} (h : Square L N f f') :
    f' = f := by
  simpa using h 1 (by rw [sub_self]; exact one_mem_sections ..)

variable [stage.GradeAPI]

lemma extend_split (h : Square L N f j) (k : Square L N j g)
    (d : Disjoint t u) (ht : t ⊆ s) (hu : u ⊆ s)
    (e : GoodWidthIn u (W - U)) (b : GoodWidthIn t (V - W)) :
    Square L N f g := by
  intro a ha
  rw [← sub_add_sub_cancel V W U] at ha
  refine sections_add_induction b.1.toRawWidth e.1.toRawWidth b.2 e.2 d a ha ?_ ?_
  · intro x y hx hy
    rw [L.act_mul_diff (e.mono hu) (b.mono ht) hx hy,
      N.act_mul_diff (e.mono hu) (b.mono ht) hx hy,
      ← Hom.assoc, k x hx, Hom.assoc, h y hy, Hom.assoc]
  · intro x y _ _ hx hy
    rw [L.act_add, N.act_add, Hom.comp_add, Hom.add_comp, hx, hy]

variable [LexPSD]

lemma continue_to (h : Square L N f g) (k : Square L N f j)
    (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U) (d : Inc s (V - U))
    (e : GoodWidthIn s (W - V)) :
    Square L N g j := by
  intro a ha
  refine ext_on_marks ad hL hu d fun b hb => ?_
  have hab : a*b ∈ marks E (W - U) := by
    rw [← sub_add_sub_cancel W V U]
    exact mul_mem_sections ha hb
  rw [Hom.assoc, Hom.assoc, h b hb, ← Hom.assoc (N.act V W a),
      ← L.act_mul_diff d.valid e ha hb, ← N.act_mul_diff d.valid e ha hb, k _ hab]

end Square

open Pattern

variable {σ : Type}

section
variable [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI] [LexPSD]

lemma hom_unique (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U)
    {a b : L.Hom N} (h : a.eval U = b.eval U) : a = b :=
  LexMod.Hom.grid_ext (.diagonal_add hu.gin) fun V d =>
    (square_hom a U V).unique (by rw [h]; exact square_hom b U V)
      ad hL hu (diag_inc d)

variable [MarkAPI] [EncodeAPI]

lemma exists_hom_of_squares (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U)
    (h : ∀ V, DiagonalWidthIn s (V - U) →
      ∃ g : L.eval V ⟶ₒ N.eval V, Square L N f g) :
    ∃ a : L.Hom N, a.eval U = f := by
  let G := IsGrid.diagonal_add hu.gin
  choose g hg using h
  have d : DiagonalWidthIn s (U - U) := by rw [sub_self]; exact .zero
  refine ⟨LexMod.Hom.ofGrid G g ?_,
    (LexMod.Hom.ofGrid_eval G g _ d).trans (hg U d).at_self⟩
  intro V hv W hw
  exact (hg V hv).continue_to (hg W hw) ad hL hu (diag_inc hv)
    ((G.valid hw).sub (G.valid hv))

private lemma exists_square_multiple (ad : AllDiv s) (hL : L.GoodPD) (hN : N.GoodPD)
    {f : L.eval (dflt s) ⟶ₒ N.eval (dflt s)} (self : Square L N f f)
    (p : Pattern σ) (hp : p.scope ⊆ s)
    (h : ∀ ⦃e i⦄, (e,i) ∈ p → ∀ {ι} [Finite ι] {r : Row ι},
      r.Universal E e.scope → Respects L N f r)
    (V : Width) (d : DiagonalWidthIn p.scope (V - dflt s)) :
    ∃ g : L.eval V ⟶ₒ N.eval V, Square L N f g := by
  induction p using Pattern.induction generalizing V with
  | empty =>
    rw [scope_empty] at d
    obtain rfl := diag_empty d
    exact ⟨_,self⟩
  | step e i p dj ih =>
    have dis : Disjoint (single e i).scope p.scope := by rwa [scope_single]
    rw [scope_union dis, scope_single] at d hp
    obtain ⟨W,d₁,d₂⟩ := diag_split dj d
    obtain ⟨he,sub⟩ := Finset.union_subset_iff.mp hp
    obtain ⟨j,sq⟩ := ih sub (fun _ _ hi => @h _ _ (le_union_right dis hi)) W d₁
    have tail := tail_dflt ad hp
    have inc := diag_inc d₁
    have hw : Valid s W := by simpa using tail.valid.add (inc.mono sub)
    have mem : (e,i) ∈ single e i ∪ p := le_union_left dis (mem_single.mpr rfl)
    obtain ⟨g,sg⟩ := exists_square_universal (f := j) ad hL hw he (diag_inc d₂) 0
      (fun _ _ hr _ => Square.propagate hL hN tail dj inc hr sq (h mem hr))
    exact ⟨g,sq.extend_split sg dj he sub d₁.valid d₂.valid⟩

end

/-- Local presentation theorem. -/
class Locality : Prop where
  unique {E : Geo} {R : RankStage} {s} {X Y : R.C.Obj}
      (m : Model E R s X) (n : Model E R s Y)
      (a b : m.lex.Hom n.lex) :
    a.eval (dflt s) = b.eval (dflt s) → a = b
  extend {E : Geo} {R : RankStage} {σ : Type} {X Y : R.C.Obj} (p : Pattern σ)
      (m : Model E R p.scope X) (n : Model E R p.scope Y)
      (f : X ⟶ₒ Y) :
    (∀ ⦃e i⦄, (e,i) ∈ p → (m.profile e).Maps f (n.profile e)) →
      ∃ a, m.Extends n f a

theorem locality [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
    [LexPSD] [MarkAPI] [EncodeAPI] : Locality where
  unique m _ _ _ := hom_unique m.ad m.pd (dflt_valid m.ad)
  extend p m n f h := by
    apply exists_hom_of_squares m.ad m.pd (dflt_valid m.ad)
    apply exists_square_multiple m.ad m.pd n.pd (Square.self m.lin n.lin _) p (Finset.Subset.refl _)
    intro e i hi ι _ r hr
    rw [Model.respects_move]
    exact (m.maps_profile_iff ..).mp (h hi) hr.toOk

variable {R : RankStage} {X Y : R.C.Obj} {p : Pattern σ}
variable [Locality]

namespace Model

variable {m : Model E R s X} {n : Model E R s Y}
variable {a : m.lex.Hom n.lex} {f : X ⟶ₒ Y}

lemma Extends.unique (h : m.Extends n f a) {b} (k : m.Extends n f b) : a = b :=
  Locality.unique m n a b (Eq.trans h k.symm)

lemma Extends.idem {a : m.lex.Hom m.lex} {f : X ⟶ₒ X}
    (h : m.Extends m f a) (hf : f ∘ₒ f = f) : a.comp a = a :=
  (h.comp h).unique (by rwa [hf])

lemma Extends.leftInverse {b : n.lex.Hom m.lex} {g : Y ⟶ₒ X}
    (h : m.Extends n f a) (k : n.Extends m g b) (eq : g ∘ₒ f = X.id) (U) :
    Function.LeftInverse (b.app U) (a.app U) := by
  have e : b.comp a = m.lex.id := (k.comp h).unique (by rw [eq]; exact m.extends_id)
  exact fun x => congrArg (fun z => z.app U x) e

variable (m n)

lemma extend (hs : p.scope = s)
    (h : ∀ ⦃e i⦄, (e,i) ∈ p → (m.profile e).Maps f (n.profile e)) :
    ∃ a, m.Extends n f a := by
  subst s
  exact Locality.extend p m n f h

lemma extendIso (hs : p.scope = s) (j : X ≅ₒ Y)
    (h : ∀ ⦃e i⦄, (e,i) ∈ p → (m.profile e).Matches j.hom (n.profile e)) :
    ∃ a : m.lex.Iso n.lex, m.Extends n j.hom a.hom := by
  obtain ⟨a,ha⟩ := m.extend n hs fun _ _ hi => (h hi).maps
  obtain ⟨b,hb⟩ := n.extend m hs fun _ _ hi => (h hi).symm.maps
  have bij (U) : Function.Bijective (a.app U) :=
    ⟨(ha.leftInverse hb (by simp) U).injective,
     Function.RightInverse.surjective (hb.leftInverse ha (by simp) U)⟩
  exact ⟨a.iso bij,ha⟩

end Model

namespace Tape

variable {T : Tape E R σ X} {T' : Tape E R σ Y}
variable {m : Model E R s X} {n : Model E R s Y} {m' : Model E R s X}
variable {f : X ⟶ₒ Y}

lemma Fits.extend (hm : T.Fits p m) (hn : T'.Fits p n) (hs : p.scope = s)
    (h : ∀ ⦃e i⦄, (e,i) ∈ p → (T.profile i e).Maps f (T'.profile i e)) :
    ∃ a, m.Extends n f a :=
  m.extend n hs fun _ _ hi => by rw [hm hi, hn hi]; exact h hi

lemma Fits.iso (hm : T.Fits p m) (hn : T.Fits p m') (hs : p.scope = s) :
    ∃ a : m.lex.Iso m'.lex, m.Extends m' X.id a.hom :=
  m.extendIso m' hs (.refl _) fun _ _ hi => by rw [hm hi, hn hi]; rfl

lemma Fits.kernel_eq (hm : T.Fits p m) (hn : T.Fits p m') (hs : p.scope = s)
    {ι} [Finite ι] {r : Row ι} (hr : r.Ok E t) :
    m.kernel r = m'.kernel r := by
  obtain ⟨_,h⟩ := hm.iso hn hs
  obtain ⟨_,k⟩ := hn.iso hm hs
  exact le_antisymm (h.kernel hr) (k.kernel hr)

variable [stage.GradeAPI] [EncodeAPI] [MarkAPI]

omit [Locality] in
lemma Fits.freeze (hm : T.Fits p m) (sub : t ⊆ s) (h : p.scope ⊆ t) :
    T.Fits p (m.freeze sub) := by
  intro e i hi
  rw [Model.freeze_profile _ _ ((p.scope_sub hi).trans h), hm hi]

lemma Fits.kernel_of_sub (hm : T.Fits p m) {w : Model E R p.scope X}
    (hw : T.Fits p w) (h : p.scope ⊆ s)
    {ι} [Finite ι] {r : Row ι} (hr : r.Ok E p.scope) :
    m.kernel r = w.kernel r := by
  rw [← m.freeze_kernel h hr.inc.supp]
  exact (hm.freeze h (Finset.Subset.refl _)).kernel_eq hw rfl hr

end Tape

end OAI.NumberTheory.BSD.C06.Frame
