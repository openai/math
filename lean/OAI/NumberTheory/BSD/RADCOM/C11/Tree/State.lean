module
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Chart classes as states of a splitting tree

Also here the kernel exchange step used for reverse moves.

For separation we use an additive monoid of states: isometry
classes of frames in a single chart. The only application will
use a product over events of a spectral label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet

variable {C : Sheet} {S : Shell C} {c : Chart S ℝ}

/-- Setup to ensure the state monoid has an identity. -/
structure FrameBasis (c : Chart S ℝ) where
  law : c.Law
  blank : S.F
  ok : S.Ok blank
  null : (S.η blank).full = ⊥

namespace FrameBasis

theorem exists_of_full [C.Ab] (law : c.Law) {q} (full : c.Full q)
    {A} (a : S.Ok A) : Nonempty (FrameBasis c) := by
  have i := full.incl (law.bot a)
  refine ⟨law,_,i.ok_src,?_⟩
  rw [← i.on.src]
  have m := (S.η A).mono_incl ⊥
  have e := m.comap_map le_rfl
  rw [Arr.map_full rfl, Ob.im_incl bot_le, Arr.comap_bot,m] at e
  exact e.symm

variable (g : FrameBasis c)

def isoSetoid : Setoid {A // S.Ok A} where
  r x y := ∃ f, c.Isom x y f
  iseqv := {
    refl := fun x => ⟨_,g.law.isom_id x.2⟩
    symm := fun ⟨_,h⟩ => ⟨_,h.inv g.law⟩
    trans := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,k.comp g.law h⟩
  }

def State := Quotient g.isoSetoid

open Classical in
def val (A : S.F) : g.State :=
  Quotient.mk _ (if a : S.Ok A then ⟨A,a⟩ else ⟨g.blank,g.ok⟩)

variable {A B D : S.F} {f k : C.Arr}

private theorem val_def (a : S.Ok A) :
    g.val A = Quotient.mk g.isoSetoid ⟨A,a⟩ := by
  simp [val,a]

theorem val_eq (h : c.Isom A B f) : g.val A = g.val B := by
  rw [g.val_def h.ok_src,g.val_def h.ok_tgt]
  exact Quotient.sound ⟨_,h⟩

theorem isom (a : S.Ok A) (b : S.Ok B) (h : g.val A = g.val B) : ∃ f, c.Isom A B f := by
  rw [g.val_def a,g.val_def b] at h
  exact Quotient.exact h

theorem rep (x : g.State) : ∃ A, S.Ok A ∧ g.val A = x := by
  induction x using Quotient.inductionOn with
  | _ z => exact ⟨_,z.2,g.val_def z.2⟩

instance : Zero g.State := ⟨g.val g.blank⟩

instance : Add g.State where
  add := Quotient.map₂ (fun x y => ⟨_,S.ok_plus x.2 y.2⟩)
    (by rintro x x' ⟨_,h⟩ y y' ⟨_,k⟩; exact ⟨_,h.plus g.law k⟩)

theorem val_blank : g.val g.blank = 0 := rfl

theorem val_plus (a : S.Ok A) (b : S.Ok B) :
    g.val (S.plus A B) = g.val A + g.val B := by
  rw [g.val_def (S.ok_plus a b),g.val_def a,g.val_def b]
  rfl

lemma comm (x y : g.State) : x + y = y + x := by
  obtain ⟨_,a,rfl⟩ := g.rep x
  obtain ⟨_,b,rfl⟩ := g.rep y
  rw [← g.val_plus a b, ← g.val_plus b a]
  exact g.val_eq (g.law.isom_plusSwap a b)

lemma unit (x : g.State) : 0 + x = x := by
  obtain ⟨X,a,rfl⟩ := g.rep x
  rw [← g.val_blank, ← g.val_plus g.ok a]
  have e := (S.η g.blank).shortExact_inl_snd (S.η X)
  refine g.val_eq ⟨g.law.tight_snd g.ok a, ?_,e.epi⟩
  rw [Arr.Mono, ← e.eq, ← Arr.map_full (show _ = S.η g.blank from rfl),
    g.null, Arr.map_bot]

instance : AddCommMonoid g.State where
  add_comm := g.comm
  zero_add := g.unit
  add_zero x := (g.comm _ _).trans (g.unit x)
  add_assoc x y z := by
    obtain ⟨_,a,rfl⟩ := g.rep x
    obtain ⟨_,b,rfl⟩ := g.rep y
    obtain ⟨_,d,rfl⟩ := g.rep z
    rw [← g.val_plus a b, ← g.val_plus b d,
      ← g.val_plus (S.ok_plus a b) d, ← g.val_plus a (S.ok_plus b d)]
    exact g.val_eq (g.law.isom_plusAssoc a b d)
  nsmul := nsmulRec


instance : SplitRel g.State where
  Splits x y z :=
    ∃ A B D f k, c.Tight B A f ∧ c.Tight A D k ∧ ShortExact f k ∧
      g.val A = x ∧ g.val B = y ∧ g.val D = z
  trivial x y := by
    obtain ⟨_,a,rfl⟩ := g.rep x
    obtain ⟨_,b,rfl⟩ := g.rep y
    exact ⟨_,_,_,_,_, g.law.tight_inl a b, g.law.tight_snd a b,
      Ob.shortExact_inl_snd .., g.val_plus a b, rfl, rfl⟩
  add := by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,_,f,k,e,rfl,rfl,rfl⟩ ⟨_,_,_,_,_,f',k',e',rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_, f.plus g.law f', k.plus g.law k', e.plus e',
      g.val_plus f.ok_tgt f'.ok_tgt, g.val_plus f.ok_src f'.ok_src,
      g.val_plus k.ok_tgt k'.ok_tgt⟩

theorem splits (hf : c.Tight B A f) (hk : c.Tight A D k) (e : ShortExact f k) :
    Splits (g.val A) (g.val B) (g.val D) :=
  ⟨_,_,_,_,_,hf,hk,e,rfl,rfl,rfl⟩

/-- Realize an abstract tree of states by tight SES. -/
theorem tree {I : Type*} {F : I → S.F} (ok : ∀ i, S.Ok (F i))
    {t : Multiset I} {x} (h : GradesTo x (t.map (fun i => g.val (F i))))
    (a : S.Ok A) (e : g.val A = x) :
    c.Tree A (t.map F) := by
  refine h.induction_map (fun x t => ∀ A, S.Ok A → g.val A = x → c.Tree A (t.map F))
    ?_ ?_ ?_ A a e
  · intro A a e
    obtain ⟨_,i⟩ := g.isom a g.ok e
    rw [Multiset.map_zero]
    exact .isom i (.empty g.ok g.null)
  · intro j A a e
    obtain ⟨_,i⟩ := g.isom a (ok j) e
    rw [Multiset.map_singleton]
    exact .isom i (.single (ok j))
  · rintro _ _ _ _ _ ⟨_,_,_,_,_,f,k,s,rfl,rfl,rfl⟩ _ _ l r A a e
    obtain ⟨_,i⟩ := g.isom a f.ok_tgt e
    rw [Multiset.map_add]
    exact .isom i (.split f k s (l _ f.ok_src rfl) (r _ k.ok_tgt rfl))

end FrameBasis


/-! ### The kernel exchange step -/

structure RowSES (c : Chart S ℝ) (A B D : S.F) (i p : C.Arr) : Prop where
  first : c.Tight A B i
  last : c.Tight B D p
  exact : ShortExact i p

namespace RowSES

variable {A B D X Y Z : S.F} {i p j r u : C.Arr}

theorem plus (h : RowSES c A B D i p) (hc : c.Law) (k : RowSES c X Y Z j r) :
    RowSES c (S.plus A X) (S.plus B Y) (S.plus D Z) (i ⊞ j) (p ⊞ r) :=
  ⟨h.first.plus hc k.first, h.last.plus hc k.last, h.exact.plus k.exact⟩

theorem splits (h : RowSES c A B D i p) (g : FrameBasis c) :
    Splits (g.val B) (g.val A) (g.val D) :=
  g.splits h.first h.last h.exact

private lemma deg (h : RowSES c A B D i p) (hc : c.Law) :
    c.d A + c.d D = c.d B := by
  rw [← h.first.deg_im_mono hc h.exact.mono, h.exact.eq,
    h.last.deg_ker_epi h.exact.epi, sub_add_cancel]

private lemma factor (hc : c.Law)
    (hi : c.Tight A B i) (m : i.Mono)
    (hj : c.Integral X B j) (le : j.im ≤ i.im) :
    ∃ v, c.Integral X A v ∧ i ⊚ v = j := by
  have e := Arr.comp_into m (hj.on.tgt.trans hi.on.tgt.symm) le
  refine ⟨_, (hi.integral_post hc m ((j.tgt_into i).trans hi.on.src)).mp ?_, e⟩
  rwa [e]

-- Verify tightness when degrees add up AND the subobject embeds tightly further.
private lemma recognize (hc : c.Law)
    (hi : c.Integral A B i) (hp : c.Integral B D p) (e : ShortExact i p)
    (d : c.d A + c.d D = c.d B)
    (hj : c.Integral B X j)
    (hr : c.Tight A X r) (m : r.Mono) (sq : j ⊚ i = r) :
    RowSES c A B D i p := by
  have mid := hi.on.tgt.trans hj.on.src.symm
  have l := hj.deg_map hc (hi.im hc)
  rw [show i.im ⊓ j.ker = ⊥ by chase only [mid,m,sq],
      hc.deg_bot hj.ok_src, zero_add,
      show j.map i.im = r.im by chase only [mid,sq], hr.deg_im_mono hc m] at l
  refine ⟨hi.tight_mono hc e.mono l, hp.tight_epi hc e.epi ?_, e⟩
  rw [← e.eq,← d]
  exact add_le_add_left l _


/-- If p and r are tight epis to the same target, and r lifts along p,
then the induced sequence
`ker r → ker p ⊕ Y → B`
is tight. Projection to Y will help certify tightness. -/
theorem exchange (h : RowSES c A B D i p) (g : FrameBasis c)
    (k : RowSES c X Y D j r)
    (lift : c.Integral Y B u) (sq : p ⊚ u = r) :
    Splits (g.val A + g.val Y) (g.val X) (g.val B) := by
  have hc := g.law
  obtain ⟨v,hv,ev⟩ := factor hc h.first h.exact.mono
    (((lift.neg hc).comp hc k.first.toIntegral)) (by
      chase only [sq,h.last.on,h.exact,k.first.on,k.last.on,k.exact,lift.on])
  have a := h.first.ok_src
  have y := lift.ok_src
  rw [← g.val_plus a y]
  refine splits (recognize hc (hv.pair hc k.first.toIntegral)
    (h.first.toIntegral.copair hc lift) ?_ ?_
    (hc.integral_snd a y) k.first k.exact.mono ?_) g
  · chase only [sq,ev,h.first.on,h.last.on,h.exact,k.first.on,k.last.on,k.exact,lift.on,hv.on]
  · rw [hc.d_plus a y]
    linarith [h.deg hc,k.deg hc]
  · chase only [hv.on,k.first.on]


private lemma extend [C.Ab] (hc : c.Law) {q} (full : c.Full q)
    (hp : c.Tight B D p) (m : p.Epi) : ∃ A i, RowSES c A B D i p := by
  exact ⟨_,_, full.incl (hp.ker hc), hp, by chase only [hp.on,m]⟩

private lemma ker_row (hc : c.Law)
    (h : RowSES c A B D i p) (k : RowSES c X D Y j r)
    (l : RowSES c Z B Y u (r ⊚ p)) :
    ∃ v w, RowSES c A Z X v w := by
  have ie := h.exact
  have je := k.exact
  have ue := l.exact
  have pm := h.last.on.tgt.trans k.last.on.src.symm
  obtain ⟨v,hv,ev⟩ := factor hc l.first ue.mono h.first.toIntegral (by chase)
  obtain ⟨w,hw,ew⟩ := factor hc k.first je.mono
    (h.last.toIntegral.comp hc l.first.toIntegral) (by chase)
  refine ⟨_,_,recognize hc hv hw ?_ ?_ l.first.toIntegral h.first ie.mono ev⟩
  · chase [hv.on,hw.on,l.first.on,k.first.on]
  · linarith [h.deg hc,k.deg hc,l.deg hc]

theorem compose [C.Ab] (h : RowSES c A B D i p) (g : FrameBasis c)
    {q} (full : c.Full q) (k : RowSES c X D Y j r) :
    ∃ Z u, RowSES c Z B Y u (r ⊚ p) ∧ Splits (g.val Z) (g.val A) (g.val X) := by

  obtain ⟨Z,u,l⟩ := extend g.law full
    (k.last.comp_epi g.law h.last h.exact.epi)
    (by chase only [k.last.on,k.exact.epi,h.last.on,h.exact.epi])
  obtain ⟨_,_,d⟩ := ker_row g.law h k l
  exact ⟨_,_,l,d.splits g⟩

end RowSES
end OAI.NumberTheory.BSD.RADCOM.C11
