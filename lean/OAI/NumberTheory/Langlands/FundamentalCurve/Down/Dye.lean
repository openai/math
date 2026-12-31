module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Scroll.Gen
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.ProtoSaturation

/-! A central arrow on a generator extends uniquely to all objects. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open scoped Ac
open Spindle

variable {G : Ac} {X Y Z : G}

/-- Column copies of an arrow. -/
def array (f : Mor X Y) : (c : Col) → Mor (c.eval X) (c.eval Y)
  | .zero => 0
  | .one => f
  | .plus c d => bip.map (array f c) (array f d)

/-- A family of endomorphisms commutes with everything. -/
def Dye (e : (X : G) → Mor X X) : Prop :=
  ∀ {X Y} (f : Mor X Y), e X ≫ₐ f = f ≫ₐ e Y

namespace Dye

variable {e e' : (X : G) → Mor X X} (h : Dye e)

theorem zero : Dye (fun (_ : G) => 0) := fun _ => by simp
theorem one : Dye (G := G) aid := fun _ => by simp

include h

theorem add (k : Dye e') : Dye (fun X => e X + e' X) := by
  intro _ _ f; rw [Mor.add_seq, Mor.seq_add, h f, k f]

theorem seq (k : Dye e') : Dye (fun X => e X ≫ₐ e' X) := by
  intro _ _ f
  rw [Mor.seq_assoc, k f, ← Mor.seq_assoc, h f, Mor.seq_assoc]

theorem plus (X Y) : e (bip X Y) = bip.map (e X) (e Y) := by
  apply bip.ext_in
  · rw [h bip.fst, bip.map_fst]
  · rw [h bip.snd, bip.map_snd]

theorem col (X) (c : Col) : e (c.eval X) = array (e X) c := by
  induction c with
  | zero => exact (IsZeroA.zero G).eq_from _
  | one => rfl
  | plus c d l r =>
    exact (h.plus _ _).trans (congrArg₂ bip.map l r)

variable [Abel G]

theorem keeps (U : Sb X) : (e X).push U ≤ U := by
  rw [← U.range_incl, ← Mor.range_seq, ← h U.incl]
  exact Mor.range_seq_le ..

theorem square (q : Sq X Y) : q.Square q (e X) (e Y) := by
  rw [Sq.square_iff, ← h.plus]
  exact h.keeps _

theorem sound {J : Type} {S : Atelier G J} {x : S.M X}
    (g : S.Generated x) (b : S.Sound x x (e X))
    (y : S.M Y) : S.Sound y y (e Y) := by
  obtain ⟨c, q, k⟩ := g y
  have hc (c) : S.Sound (S.col c x) (S.col c x) (array (e X) c) := by
    induction c with
    | zero => exact S.good_zero ..
    | one => exact b
    | plus _ _ l r => exact l.map r
  exact ProtoAdd.Sat.descend k k (h.square q) (h.col X c ▸ hc c)

end Dye

variable [Abel G]

/-- The object generates by columns and subquotients. -/
def Stock (X : G) : Prop := ∀ Y : G, ∃ c : Col, Nonempty (Sq (c.eval X) Y)

/-- Central candidate on a generator. -/
def Dyable (f : Mor X X) : Prop :=
  ∀ c U, (array f c).push U ≤ U

theorem Dye.dyable {e : (X : G) → Mor X X} (h : Dye e) (X) : Dyable (e X) :=
  fun c U => by rw [← h.col]; exact h.keeps U

theorem Dye.ext {e e' : (X : G) → Mor X X} (h : Dye e) (k : Dye e')
    (s : Stock X) (eq : e X = e' X) : e = e' := by
  funext Y
  obtain ⟨c, ⟨q⟩⟩ := s Y
  apply (h.square q).unique
  rw [h.col, eq, ← k.col]
  exact k.square q

namespace Dyable

variable {f : Mor X X} (h : Dyable f)

include h

open bip in
private theorem nat {c d : Col} {q : Sq (c.eval X) Y} {r : Sq (d.eval X) Z}
    {u : Mor Y Y} {v : Mor Z Z}
    (a : q.Square q (array f c) u) (b : r.Square r (array f d) v)
    (m : Mor Y Z) : u ≫ₐ m = m ≫ₐ v := by
  have e : (q.prod r).Square (q.prod r)
      (bip.map (array f c) (array f d)) (bip.map u v) := by
    intro x y p
    rw [Sq.prod_has] at p
    simp only [Sq.prod_has, bip.map_apply, fst_pair, snd_pair]
    exact ⟨a p.1, b p.2⟩
  have k : (bip.map u v).Sends m.graph m.graph :=
    Mor.sends_iff_push.mpr (e.push_le_iff.mpr (h (.plus c d) _))
  apply Mor.ext
  intro x
  have := k (show pair x (m x) ∈ m.graph by simp)
  simpa [bip.map_apply] using this

theorem extends_to (s : Stock X) : ∃ e, Dye e ∧ e X = f := by
  choose c q using s
  have ex (Y) : ∃ v, (q Y).some.Square (q Y).some (array f (c Y)) v :=
    Sq.Carries.exists_square ⟨h _ _, h _ _⟩
  choose e sq using ex
  refine ⟨e, fun {_ _} => h.nat (sq _) (sq _), ?_⟩
  simpa using h.nat (sq X) (d := .one) (v := f) (Sq.square_refl f) (aid X)

end Dyable

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Spindle

variable {G D : Ac} {F : AF G D} {X : G} {Y : D}

theorem Lens.send_array (x : Lens F X Y) (f : Mor X X) (c) :
    (x.col c).send (x.col c) (array f c) = array (x.send x f) c := by
  induction c with
  | zero => exact Lens.send_zero ..
  | one => rfl
  | plus c d l r => simp only [array, col, send_map, l, r]

variable [Abel G] [Abel D]

/-- Reflect dyability given preservation of the images of cuts. -/
theorem dyable_reflect (h : F.Exact) (k : F.Faithful) (x : Lens F X Y) (f : Mor X X)
    (s : ∀ c U, (array (x.send x f) c).push ((x.col c).cut U) ≤ (x.col c).cut U) :
    Dyable f := by
  intro c U
  rw [← (x.col c).cut_le k, (x.col c).cut_push (x.col c) h, Lens.send_array]
  exact s c U

theorem Dye.matching {e : (X : G) → Mor X X} {e' : (X : D) → Mor X X}
    (h : Dye e) (h' : Dye e') (k : F.Exact) (s : Stock X)
    (x : Lens F X Y) (b : x.send x (e X) = e' Y) (Z : G) :
    F.map (e Z) = e' (F Z) := by
  obtain ⟨c, ⟨q⟩⟩ := s Z
  have t := (x.col c).commute (x.col c) (e (c.eval X))
  rw [h.col, Lens.send_array, b, ← h'.col, ← h' _, ← h.col] at t
  have t₂ : F.map (e q.hi.obj) = e' (F q.hi.obj) := by
    apply (k.map_monic q.hi.incl_monic).cancel.mp
    rw [← F.map_seq, h _, F.map_seq, ← (x.col c).i.hom_monic.cancel.mp t, h' _]
  apply (k.map_epic q.proj_epic).cancel.mp
  rw [← F.map_seq, ← h _, F.map_seq, t₂, h' _]

theorem Tints.lift {t : Pigment D} (h : Tints t) (k : F.Exact)
    (m : F.Faithful) (s : Stock X) (x : Lens F X Y)
    (b : ∀ a, ∃ f, x.send x f = t a Y) :
    ∃ u : Pigment G, Tints u ∧ ∀ a Z, F.map (u a Z) = t a (F Z) := by
  have claim (a) : ∃ e, Dye e ∧ ∀ Z, F.map (e Z) = t a (F Z) := by
    obtain ⟨f, r⟩ := b a
    have ta : Dye (t a) := h.natural a
    have d : Dyable f := dyable_reflect k m x f (by
      intro c U; rw [r]; exact ta.dyable ..)
    obtain ⟨e, he, rfl⟩ := d.extends_to s
    exact ⟨e, he, he.matching ta k s x r⟩
  choose u hu eq using claim
  refine ⟨u, ⟨?_, ?_, ?_, hu⟩, eq⟩
  · intros; apply m; rw [eq, F.map_add, eq, eq, h.add]
  · intros; apply m; rw [eq, F.map_seq, eq, eq, h.mul]
  · intros; apply m; rw [eq, F.map_aid, h.one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
