module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Base
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Wide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Lift geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

open Assembly
variable [Engine] [Nontrivial N]

variable {c : ℝ} {α : Apt N} {f : Price}

/-- Even domain-wide: all secured prices at once. -/
lemma Live.convoy (hx : w.Live t X) (α) :
    ∀ᶠ v in w.future, ∀ r f, w.Secured α X f → (v.via r).Secured α X f := by
  obtain ⟨s, ct, hs⟩ := TopologicalSpace.exists_countable_dense {f // w.Secured α X f}
  let := ct.to_subtype
  filter_upwards [hx.future, eventually_countable_forall.mpr fun i : s =>
      Read.future i.val.property] with v h k r f hf
  exact closure_minimal (fun g hg => k ⟨g, hg⟩ r)
    ((BaseLaw.isClosed_secured (d := (A.stage r).rawData) (h r) α).preimage
      continuous_subtype_val) (hs ⟨f, hf⟩)

lemma Ray.uniform (g : w.Ray α X f) (hx : w.Live t X) :
    ∀ᶠ v in w.future, v.AllRay α X f := by
  obtain ⟨k, g⟩ := g
  exact (hx.convoy α).mono fun _ h => ⟨k, fun r z hz => h r _ (g z hz)⟩

lemma Ray.future (g : w.Ray α X f) (hx : w.Live t X) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Ray α X f :=
  (g.uniform hx).mono fun _ ⟨k, h⟩ r => ⟨k, h r⟩

lemma Right.future (h : w.Right t X b c) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Right t X b c := by
  have l : w.Val t X b := by simpa using h t le_rfl
  filter_upwards [l.future, future_free, eventually_countable_forall.mpr fun i : ℕ =>
    Val.future (h (t+i) (by simp))] with v l z k r s hs
  obtain ⟨i, hi⟩ := exists_nat_gt (s-t)
  exact Vertical.World.Val.between (l r) (k i r)
    (Set.mem_uIcc_of_le hs (by linarith))
    (((Val.at_site (h _ hs)).extend z.le).via r)

lemma Left.future (h : w.Left t X b c) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Left t X b c := by
  have l : w.Val t X b := by simpa using h t le_rfl
  filter_upwards [l.future, future_free, eventually_countable_forall.mpr fun i : ℕ =>
    Val.future (h (t-i) (by simp))] with v l z k r s hs
  obtain ⟨i, hi⟩ := exists_nat_gt (t-s)
  exact Vertical.World.Val.between (l r) (k i r)
    (by rw [Set.uIcc_comm]; exact Set.mem_uIcc_of_le (by linarith) hs)
    (((Val.at_site (h _ hs)).extend z.le).via r)

lemma Compact.uniform (h : w.Compact X) :
    ∀ᶠ v in w.future, v.AllCompact X := by
  obtain ⟨t, b, c, k, h, g⟩ := h
  filter_upwards [Left.future h, Right.future g] with _ h g
  exact ⟨t, b, c, k, fun r => ⟨h r, g r⟩⟩

lemma Compact.future (h : w.Compact X) :
    ∀ᶠ v in w.future, ∀ r, (v.via r).Compact X :=
  h.uniform.mono fun _ ⟨_, _, _, _, h⟩ r => ⟨_, _, _, _, h r⟩

section
omit [Nontrivial N]
lemma Left.of_via (h : ∀ r, (w.via r).Left t X b c) : w.Left t X b c :=
  fun _ k => Val.of_via fun r => h r _ k

lemma Right.of_via (h : ∀ r, (w.via r).Right t X b c) : w.Right t X b c :=
  fun _ k => Val.of_via fun r => h r _ k

lemma AllRay.ray (h : w.AllRay α X f) (hx : w.Open X) : w.Ray α X f :=
  let ⟨g, h⟩ := h
  ⟨g, fun _ k => Read.of_via hx fun r => h r _ k⟩

lemma AllCompact.compact (h : w.AllCompact X) : w.Compact X :=
  let ⟨_, _, _, _, h⟩ := h
  ⟨_, _, _, _, Left.of_via (fun r => (h r).1), Right.of_via fun r => (h r).2⟩

lemma Wide.free (h : u.Wide v) : u.Free v :=
  fun _ k => (h _ k).mono fun _ ⟨_, h⟩ =>
    ⟨_, fun i => Band.of_bounded (h i).2 (h i).1⟩

end
attribute [local instance] baseLaw

omit [Engine] [Nontrivial N] in
lemma Compact.isOpen (h : w.Compact X) : w.Open X :=
  Live.isOpen (h.live 0)

lemma compact_add (h : w.Compact X) (k : w.Compact Y)
    (r : w.Read x X b) (s : w.Read x Y b) : w.Read x (X+Y) b := by
  apply read_back (Compact.isOpen (h.add k))
  filter_upwards [h.future, k.future, r.future, s.future] with _ h k r s e
  exact Law.read_add (h e) (k e) (r e) (s e)

variable [WideAPI A]

omit [Nontrivial N] in
lemma vertical (hx : w.Val t X b) (hc : c ≠ 0) :
    ∃ v, w.Free v ∧ ∃ Y, v.Right t Y b c ∧ v.Left t (X-Y) b c :=
  let ⟨_, s, h⟩ := attained hx.future
  let ⟨v, k, Y, g⟩ := WideAPI.vertical h hc
  ⟨v, s.trans k.free, Y, Right.of_via (fun r => (g r).right), Left.of_via fun r => (g r).left⟩

lemma split (hx : w.Compact X) (α) (hd : f.1 ≠ 0) (hb : 0 < f.2) :
    ∃ v, w.Free v ∧ ∃ Y, v.Compact Y ∧ v.Ray α Y f ∧ v.Ray α (X-Y) (-f) :=
  let ⟨_, s, h⟩ := attained hx.uniform
  let ⟨_, k, _, g, l, r, _⟩ := WideAPI.split h α hd hb
  have z := s.trans k.free
  have c := g.compact
  ⟨_, z, _, c, l.ray c.isOpen, r.ray (Compact.isOpen ((hx.extend z.le).sub c))⟩

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
