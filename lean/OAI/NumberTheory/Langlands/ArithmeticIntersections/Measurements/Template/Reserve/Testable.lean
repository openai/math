module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Pair

/-!
Closure properties for testable probe families. The key is stability
of uniform licenses under pairing two templates. Thus a whole experiment
on the same labels – or on joint labels via relabeling – is testable.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Literal Oscillator Filter

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L M H I : Type} {D : ProbeData.{1}}
  {f : Frame s} {r : Reader s (QpBar p) N D} {R : Reserve f r}

namespace Reserve

variable {α β : Type} [Finite L] {allow : Set (α → QpBar p → Prop)}
  {rel : H → α → QpBar p → Prop} {x y : α → Probe D L}

/-- Using the same parameter values across the family compares prices. -/
lemma Covers.compare (h : R.Covers rel x y) (law : R.Law)
    {a b : α} {u : H → QpBar p} (ha : ∀ j, rel j a (u j)) (hb : ∀ j, rel j b (u j)) :
    x a ≤ y b := by
  refine (h a u ha).trans (iSup₂_le ?_)
  rintro _ ⟨c, t, cash, g, hlt, hg, rfl⟩
  obtain ⟨_, he, he'⟩ := hlt b u hb
  exact (law.license he' hg).2.trans he

/-- Descent along matched parameter tuples. A match in the new family
asks for one in the old family, with arbitrary reindexing, sandwiching
the desired low/high prices. -/
lemma Covers.descent (h : R.Covers rel x y) (j : H → I)
    {rel' : I → β → QpBar p → Prop} {x' y' : β → Probe D L}
    (he : ∀ b (u : I → QpBar p), (∀ i, rel' i b (u i)) →
      ∃ a, (∀ k, rel k a (u (j k))) ∧ x' b ≤ x a ∧ y a ≤ y' b) :
    R.Covers rel' x' y' := by
  intro b u hu
  obtain ⟨a, ha, hx, -⟩ := he b u hu
  refine hx.trans ((h a (u ∘ j) ha).trans (iSup₂_le fun P hP => le_iSup₂_of_le P ?_ le_rfl))
  obtain ⟨c, t, cash, g, hlt, hg, rfl⟩ := hP
  refine ⟨c, c.reparam t j, cash, g, ?_, hg, by rw [Cap.run_reparam]⟩
  intro b v hv
  obtain ⟨a, ha, -, hy⟩ := he b v hv
  obtain ⟨_, h₁, h₂⟩ := hlt a (v ∘ j) ha
  exact ⟨_, h₁.trans hy, by rwa [Cap.run_reparam]⟩

lemma Covers.mono (h : R.Covers rel x y)
    {x' y' : α → Probe D L} (hx : x' ≤ x) (hy : y ≤ y') :
    R.Covers rel x' y' :=
  h.descent id (fun b _ hu => ⟨b, hu, hx b, hy b⟩)

/-- Pull parameters back, require stricter matches, and enlarge the parameter list. -/
lemma Covers.change (h : R.Covers rel x y) (F : β → α) (j : H → I)
    {rel' : I → β → QpBar p → Prop}
    (he : ∀ i b u, rel' (j i) b u → rel i (F b) u) :
    R.Covers rel' (x ∘ F) (y ∘ F) :=
  h.descent j (fun b _ hu => ⟨F b, fun i => he i _ _ (hu _), le_rfl, le_rfl⟩)

lemma Testable.comp (h : R.Testable allow y) (F : β → α) {allow'}
    (he : ∀ r ∈ allow, ∃ q ∈ allow', ∀ b u, q b u → r (F b) u) :
    R.Testable allow' (y ∘ F) := by
  intro ε hε
  obtain ⟨H, _, rel, hr, h⟩ := h ε hε
  choose rel' hr' he' using (fun j => he _ (hr j))
  exact ⟨H, ‹_›, rel', hr', h.change F id he'⟩

lemma Testable.mono (h : R.Testable allow y) {allow'} (he : allow ⊆ allow') :
    R.Testable allow' y :=
  h.comp id (fun r hr => ⟨r, he hr, fun _ _ => id⟩)

lemma Covers.pull (h : R.Covers rel x y) (law : R.Law) [Finite M] (F : M → L) :
    R.Covers rel (fun a => (x a).pull F) (fun a => (y a).pull F) := by
  intro a u hu
  refine (Probe.pull_mono F (h a u hu)).trans ?_
  simp only [Probe.pull_iSup]
  refine iSup₂_le fun P hP => le_iSup₂_of_le (P.pull F) ?_ le_rfl
  obtain ⟨c, t, cash, g, hlt, hg, rfl⟩ := hP
  refine ⟨c.pull F, t, cash.pull F, g, ?_, hg, ?_⟩
  · intro b v hv
    obtain ⟨_, he, he'⟩ := hlt b v hv
    exact ⟨_, Probe.pull_mono F he, law.relabel he' F⟩
  · rw [Probe.pull_mul]
    obtain ⟨_, -, he⟩ := hlt a u hu
    exact congrArg (_ * ·) (law.pull F (law.license he hg).1).symm

lemma Testable.pull (h : R.Testable allow y) (law : R.Law) [Finite M] (F : M → L) :
    R.Testable allow (fun a => (y a).pull F) := by
  intro ε hε
  obtain ⟨H, _, rel, hr, h⟩ := h ε hε
  refine ⟨H, ‹_›, rel, hr, ?_⟩
  simpa only [Probe.pull_shift] using h.pull law F

lemma Testable.of_approx
    (h : ∀ δ : ℝ, 0 < δ → ∃ x, R.Testable allow x ∧
      (∀ a, y a ≤ (x a).shift δ) ∧ (∀ a, x a ≤ (y a).shift δ)) :
    R.Testable allow y := by
  intro ε hε
  obtain ⟨x, hx, le, ge⟩ := h _ (half_pos hε)
  obtain ⟨H, _, rel, hr, hx⟩ := hx _ (half_pos hε)
  refine ⟨H, ‹_›, rel, hr, hx.mono (fun a => ?_) (fun a => ?_)⟩
  · refine (Probe.shift_mono (le a) le_rfl).trans ?_
    rw [Probe.shift_shift, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg]
    rw [show ε/2 + -ε = -(ε/2) by ring]
  · refine (Probe.shift_mono (ge a) le_rfl).trans ?_
    rw [Probe.shift_shift, ← EReal.coe_add, add_halves]

/-- Pairing uniform license families. -/
lemma Covers.mul [Helpers] {x' y' : α → Probe D L}
    (h : R.Covers rel x y) (h' : R.Covers rel x' y') (law : R.Law) :
    R.Covers rel (fun a => x a * x' a) (fun a => y a * y' a) := by
  intro a u hu
  refine (mul_le_mul' (h a u hu) (h' a u hu)).trans ?_
  simp only [Probe.iSup_mul]
  simp only [Probe.mul_iSup]
  refine iSup₂_le fun P hP => iSup₂_le fun Q hQ => le_iSup₂_of_le (P * Q) ?_ le_rfl
  obtain ⟨c, t, B, g, lic, hg, rfl⟩ := hP
  obtain ⟨d, t', B', g', lic', hg', rfl⟩ := hQ
  refine ⟨c.pair d, c.pairProgram d t t', B * B', c.pairPack d g g',
    ?_, Cap.pairPack_legal _ _ hg hg', ?_⟩
  · intro b v hv
    obtain ⟨_, he, he'⟩ := lic b v hv
    obtain ⟨_, k, k'⟩ := lic' b v hv
    rw [Cap.run_pairProgram]
    exact ⟨_, mul_le_mul' he k, law.pair he' k'⟩
  · obtain ⟨_, -, he⟩ := lic a u hu
    obtain ⟨_, -, k⟩ := lic' a u hu
    rw [Cap.run_pairProgram, Cap.read_pairPack _ _ _ _ _ _ law.toLaw
      (law.license he hg).1 (law.license k hg').1, mul_mul_mul_comm]

lemma Testable.mul [Helpers] (h : R.Testable allow x) (h' : R.Testable allow y)
    (law : R.Law) : R.Testable allow (fun a => x a * y a) := by
  intro ε hε
  obtain ⟨H, _, rel, hr, hx⟩ := h _ (half_pos hε)
  obtain ⟨I, _, rel', hr', hy⟩ := h' _ (half_pos hε)
  let rel'' := Sum.elim rel rel'
  refine ⟨H ⊕ I, inferInstance, rel'', Sum.rec hr hr', ?_⟩
  have a := hx.change id Sum.inl (rel' := rel'') (fun _ _ _ => id)
  have b := hy.change id Sum.inr (rel' := rel'') (fun _ _ _ => id)
  have k := a.mul b law
  simp only [Function.comp_id, Probe.mul_shift, Probe.shift_mul, Probe.shift_shift,
    ← EReal.coe_neg, ← EReal.coe_add, ← neg_add, add_halves] at k
  exact k

lemma Testable.prod [Helpers] (law : R.Law) (S : Finset I) (x : I → α → Probe D L)
    (h : ∀ i ∈ S, R.Testable allow (x i)) :
    R.Testable allow (fun a => ∏ i ∈ S, x i a) := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty] using law.const (allow := allow) (1 : Probe D L)
  | cons i S _ ih =>
    simp only [Finset.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj]))) law

lemma Testable.covers (h : R.Testable (Set.range rel) x)
    {ε : ℝ} (hε : 0 < ε) :
    R.Covers rel (fun a => (x a).shift (-↑ε)) (fun a => (x a).shift ε) := by
  obtain ⟨_, _, _, hr, h⟩ := h ε hε
  choose j hj using hr
  exact h.change id j (by intro i _ _; rw [hj]; exact id)

lemma testable_range_iff [Finite H] :
    R.Testable (Set.range rel) x ↔ ∀ ε : ℝ, 0 < ε →
      R.Covers rel (fun a => (x a).shift (-↑ε)) (fun a => (x a).shift ε) :=
  ⟨fun h _ => h.covers, fun h _ hε =>
    ⟨H, ‹_›, rel, Set.mem_range_self, h _ hε⟩⟩

end Reserve

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
