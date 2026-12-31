module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Quotient objects between forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {P Q : R.G} {L M N : Form P} {X Y Z : R.C}

/-- An identification of X with M/L. -/
def Presents (L M : Form P) {X} (p : Mor M.rep.obj X) : Prop :=
  L ≤ M ∧ p.Epic ∧ p.ker = M.rep.shadow L

/-- L ≤ M and X is M/L. -/
def Edge (L M : Form P) (X : R.C) : Prop :=
  ∃ p : Mor M.rep.obj X, Presents L M p

/-- The quotient M/L, if L ≤ M. -/
def difference (L M : Form P) : R.C := (M.rep.shadow L).quot

theorem edge_difference (h : L ≤ M) : Edge L M (difference L M) :=
  ⟨_, h, Sb.proj_epic _, Sb.ker_proj _⟩

def toUpper (h : L ≤ M) : Mor L.rep.obj M.rep.obj :=
  M.rep.fromForm (by rwa [form_rep])

theorem map_toUpper (h : L ≤ M) : L.rep.map M.rep (toUpper h) = aid _ :=
  M.rep.map_fromForm _

theorem range_toUpper (h : L ≤ M) : (toUpper h).range = M.rep.shadow L :=
  M.rep.range_fromForm _

theorem toUpper_monic (h : L ≤ M) : (toUpper h).Monic :=
  M.rep.fromForm_monic _

theorem toUpper_seq (h : L ≤ M) (k : M ≤ N) :
    toUpper h ≫ₐ toUpper k = toUpper (h.trans k) :=
  L.rep.map_injective N.rep (by rw [Bundle.map_seq _ M.rep]; simp [map_toUpper])

theorem push_toUpper (h : L ≤ M) (k : M ≤ N) :
    (toUpper k).push (M.rep.shadow L) = N.rep.shadow L := by
  rw [← range_toUpper h, ← Mor.range_seq, toUpper_seq, range_toUpper]

namespace Presents

variable {p : Mor M.rep.obj X} (h : Presents L M p)
include h

theorem le : L ≤ M := h.1

theorem epic : p.Epic := h.2.1

theorem ker : p.ker = M.rep.shadow L := h.2.2

theorem short : ShortExactA (toUpper h.le) p :=
  ⟨toUpper_monic _, ExactA.iff_range.mpr ((range_toUpper h.le).trans h.ker.symm), h.epic⟩

theorem edge : Edge L M X := ⟨_, h⟩

end Presents

namespace Edge

theorem le (h : Edge L M X) : L ≤ M := h.choose_spec.le

theorem iso (h : Edge L M X) (e : IsoA X Y) : Edge L M Y :=
  let ⟨p, hp⟩ := h
  ⟨p ≫ₐ e.hom, hp.le, hp.epic.seq e.hom_epic, (e.hom_monic.ker_seq _).trans hp.ker⟩

theorem unique (h : Edge L M X) (k : Edge L M Y) : Nonempty (IsoA X Y) :=
  let ⟨_, hp⟩ := h
  let ⟨_, hq⟩ := k
  ⟨hp.epic.iso hq.epic (hp.ker.trans hq.ker.symm)⟩

theorem of_shadow (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form)
    (p : Mor A.obj X) (hp : p.Epic) (hk : p.ker = A.shadow L) : Edge L A.form X := by
  let i := A.fromForm (L := A.form) le_rfl
  have hi := A.fromForm_monic (L := A.form) le_rfl
  have hie : i.Epic := Mor.epic_iff_range.mpr ((A.range_fromForm _).trans A.shadow_self)
  have hiu : i.push (A.form.rep.shadow L) = A.shadow L := by
    simpa using A.form.rep.push_shadow (L := L) (by rwa [form_rep]) A
      (.refl _) i (A.map_fromForm _)
  exact ⟨i ≫ₐ p, h, hie.seq hp, by rw [Mor.ker_seq, hk, ← hiu, hi.pull_push]⟩

theorem of_short (A B : R.Bundle) (e : IsoA A.gen B.gen)
    {i : Mor A.obj B.obj} {p : Mor B.obj X} (hs : ShortExactA i p)
    (hi : A.map B i = e.hom) : Edge (A.form.reframe e) B.form X :=
  (B.shadow_reframe A e i hi).elim fun h hk =>
    of_shadow B h p hs.epic ((ExactA.iff_range.mp hs.exact).symm.trans hk.symm)

theorem reframe (h : Edge L M X) (e : IsoA P Q) : Edge (L.reframe e) (M.reframe e) X := by
  obtain ⟨p, hp⟩ := h
  rw [← form_rep L]
  refine of_short L.rep (M.rep.reframe e) e hp.short ?_
  have ha := map_toUpper hp.le
  simpa [Bundle.map, Bundle.reframe] using congrArg (· ≫ₐ e.hom) ha

theorem of_image (A : R.Bundle) {L M : Form A.gen} (h : L ≤ M) (k : M ≤ A.form)
    (p : Mor A.obj X) {i : Mor Y X} (hi : i.Monic)
    (hr : p.push (A.shadow M) = i.range)
    (hk : p.ker ⊓ A.shadow M = A.shadow L) : Edge L M Y := by
  rw [← A.range_fromForm k] at hr hk
  rw [← Mor.range_seq] at hr
  obtain ⟨q, hq⟩ := hi.exists_lift _ hr.le
  refine ⟨q, h, Mor.epic_iff_range.mpr ?_, ?_⟩
  · rw [← hi.pull_push q.range, ← Mor.range_seq, hq, hr, Mor.pull_range]
  · have : (A.fromForm k).push (M.rep.shadow L) = A.shadow L := by
      simpa using M.rep.push_shadow (L := L) (by rwa [form_rep]) A (.refl _) _ (A.map_fromForm k)
    rw [← hi.ker_seq q, hq, Mor.ker_seq, ← (A.fromForm_monic k).pull_push
      ((A.fromForm k).pull p.ker), Mor.push_pull, hk, ← this, (A.fromForm_monic k).pull_push]

end Edge

namespace Presents

theorem split (h : L ≤ M) (k : M ≤ N) {p : Mor N.rep.obj Y} (hp : Presents L N p)
    {i : Mor X Y} {q : Mor Y Z} (hs : ShortExactA i q)
    (hr : p.push (N.rep.shadow M) = i.range) :
    Edge L M X ∧ Presents M N (p ≫ₐ q) := by
  have le : p.ker ≤ N.rep.shadow M := by
    rw [hp.ker, N.rep.shadow_le_shadow (by rw [form_rep]; exact h.trans k) (by rwa [form_rep])]
    exact h
  refine ⟨Edge.of_image N.rep h (by rwa [form_rep]) p hs.monic hr ?_, k, hp.epic.seq hs.epic, ?_⟩
  · rw [inf_eq_left.mpr le, hp.ker]
  · rw [Mor.ker_seq, ← ExactA.iff_range.mp hs.exact, ← hr, Mor.pull_push, sup_eq_left.mpr le]

end Presents

namespace Edge

/-- Subdividing an edge gives a short exact sequence. -/
theorem split (he : Edge L N Y) (h : L ≤ M) (k : M ≤ N) :
    ∃ U : Sb Y, Edge L M U.obj ∧ Edge M N U.quot := by
  obtain ⟨p, hp⟩ := he
  let U := p.push (N.rep.shadow M)
  obtain ⟨h1, h2⟩ := hp.split h k U.short U.range_incl.symm
  exact ⟨U, h1, h2.edge⟩

theorem refine (he : Edge L N Y) {i : Mor X Y} {q : Mor Y Z} (hs : ShortExactA i q) :
    ∃ M, Edge L M X ∧ Edge M N Z := by
  obtain ⟨p, hp⟩ := he
  have hl : L ≤ N.rep.form := hp.le.trans (form_rep _).ge
  have hl' : N.rep.shadow L ≤ p.pull i.range := by rw [← hp.ker]; exact Mor.ker_le_pull ..
  obtain ⟨M, hm, heq⟩ := N.rep.exists_shadow (p.pull i.range)
    (top_unique ((N.rep.fiber_shadow hl).ge.trans (N.rep.monotone_fiber hl')))
  rw [← heq, N.rep.shadow_le_shadow hl hm] at hl'
  obtain ⟨h1, h2⟩ := hp.split hl' (by rwa [form_rep] at hm) hs (by rw [heq, hp.epic.push_pull])
  exact ⟨_, h1, h2.edge⟩

theorem deg (he : Edge L M X) : M.deg = L.deg + R.deg X :=
  let ⟨_, hp⟩ := he
  R.deg_exact hp.short

variable {L' M' : Form Q}

theorem bip (h : Edge L M X) (k : Edge L' M' Y) :
    Edge (L.bip L') (M.bip M') (Langlands.bip X Y) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  have hs : ShortExactA (bip.map (toUpper hp.le) (toUpper hq.le)) (bip.map p q) :=
    ⟨bip.monic_map hp.short.monic hq.short.monic,
      bip.exact_map hp.short.exact hq.short.exact, bip.epic_map hp.epic hq.epic⟩
  rw [← reframe_refl (L.bip L')]
  apply of_short _ _ _ hs
  rw [Bundle.map_bip_map, map_toUpper, map_toUpper]
  simp
  rfl

theorem tensor_left (h : Edge L M X) (A : R.Bundle) :
    Edge (A.form.tensor L) (A.form.tensor M) (A.obj ⊗ₒ X) := by
  obtain ⟨p, hp⟩ := h
  rw [← form_rep L, ← form_rep M, Bundle.tensor_form, Bundle.tensor_form]
  rw [← reframe_refl (A.tensor L.rep).form]
  apply of_short _ _ _ (R.exact_left A.obj hp.short)
  change _ = aid _
  rw [show (tLeft A.obj).map _ = aid _ ⊗ₐ toUpper hp.le from rfl,
    Bundle.map_tensor, Bundle.map_aid, map_toUpper]
  simp
  rfl

theorem tensor_right (h : Edge L M X) (A : R.Bundle) :
    Edge (L.tensor A.form) (M.tensor A.form) (X ⊗ₒ A.obj) := by
  obtain ⟨p, hp⟩ := h
  rw [← form_rep L, ← form_rep M, Bundle.tensor_form, Bundle.tensor_form,
    ← reframe_refl (L.rep.tensor A).form]
  apply of_short _ _ _ (R.exact_right A.obj hp.short)
  rw [show (tRight A.obj).map _ = toUpper hp.le ⊗ₐ aid _ from rfl,
    Bundle.map_tensor, Bundle.map_aid, map_toUpper]
  simp
  rfl

end Edge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
