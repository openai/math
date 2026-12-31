module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk

/-!
# Endomorphisms in an unlimited air retain finite behavior
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open scoped Topology
variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    (b : Bulk U C)
variable (X Y : b.plan.cat)

private def finDefect (i : I) :=
  b.factor i * (len _ (Y.rep i) - len _ (X.rep i))

variable (f : ∀ i, Mor (X.rep i) (Y.rep i))

private def west (i : I) := b.factor i * gap (f i).ker ⊥
private def east (i : I) := b.factor i * gap ⊤ (f i).range

private lemma eqn (i : I) : east b X Y f i - west b X Y f i = finDefect b X Y i := by
  rw [east, west, finDefect, ← mul_sub, gap_eq, gap_eq, top_sup_eq, sup_bot_eq]
  change b.factor i * (((len _).sb (⊤ : Sb (Y.rep i)) - (len _).rk (f i)) -
    ((len _).sb (f i).ker - (len _).sb (⊥ : Sb (X.rep i)))) = _
  rw [Length.sb_bot, Length.sb_top, sub_zero, sub_sub, add_comm, Length.ker_add_rk]

private lemma west_iff :
    (b.plan.map X Y f).Monic ↔ Tendsto (west b X Y f) U.f (𝓝 0) := by
  rw [Mor.monic_iff_ker, ← b.plan.sub_ker, ← le_bot_iff, ← b.plan.sub_bot]
  exact b.sub_le_iff ..

private lemma east_iff :
    (b.plan.map X Y f).Epic ↔ Tendsto (east b X Y f) U.f (𝓝 0) := by
  rw [Mor.epic_iff_range, ← b.plan.sub_range, ← top_le_iff, ← b.plan.sub_top]
  exact b.sub_le_iff ..

private theorem finMap_iso (s : ∀ i, Mor (X.rep i) (Y.rep i))
    (hs : (b.plan.map X Y s).IsIso)
    (hf : (b.plan.map X Y f).Monic ∨ (b.plan.map X Y f).Epic) :
    (b.plan.map X Y f).IsIso := by
  have e := ((east_iff b X Y s).mp hs.epic).sub ((west_iff ..).mp hs.monic)
  rw [sub_self] at e
  have h : Tendsto (fun i => east b X Y f i - west b X Y f i) U.f (𝓝 0) :=
    e.congr (fun i => (eqn b X Y s i).trans (eqn b X Y f i).symm)
  rcases hf with hm | he
  · apply hm.isIso
    rw [east_iff]
    simpa using h.add ((west_iff ..).mp hm)
  · refine Mor.Monic.isIso ?_ he
    rw [west_iff]
    simpa using ((east_iff ..).mp he).sub h

theorem end_iso (g : Mor X X) (h : g.Monic ∨ g.Epic) : g.IsIso := by
  obtain ⟨Y, s, f, hs, t⟩ := b.plan.roof g
  refine Mor.IsIso.of_seq_right ?_ hs
  rw [t]
  apply finMap_iso b Y X f s hs
  rw [← t]
  exact h.imp hs.monic.seq hs.epic.seq

variable {X Y} {g : Mor X X}

theorem end_fixed (h : g.Monic) {S} (p : g.push S ≤ S) :
    g.push S = S := by
  have t := Mor.sends_iff_push.mpr p
  have k : (t.restrict ≫ₐ S.incl).Monic := by
    rw [t.restrict_incl]
    exact S.incl_monic.seq h
  have y := (end_iso b _ _ (.inl k.of_seq)).epic
  have e := congrArg Mor.range t.restrict_incl
  rw [Mor.range_seq, Mor.range_seq, Mor.epic_iff_range.mp y, Mor.push_top, S.range_incl] at e
  exact e.symm

theorem end_sq {p : Mor Y Y} {q : Sq X Y} (h : q.Square q g p) (hf : g.Monic) :
    p.IsIso := by
  apply end_iso b _ _ (.inl (h.monic ?_))
  calc
    g.pull q.lo = g.pull (g.push q.lo) := by rw [end_fixed b hf h.carries.lo]
    _ = q.lo := by rw [Mor.pull_push, Mor.monic_iff_ker.mp hf, sup_bot_eq]

theorem end_cancel {X' Y' : b.plan.cat} {p : Mor Y Y} {q : Sq X Y}
    (h : q.Square q g p) (hf : g.Monic)
    {j : Mor X X'} {i : Mor Y Y'} {q' : Sq X' Y'}
    (k : q.Square q' (g ≫ₐ j) (p ≫ₐ i)) : q.Square q' j i := by
  have c := k.carries
  have fixed {S T} (hne : g.push S ≤ S) (r : (g ≫ₐ j).push S ≤ T) : j.push S ≤ T := by
    rwa [Mor.seq_push, end_fixed b hf hne] at r
  have t : q.Carries q' j := {
    lo := fixed h.carries.lo c.lo
    hi := fixed h.carries.hi c.hi }
  have e : t.map = i := (end_sq b h hf).epic.cancel.mp ((h.seq t.square).unique k)
  rw [← e]
  exact t.square

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
