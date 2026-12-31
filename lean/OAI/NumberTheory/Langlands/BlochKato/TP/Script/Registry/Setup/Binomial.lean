module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Equations

/-! # Binomial subsystem respects script levels -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Setup

open Binomial Spec.Word

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  (s : Setup P V)
  {i m n : ℕ} {q : Doc P V}

theorem bin_levels (hi : i < n) (hq : (s.contact i).Eqn n q) :
    ∀ t ∈ q.vars, t.level ≤ n :=
  hq.vars (c := s.contact i) (fun _ hl => max_le hi hl)
    (fun _ _ _ _ _ => hi)
    (fun _ hj _ _ => max_le hi hj)

theorem bin_guard (hq : (s.contact i).Eqn m q) (hl : ∀ t ∈ q.vars, t.level ≤ n) :
    i < n ∧ (s.contact i).Eqn n q := by
  have useLetter (l : Letter) (hm : (s.contact i).letter l ∈ q.vars) :
      i < n ∧ l.support ≤ n :=
    max_le_iff.mp (hl _ hm)
  cases hq with
  | zero r hr =>
    exact ⟨(useLetter (.code 0 r) (by simp [Contact.written])).1, .zero r hr⟩
  | at_zero f hf _ =>
    obtain ⟨hi,h⟩ := useLetter (.code f 0) (by simp [vars_diff, Contact.written])
    exact ⟨hi, .at_zero f hf h⟩
  | correction e he _ =>
    obtain ⟨hi,h⟩ := useLetter (.correction e false) (by simp [vars_diff, Contact.corr])
    exact ⟨hi, .correction e he h⟩
  | inv e he _ =>
    obtain ⟨hi,h⟩ := useLetter (.correction e false) (by simp [vars_diff, Contact.corr])
    exact ⟨hi, .inv e he h⟩
  | split f g r d hf hg hr hd _ _ =>
    obtain ⟨hi,h⟩ := useLetter (.tail f g r d 0) (Contact.splitting_tail ..)
    exact ⟨hi, .split f g r d hf hg hr hd (max_le_iff.mp h).1 (max_le_iff.mp h).2⟩
