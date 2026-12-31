module

public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Cogeneration from generation

Cover a lifted lattice through twice the width by an endomorphism `f`.
Then the compensated inverse at the original width specializes as well and
has kernel the original cut. Uniform in specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires

namespace Companion

/-- Double width; nondecreasing even for negative `d`. -/
def wide (d : ℝ) := d + max d 0

lemma k (d : ℝ) : d ≤ wide d := le_add_of_nonneg_right (le_max_right ..)

section
variable {A : Cloud} [A.Central] {d : ℝ} {X : A.N}

local notation "M" => A.W.eval d X
local notation "N" => A.W.eval (wide d) X
local notation "π" => A.W.down (k d) X
local notation "ι" => A.W.up (k d) X
local notation "T" => tau d N

private lemma down_up : π ≫ₐ ι = T := by
  rw [Wires.down_up, show wide d - d = max d 0 from add_sub_cancel_left ..]
  rcases le_total 0 d with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h, tau_nonpos le_rfl, tau_nonpos h]

private lemma bottom : (T).range = (π).ker := by
  rw [down_ker, Central.tau_range']

private lemma ker_size : (len A.C).sb (π).ker = len A.C M := by
  rw [← bottom, ← down_up, Mor.range_seq, (A.W.down_epic (k d) X).range,
    (len A.C).sb_push_monic (A.W.up_monic (k d) X), Length.sb_top]

private lemma pull_eq {p : Sb M} {f : Mor N N} (hf : f.range = (π).pull p) :
    (π).ker = f.pull ((ι).push p) := by
  have hit : (ι).push p ≤ f.range := by
    calc
      _ ≤ (T).range := by
        rw [← down_up, Mor.range_seq, (A.W.down_epic (k d) X).range]
        exact (ι).push_mono le_top
      _ = (π).ker := bottom
      _ ≤ f.range := by rw [hf]; exact (π).ker_le_pull p
  apply (len_faithful A.C).sb_eq
  · rw [← Mor.push_le_iff, ← bottom, ← Mor.range_seq, tau_nat,
      Mor.range_seq, hf, ← down_up, Mor.seq_push, (A.W.down_epic (k d) X).push_pull]
  · rw [Length.sb_pull, inf_eq_left.mpr hit,
      (len A.C).sb_push_monic (A.W.up_monic (k d) X)]
    have h := (len A.C).ker_add_rk f
    rw [Length.rk, hf, Length.sb_pull, (A.W.down_epic (k d) X).range, inf_top_eq] at h
    have h' := (len A.C).ker_add_rk π
    rw [Length.rk_epic _ (A.W.down_epic (k d) X), ← ker_size] at h'
    linarith

/-- Input/output law for the compensated inverse. -/
def Law (p : Sb M) (f : Mor N N) (h : Mor M M) : Prop :=
  ∀ y x, h (π y) = π x ↔ T y - f x ∈ (ι).push p

theorem exists_law {p : Sb M} {f : Mor N N} (hf : f.range = (π).pull p) :
    ∃ h, Law p f h := by
  obtain ⟨a, ha⟩ := A.W.factor_window f T (by rw [hf, bottom]; exact (π).ker_le_pull _)
  refine ⟨A.W.res (k d) a, fun y x => ?_⟩
  rw [← Mor.seq_apply, down_res, Mor.seq_apply, ← sub_eq_zero, ← Mor.map_sub,
    ← Mor.mem_ker, pull_eq hf, Mor.mem_pull, ← ha, Mor.seq_apply, Mor.map_sub]

theorem Law.ker {p : Sb M} {f : Mor N N} {h} (hh : Law p f h) : h.ker = p := by
  ext z
  obtain ⟨y, rfl⟩ := A.W.down_epic (k d) X z
  rw [Mor.mem_ker, ← (π).map_zero, hh y 0, (f).map_zero, sub_zero, ← down_up,
    Mor.seq_apply, ← Mor.mem_pull, (A.W.up_monic (k d) X).pull_push]

end

open bip

private theorem Law.graph {A B : Cloud} [B.Central] {d : ℝ} {F : AF A.N B.N}
    {X : A.N} {p : Sb (B.W.eval d (F X))}
    {f : Mor (B.W.eval (wide d) (F X)) (B.W.eval (wide d) (F X))}
    {h} (hh : Law p f h) :
    (B.W.down (k d) (F (bip X X))).pull ((F.seq (B.W.eval d)).graphSb h) =
      (((F.seq (B.W.eval (wide d))).map fst ≫ₐ tau d _) -
        ((F.seq (B.W.eval (wide d))).map snd ≫ₐ f)).pull ((B.W.up (k d) (F X)).push p) := by
  ext
  rw [Mor.mem_pull, AF.mem_graphSb, Spree.down_proj, Spree.down_proj, hh _ _,
    Mor.mem_pull, Mor.sub_apply, Mor.seq_apply, Mor.seq_apply]
  rfl

variable {A B : Cloud} [A.Central] [B.Central] {F : AF A.N B.N} {s : A.Spree B F}
variable {d : ℝ} {X : A.N} {p : Sb (A.W.eval d X)}
variable {f : Mor (A.W.eval (wide d) X) (A.W.eval (wide d) X)}
variable {h : Mor (A.W.eval d X) (A.W.eval d X)}

theorem Law.rel (hh : Law p f h) (hs : s.Scalar)
    {g : Mor (B.W.eval (wide d) (F X)) (B.W.eval (wide d) (F X))}
    (hr : s.Rel (wide d) f g)
    {j} (hj : Law (s.sp p) g j) :
    s.Rel d h j := by
  apply Spree.rel_of_le
  apply (B.W.down_epic (k d) (F (bip X X))).pull_le_pull.mp
  rw [← s.sp_pull_down, hj.graph]
  have e := hh.graph (F := .id _) (A := A) (X := X)
  refine (congrArg s.sp e).trans_le ?_
  rw [← hs.sp_push_up]
  exact (((s.rel_map _ fst).seq (hs _ _ X)).sub ((s.rel_map _ snd).seq hr)).le_pull _

theorem Law.covers (hh : Law p f h) (hs : s.Scalar)
    (hf : f.range = (A.W.down (k d) X).pull p)
    (hc : s.Covers (wide d) f) :
    s.Covers d h := by
  obtain ⟨g, hr, hg⟩ := hc
  rw [hf, s.sp_pull_down] at hg
  obtain ⟨j, hj⟩ := exists_law hg
  rw [(hh.rel hs hr hj).covers_iff_ker, hh.ker, hj.ker]

end Companion
end OAI.NumberTheory.Langlands.Cloud
