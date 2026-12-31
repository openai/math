module

public import OAI.NumberTheory.Langlands.Cloud.Spree
public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.NumberTheory.Langlands.Obs.OnArrow
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Arrow calculus for through specializations

Bridge to `Obs`. In addition, incidence between widths via down, restriction
of specialized arrows, and compatibility with up (given `Scalar`).
`Covers` criteria by range or by kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud.Spree

open scoped Ac

open Wires

variable {A B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)
variable {c d : ℝ} {X Y Z : A.N}
variable {f f' : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g g' : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))}

/-- The underlying observation at one width. -/
def obs (d : ℝ) : Obs (A.W.eval d).rankPP (F.seq (B.W.eval d)).rankPP where
  scale := s.scale
  nonneg := s.pos.le
  sp := s.sp
  sp_bot := s.sp_bot _ _
  sp_top := s.sp_top _ _
  inc := s.inc
  len := s.len_sp

lemma mono : Monotone (s.sp (d := d) (X := X)) := (s.obs d).sb_mono

lemma len_eval_scaled (d : ℝ) (X : A.N) :
    len B.C (B.W.eval d (F X)) = s.scale * len A.C (A.W.eval d X) := by
  simpa only [sp_top, Length.sb_top] using s.len_sp (⊤ : Sb (A.W.eval d X))

lemma rank (X : A.N) : B.W.rank (F X) = s.scale * A.W.rank X := by
  simpa only [len_eval_one] using s.len_eval_scaled 1 X

lemma inc_down (h : c ≤ d) {p : Sb (A.W.eval d X)} {q : Sb (A.W.eval c X)}
    (hp : (A.W.down h X).push p ≤ q) :
    (B.W.down h (F X)).push (s.sp p) ≤ s.sp q := by
  rw [Mor.push_le_iff] at *
  rw [← sp_pull_down]
  exact s.mono hp

lemma rel_map (d : ℝ) (a : Mor X Y) :
    s.Rel d ((A.W.eval d).map a) ((B.W.eval d).map (F.map a)) :=
  (s.obs d).rel_map _

lemma rel_zero (d : ℝ) : s.Rel d (0 : Mor (A.W.eval d X) (A.W.eval d Y)) 0 :=
  (s.obs d).rel_zero

lemma rel_aid (d : ℝ) (X : A.N) : s.Rel d (aid (A.W.eval d X)) (aid _) :=
  (s.obs d).rel_aid _

variable {s}

lemma rel_of_le (h : s.sp ((A.W.eval d).graphSb f) ≤ (F.seq (B.W.eval d)).graphSb g) :
    s.Rel d f g :=
  Obs.rel_of_le (o := s.obs d) h

lemma rel_of_ge (h : (F.seq (B.W.eval d)).graphSb g ≤ s.sp ((A.W.eval d).graphSb f)) :
    s.Rel d f g :=
  Obs.rel_of_ge (o := s.obs d) h

namespace Rel

lemma obsRel (h : s.Rel d f g) : (s.obs d).Rel f g := h

lemma unique (h : s.Rel d f g) (h' : s.Rel d f g') : g = g' :=
  h.obsRel.unique h'

lemma print (h : s.Rel d f g) : s.Print d f := ⟨_, h⟩

lemma inc (h : s.Rel d f g) {p q} (hp : f.push p ≤ q) :
    g.push (s.sp p) ≤ s.sp q := h.obsRel.inc hp

lemma push_le (h : s.Rel d f g) (p) : g.push (s.sp p) ≤ s.sp (f.push p) := h.obsRel.push_le _

lemma le_pull (h : s.Rel d f g) (q) : s.sp (f.pull q) ≤ g.pull (s.sp q) := h.obsRel.le_pull _

lemma seq {k : Mor (A.W.eval d Y) (A.W.eval d Z)} {l : Mor (B.W.eval d (F Y)) (B.W.eval d (F Z))}
    (h : s.Rel d f g) (h' : s.Rel d k l) :
    s.Rel d (f ≫ₐ k) (g ≫ₐ l) := h.obsRel.seq h'

lemma add (h : s.Rel d f g) (h' : s.Rel d f' g') :
    s.Rel d (f + f') (g + g') := h.obsRel.add h'

lemma neg (h : s.Rel d f g) : s.Rel d (-f) (-g) := h.obsRel.neg

lemma sub (h : s.Rel d f g) (h' : s.Rel d f' g') :
    s.Rel d (f - f') (g - g') := h.obsRel.sub h'

lemma range_le (h : s.Rel d f g) : g.range ≤ s.sp f.range := by
  simpa only [sp_top, Mor.push_top] using h.push_le ⊤

lemma le_ker (h : s.Rel d f g) : s.sp f.ker ≤ g.ker := by
  simpa only [sp_bot, Mor.pull_bot] using h.le_pull ⊥

lemma covers_iff_range (h : s.Rel d f g) :
    s.Covers d f ↔ g.range = s.sp f.range := by
  refine ⟨?_, fun he => ⟨_, h, he⟩⟩
  rintro ⟨_, h', he⟩
  rwa [h.unique h']

lemma rk_le (h : s.Rel d f g) : (len B.C).rk g ≤ s.scale * (len A.C).rk f := by
  rw [Length.rk, Length.rk, ← s.len_sp]
  exact (len B.C).sb_mono h.range_le

lemma covers_iff_rk (h : s.Rel d f g) :
    s.Covers d f ↔ (len B.C).rk g = s.scale * (len A.C).rk f := by
  rw [h.covers_iff_range, Length.rk, Length.rk, ← s.len_sp]
  exact ⟨congrArg _, (len_faithful B.C).sb_eq h.range_le⟩

lemma covers_iff_ker (h : s.Rel d f g) :
    s.Covers d f ↔ g.ker = s.sp f.ker := by
  have hi := s.len_eval_scaled d X
  rw [← (len B.C).ker_add_rk g, ← (len A.C).ker_add_rk f,
    mul_add, ← s.len_sp] at hi
  rw [h.covers_iff_rk]
  constructor
  · intro he
    rw [he] at hi
    exact ((len_faithful B.C).sb_eq h.le_ker (add_right_cancel hi).symm).symm
  · intro he
    rw [he] at hi
    exact add_left_cancel hi

end Rel

lemma Covers.print (h : s.Covers d f) : s.Print d f := by
  obtain ⟨_, h, _⟩ := h; exact h.print

open bip

lemma down_proj (k : c ≤ d) (a : Mor X Y) (x) :
    (F.seq (B.W.eval c)).map a (B.W.down k (F X) x) =
      B.W.down k (F Y) ((F.seq (B.W.eval d)).map a x) := by
  rw [← Mor.seq_apply, ← Mor.seq_apply]
  exact congrArg (fun u : Mor (B.W.eval d (F X)) (B.W.eval c (F Y)) => u x) (B.W.down_nat k (F.map a)).symm

private lemma down_graph (k : c ≤ d) (g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))) :
    (B.W.down k (F (bip X Y))).push ((F.seq (B.W.eval d)).graphSb g) =
      (F.seq (B.W.eval c)).graphSb (B.W.res k g) := by
  let u : AT (F.seq (B.W.eval d)) (F.seq (B.W.eval c)) :=
    ⟨fun X => B.W.down k (F X), fun a => B.W.down_nat k (F.map a)⟩
  exact u.graphSb_eq _ _ (B.W.down_epic k _) (B.W.down_res k g)

lemma Rel.res (h : s.Rel d f g) (k : c ≤ d) :
    s.Rel c (A.W.res k f) (B.W.res k g) := by
  apply rel_of_ge
  unfold Rel at h
  rw [← down_graph, ← h]
  exact s.inc_down k (down_graph (A := A) (B := A) (F := .id _) k f).le

lemma Print.res (h : s.Print d f) (k : c ≤ d) : s.Print c (A.W.res k f) := by
  obtain ⟨_, h⟩ := h; exact (h.res k).print

variable [A.Central] [B.Central]

private lemma up_eq (k : c ≤ d) (p : Sb (A.W.eval c X)) :
    (tau (d-c) _).push ((A.W.down k X).pull p) = (A.W.up k X).push p := by
  rw [← A.W.down_up k X, Mor.seq_push, Mor.push_pull, (A.W.down_epic k X).range, inf_top_eq]

lemma Scalar.sp_push_up (hs : s.Scalar) (k : c ≤ d) (p : Sb (A.W.eval c X)) :
    s.sp ((A.W.up k X).push p) = (B.W.up k (F X)).push (s.sp p) := by
  symm
  apply (len_faithful B.C).sb_eq
  · rw [← up_eq, ← sp_pull_down, ← up_eq]
    exact (hs d _ X).push_le _
  · rw [len_sp, (len B.C).sb_push_monic (B.W.up_monic k _), len_sp,
      (len A.C).sb_push_monic (A.W.up_monic k _)]

end OAI.NumberTheory.Langlands.Cloud.Spree
