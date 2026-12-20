module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine
public import OAI.NumberTheory.BSD.C06.Poly.Defs
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Topology
public import OAI.NumberTheory.BSD.C06.XP.Affine
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.AG.Widths.Density
public import OAI.NumberTheory.BSD.AG.FMat.Order
import Mathlib.Data.Rat.Star
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
open Filter Topology

namespace OAI.NumberTheory.BSD.C06.Scene
open EP
open scoped ComplexOrder

variable {s t : Scope} {A : Width} {d : Op}

inductive CanUse (s : Scope) : Op → Prop
  | one : CanUse s 1
  | u {i x} (good : GoodRowIn s i x) : CanUse s (EP.u x)

def Converges (V : ℕ → Width) (v : Width) : Prop :=
  ∀ a b, Tendsto (fun n => V n a b) atTop (𝓝 (v a b))

lemma Converges.eval {V v} (hv : Converges V v) {P : Poly} (on : P.On s) :
    Tendsto (fun n => P (V n)) atTop (𝓝 (P v)) :=
  on.tendsto_eval tendsto_const_nhds (.of_forall fun _ => on) (fun i _ j _ => hv i j)

lemma Converges.add {V W : ℕ → Width} {v w} (h : Converges V v) (g : Converges W w) :
    Converges (fun n => V n + W n) (v+w) :=
  fun a b => (h a b).add (g a b)

lemma Converges.const (v : Width) : Converges (fun _ => v) v :=
  fun _ _ => tendsto_const_nhds

lemma Converges.pull {V : ℕ → Width} {v} (h : Converges V v) (W : Width) :
    Converges (fun n => pullW (V n) W) (pullW v W) := by
  obtain ⟨_, hw⟩ := W.exists_in
  intro a b
  simp only [pullW, hw.2.mul.mul_apply, hw.1.mul_apply]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    (h j a).star.mul_const _).mul (h i b)

def Hits (d : Op) (T : ℕ → Width) (σ : ℕ → ℝ) : Prop :=
  ∀ {s} {P : Poly}, P.On s → ∀ {V v}, Converges V v →
    Tendsto (fun n => σ n * P (T n + V n)) atTop (𝓝 ((d • P) v))

structure Recipe (s t : Scope) (A : Width) (d : Op) where
  c : ℕ → WidthAffine s t
  σ : ℕ → ℝ
  pos (n) : 0 < σ n
  pd (n) : (c n).T.PD t
  tends : Converges (fun n => (c n).A) A
  hits : Hits d (fun n => (c n).T) σ

namespace Recipe

lemma good (r : Recipe s t A d) (n : ℕ) {W : Width}
    (h : GoodWidthIn s W) (hw : 0 ≤ W) :
    ((r.c n).wt W).PD t := by
  rw [(r.c n).wt_eq h, add_comm]
  exact (r.pd n).add_psd ((r.c n).pull_valid h).2 ((FMat.nonneg_iff.mp hw).conj _)

private def tiny (n : ℕ) : ℚ := 1 / (n+1)

private theorem tiny_pos (n : ℕ) : 0 < tiny n :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)

private theorem tiny_lim : Tendsto (fun n => (tiny n : ℝ)) atTop (𝓝 0) := by
  simp only [tiny, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private theorem regularize {T σ} (h : Hits d T σ) (W : Width) :
    Hits d (fun n => tiny n • W + T n) σ := by
  have z : Converges (fun n => tiny n • W) 0 := by
    intro a b
    have t := tiny_lim.smul_const (W a b)
    simpa only [FMat.zero_apply, FMat.smul_apply, Rat.cast_smul_eq_qsmul, zero_smul] using t
  intro s P on V v hv
  have lim := h on (z.add hv)
  simp only [zero_add] at lim
  exact lim.congr (fun n => by beta_reduce; rw [add_comm (tiny n • W) (T n), add_assoc])

private theorem large {x : MarkRow} (h : SqRow x) :
    Hits (u x) (fun n => (tiny n)⁻¹ • FMat.outer x) (fun n => (tiny n : ℝ)) := by
  intro s P on V v hv
  have lim := (tiny_lim.mul (hv.eval on)).add (hv.eval (on.op (u x)))
  rw [zero_mul, zero_add] at lim
  refine lim.congr (fun n => ?_)
  beta_reduce
  rw [add_comm _ (V n), ← Rat.cast_smul_eq_qsmul ℝ, P.add_smul_outer h, Rat.cast_inv,
    mul_add, mul_inv_cancel_left₀ (Rat.cast_pos.mpr (tiny_pos n)).ne']

private theorem basic (dt : AllDiv t) (hd : CanUse t d) :
    ∃ T σ, Hits d T σ ∧ (∀ n, 0 < σ n) ∧ (∀ n, GoodWidthIn t (T n)) ∧ (∀ n, (T n).PSD) := by
  cases hd with
  | one =>
    refine ⟨fun _ => 0, fun _ => 1, ?_, fun _ => one_pos, fun _ => .zero, fun _ => .zero⟩
    intro s P on V v hv
    simp only [zero_add, one_mul, one_smul]
    exact hv.eval on
  | u h =>
    exact ⟨_, _, large h.1.toRealRow.sqRow,
      fun n => Rat.cast_pos.mpr (tiny_pos n),
      fun _ => h.outer.qsmul dt _,
      fun n => (FMat.PSD.outer _).smul (inv_pos.mpr (tiny_pos n)).le⟩

private theorem aux (dt : AllDiv t) {M} (hm : Converges M A)
    (g : ∀ n, GoodSubst (M n)) (sh : ∀ n, (M n).On s t)
    (hd : CanUse t d) : Nonempty (Recipe s t A d) := by
  obtain ⟨T, σ, hit, pos, w, p⟩ := basic dt hd
  have tiny_ok (n : ℕ) : GoodWidthIn t (tiny n • projW t) :=
    (GoodWidthIn.proj dt).qsmul dt _
  exact ⟨⟨fun n => .ofAffine (g n) (sh n) ((tiny_ok n).add (w n)), σ, pos,
    fun n => (FMat.PD.proj.smul (tiny_pos n)).add_psd (w n).2 (p n),
    hm, regularize hit (projW t)⟩⟩

open FMat in
theorem approximate (ds : AllDiv s) (h : RealSubst A) (sh : A.On s t) :
    ∃ M : ℕ → Width, Converges M A ∧ (∀ n, GoodSubst (M n)) ∧ (∀ n, (M n).On s t) := by
  have row (i : Axis) : RealRowIn t i.color (A.rf i) := by
    refine ⟨?_, sh.2.support_rf i⟩
    by_cases hi : i ∈ s
    · exact h.rf (ds hi)
    · rw [show A.rf i = 0 from Finsupp.ext (fun _ => sh.1 hi)]
      exact .zero
  choose m g lim using fun i => (row i).exists_seq_good
  let M (n : ℕ) := ∑ i ∈ s, rowAt i (m i n)
  have shape (n) : (M n).On s t :=
    .sum fun i hi => ⟨.rowAt hi, .rowAt (g i n).2⟩
  have eq (n) {i} (hi : i ∈ s) (j) : M n i j = m i n j := by
    simp [M, FMat.sum_apply, rowAt_apply, hi]
  refine ⟨M, ?_, ?_, shape⟩
  · intro i j
    by_cases hi : i ∈ s
    · simpa only [eq _ hi, rf_apply] using lim i j
    · rw [sh.1 hi]
      exact tendsto_const_nhds.congr fun n => ((shape n).1 hi).symm
  · intro n
    apply GoodSubst.of_rows
    intro i
    by_cases hi : i ∈ s
    · rw [show (M n).rf i = m i n from Finsupp.ext (eq n hi)]
      exact (g i n).1
    · rw [show (M n).rf i = 0 from Finsupp.ext (fun _ => (shape n).1 hi)]
      exact .zero

theorem exists_recipe
    (ds : AllDiv s) (dt : AllDiv t) (h : RealSubst A) (sh : A.On s t)
    (hd : CanUse t d) : Nonempty (Recipe s t A d) :=
  let ⟨_, lim, g, shape⟩ := approximate ds h sh
  aux dt lim g shape hd

variable (r : Recipe s t A d)

private theorem limit_aux {s' t' : Scope} {A' : Width} (h : RealSubst A')
    (c : ℕ → WidthAffine s' t')
    (off : ∀ n, (c n).T = (r.c n).T) (m : Converges (fun n => (c n).A) A')
    {P : Poly} (hp : P.On t') :
    Tendsto (fun n => r.σ n • pre (c n).A (shift (c n).T • P))
      atTop (𝓝 (pre A' (d • P))) := by
  refine Poly.tendsto_iff.mpr fun W => ?_
  rw [pre_apply h]
  refine (r.hits hp (m.pull _)).congr fun n => ?_
  rw [Poly.smul_apply, pre_apply (c n).subst.toRealSubst, shift_apply, off]

theorem limit (h : RealSubst A) {P : Poly} (hp : P.On t) :
    Tendsto (fun n => r.σ n • pre (r.c n).A (shift (r.c n).T • P))
      atTop (𝓝 (pre A (d • P))) :=
  r.limit_aux h _ (fun _ => rfl) r.tends hp

section
variable {u s' t' : Scope} (p : FParts₂ s u s') (q : FParts₂ t u t')

abbrev block (n : ℕ) : WidthAffine s' t' :=
  (r.c n).blockAdd (.id u) p q

theorem block_add (n) : WidthAffine.IsAdd (r.c n) (.id u) (r.block p q n) :=
  WidthAffine.isAdd_blockAdd ..

theorem limit_block (h : RealSubst A) (sh : A.Rows s)
    {P : Poly} (hp : P.On t') :
    Tendsto (fun n => r.σ n • pre (r.block p q n).A (shift (r.block p q n).T • P))
      atTop (𝓝 (pre (A + projW u) (d • P))) :=
  r.limit_aux (h.add_disjoint .proj sh FMat.In.proj.1 p.disj) _
    (fun n => by simp only [(r.block_add p q n).T, WidthAffine.id_T, add_zero])
    (r.tends.add (.const _)) hp

theorem block_pd (n : ℕ) (du : AllDiv u) : ((r.block p q n).wt (projW u)).PD t' := by
  have v := GoodWidthIn.proj du
  rw [← zero_add (projW u), (r.block_add p q n).wt .zero v]
  exact q.addPD (r.good n .zero le_rfl) .proj

end
end Recipe
end OAI.NumberTheory.BSD.C06.Scene
