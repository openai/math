module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Flags
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor

/-! Closure rules for regular/free flags (mainly finite). -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*}

theorem smul_nonpos (x : C.NFlag) {c : ℝ} (h : c ≤ 0) :
    c • x = x.host.anchor 0 := by
  rw [← NFlag.zero_smul x]
  rwₒ [eq_at x.host, valAt_smul, valAt_smul, ← OAI.NumberTheory.HeckeWeil.AR.dil_max_zero c, max_eq_right h]

theorem simple_joinF {s : Finset ι} {z : ι → C.NFlag} {X : C.Ob} (h : s.Nonempty)
    (hx : ∀ i ∈ s, (z i).host = X) (hz : ∀ i ∈ s, (z i).Simple) :
    (X.joinF s z).Simple := by
  rwₒ [Simple_at X, valAt_joinF h hx]
  exact Finset.sup'_induction h _ (fun _ a _ b => a.sup b)
    (fun i hi => (Simple_at X (hx i hi)).mp (hz i hi))

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet NFlag
open scoped unitInterval

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {x y : W.G.Back.NFlag} {X : W.G.Back.Cut}
variable {f : W.C.Back.Arr} {ι : Type*}
variable [BackAPI]

/-! ## Regular simple flags -/

@[wt] theorem Bundle.step_anchor (a : W.Bundle A) (t : ℝ) :
    W.StepF A ((W.H A).anchor t) := by
  refine ⟨⟨rfl, fun u => ?_⟩, NFlag.simple_anchor ..⟩
  rw [cut_anchor]
  split
  · exact a.regular_full
  · exact a.regular_bot

@[wt] theorem Regular.step_indic (h : W.Regular A X) :
    W.StepF A ((W.H A).indic X) := by
  refine ⟨⟨rfl, fun u => ?_⟩, simple_indic ..⟩
  rw [cut_indic h.le]
  split
  · exact h.bundle.regular_full
  split
  · exact h
  · exact h.bundle.regular_bot

namespace StepF

@[wt] theorem inf (hx : W.StepF A x) (hy : W.StepF A y) : W.StepF A (x ⊓ y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.inf hy.simple e⟩
  rw [cut_inf e]
  exact (hx.regular t).inf (hy.regular t)

@[wt] theorem sup (hx : W.StepF A x) (hy : W.StepF A y) : W.StepF A (x ⊔ y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.sup hy.simple e⟩
  rw [cut_sup e]
  exact (hx.regular t).sup (hy.regular t)

@[wt] theorem add (hx : W.StepF A x) (hy : W.StepF A y) : W.StepF A (x + y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.add hy.simple e⟩
  exact hx.simple.rec_cut_add e t (W.Regular A)
    (fun s => (hx.regular s).inf (hy.regular _)) (fun _ _ => Regular.sup)

omit [BackAPI] in
@[wt] theorem shift (hx : W.StepF A x) (a : ℝ) : W.StepF A (x.shift a) := by
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.shift a⟩
  rw [cut_shift]
  exact hx.regular _

@[wt] theorem clip (hx : W.StepF A x) (a b : ℝ) : W.StepF A (x.clip a b) := by
  rw [clip_eq hx.host]
  exact (hx.inf (hx.bundle.step_anchor _)).sup (hx.bundle.step_anchor _)

@[wt] theorem smul (hx : W.StepF A x) (a : ℝ) : W.StepF A (a • x) := by
  rcases le_or_gt a 0 with h|h
  · rw [x.smul_nonpos h, hx.host]
    exact hx.bundle.step_anchor _
  · refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.smul a⟩
    rw [cut_smul _ h]
    exact hx.regular _

@[wt] theorem mix (hx : W.StepF A x) (hy : W.StepF A y) (t : I) : W.StepF A (x.mix y t) := by
  rw [mix_eq (hx.host.trans hy.host.symm)]
  exact (hx.smul _).add (hy.smul _)

theorem joinF {s : Finset ι} {z : ι → W.G.Back.NFlag} (hs : s.Nonempty)
    (hz : ∀ i ∈ s, W.StepF A (z i)) :
    W.StepF A ((W.H A).joinF s z) := by
  have hu := fun i hi => (hz i hi).host
  refine ⟨⟨rfl, fun t => ?_⟩, simple_joinF hs hu (fun i hi => (hz i hi).simple)⟩
  rw [cut_joinF hs hu, ← Finset.sup'_eq_sup hs]
  exact Finset.sup'_induction hs _ (fun _ x _ y => x.sup y) (fun i hi => (hz i hi).regular t)

theorem act (hx : W.StepF A x) (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) (b : W.Bundle B) :
    W.StepF B ((W.Harr f).act x) := by
  have h : x.host = (W.Harr f).src := hx.host.trans (W.Harr_on hf).src.symm
  have ii := W.iso_Harr i
  refine ⟨⟨(W.Harr_on hf).tgt, fun t => ?_⟩, ii.push.simple h hx.simple⟩
  rw [ii.cut_act h]
  exact (hx.regular t).map b hf

theorem aut (hx : W.StepF A x) (hf : f :ₒ A.back ⟶ A.back) (i : f.Iso) :
    W.StepF A ((W.Harr f).act x) :=
  hx.act hf i hx.bundle

end StepF

/-! ## Free simple flags -/

@[wt] theorem Neutral.test_anchor (a : W.Neutral A) (t : ℝ) :
    W.TestF A ((W.H A).anchor t) := by
  refine ⟨⟨rfl, fun u => ?_⟩, NFlag.simple_anchor ..⟩
  rw [cut_anchor]
  split
  · exact a.free_full
  · exact a.free_bot

@[wt] theorem Free.test_indic (h : W.Free A X) :
    W.TestF A ((W.H A).indic X) := by
  refine ⟨⟨rfl, fun u => ?_⟩, simple_indic ..⟩
  rw [cut_indic h.le]
  split
  · exact h.neutral.free_full
  split
  · exact h
  · exact h.neutral.free_bot

namespace TestF

@[wt] theorem inf (hx : W.TestF A x) (hy : W.TestF A y) : W.TestF A (x ⊓ y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.inf hy.simple e⟩
  rw [cut_inf e]
  exact (hx.free t).inf (hy.free t)

@[wt] theorem sup (hx : W.TestF A x) (hy : W.TestF A y) : W.TestF A (x ⊔ y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.sup hy.simple e⟩
  rw [cut_sup e]
  exact (hx.free t).sup (hy.free t)

@[wt] theorem add (hx : W.TestF A x) (hy : W.TestF A y) : W.TestF A (x + y) := by
  have e : x.host = y.host := hx.host.trans hy.host.symm
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.add hy.simple e⟩
  exact hx.simple.rec_cut_add e t (W.Free A)
    (fun s => (hx.free s).inf (hy.free _)) (fun _ _ => Free.sup)

omit [BackAPI] in
@[wt] theorem shift (hx : W.TestF A x) (a : ℝ) : W.TestF A (x.shift a) := by
  refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.shift a⟩
  rw [cut_shift]
  exact hx.free _

@[wt] theorem clip (hx : W.TestF A x) (a b : ℝ) : W.TestF A (x.clip a b) := by
  rw [clip_eq hx.host]
  exact (hx.inf (hx.neutral.test_anchor _)).sup (hx.neutral.test_anchor _)

@[wt] theorem smul (hx : W.TestF A x) (a : ℝ) : W.TestF A (a • x) := by
  rcases le_or_gt a 0 with h|h
  · rw [x.smul_nonpos h, hx.host]
    exact hx.neutral.test_anchor _
  · refine ⟨⟨hx.host, fun t => ?_⟩, hx.simple.smul a⟩
    rw [cut_smul _ h]
    exact hx.free _

@[wt] theorem mix (hx : W.TestF A x) (hy : W.TestF A y) (t : I) : W.TestF A (x.mix y t) := by
  rw [mix_eq (hx.host.trans hy.host.symm)]
  exact (hx.smul _).add (hy.smul _)

theorem joinF {s : Finset ι} {z : ι → W.G.Back.NFlag} (hs : s.Nonempty)
    (hz : ∀ i ∈ s, W.TestF A (z i)) :
    W.TestF A ((W.H A).joinF s z) := by
  have hu := fun i hi => (hz i hi).host
  refine ⟨⟨rfl, fun t => ?_⟩, simple_joinF hs hu (fun i hi => (hz i hi).simple)⟩
  rw [cut_joinF hs hu, ← Finset.sup'_eq_sup hs]
  exact Finset.sup'_induction hs _ (fun _ x _ y => x.sup y) (fun i hi => (hz i hi).free t)

theorem act (hx : W.TestF A x) (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) (b : W.Neutral B) :
    W.TestF B ((W.Harr f).act x) := by
  have h : x.host = (W.Harr f).src := hx.host.trans (W.Harr_on hf).src.symm
  have ii := W.iso_Harr i
  refine ⟨⟨(W.Harr_on hf).tgt, fun t => ?_⟩, ii.push.simple h hx.simple⟩
  rw [ii.cut_act h]
  exact (hx.free t).map b hf

theorem aut (hx : W.TestF A x) (hf : f :ₒ A.back ⟶ A.back) (i : f.Iso) :
    W.TestF A ((W.Harr f).act x) :=
  hx.act hf i hx.neutral

end TestF

namespace StepF

variable [W.Strict]

@[wt] theorem rr (hx : W.StepF A x) (b : W.Bundle B) :
    W.StepF (A * B) (x.rr (W.H B)) := by
  refine ⟨⟨?_, fun t => ?_⟩, (push_rr ..).simple hx.host hx.simple⟩
  · rw [host_rr, hx.host, H_mul]
  · rw [cut_rr]
    exact (hx.regular t).mul b.regular_full

@[wt] theorem ll (hy : W.StepF B y) (a : W.Bundle A) :
    W.StepF (A * B) (y.ll (W.H A)) := by
  refine ⟨⟨?_, fun t => ?_⟩, (push_ll ..).simple hy.host hy.simple⟩
  · rw [host_ll, hy.host, H_mul]
  · rw [cut_ll]
    exact a.regular_full.mul (hy.regular t)

@[wt] theorem mul (hx : W.StepF A x) (hy : W.StepF B y) : W.StepF (A * B) (x * y) := by
  rw [mul_def, hx.host, hy.host]
  exact (hx.rr hy.bundle).add (hy.ll hx.bundle)

end StepF

end OAI.NumberTheory.BSD.RADCOM.Coh
