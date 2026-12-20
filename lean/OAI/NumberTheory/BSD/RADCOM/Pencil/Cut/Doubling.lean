module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Row
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull

/-!
# Doubling lemma

A pencil module on a ray with rank proportional to the width parameter:

* doubling row of maximal rank, hence iso for strict length;
* either pencil member individually of full source rank, at arbitrary
  positive width, hence mono for strict length.

We give the latter for vanishing backward ranks even without an
exact zero-intercept ray.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {u v d : HMat ℕ} {s t : T.A}

lemma IsLocal.plus {G : Pen T C} (hf : F.IsLocal ℓ) (hg : G.IsLocal ℓ) :
    (F.plus G).IsLocal ℓ :=
  fun _ hu => (hf hu.1).plus (hg hu.2)

lemma Domain.shift_mono (h : Domain F.supp F.dom) (hon : d.On F.supp) (hd : d.Step) :
    F.dom ⊆ (F.shift d).dom :=
  fun _ hu => ⟨h.width hu, h.add_step hu hon hd⟩


namespace ZeroRay

variable (hr : F.ZeroRay ℓ u d)
include hr

lemma mem_one : u+d ∈ F.dom := by
  simpa using hr.mem (show (0:ℚ)<1 from zero_lt_one)

lemma mem_two : u+d+d ∈ F.dom := by
  simpa [two_smul, ← add_assoc] using hr.mem (show (0:ℚ)<2 from zero_lt_two)

lemma on (hf : Widths F.supp F.dom) : d.On F.supp :=
  hf.on_step hr.mem_one hr.mem_two

lemma rank_two : ℓ.obj (F.obj (u+d+d)) = 2 * ℓ.obj (F.obj (u+d)) := by
  simpa [two_smul, ← add_assoc] using hr.rank (show (0:ℚ)<2 from zero_lt_two)

lemma rescale {q : ℚ} (hq : 0 < q) : F.ZeroRay ℓ u (q • d) where
  step := hr.step.rat_smul hq.le
  mem ha := by rw [← mul_smul]; exact hr.mem (mul_pos ha hq)
  rank ha := by rw [← mul_smul, hr.rank (mul_pos ha hq), hr.rank hq, Rat.cast_mul, mul_assoc]

lemma exists_small {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ ℓ.obj (F.obj (u + q • d)) < ε := by
  set r := ℓ.obj (F.obj (u+d))
  obtain ⟨q,hq,h⟩ := exists_rat_btwn (show 0 < ε / max r 1 from
    div_pos hε (zero_lt_one.trans_le (le_max_right _ _)))
  have hq' : 0 < q := by exact_mod_cast hq
  refine ⟨q,hq', (hr.rank hq').trans_lt ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_max_left r 1) hq.le).trans_lt
    ((lt_div_iff₀ (zero_lt_one.trans_le (le_max_right _ _))).mp h)

end ZeroRay

lemma LexAt.row_ker_rank (h : F.LexAt u d s t) (hl : ℓ.Local (F.obj u).full) :
    ℓ (F.row u d s t).ker = ℓ.obj (F.obj u) := by
  rw [← h.exact.eq]
  simpa only [LocLen.arr, src_col] using ℓ.arr_of_mono h.mono (by simpa using hl)

section Doubling

variable [Steps] [T.Laws]

lemma Lex.row_ker_mono (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hon : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    MonotoneOn (fun u => ℓ (F.rowMap u (u+d) s t).ker) F.dom := by
  have hD := hf.toDomain.shift_mono hon hd
  have h := hf.homOn_row (D := (F.plus F).dom)
      (fun _ hu => ⟨hu.1, hD hu.1⟩) hp.left hp.right
  intro u hu v hv huv
  have hFF := hf.plus hf rfl (by simpa using hf.toDomain)
  exact h.ker_mono hFF.toSeparated (hf.shift d).toSeparated
    (fun _ hx => hD hx.1) (hl.plus hl) ⟨hu,hu⟩ ⟨hv,hv⟩ huv

lemma ZeroRay.row_ker (hr : F.ZeroRay ℓ u d)
    (hf : F.Lex) (hl : F.IsLocal ℓ) (hp : T.Pencil d s t) :
    ℓ (F.row u d s t).ker = 0 := by
  have hloc : ℓ.Local (F.row u d s t).src.full := by
    simpa using (hl hr.mem_one).plus (hl hr.mem_one)
  apply le_antisymm _ (ℓ.nonneg hloc.ker)
  by_contra! hpos
  obtain ⟨q,hq,h⟩ := hr.exists_small hpos
  have hm := hr.mem hq
  have hon := hr.on hf.toWidths
  rw [← (hf.lexAt hm hon hr.step hp).row_ker_rank (hl hm)] at h
  exact h.not_ge (hf.row_ker_mono hl hon hr.step hp hr.mem_one
    (hf.add_step hm hon hr.step) (add_le_add (le_add_of_nonneg_right
      (hr.step.rat_smul hq.le).nonneg) le_rfl))

lemma ZeroRay.row_rank (hr : F.ZeroRay ℓ u d)
    (hf : F.Lex) (hl : F.IsLocal ℓ) (hp : T.Pencil d s t) :
    ℓ.arr (F.row u d s t) = ℓ.obj (F.obj (u+d+d)) := by
  have eq := ℓ.arr_add_ker (F.row u d s t) (by
    simpa using (hl hr.mem_one).plus (hl hr.mem_one))
  rw [hr.row_ker hf hl hp, add_zero, src_row, ℓ.obj_plus (hl hr.mem_one) (hl hr.mem_one)] at eq
  rw [eq, hr.rank_two, two_mul]

lemma ZeroRay.row_iso [ℓ.Strict] (hr : F.ZeroRay ℓ u d)
    (hf : F.Lex) (hl : F.IsLocal ℓ) (hp : T.Pencil d s t) :
    (F.row u d s t).Iso := by
  have hloc : ℓ.Local (F.row u d s t).src.full := by
    simpa using (hl hr.mem_one).plus (hl hr.mem_one)
  refine ⟨ℓ.eq_bot hloc.ker (hr.row_ker hf hl hp).le,
    ℓ.epi_of_le (by simpa using hl hr.mem_two) ?_⟩
  rw [tgt_row, hr.row_rank hf hl hp]

end Doubling

/-! ## Individual pencil entries -/

lemma LexAt.map_ker_le (h : F.LexAt u d s t) :
    (F.map (u+d) (u+d+d) s).ker ≤ (F.map u (u+d) t).map (F.map u (u+d) s).ker := by
  rintro y ⟨hy,hy0⟩
  rw [src_map] at hy
  obtain ⟨x,hx,hx0,rfl⟩ := h.lift (Cut.zero_mem _) hy (by rw [hy0, map_zero])
  exact Arr.mem_map.mpr ⟨x, ⟨by rw [src_map]; exact hx, hx0⟩, rfl⟩

namespace Lex

variable [Steps] [T.Laws]
variable (hf : F.Lex) (hl : F.IsLocal ℓ) (hon : d.On F.supp) (hd : d.Step)
include hf hl hon hd

lemma map_ker_mono (hs : s ∈ T.H d) :
    MonotoneOn (fun u => ℓ (F.map u (u+d) s).ker) F.dom :=
  let hD := hf.toDomain.shift_mono hon hd
  (hf.homOn_map (Set.subset_inter (Set.Subset.refl _) hD) hs).ker_mono
    hf.toSeparated (hf.shift d).toSeparated hD hl

variable (hp : T.Pencil d s t)
include hp

lemma map_ker_step (hu : u ∈ F.dom) :
    ℓ (F.map (u+d) (u+d+d) s).ker = ℓ (F.map u (u+d) s).ker := by
  refine le_antisymm ?_ (hf.map_ker_mono hl hon hd hp.left hu (hf.add_step hu hon hd)
    (le_add_of_nonneg_right hd.nonneg))
  have hloc : ℓ.Local (F.map u (u+d) s).src.full := by simpa using hl hu
  exact (ℓ.mono (hloc.ker.map _) (hf.lexAt hu hon hd hp).map_ker_le).trans
    (ℓ.map_le _ hloc.ker)

lemma map_ker_compare (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    {q : ℚ} (h : u ≤ v + q • d) :
    ℓ (F.map u (u+d) s).ker ≤ ℓ (F.map v (v+d) s).ker := by
  have step (n : ℕ) :
      (v + (n : ℚ) • d) ∈ F.dom ∧
      ℓ (F.map (v + (n : ℚ) • d) (v + (n : ℚ) • d + d) s).ker =
        ℓ (F.map v (v+d) s).ker := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      exact ⟨hf.add_step ih.1 hon hd, (hf.map_ker_step hl hon hd hp ih.1).trans ih.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt q
  have hs := step n
  rw [← hs.2]
  exact hf.map_ker_mono hl hon hd hp.left hu hs.1 (h.trans
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right hn.le hd.nonneg)))

lemma map_ker_zero (hu : u ∈ F.dom)
    (back : ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ F.dom, ℓ.obj (F.obj w) < ε ∧ ∃ q : ℚ, u ≤ w + q • d) :
    ℓ (F.map u (u+d) s).ker = 0 := by
  have hloc : ℓ.Local (F.map u (u+d) s).src.full := by simpa using hl hu
  apply le_antisymm _ (ℓ.nonneg hloc.ker)
  by_contra! hpos
  obtain ⟨w,hw,h,q,hq⟩ := back _ hpos
  have hker : (F.map w (w+d) s).ker ≤ (F.obj w).full := by
    simpa using (F.map w (w+d) s).ker_le_full
  exact h.not_ge ((hf.map_ker_compare hl hon hd hp hu hw hq).trans (ℓ.mono (hl hw) hker))

lemma mono_map [ℓ.Strict] (hu : u ∈ F.dom)
    (back : ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ F.dom, ℓ.obj (F.obj w) < ε ∧ ∃ q : ℚ, u ≤ w + q • d) :
    (F.map u (u+d) s).Mono := by
  have hloc : ℓ.Local (F.map u (u+d) s).src.full := by simpa using hl hu
  exact ℓ.eq_bot hloc.ker (hf.map_ker_zero hl hon hd hp hu back).le

end Lex

namespace ZeroRay

variable [Steps] [T.Laws]
variable (hr : F.ZeroRay ℓ u d)
include hr

lemma map_ker (hf : F.Lex) (hl : F.IsLocal ℓ) (hp : T.Pencil d s t)
    {q : ℚ} (hq : 0 < q) :
    ℓ (F.map (u+q • d) (u+q • d+d) s).ker = 0 := by
  apply hf.map_ker_zero hl (hr.on hf.toWidths) hr.step hp (hr.mem hq)
  intro ε hε
  obtain ⟨q',hq',h⟩ := hr.exists_small hε
  exact ⟨_, hr.mem hq', h, q-q', by rw [add_assoc, ← add_smul, add_sub_cancel]⟩

lemma mono_map [ℓ.Strict] (hf : F.Lex) (hl : F.IsLocal ℓ) (hp : T.Pencil d s t)
    {q : ℚ} (hq : 0 < q) :
    (F.map (u+q • d) (u+q • d+d) s).Mono := by
  have hloc : ℓ.Local (F.map (u+q • d) (u+q • d+d) s).src.full := by
    simpa using hl (hr.mem hq)
  exact ℓ.eq_bot hloc.ker (hr.map_ker hf hl hp hq).le

end ZeroRay

end OAI.NumberTheory.BSD.RADCOM.Pen
