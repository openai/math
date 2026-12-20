module

public import OAI.NumberTheory.BSD.C07.Horiz.Valid
public import OAI.NumberTheory.BSD.AG.Widths.Uniform
public import OAI.NumberTheory.BSD.AG.Widths.Unimodular
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Width API for plain horizontal modules

Widths, shapes, diagonal shape and changes of variables.
-/

@[expose] public section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD.Horiz

open scoped ComplexOrder
open FMat

variable {I J : Scope} {U V W D : Width} {i : Axis}

namespace Valid

theorem allDiv (h : Valid J U) : AllDiv J := h.unif.allDiv

theorem mono (h : Valid I U) (s : I ⊆ J) (hu : UniformDiv J) : Valid J U :=
  ⟨hu, GoodWidthIn.mono h.good s⟩

theorem zero (h : UniformDiv J) : Valid J 0 := ⟨h, .zero⟩

theorem add (h : Valid J U) (g : Valid J V) : Valid J (U + V) :=
  ⟨h.unif, GoodWidthIn.add h.good g.good⟩

theorem neg (h : Valid J U) : Valid J (-U) := ⟨h.unif, GoodWidthIn.neg h.good⟩

theorem sub (h : Valid J U) (g : Valid J V) : Valid J (U - V) :=
  ⟨h.unif, GoodWidthIn.sub h.good g.good⟩

theorem smul (h : Valid J U) (q : ℚ) : Valid J (q • U) :=
  ⟨h.unif, GoodWidthIn.qsmul h.good h.allDiv q⟩

theorem sq (h : UniformDiv J) (hi : i ∈ J) : Valid J i.sq :=
  ⟨h, .sq hi (h.allDiv hi)⟩

theorem proj (h : UniformDiv J) : Valid J (projW J) :=
  ⟨h, .proj h.allDiv⟩

theorem step (h : Valid J U) (g : Valid J V) : Step J U V (V - U) :=
  ⟨h, g, rfl⟩

theorem step_add (h : Valid J U) (g : Valid J D) : Step J U (U + D) D :=
  ⟨h, h.add g, add_sub_cancel_left ..⟩

theorem step_sub (h : Valid J V) (g : Valid J D) : Step J (V - D) V D :=
  ⟨h.sub g, h, sub_sub_cancel ..⟩

end Valid

namespace Pos

theorem proj (h : UniformDiv J) : Pos J (projW J) := ⟨.proj h, .proj⟩

theorem empty : Pos ∅ 0 := ⟨.zero .empty, .empty⟩

theorem mono (h : Pos J U) (g : Valid J V) (hle : U ≤ V) : Pos J V :=
  ⟨g, h.pd.mono g.good.2 hle⟩

theorem add (h : Pos J U) (g : Pos J V) : Pos J (U + V) :=
  ⟨h.toValid.add g.toValid, h.pd.add g.pd⟩

theorem add_nonneg (h : Pos J U) (g : Valid J V) (hn : 0 ≤ V) : Pos J (U + V) :=
  h.mono (h.toValid.add g) (le_add_of_nonneg_right hn)

theorem smul (h : Pos J U) {q : ℚ} (hq : 0 < q) : Pos J (q • U) := by
  refine ⟨h.toValid.smul q, ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact h.pd.smul (Rat.cast_pos.mpr hq)

end Pos

namespace Step

theorem add_eq (h : Step J U V D) : U + D = V := by
  rw [← h.diff, add_sub_cancel]

theorem refl (h : Valid J U) : Step J U U 0 := ⟨h, h, sub_self _⟩

theorem trans {D' : Width} (h : Step J U V D) (g : Step J V W D') :
    Step J U W (D + D') :=
  ⟨h.src, g.tgt, by rw [← h.diff, ← g.diff, add_comm, sub_add_sub_cancel]⟩

theorem shift (h : Step J U V D) (g : Valid J W) : Step J (U + W) (V + W) D :=
  ⟨h.src.add g, h.tgt.add g, by rw [add_sub_add_right_eq_sub, h.diff]⟩

theorem shift_sub (h : Step J U V D) (g : Valid J W) : Step J (U - W) (V - W) D := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.shift g.neg

theorem valid (h : Step J U V D) : Valid J D :=
  h.diff ▸ h.tgt.sub h.src

theorem pos (h : Step J U V D) (hu : Pos J U) (hn : 0 ≤ D) : Pos J V :=
  h.add_eq ▸ hu.add_nonneg h.valid hn

end Step

namespace Unary

variable {a b : ℚ}

theorem valid (h : Unary i U a) : Valid {i} U := by
  rw [h.eq]
  exact (Valid.sq (.singleton h.div) (Finset.mem_singleton_self _)).smul _

theorem pos (h : Unary i U a) (ha : 0 < a) : Pos {i} U := by
  rw [h.eq, i.sq_eq_proj]
  exact (Pos.proj (.singleton h.div)).smul ha

theorem entry (h : Unary i U a) : U i i = a := by
  rw [h.eq, FMat.smul_apply, i.sq_eq, single_self, Rat.smul_def, mul_one]

theorem pd_iff (h : Unary i U a) : U.PD {i} ↔ 0 < a :=
  ⟨fun hp => by
    have e := hp.diag_pos (Finset.mem_singleton_self i)
    rw [h.entry, ← Complex.ofReal_ratCast] at e
    exact Rat.cast_pos (K := ℝ) |>.mp e.1, fun ha => (h.pos ha).pd⟩

theorem add (h : Unary i U a) (g : Unary i V b) : Unary i (U + V) (a + b) :=
  ⟨h.div, by rw [h.eq, g.eq, add_smul]⟩

theorem sub (h : Unary i U a) (g : Unary i V b) : Unary i (U - V) (a - b) :=
  ⟨h.div, by rw [h.eq, g.eq, sub_smul]⟩

theorem step (h : Unary i U a) (g : Unary i V b) :
    Step {i} U V ((b - a) • i.sq) :=
  ⟨h.valid, g.valid, (g.sub h).eq⟩

end Unary

namespace Parts₂

variable {I' : Scope} {U' V' : Width}

theorem swap (h : Parts₂ I I' J U U' V) : Parts₂ I' I J U' U V :=
  ⟨h.parts.swap, h.unif, h.second, h.first, (add_comm ..).trans h.add⟩

theorem left (h : Parts₂ I I' J U U' V) : Valid I U :=
  ⟨h.unif.mono h.parts.left, h.first⟩

theorem right (h : Parts₂ I I' J U U' V) : Valid I' U' := h.swap.left

theorem valid (h : Parts₂ I I' J U U' V) : Valid J V := by
  rw [← h.add]
  exact (h.left.mono h.parts.left h.unif).add (h.right.mono h.parts.right h.unif)

theorem sub {W' : Width} (h : Parts₂ I I' J U U' V) (g : Parts₂ I I' J W W' V') :
    Parts₂ I I' J (U - W) (U' - W') (V - V') :=
  ⟨h.parts, h.unif, .sub h.first g.first, .sub h.second g.second,
    by rw [← h.add, ← g.add, add_sub_add_comm]⟩

theorem sub_left (h : Parts₂ I I' J U U' V) (hw : Valid I W) :
    Parts₂ I I' J (U - W) U' (V - W) :=
  ⟨h.parts, h.unif, .sub h.first hw.good, h.second,
    by rw [← h.add, sub_add_eq_add_sub]⟩

theorem pd (h : Parts₂ I I' J U U' V) (hu : U.PD I) (hu' : U'.PD I') : V.PD J := by
  rw [← h.add, ← h.parts.union]
  exact hu.add_union hu'

theorem pos (h : Parts₂ I I' J U U' V) (hu : Pos I U) (hu' : Pos I' U') : Pos J V :=
  ⟨h.valid, h.pd hu.pd hu'.pd⟩

end Parts₂

variable {ι : Type}

namespace Parts

variable [Fintype ι] {s : ι → Scope} {u v : ι → Width}

theorem validAt (h : Parts s J u U) (i : ι) : Valid (s i) (u i) :=
  ⟨h.unif.mono (h.parts.sub i), h.each i⟩

theorem valid (h : Parts s J u U) : Valid J U := by
  rw [← h.sum]
  exact ⟨h.unif, .sum fun i _ => .mono (h.each i) (h.parts.sub i)⟩

theorem sub (h : Parts s J u U) (g : Parts s J v V) :
    Parts s J (fun i => u i - v i) (U - V) :=
  ⟨h.parts, h.unif, fun i => .sub (h.each i) (g.each i),
   by rw [Finset.sum_sub_distrib, h.sum, g.sum]⟩

theorem pd (h : Parts s J u U) (hu : ∀ i, (u i).PD (s i)) : U.PD J := by
  rw [← h.sum, ← h.parts.union]
  exact PD.sum_union fun i _ => hu i

theorem pos (h : Parts s J u U) (hu : ∀ i, Pos (s i) (u i)) : Pos J U :=
  ⟨h.valid, h.pd fun i => (hu i).pd⟩

end Parts

namespace Diag

variable {z : ι → Axis} {c d : ι → ℚ}

theorem mem_iff (h : Diag z J c U) (i : Axis) : i ∈ J ↔ ∃ j, z j = i := by
  change i ∈ (J : Set Axis) ↔ i ∈ Set.range z
  rw [h.range]

theorem mem (h : Diag z J c U) (i : ι) : z i ∈ J := (h.mem_iff _).mpr ⟨i, rfl⟩

theorem div (h : Diag z J c U) (i : ι) : (z i).div = true := h.unif.allDiv (h.mem i)

theorem card [Fintype ι] (h : Diag z J c U) : J.card = Fintype.card ι := by
  have e : J = Finset.univ.image z := Finset.ext fun i => by
    simp only [h.mem_iff i, Finset.mem_image, Finset.mem_univ, true_and]
  rw [e, Finset.card_image_of_injective _ h.inj, Finset.card_univ]

theorem unary (h : Diag z J c U) (i : ι) : Unary (z i) (c i • (z i).sq) (c i) :=
  ⟨h.div i, rfl⟩

theorem partition (h : Diag z J c U) : FParts (fun i => {z i}) J where
  disj _ _ hij := Finset.disjoint_singleton.mpr (h.inj.ne hij)
  mem x := by simp only [Finset.mem_singleton, h.mem_iff x, eq_comm (a := x)]

theorem parts [Fintype ι] (h : Diag z J c U) :
    Parts (fun i => {z i}) J (fun i => c i • (z i).sq) U :=
  ⟨h.partition, h.unif, fun i => (h.unary i).valid.good,
    by simpa only [finsum_eq_sum_of_fintype] using h.sum⟩

theorem finite (h : Diag z J c U) : Finite ι :=
  Finite.of_injective (fun i => (⟨z i, h.mem i⟩ : J)) fun _ _ he =>
    h.inj (congrArg Subtype.val he)

theorem valid (h : Diag z J c U) : Valid J U := by
  have := h.finite
  let := Fintype.ofFinite ι
  exact h.parts.valid

theorem pos (h : Diag z J c U) (hc : ∀ i, 0 < c i) : Pos J U := by
  have := h.finite
  let := Fintype.ofFinite ι
  exact h.parts.pos fun i => (h.unary i).pos (hc i)

theorem sub (h : Diag z J c U) (g : Diag z J d V) :
    Diag z J (fun i => c i - d i) (U - V) := by
  refine ⟨h.inj, h.range, h.unif, ?_⟩
  have := h.finite
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  simp_rw [sub_smul]
  exact (h.parts.sub g.parts).sum

end Diag

section change

variable {K : Scope} {M N : Width}

theorem _root_.OAI.NumberTheory.BSD.IntegralUnimod.card (h : IntegralUnimod I J M) :
    I.card = J.card := by
  obtain ⟨N, g⟩ := h
  have e := Matrix.trace_mul_comm (M.slice I J) (N.slice J I)
  rw [← g.on.2.slice_mul, ← g.on_inv.2.slice_mul, g.mul_inv, g.inv_mul,
    slice_proj, slice_proj, Matrix.trace_one, Matrix.trace_one, Nat.cast_inj,
    Fintype.card_coe, Fintype.card_coe] at e
  exact e

theorem _root_.OAI.NumberTheory.BSD.IntegralUnimod.uniform (h : IntegralUnimod I J M) {c : Color}
    (hI : Uniform I c) (hj : AllDiv J) : Uniform J c := by
  obtain ⟨N, g⟩ := h
  refine ⟨?_, hj⟩
  intro j hj
  by_contra hx
  have e : (N * M) j j = 0 := by
    rw [g.on.1.mul_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [g.sub.cross (fun hc => hx (hc.symm.trans (hI.1 hi))), mul_zero]
  rw [g.inv_mul, proj_apply, ite_eq_left (And.intro hj rfl)] at e
  exact one_ne_zero e

theorem Valid.pull (h : Valid I U) (g : IntegralUnimod I J M) (hj : AllDiv J) :
    Valid J (pullW M U) :=
  ⟨h.unif.imp (fun _ hI => g.uniform hI hj), g.pullW hj h.good⟩

theorem Pos.pull (h : Pos I U) (g : IntegralUnimod I J M) (hj : AllDiv J) :
    Pos J (pullW M U) :=
  ⟨h.toValid.pull g hj, g.pd h.pd⟩

/-- Widths for change of variables by an integral unimodular substitution.
The variance is primal (on sections); rows of `M` indexed by `I`, columns by `J`. -/
structure Changed (I J : Scope) (U V M : Width) : Prop where
  src : Valid I U
  tgt : Valid J V
  change : IntegralUnimod I J M
  pull : pullW M U = V

theorem Valid.changed (h : Valid I U) (g : IntegralUnimod I J M) (hj : AllDiv J) :
    Changed I J U (pullW M U) M :=
  ⟨h, h.pull g hj, g, rfl⟩

namespace Changed

theorem good (h : Changed I J U V M) : GoodSubst M :=
  h.change.goodSubst h.tgt.allDiv

theorem proj (h : Valid I U) : Changed I I U U (projW I) :=
  ⟨h, h, .proj _, h.good.2.pullW_proj⟩

theorem neg (h : Changed I J U V M) : Changed I J U V (-M) :=
  ⟨h.src, h.tgt, h.change.neg, by rw [neg_pullW, h.pull]⟩

theorem trans (h : Changed I J U V M) (g : Changed J K V W N) :
    Changed I K U W (M * N) :=
  ⟨h.src, g.tgt, h.change.trans g.change, by rw [pullW_mul, h.pull, g.pull]⟩

theorem symm (h : Changed I J U V M) (g : IntegralIso I J M N) :
    Changed J I V U N :=
  ⟨h.tgt, h.src, g.symm.unimod, by rw [← h.pull, g.inv_pullW h.src.good.2]⟩

theorem add (h : Changed I J U V M) (g : Changed I J W D M) :
    Changed I J (U + W) (V + D) M :=
  ⟨h.src.add g.src, h.tgt.add g.tgt, h.change, by rw [pullW_add, h.pull, g.pull]⟩

theorem sub (h : Changed I J U V M) (g : Changed I J W D M) :
    Changed I J (U - W) (V - D) M :=
  ⟨h.src.sub g.src, h.tgt.sub g.tgt, h.change, by rw [pullW_sub, h.pull, g.pull]⟩

theorem pd (h : Changed I J U V M) (hu : U.PD I) : V.PD J :=
  h.pull ▸ h.change.pd hu

theorem pd_iff (h : Changed I J U V M) : V.PD J ↔ U.PD I := by
  obtain ⟨_, g⟩ := h.change
  exact ⟨(h.symm g).pd, h.pd⟩

theorem pos (h : Changed I J U V M) (hu : Pos I U) : Pos J V := ⟨h.tgt, h.pd hu.pd⟩

end Changed
end change

end OAI.NumberTheory.BSD.Horiz
