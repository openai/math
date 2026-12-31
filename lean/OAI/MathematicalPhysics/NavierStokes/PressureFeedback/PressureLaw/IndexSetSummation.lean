module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HyperfiniteIndexSets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.LocalPressureToolbox
public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Patches
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Joint calculus and summation on index sets

Basic API for `Varies`, `Select` and `Change` in `Ix`. Here:

* Joint regularity for stores. We use a tube, an open parameter domain
  around the indices with a locally constant index map. Reindexing,
  branching and sampling. Differentiation. (It would suffice to check
  regularity on just the indices, see `Store.of_idx`.)
* Total over an index. Linearity, estimates, Fubini, naturality. Summation
  acts on stores, preserving joint regularity and commuting with derivatives
  and integration.
* Going beyond pointwise operations: summation commutes with any additive
  operator on regular fields, provided the operator takes stores, of any
  index, to varying families (`total_commute`). Applied e.g. to the
  pulled-back Leray projection.
-/

open OAI.Analysis AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set Filter
open scoped FastCol

open Index
variable [Scale] {ι κ : Type} [Index ι] [Index κ]

/-! ## Joint regularity -/

section Stores

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Index

theorem openRep_tube : OpenRep (tube ι) := by
  obtain ⟨s, hs, e⟩ := idx_kSet (ι := ι)
  let J := Ioo (-(1 / 4) : 𝓡) (1 / 4)
  let R (x y : RepresentativeSequence ℝ) := (Ev i, y i ∈ s i) ∧ Reps J (x - y)
  have h : NOpen (fun x => ∃ y, R x y) :=
    NOpen.exists_seq ((NOpen.ev fun i (p : ℝ × ℝ) => p.2 ∈ s i).and
      ((OpenRep.Ioo _ _).nOpen.comp fun _ (p : ℝ × ℝ) => p.1 - p.2))
  refine h.congr fun x => ⟨?_, ?_⟩
  · rintro ⟨y, g, d, hd, h⟩
    obtain ⟨a, ha⟩ := hs y g
    exact ⟨d + a, ⟨a, e.symm ▸ ⟨y, g, ha⟩, by simpa using abs_lt.mpr hd⟩,
      by simpa using h.add ha⟩
  · rintro ⟨c, ⟨a, ha, k⟩, h⟩
    rw [e] at ha
    obtain ⟨y, g, hy⟩ := ha
    exact ⟨y, g, c - a, abs_lt.mp k, h.sub hy⟩

theorem floor_mem {x} (hx : x ∈ tube ι) : cfloor (x + 1 / 2) ∈ (count ι).idx := by
  obtain ⟨y, hy, h⟩ := hx
  rwa [floor_near hy.1 h]

theorem tick_local {x} (hx : x ∈ tube ι) :
    (tick (ι := ι)) =ᶠ[nhds x] fun _ => tick x := by
  obtain ⟨y, hy, h⟩ := hx
  have e : ∀ᶠ z in nhds x, |z - y| < 1 / 4 :=
    (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds h
  filter_upwards [e] with z hz
  simp only [tick, floor_near hy.1 h, floor_near hy.1 hz]

theorem floor_ni : NearlyInternalOn (fun x => cfloor (x + 1 / 2)) (tube ι) := by
  apply NearlyInternalOn.floor_comp (g := Prod.snd) (by fun_prop) (by fun_prop)
  rintro x ⟨y, hy, h⟩ k
  exfalso
  exact (near_mem h).1.ne ((floor_near hy.1 h).symm.trans (cfloor_eq_self k))

end Index

/-- A varying coefficient amounts to a regular field of one scalar
variable, constant on each little interval. The tube readout stays
away from floor boundaries, so this is nearly internal; since locally
constant, automatically regular. -/
theorem Varies.reg {f : ι → E} (hf : Varies f) :
    RegularOn (fun x => f (tick x)) (tube ι) := by
  have h : NearlyInternalOn (fun x => f (tick x)) (tube ι) :=
    hf.ni.comp floor_ni (fun _ hx => Index.floor_mem hx)
  intro n
  cases n
  · rw [RegularUpToOn]; exact h
  · rw [RegularUpToOn]
    refine ⟨h, fun _ => 0, fun x hx => ?_, RegularUpToOn.const _⟩
    exact ((hasFDerivAt_const (f (tick x)) x).congr_of_eventuallyEq
      ((tick_local hx).mono fun _ => congrArg f)).hasFDerivWithinAt

namespace Index

theorem tick_idx {x} (hx : x ∈ (count ι).idx) : tick x = (decode x : ι) :=
  by simpa only [encode_decode x hx] using tick_encode (decode x : ι)

end Index

theorem varies_of_tube {f : ι → E} (hf : RegularOn (fun x => f (tick x)) (tube ι)) :
    Varies f := (hf.ni.mono idx_tube).congr fun _ hx => by simp only [tick_idx hx]

variable {X F : Type} {X₀ F₀ : ℕ → Type} [Model X X₀] [Model F F₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {U : Set X}

namespace Store

variable {f g : ι → X → E}

theorem congr (hf : Store U f) (h : ∀ i, EqOn (g i) (f i) U) : Store U g :=
  hf.joint.congr fun _ hp => h _ hp.2

theorem mono {V : Set X} (hf : Store U f) (h : V ⊆ U) : Store V f :=
  hf.joint.mono (prod_mono (Subset.refl _) h)

/-- Sampling jointly: a regular family of indices and arbitrary
regular choice of inputs on one parameter domain. -/
theorem eval (hf : Store U f) {V : Set F} {u : F → ι} {x : F → X}
    (hu : RegularOn (fun y => encode (u y)) V) (hx : RegularOn x V) (h : MapsTo x V U) :
    RegularOn (fun y => f (u y) (x y)) V := by
  simpa using hf.joint.comp (hu.prod hx) fun _ hy => ⟨mem_tube _, h hy⟩

theorem idx (hf : Store U f) :
    RegularOn (fun p : 𝓡 × X => f (decode p.1) p.2) ((count ι).idx ×ˢ U) :=
  (hf.joint.mono (prod_mono idx_tube (Subset.refl _))).congr fun p hp =>
    congrArg (fun i => f i p.2) (tick_idx hp.1).symm

theorem joint_swap (hf : Store U f) :
    RegularOn (fun p : X × 𝓡 => f (decode p.2) p.1) (U ×ˢ (count ι).idx) :=
  hf.idx.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hp => ⟨hp.2, hp.1⟩)

theorem variesAt (hf : Store U f) {x : ι → X} (hx : Varies x) (h : ∀ i, x i ∈ U) :
    Varies (fun i => f i (x i)) :=
  hf.idx.ni.comp (NearlyInternalOn.id.prod hx.ni) (fun _ hy => ⟨hy, h _⟩)

theorem varies (hf : Store U f) {x : X} (hx : x ∈ U) : Varies (fun i => f i x) :=
  hf.variesAt (Varies.const x) (fun _ => hx)

theorem of_idx (hf : RegularOn (fun p : 𝓡 × X => f (decode p.1) p.2) ((count ι).idx ×ˢ U)) :
    Store U f := by
  have h := ((Varies.encode (ι := ι)).reg.comp
    (RegularOn.id (S := tube ι ×ˢ U)).fst (fun _ hp => hp.1)).prod RegularOn.id.snd
  unfold Store
  simpa using hf.comp h (fun _ hp => ⟨mem _, hp.2⟩)

theorem const {f : X → E} (hf : RegularOn f U) : Store U (fun _ : ι => f) :=
  hf.comp RegularOn.id.snd fun _ hp => hp.2

theorem pull {u : κ → ι} (hf : Store U f) (hu : Change u) :
    Store U (fun i => f (u i)) :=
  hf.eval (hu.varies.reg.comp RegularOn.id.fst fun _ hp => hp.1) RegularOn.id.snd fun _ hp => hp.2

theorem comp (hf : Store U f) {V : Set F} {g : ι → F → X} (hg : Store V g)
    (h : ∀ i, MapsTo (g i) V U) :
    Store V (fun i x => f i (g i x)) :=
  hf.joint.comp (RegularOn.id.fst.prod hg.joint) fun _ hp => ⟨hp.1, h _ hp.2⟩

theorem prod {g : ι → X → F} (hf : Store U f) (hg : Store U g) :
    Store U (fun i x => (f i x, g i x)) := hf.joint.prod hg.joint

theorem fst {g : ι → X → E × F} (hg : Store U g) : Store U (fun i x => (g i x).1) :=
  hg.joint.fst

theorem snd {g : ι → X → E × F} (hg : Store U g) : Store U (fun i x => (g i x).2) :=
  hg.joint.snd

variable [ModelVectorSpace E E₀]

theorem add (hf : Store U f) (hg : Store U g) : Store U (fun i x => f i x + g i x) :=
  hf.joint.add hg.joint

theorem sub (hf : Store U f) (hg : Store U g) : Store U (fun i x => f i x - g i x) :=
  hf.joint.sub hg.joint

theorem neg (hf : Store U f) : Store U (fun i x => -f i x) := hf.joint.neg

theorem smul {g : ι → X → 𝓡} (hg : Store U g) (hf : Store U f) :
    Store U (fun i x => g i x • f i x) := hg.joint.smul hf.joint

theorem mul {f g : ι → X → 𝓡} (hf : Store U f) (hg : Store U g) :
    Store U (fun i x => f i x * g i x) := hf.smul hg

theorem sum {A : Type} {s : Finset A} {f : A → ι → X → E} (h : ∀ a ∈ s, Store U (f a)) :
    Store U (fun i x => ∑ a ∈ s, f a i x) := RegularOn.sum (fun a ha => (h a ha).joint)

end Store

theorem Varies.store {f : ι → E} (hf : Varies f) : Store U (fun i _ => f i) :=
  hf.reg.comp RegularOn.id.fst fun _ hp => hp.1

variable [ModelVectorSpace E E₀]

/-- Branching on an arbitrary selected value. -/
theorem Select.store {A : Type} {d : ι → A} (hd : Select d)
    {f : A → ι → X → E} (hf : ∀ a, Store U (f a)) : Store U (fun i => f (d i) i) := by
  classical
  suffices h : Store U (fun i x => ∑ a ∈ hd.finite.toFinset,
      (if a = d i then (1 : 𝓡) else 0) • f a i x) by
    simpa [ite_smul, Set.mem_range_self] using h
  apply Store.sum
  exact fun a _ => (hd.varies fun b => if a = b then (1 : 𝓡) else 0).store.smul (hf a)

open Classical in
theorem Select.store_ite {p : ι → Prop} [DecidablePred p] (hp : Select p)
    {f g : ι → X → E} (hf : Store U f) (hg : Store U g) :
    Store U (fun i => if p i then f i else g i) := by
  convert hp.store (f := fun a => if a then f else g) (fun a => by split <;> assumption) using 1
  funext i; by_cases h : p i <;> simp [h]

theorem Store.sum_elim {f : ι → X → E} {g : κ → X → E} (hf : Store U f) (hg : Store U g) :
    Store U (Sum.elim f g) := by
  convert select_side.store_ite (hf.pull (change_left (decode 0)))
    (hg.pull (change_right (decode 0))) using 1
  funext i; cases i <;> simp

theorem Store.of_finite [Finite ι] {f : ι → X → E} (hf : ∀ i, RegularOn (f i) U) :
    Store U f := Change.id.select.store (f := fun i _ => f i) (fun i => const (hf i))

end Stores

/-! ## Summation -/

section Sum

variable {E F : Type} {E₀ F₀ : ℕ → Type} [Model E E₀] [Model F F₀]

theorem Varies.rectangle {f : ι × κ → E} (hf : Varies f) :
    NearlyInternalOn (fun p : 𝓡 × 𝓡 => f (decode p.1, decode p.2))
      ((count ι).idx ×ˢ (count κ).idx) := by
  apply hf.joint
  simp only [encode_prod]
  refine ((NearlyInternalOn.id.fst.mul (NearlyInternalOn.const (size κ))).add
    NearlyInternalOn.id.snd).congr fun p hp => ?_
  simp only [encode_decode _ hp.1, encode_decode _ hp.2]

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]

variable {f g : ι → E}

namespace Varies

theorem add (hf : Varies f) (hg : Varies g) : Varies (fun i => f i + g i) :=
  hf.ni.add hg.ni

theorem sub (hf : Varies f) (hg : Varies g) : Varies (fun i => f i - g i) :=
  hf.ni.sub hg.ni

theorem neg (hf : Varies f) : Varies (fun i => -f i) := hf.ni.neg

theorem smul {g : ι → 𝓡} (hg : Varies g) (hf : Varies f) : Varies (fun i => g i • f i) :=
  hg.ni.smul hf.ni

theorem mul {f g : ι → 𝓡} (hf : Varies f) (hg : Varies g) :
    Varies (fun i => f i * g i) := hf.ni.mul hg.ni

theorem total {f : ι × κ → E} (hf : Varies f) :
    Varies (fun i => total fun j => f (i, j)) := hf.rectangle.isum

end Varies

theorem total_zero : total (fun _ : ι => (0 : E)) = 0 := isum_zero ..

theorem total_single (i : ι) (h : ∀ j ≠ i, f j = 0) : total f = f i := by
  unfold total StepCount.sum
  rw [isum_eq_single (mem i), decode_encode]
  intro j hj ne
  exact h _ fun e => ne (by rw [← e, encode_decode _ hj])

theorem total_fintype [Fintype ι] (f : ι → E) : total f = ∑ i, f i := by
  unfold total StepCount.sum
  rw [isum_eq_fintype mem Index.inj]
  · simp
  · intro k hk h
    exact (h _ (encode_decode k hk).symm).elim

theorem total_add (hf : Varies f) (hg : Varies g) :
    total (fun i => f i + g i) = total f + total g := isum_add hf.ni hg.ni

theorem total_sub (hf : Varies f) (hg : Varies g) :
    total (fun i => f i - g i) = total f - total g := isum_sub hf.ni hg.ni

theorem total_neg (hf : Varies f) :
    total (fun i => -f i) = -total f := isum_neg hf.ni

theorem total_map {L : E → F} (hf : Varies f) (hL : NearlyInternal L)
    (hl : ∀ x y, L (x - y) = L x - L y) :
    total (fun i => L (f i)) = L (total f) := isum_map hf.ni hL hl

theorem total_linear [FiniteDimensional 𝓡 E] (hf : Varies f) (L : E →ₗ[𝓡] F) :
    total (fun i => L (f i)) = L (total f) := isum_linear hf.ni L

theorem total_smul (hf : Varies f) (a : 𝓡) :
    total (fun i => a • f i) = a • total f := isum_smul hf.ni a

theorem total_smul_const {g : ι → 𝓡} (hg : Varies g) (x : E) :
    total (fun i => g i • x) = total g • x :=
  total_map (L := fun a => a • x) hg (by fun_prop) (by simp [sub_smul])

theorem norm_total_le {M : ℝ} (hf : Varies f) (h : ∀ i, ‖f i‖ ≤ M) :
    ‖total f‖ ≤ ‖size ι‖ * M := by
  have h := norm_isum_bound hf.ni (fun _ _ => h _)
  rw [StepCount.size] at h
  exact h

theorem total_comm {f : ι × κ → E} (hf : Varies f) :
    (total fun i => total fun j => f (i, j)) = total fun j => total fun i => f (i, j) :=
  isum_comm (g := fun x y => f (decode x, decode y)) hf.rectangle

theorem total_prod {f : ι × κ → E} (hf : Varies f) :
    total f = total fun i => total fun j => f (i, j) :=
  StepCount.sum_prod _ _ (f := fun x y => f (decode x, decode y)) hf.rectangle

/-- Change of variables along an injection. Apply Fubini to
values on the graph, zero elsewhere. -/
theorem total_inj {u : ι → κ} {g : κ → E} (hu : Change u) (hi : Function.Injective u)
    (hg : Varies g) (h : ∀ j ∉ range u, g j = 0) :
    total (fun i => g (u i)) = total g := by
  classical
  let f (p : ι × κ) := if u p.1 = p.2 then g p.2 else 0
  have hf : Varies f :=
    ((hu.comp Change.id.fst).select_eq Change.id.snd).branch_ite
      (hg.pull Change.id.snd) (Varies.const _)
  convert total_comm hf using 2
  · funext i
    rw [total_single (u i) (fun _ hj => ite_eq_right hj.symm), ite_eq_left rfl]
  · funext j
    by_cases k : j ∈ range u
    · obtain ⟨i, rfl⟩ := k
      rw [total_single i (fun _ hj => ite_eq_right fun e => hj (hi e))]
      simp
    · simp [f, h j k, total_zero]

theorem total_sum {f : ι ⊕ κ → E} (hf : Varies f) :
    total f = total (fun i => f (.inl i)) + total (fun j => f (.inr j)) := by
  have h := select_side.branch_ite hf (Varies.const 0)
  have g := select_side.branch_ite (Varies.const 0) hf
  have e := total_add h g
  rw [← total_inj Change.id.inl Sum.inl_injective h,
      ← total_inj Change.id.inr Sum.inr_injective g] at e
  · simpa [ite_add_ite] using e
  · rintro (i|j) <;> simp
  · rintro (i|j) <;> simp

theorem intervalIntegral_total {f : ι → 𝓡 → E} {a b} (hf : Store (uIcc a b) f) :
    intervalIntegral a b (fun t => total fun i => f i t) =
      total fun i => intervalIntegral a b (f i) :=
  intervalIntegral_isum (g := fun t x => f (decode x) t) hf.joint_swap.ni

namespace Store

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {U : Set X} {f : ι → X → E}

omit [ModelVectorSpace E E₀] in
theorem cds (hf : Store U f) (h : IsOpen U) (vs : List X) :
    Store U (fun i => cds univ vs (f i)) :=
  hf.joint.sliceCds_right_prod h vs

omit [ModelVectorSpace E E₀] in
theorem cd (hf : Store U f) (h : IsOpen U) (v) :
    Store U (fun i => dirDerivWithin univ v (f i)) := hf.cds h [v]

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

theorem reg_total (hf : Store U f) (h : IsOpen U) :
    RegularOn (fun x => total fun i => f i x) U :=
  hf.joint_swap.isum_const_open h

/-- Commutation with all orders of directional derivative. -/
theorem cds_total (hf : Store U f) (h : IsOpen U) {x} (hx : x ∈ U) (vs) :
    AsymptoticField.cds univ vs (fun y => total fun i => f i y) x =
      total fun i => AsymptoticField.cds univ vs (f i) x :=
  hf.joint_swap.cds_isum_const_open h hx vs

theorem dirDerivWithin_total (hf : Store U f) (h : IsOpen U) {x} (hx : x ∈ U) (v) :
    AsymptoticField.dirDerivWithin univ v (fun y => total fun i => f i y) x =
      total fun i => AsymptoticField.dirDerivWithin univ v (f i) x :=
  hf.cds_total h hx [v]

/-- Summing over one index variable in a store preserves joint regularity.
Use that the other index now corresponds to an open tube of parameters. -/
theorem total {f : ι × κ → X → E} (hf : Store U f) (h : IsOpen U) :
    Store U (fun i x => total fun j => f (i, j) x) := by
  suffices g : Store (tube ι ×ˢ U) (fun j (p : 𝓡 × X) => f (tick p.1, j) p.2) from
    g.reg_total (isOpen_tube.prod h)
  apply hf.eval
  · simp only [encode_prod]
    exact ((Varies.encode.reg.comp RegularOn.id.snd.fst (fun _ hp => hp.2.1)).mul
      (RegularOn.const _)).add (Varies.encode.reg.comp RegularOn.id.fst (fun _ hp => hp.1))
  · exact RegularOn.id.snd.snd
  · exact fun _ hp => hp.2.2

end Store

end Sum

/-! ## Commuting additive operators through a total

Induction along prefixes. These partial sums themselves form a
store over the range including both endpoints (we construct them
via masks). So the images under our operator vary. The induction
step follows by additivity, used on the partial sum and next term.
The equality of functions here holds only on the chart; hence we
ask that the operator respect restriction to it.

We allow a support constraint (`Inside` a smaller set in the chart),
e.g., to apply the operator on regular compactly supported fields.
-/

variable {X E F : Type} {X₀ E₀ F₀ : ℕ → Type}
variable [Model X X₀] [Model E E₀] [Model F F₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]

variable {U K : Set X} {f : ι → X → E}

private def tally (f : ι → X → E) (t : 𝓡) (x : X) : E :=
  total fun i => if encode i < t then f i x else 0

private theorem tally_zero : tally f 0 = 0 := by
  funext x
  simp [tally, not_lt.mpr (mem _).2.1, total_zero]

omit [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
private theorem tally_end : tally f (size ι) = fun x => total fun i => f i x := by
  funext x
  simp [tally, less]

/-- Count including the additional step endpoint. -/
private abbrev extent (ι : Type) [Index ι] := count (ι ⊕ Unit)

private theorem extent_idx : (extent ι).idx = (count ι).times :=
  congrArg (irange 0) (add_sub_cancel_right (size ι) 1)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

private theorem tally_store (hu : IsOpen U) (hf : Store U f) :
    Store U (fun t : Range (extent ι) => tally f (encode t)) := by
  unfold tally
  have h : Select (fun p : Range (extent ι) × ι => encode p.2 < encode p.1) :=
    Change.id.snd.varies.select_int_lt Change.id.fst.varies
      (fun _ => integer _) (fun _ => integer _)
  let d (p : Range (extent ι) × ι) (x : X) :=
    if encode p.2 < encode p.1 then f p.2 x else 0
  have hd : Store U d :=
    (h.store_ite (hf.pull Change.id.snd) (.const (RegularOn.const 0))).congr
      fun p x _ => by unfold d; split <;> rfl
  exact hd.total hu

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
private theorem tally_step (hf : Store U f) (i : ι) :
    EqOn (tally f (encode i) + f i) (tally f (encode i + 1)) U := by
  intro x hx
  rw [Pi.add_apply]
  have h (t : 𝓡) (ht : t ∈ cInt) :=
    (Varies.encode.select_int_lt (Varies.const t) integer (fun _ => ht)).branch_ite
      (hf.varies hx) (Varies.const 0)
  rw [← eq_sub_iff_add_eq', tally, tally,
    ← total_sub (h _ (add_mem (integer i) (one_mem _))) (h _ (integer i))]
  rw [total_single i]
  · simp
  · intro j ne
    have ne' : encode j ≠ encode i := fun e => ne (Index.inj e)
    have e : encode j ≤ encode i ↔ encode j < encode i :=
      ⟨fun h => lt_of_le_of_ne h ne', le_of_lt⟩
    simp only [cInt_lt_succ_iff (integer j) (integer i), e, sub_self]

/-- Commute an additive operator on regular fields through a total,
assuming it respects the chart and preserves variation in parameters. -/
theorem total_commute (hu : IsOpen U) (hf : Store U f) (hs : ∀ i, Inside U K (f i))
    (L : (X → E) → F)
    (varies : ∀ {κ : Type} [Index κ] (g : κ → X → E),
      Store U g → (∀ i, Inside U K (g i)) → Varies (fun i => L (g i)))
    (add : ∀ g h, RegularOn g U → RegularOn h U → Inside U K g → Inside U K h →
      L (g + h) = L g + L h)
    (locality : ∀ g h, EqOn g h U → L g = L h) :
    total (fun i => L (f i)) = L (fun x => total (fun i => f i x)) := by
  have z : Inside U K (0 : X → E) := by simp [Inside]
  have h0 : L 0 = 0 := by simpa using (add 0 0 (.const _) (.const _) z z).symm
  have hb (t : 𝓡) : Inside U K (tally f t) := by
    intro x hx
    contrapose!
    intro n
    have e (i) : f i x = 0 := by_contra fun h => n (hs i x hx h)
    simp [tally, e, total_zero]
  have hv := varies _ (tally_store hu hf) (fun _ => hb _)
  have hni : NearlyInternalOn (fun t => L (tally f t)) (extent ι).idx :=
    hv.ni.congr fun x hx => by simp only [encode_decode x hx]
  rw [extent_idx] at hni
  unfold total
  rw [StepCount.sum_of_primitive _ hni]
  · rw [tally_zero, h0, sub_zero, tally_end]; rfl
  intro x hx
  have hx' : x ∈ (extent ι).idx := by rw [extent_idx]; exact (count ι).sub hx
  have ht : RegularOn (tally f x) U := (tally_store hu hf).slice ⟨x, hx'⟩
  have hadd := add _ _ ht (hf.slice (decode x)) (hb x) (hs _)
  have he := tally_step hf (decode x)
  rw [encode_decode x hx] at he
  rw [← locality _ _ he, hadd, add_sub_cancel_left]

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
