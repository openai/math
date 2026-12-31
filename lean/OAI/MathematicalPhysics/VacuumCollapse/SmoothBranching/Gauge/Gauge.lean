module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extended seminorms represented by closed balls

`Gauge E` on a raw type (e.g. a field) is just a ball predicate `p x r`, meaning "size ≤ r".
`p.Valid` gives it the laws of an extended seminorm (real vector spaces). No topology required.

* Work with `hp : p.Valid` and `hx : p x r`:
  `hp.nonneg hx`, `hp.mono hx hrs`, `hp.zero`, `hp.add hx hy`, `hp.smul a hx`, ...
* `p.mem x`: finite. Then `hp.self hx : p x (p.norm x)` if `hx : p.mem x`.
* Constructors: `Gauge.ofNorm` (ordinary), `p.pull f`, `p.pullOn s f`,
  `Gauge.all ps`, `p.prod q`, ...

With `hp : p.Valid`, the subtype of finite elements `hp.Space` is a seminormed space.

* `p.Tendsto f l x`: convergence in the gauge.
* `p.Complete`: completeness of the finite subspace in raw form; equivalent to
  `CompleteSpace hp.Space`.
* `p.Separated`: zero ball trivial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section

/-- Gauge (ball predicate). The intended use is as a closed ball; see `Gauge.Valid`. -/
structure Gauge (E : Type*) where
  ball : E → ℝ → Prop

namespace Gauge

variable {E F : Type*}

instance : CoeFun (Gauge E) (fun _ => E → ℝ → Prop) := ⟨Gauge.ball⟩

@[ext] theorem ext {p q : Gauge E} (h : ∀ x r, p x r ↔ q x r) : p = q := by
  cases p; cases q
  congr
  exact funext fun x => funext fun r => propext (h x r)

/-- Finite gauge. -/
def mem (p : Gauge E) (x : E) : Prop := ∃ r, p x r

/-- Gauge value. Junk off the domain. -/
def norm (p : Gauge E) (x : E) : ℝ := sInf {r | p x r}

section Valid

variable [AddCommGroup E] [Module ℝ E]

/-- The laws of an extended seminorm. -/
structure Valid (p : Gauge E) : Prop where
  nonneg : ∀ ⦃x r⦄, p x r → 0 ≤ r
  mono : ∀ ⦃x r s⦄, p x r → r ≤ s → p x s
  closed : ∀ ⦃x r⦄, (∀ s > r, p x s) → p x r
  zero : p 0 0
  add : ∀ ⦃x y r s⦄, p x r → p y s → p (x + y) (r + s)
  smul : ∀ (a : ℝ) ⦃x r⦄, p x r → p (a • x) (|a| * r)

namespace Valid

variable {p : Gauge E} (hp : p.Valid) {x y : E} {r s : ℝ}
include hp

theorem zero_of_nonneg (h : 0 ≤ r) : p 0 r := hp.mono hp.zero h

theorem neg (hx : p x r) : p (-x) r := by simpa using hp.smul (-1) hx

theorem sub (hx : p x r) (hy : p y s) : p (x - y) (r + s) :=
  sub_eq_add_neg x y ▸ hp.add hx (hp.neg hy)

theorem sum {ι : Type*} {t : Finset ι} {f : ι → E} {b : ι → ℝ} (hf : ∀ i ∈ t, p (f i) (b i)) :
    p (∑ i ∈ t, f i) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hp.zero
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact hp.add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

theorem self (hx : p.mem x) : p x (p.norm x) := by
  refine hp.closed fun s hs => ?_
  obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt (show {r | p x r}.Nonempty from hx) hs
  exact hp.mono hr hrs.le

theorem norm_le (hx : p x r) : p.norm x ≤ r :=
  csInf_le ⟨0, fun _ h => hp.nonneg h⟩ hx

theorem ball_iff : p x r ↔ p.mem x ∧ p.norm x ≤ r :=
  ⟨fun hx => ⟨⟨_, hx⟩, hp.norm_le hx⟩, fun h => hp.mono (hp.self h.1) h.2⟩

theorem zero_mem : p.mem 0 := ⟨_, hp.zero⟩

theorem add_mem (hx : p.mem x) (hy : p.mem y) : p.mem (x + y) :=
  ⟨_, hp.add (hp.self hx) (hp.self hy)⟩

theorem neg_mem (hx : p.mem x) : p.mem (-x) :=
  ⟨_, hp.neg (hp.self hx)⟩

theorem sub_mem (hx : p.mem x) (hy : p.mem y) : p.mem (x - y) :=
  ⟨_, hp.sub (hp.self hx) (hp.self hy)⟩

theorem smul_mem (a : ℝ) (hx : p.mem x) : p.mem (a • x) :=
  ⟨_, hp.smul a (hp.self hx)⟩

theorem norm_nonneg (x : E) : 0 ≤ p.norm x := by
  by_cases hx : p.mem x
  · exact hp.nonneg (hp.self hx)
  · have he : {r | p x r} = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
    simp [Gauge.norm, he]

theorem norm_zero : p.norm 0 = 0 :=
  le_antisymm (hp.norm_le hp.zero) (hp.norm_nonneg _)

theorem norm_add_le (hx : p.mem x) (hy : p.mem y) :
    p.norm (x + y) ≤ p.norm x + p.norm y :=
  hp.norm_le (hp.add (hp.self hx) (hp.self hy))

theorem norm_neg (hx : p.mem x) : p.norm (-x) = p.norm x :=
  le_antisymm (hp.norm_le (hp.neg (hp.self hx))) (hp.norm_le (by
    simpa only [neg_neg] using hp.neg (hp.self (hp.neg_mem hx))))

theorem norm_smul (a : ℝ) (hx : p.mem x) : p.norm (a • x) = |a| * p.norm x := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [hp.norm_zero]
  refine le_antisymm (hp.norm_le (hp.smul a (hp.self hx))) ?_
  have h := hp.norm_le (hp.smul a⁻¹ (hp.self (hp.smul_mem a hx)))
  rw [inv_smul_smul₀ ha, abs_inv, le_inv_mul_iff₀ (abs_pos.mpr ha)] at h
  exact h

end Valid
end Valid

/-! ## Constructors

Use dot notation on validity witnesses (`hp.prod hq`, ...).
-/

/-- Ordinary norm. -/
def ofNorm [Norm E] : Gauge E := ⟨fun x r => ‖x‖ ≤ r⟩

theorem ofNorm_valid [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (ofNorm (E := E)).Valid where
  nonneg _ _ h := (norm_nonneg _).trans h
  mono _ _ _ h hrs := le_trans h hrs
  closed _ _ h := le_of_forall_gt_imp_ge_of_dense h
  zero := (norm_zero).le
  add _ _ _ _ hx hy := (norm_add_le ..).trans (add_le_add hx hy)
  smul a x _ hx := (norm_smul a x).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- Precomposition; use `pullOn` if the map is only partially linear. -/
def pull (p : Gauge F) (f : E → F) : Gauge E := ⟨fun x r => p (f x) r⟩

/-- Precomposition on a domain. -/
def pullOn (p : Gauge F) (s : E → Prop) (f : E → F) : Gauge E :=
  ⟨fun x r => s x ∧ p (f x) r⟩

section Pull
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge F} {f : E → F}

theorem Valid.pull (hp : p.Valid)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ (a : ℝ) x, f (a • x) = a • f x) :
    (p.pull f).Valid where
  nonneg _ _ h := hp.nonneg h
  mono _ _ _ h := hp.mono h
  closed _ _ h := hp.closed h
  zero := by
    have h0 : f 0 = 0 := by simpa using hm 0 0
    change p (f 0) 0
    rw [h0]
    exact hp.zero
  add x y _ _ hx hy := show p (f (x + y)) _ from ha x y ▸ hp.add hx hy
  smul a x _ hx := show p (f (a • x)) _ from hm a x ▸ hp.smul a hx

theorem Valid.pullOn (hp : p.Valid) {s : E → Prop}
    (h0 : s 0)
    (sa : ∀ ⦃x y⦄, s x → s y → s (x + y))
    (sm : ∀ (a : ℝ) ⦃x⦄, s x → s (a • x))
    (ha : ∀ ⦃x y⦄, s x → s y → f (x + y) = f x + f y)
    (hm : ∀ (a : ℝ) ⦃x⦄, s x → f (a • x) = a • f x) :
    (p.pullOn s f).Valid where
  nonneg _ _ h := hp.nonneg h.2
  mono _ _ _ h hrs := ⟨h.1, hp.mono h.2 hrs⟩
  closed _ r h := ⟨(h _ (lt_add_one r)).1, hp.closed fun t ht => (h t ht).2⟩
  zero := ⟨h0, by
    have h : f 0 = 0 := by simpa using hm 0 h0
    rw [h]
    exact hp.zero⟩
  add _ _ _ _ hx hy := ⟨sa hx.1 hy.1, ha hx.1 hy.1 ▸ hp.add hx.2 hy.2⟩
  smul a _ _ hx := ⟨sm a hx.1, hm a hx.1 ▸ hp.smul a hx.2⟩

end Pull

variable {ι : Sort*}

/-- Supremum of gauges. -/
def all (p : ι → Gauge E) : Gauge E :=
  ⟨fun x r => 0 ≤ r ∧ ∀ i, p i x r⟩

theorem all_valid [AddCommGroup E] [Module ℝ E] {p : ι → Gauge E}
    (hp : ∀ i, (p i).Valid) : (all p).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h hrs := ⟨h.1.trans hrs, fun i => (hp i).mono (h.2 i) hrs⟩
  closed _ _ h := ⟨le_of_forall_gt_imp_ge_of_dense fun r hr => (h r hr).1,
    fun i => (hp i).closed fun r hr => (h r hr).2 i⟩
  zero := ⟨le_refl _, fun i => (hp i).zero⟩
  add _ _ _ _ hx hy := ⟨add_nonneg hx.1 hy.1, fun i => (hp i).add (hx.2 i) (hy.2 i)⟩
  smul a _ _ hx := ⟨mul_nonneg (abs_nonneg _) hx.1, fun i => (hp i).smul a (hx.2 i)⟩

/-- Binary max. -/
def both (p q : Gauge E) : Gauge E := ⟨fun x r => p x r ∧ q x r⟩

theorem Valid.both [AddCommGroup E] [Module ℝ E] {p q : Gauge E}
    (hp : p.Valid) (hq : q.Valid) : (p.both q).Valid where
  nonneg _ _ h := hp.nonneg h.1
  mono _ _ _ h hrs := ⟨hp.mono h.1 hrs, hq.mono h.2 hrs⟩
  closed _ _ h := ⟨hp.closed fun r hr => (h r hr).1, hq.closed fun r hr => (h r hr).2⟩
  zero := ⟨hp.zero, hq.zero⟩
  add _ _ _ _ hx hy := ⟨hp.add hx.1 hy.1, hq.add hx.2 hy.2⟩
  smul a _ _ hx := ⟨hp.smul a hx.1, hq.smul a hx.2⟩

/-- Product (max). -/
def prod (p : Gauge E) (q : Gauge F) : Gauge (E × F) :=
  (p.pull Prod.fst).both (q.pull Prod.snd)

theorem Valid.prod [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} (hp : p.Valid) (hq : q.Valid) : (p.prod q).Valid :=
  Valid.both (hp.pull (fun _ _ => rfl) (fun _ _ => rfl))
    (hq.pull (fun _ _ => rfl) (fun _ _ => rfl))

/-- Function space (sup). -/
def pi {ι : Type*} {V : ι → Type*} (p : ∀ i, Gauge (V i)) : Gauge (∀ i, V i) :=
  all fun i => (p i).pull (fun f => f i)

theorem pi_valid {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {p : ∀ i, Gauge (V i)} (hp : ∀ i, (p i).Valid) : (pi p).Valid :=
  all_valid fun i => (hp i).pull (fun _ _ => rfl) (fun _ _ => rfl)

/-- Pushforward (quotient gauge). -/
def push (p : Gauge E) (f : E → F) : Gauge F :=
  ⟨fun y r => ∀ s > r, ∃ x, f x = y ∧ p x s⟩

section Push
variable [AddCommGroup E] [Module ℝ E]

theorem Valid.push_apply {p : Gauge E} (hp : p.Valid) (f : E → F)
    {x : E} {r : ℝ} (hx : p x r) : p.push f (f x) r :=
  fun _ hs => ⟨x, rfl, hp.mono hx hs.le⟩

theorem Valid.push [AddCommGroup F] [Module ℝ F] {p : Gauge E} (hp : p.Valid) {f : E → F}
    (ha : ∀ ⦃x y⦄, p.mem x → p.mem y → f (x + y) = f x + f y)
    (hm : ∀ (a : ℝ) ⦃x⦄, p.mem x → f (a • x) = a • f x) :
    (p.push f).Valid where
  nonneg _ _ h := le_of_forall_gt_imp_ge_of_dense fun s hs =>
    let ⟨_, _, hx⟩ := h s hs
    hp.nonneg hx
  mono _ _ _ h hrs _ ht := h _ (hrs.trans_lt ht)
  closed _ _ h _ ht :=
    let ⟨s, hrs, hst⟩ := exists_between ht
    h s hrs _ hst
  zero := by
    have h0 : f 0 = 0 := by simpa using hm 0 hp.zero_mem
    rw [← h0]
    exact hp.push_apply f hp.zero
  add x y r s hx' hy' t ht := by
    obtain ⟨r', hr, ht⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
    have hs : s < t - r' := lt_sub_comm.mp ht
    obtain ⟨x, rfl, hx⟩ := hx' _ hr
    obtain ⟨y, rfl, hy⟩ := hy' _ hs
    exact ⟨x + y, ha ⟨_, hx⟩ ⟨_, hy⟩, by simpa using hp.add hx hy⟩
  smul a x r hx' s hs := by
    obtain ⟨t, ht, hts⟩ : ∃ t > r, |a| * t ≤ s := by
      obtain rfl | ha := eq_or_ne a 0
      · exact ⟨_, lt_add_one _, by simpa using hs.le⟩
      · have h := abs_pos.mpr ha
        exact ⟨s / |a|, (lt_div_iff₀' h).mpr hs, (mul_div_cancel₀ s h.ne').le⟩
    obtain ⟨x, rfl, hx⟩ := hx' _ ht
    exact ⟨a • x, hm a ⟨_, hx⟩, hp.mono (hp.smul a hx) hts⟩

end Push

/-! ## Operator bounds -/

/-- Operator gauge, using just the bound, not imposing linearity. -/
def op (p : Gauge E) (q : Gauge F) : Gauge (E → F) :=
  ⟨fun f r => 0 ≤ r ∧ ∀ ⦃x s⦄, p x s → q (f x) (r * s)⟩

variable {p : Gauge E} {q : Gauge F}

theorem op_comp {G : Type*} {t : Gauge G} {f : E → F} {g : F → G} {r s : ℝ}
    (hg : q.op t g s) (hf : p.op q f r) : p.op t (g ∘ f) (s * r) :=
  ⟨mul_nonneg hg.1 hf.1, fun _ _ hx => by rw [mul_assoc]; exact hg.2 (hf.2 hx)⟩

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem Valid.op (hp : p.Valid) (hq : q.Valid) : (p.op q).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h hrs := ⟨h.1.trans hrs, fun _ _ hx =>
    hq.mono (h.2 hx) (mul_le_mul_of_nonneg_right hrs (hp.nonneg hx))⟩
  zero := ⟨le_rfl, fun _ _ _ => by rw [zero_mul]; exact hq.zero⟩
  add _ _ _ _ hf hg := ⟨add_nonneg hf.1 hg.1, fun _ _ hx =>
    by rw [add_mul]; exact hq.add (hf.2 hx) (hg.2 hx)⟩
  smul a _ _ h := ⟨mul_nonneg (abs_nonneg _) h.1, fun _ _ hx =>
    by rw [mul_assoc]; exact hq.smul a (h.2 hx)⟩
  closed f r h := by
    refine ⟨le_of_forall_gt_imp_ge_of_dense (fun s hs => (h s hs).1), ?_⟩
    intro x s hx
    rcases (hp.nonneg hx).eq_or_lt with h0 | hs
    · simpa only [← h0, mul_zero] using (h _ (lt_add_one r)).2 hx
    refine hq.closed fun t ht => ?_
    simpa only [div_mul_cancel₀ t hs.ne'] using (h (t / s) ((lt_div_iff₀ hs).mpr ht)).2 hx

theorem op_of_unit (hp : p.Valid) (hq : q.Valid) {f : E → F}
    (hf : ∀ (a : ℝ) ⦃x⦄, p.mem x → f (a • x) = a • f x)
    {r : ℝ} (h : ∀ ⦃x⦄, p x 1 → q (f x) r) :
    p.op q f r := by
  refine ⟨hq.nonneg (h (hp.zero_of_nonneg zero_le_one)), ?_⟩
  intro x s hx
  have ht (t : ℝ) (hs : s ≤ t) (ht : 0 < t) : q (f x) (r * t) := by
    have hx' := hp.smul t⁻¹ (hp.mono hx hs)
    rw [abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne'] at hx'
    have hy := hq.smul t (h hx')
    rwa [hf _ ⟨_, hx⟩, smul_inv_smul₀ ht.ne', abs_of_pos ht, mul_comm] at hy
  rcases (hp.nonneg hx).eq_or_lt with hs | hs
  · refine hq.closed fun t ht' => ?_
    obtain hr | hr := (hq.nonneg (h (hp.zero_of_nonneg zero_le_one))).eq_or_lt
    · exact hq.mono (ht 1 (hs ▸ zero_le_one) zero_lt_one) (by simpa [← hr] using ht'.le)
    · have hts := (lt_div_iff₀' hr).mpr ht'
      simpa only [mul_div_cancel₀ t hr.ne'] using ht _ hts.le ((hp.nonneg hx).trans_lt hts)
  · exact ht _ le_rfl hs

end Gauge
end

/-! ## Convergence and the space of a gauge -/

section
namespace Gauge

open Filter Topology

variable {E F : Type*}

/-- Convergence in the gauge (requires finite differences eventually). -/
def Tendsto [Sub E] (p : Gauge E) {ι : Type*} (f : ι → E) (l : Filter ι) (x : E) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, p (f i - x) ε

/-- Zero ball is trivial. -/
def Separated [Zero E] (p : Gauge E) : Prop := ∀ ⦃x⦄, p x 0 → x = 0

/-- Completeness of the finite part. -/
def Complete [Sub E] (p : Gauge E) : Prop :=
  ∀ f : ℕ → E, (∀ n, p.mem (f n)) → (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, p (f i - f j) ε) →
    ∃ x, p.mem x ∧ p.Tendsto f atTop x

variable [AddCommGroup E] [Module ℝ E] {p : Gauge E}

namespace Valid

def dom (hp : p.Valid) : Submodule ℝ E where
  carrier := {x | p.mem x}
  zero_mem' := hp.zero_mem
  add_mem' := hp.add_mem
  smul_mem' _ _ hx := hp.smul_mem _ hx

/-- Space of the gauge. -/
def Space (hp : p.Valid) : Type _ := hp.dom

namespace Space

variable {hp : p.Valid}

def val (x : hp.Space) : E := x.1

theorem mem (x : hp.Space) : p.mem x.val := x.2

@[ext] theorem ext {x y : hp.Space} (h : x.val = y.val) : x = y :=
  Subtype.ext h

instance : SeminormedAddCommGroup hp.Space := by
  letI : AddCommGroup hp.Space := inferInstanceAs (AddCommGroup hp.dom)
  exact AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun x => p.norm x.val
      map_zero' := hp.norm_zero
      add_le' := fun x y => hp.norm_add_le x.mem y.mem
      neg' := fun x => hp.norm_neg x.mem }

instance : NormedSpace ℝ hp.Space where
  toModule := inferInstanceAs (Module ℝ hp.dom)
  norm_smul_le a x := (hp.norm_smul a x.mem).le

@[simp] theorem val_zero : (0 : hp.Space).val = 0 := rfl
@[simp] theorem val_add (x y : hp.Space) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : hp.Space) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : hp.Space) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul (a : ℝ) (x : hp.Space) : (a • x).val = a • x.val := rfl

theorem norm_eq (x : hp.Space) : ‖x‖ = p.norm x.val := rfl

theorem ball (x : hp.Space) : p x.val ‖x‖ := hp.self x.mem

theorem ball_iff {x : hp.Space} {r : ℝ} : p x.val r ↔ ‖x‖ ≤ r :=
  ⟨hp.norm_le, hp.mono x.ball⟩

end Space

variable (hp : p.Valid)

abbrev normed (h : p.Separated) : NormedAddCommGroup hp.Space :=
  NormedAddCommGroup.ofSeparation fun x hx =>
    Space.ext (h (hp.mono x.ball hx.le))

private theorem dist_iff {x y : hp.Space} {r : ℝ} :
    dist x y ≤ r ↔ p (x.val - y.val) r := by
  rw [dist_eq_norm]
  exact Space.ball_iff.symm

theorem tendsto_iff {ι : Type*} {f : ι → hp.Space} {l : Filter ι} {x : hp.Space} :
    Filter.Tendsto f l (𝓝 x) ↔ p.Tendsto (fun i => (f i).val) l x.val := by
  rw [Metric.tendsto_nhds]
  constructor
  · exact fun h ε hε => (h ε hε).mono fun _ hi => (hp.dist_iff).mp hi.le
  · exact fun h ε hε => (h _ (half_pos hε)).mono fun _ hi =>
      ((hp.dist_iff).mpr hi).trans_lt (half_lt_self hε)

theorem completeSpace (hc : p.Complete) : CompleteSpace hp.Space := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  obtain ⟨x, hx, ht⟩ := hc (fun i => (f i).val) (fun i => (f i).mem) (fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    exact ⟨N, fun i hi j hj => hp.dist_iff.mp (hN i hi j hj).le⟩)
  exact ⟨⟨x, hx⟩, hp.tendsto_iff.mpr ht⟩

theorem complete_iff : p.Complete ↔ CompleteSpace hp.Space := by
  refine ⟨hp.completeSpace, fun hc f hf h => ?_⟩
  let g : ℕ → hp.Space := fun i => ⟨f i, hf i⟩
  have hg : CauchySeq g := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := h _ (half_pos hε)
    exact ⟨N, fun i hi j hj =>
      ((hp.dist_iff (x := g i) (y := g j)).mpr (hN i hi j hj)).trans_lt (half_lt_self hε)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hg
  exact ⟨_, x.mem, hp.tendsto_iff.mp hx⟩

include hp

/-- Completeness from compact balls in some ambient topology. -/
theorem complete_of_compact [TopologicalSpace E] [ContinuousSub E] [T2Space E]
    (hc : ∀ r, IsCompact {x | p x r}) : p.Complete := by
  intro f hf h
  obtain ⟨N, hN⟩ := h 1 zero_lt_one
  obtain ⟨r, hr⟩ := hf N
  have ht : ∀ᶠ i in atTop, p (f i) (1 + r) :=
    (eventually_ge_atTop N).mono fun i hi => by
      simpa using hp.add (hN i hi _ le_rfl) hr
  obtain ⟨x, hx, hx'⟩ :=
    (hc _).exists_mapClusterPt_of_frequently (f := f) ht.frequently
  refine ⟨x, ⟨_, hx⟩, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := h ε hε
  refine (eventually_ge_atTop M).mono fun i hi => ?_
  by_contra hxi
  have hh : ∀ᶠ y in 𝓝 x, ¬ p (f i - y) ε :=
    ((hc ε).isClosed.preimage (continuous_const.sub continuous_id)).isOpen_compl.mem_nhds hxi
  exact (hx'.frequently hh) ((eventually_ge_atTop M).mono fun j hj hn => hn (hM _ hi _ hj))

variable {ι : Type*} {f : ι → E} {l : Filter ι} {x y : E}

theorem ball_of_tendsto [l.NeBot] (h : p.Tendsto f l x) {r : ℝ}
    (hr : ∀ᶠ i in l, p (f i) r) : p x r := by
  refine hp.closed fun s hs => ?_
  obtain ⟨i, hi, hi'⟩ := (hr.and (h (s - r) (sub_pos.mpr hs))).exists
  simpa using hp.sub hi hi'

theorem tendsto_unique [l.NeBot] (hx : p.Tendsto f l x) (hy : p.Tendsto f l y) :
    p (x - y) 0 := by
  refine hp.closed fun s hs => ?_
  obtain ⟨i, hi, hi'⟩ := ((hx _ (half_pos hs)).and (hy _ (half_pos hs))).exists
  simpa using hp.sub hi' hi

/-- Contraction mapping theorem, without separatedness. -/
theorem contraction (hc : p.Complete) {g : E → E} {c R : ℝ}
    (h0 : 0 ≤ c) (h1 : c < 1)
    (hR : p (g 0) ((1 - c) * R))
    (hg : ∀ ⦃x y r⦄, p x R → p y R → p (x - y) r → p (g x - g y) (c * r)) :
    ∃ x, p x R ∧ p (x - g x) 0 := by
  have hz : p 0 R := hp.zero_of_nonneg <|
    nonneg_of_mul_nonneg_right (hp.nonneg hR) (sub_pos.mpr h1)
  let s (i : ℕ) := g^[i] 0
  have hs (i) : s (i+1) = g (s i) := Function.iterate_succ_apply' ..
  have hb (i) : p (s i) R := by
    induction i with
    | zero => exact hz
    | succ i hi =>
      have := hg hi hz (show p (s i - 0) R by rwa [sub_zero])
      rw [hs]
      simpa [sub_mul] using hp.add this hR
  have hd (k i j) : p (s (i+k) - s (j+k)) (c ^ k * (R + R)) := by
    induction k with
    | zero => simpa using hp.sub (hb i) (hb j)
    | succ k hk =>
      rw [← add_assoc, ← add_assoc, hs, hs, pow_succ', mul_assoc]
      exact hg (hb _) (hb _) hk
  obtain ⟨x, _, hx⟩ := hc s (fun i => ⟨_, hb i⟩) (fun ε hε => by
    have : Filter.Tendsto (fun k => c ^ k * (R + R)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (R+R)
    obtain ⟨k, hk⟩ := (this.eventually (gt_mem_nhds hε)).exists
    refine ⟨k, fun i hi j hj => hp.mono ?_ hk.le⟩
    simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hd k (i-k) (j-k))
  have hx' := hp.ball_of_tendsto hx (Eventually.of_forall hb)
  have hxt : p.Tendsto (fun i => s (i+1)) atTop x :=
    fun ε hε => (tendsto_add_atTop_nat 1).eventually (hx ε hε)
  refine ⟨x, hx', hp.tendsto_unique hxt ?_⟩
  intro ε hε
  filter_upwards [hx ε hε] with i hi
  rw [hs]
  exact hp.mono (hg (hb _) hx' hi) (mul_le_of_le_one_left hε.le h1.le)

end Valid
end Gauge
end

/-! ## Finite square-sums -/

namespace Gauge

variable {ι E : Type*}

/-- Square-sum of gauges (ℓ²). -/
def sumSq (p : ι → Gauge E) (s : Finset ι) : Gauge E :=
  ⟨fun x r => 0 ≤ r ∧ (∀ i ∈ s, (p i).mem x) ∧ ∑ i ∈ s, ((p i).norm x)^2 ≤ r^2⟩

variable {p : ι → Gauge E} {s : Finset ι} {x : E} {r : ℝ}

theorem sumSq_iff : sumSq p s x r ↔
    (∀ i ∈ s, (p i).mem x) ∧ √(∑ i ∈ s, ((p i).norm x)^2) ≤ r := by
  rw [Real.sqrt_le_iff, and_left_comm]
  rfl

theorem sumSq_mem : (sumSq p s).mem x ↔ ∀ i ∈ s, (p i).mem x :=
  ⟨fun ⟨_, h⟩ => h.2.1, fun h => ⟨_, sumSq_iff.mpr ⟨h, le_refl _⟩⟩⟩

variable [AddCommGroup E] [Module ℝ E]

theorem sumSq_of_bounds (hp : ∀ i ∈ s, (p i).Valid) (hr : 0 ≤ r)
    (a : ι → ℝ) (ha : ∀ i ∈ s, p i x (a i)) (hs : ∑ i ∈ s, (a i)^2 ≤ r^2) :
    sumSq p s x r :=
  ⟨hr, fun i hi => ⟨_, ha i hi⟩, le_trans (Finset.sum_le_sum fun i hi =>
    pow_le_pow_left₀ ((hp i hi).norm_nonneg _) ((hp i hi).norm_le (ha i hi)) _) hs⟩

theorem of_sumSq {i : ι} (hi : i ∈ s) (hp : (p i).Valid) (h : sumSq p s x r) : p i x r :=
  hp.mono (hp.self (h.2.1 i hi)) ((sq_le_sq₀ (hp.norm_nonneg _) h.1).mp <|
    le_trans (Finset.single_le_sum (f := fun i => ((p i).norm x)^2)
      (fun _ _ => sq_nonneg _) hi) h.2.2)

private theorem add_sq_sum {a b : ι → ℝ} {t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : ∑ i ∈ s, (a i)^2 ≤ r^2) (hb : ∑ i ∈ s, (b i)^2 ≤ t^2) :
    ∑ i ∈ s, (a i + b i)^2 ≤ (r + t)^2 := by
  have hc : ∑ i ∈ s, a i * b i ≤ r * t := by
    apply le_of_sq_le_sq _ (mul_nonneg hr ht)
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans
      (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hc zero_le_two)) hb

theorem sumSq_valid (hp : ∀ i ∈ s, (p i).Valid) : (sumSq p s).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h hr := ⟨h.1.trans hr, h.2.1, h.2.2.trans (pow_le_pow_left₀ h.1 hr _)⟩
  closed _ _ h := sumSq_iff.mpr ⟨(h _ (lt_add_one _)).2.1,
    le_of_forall_gt_imp_ge_of_dense fun _ ht => (sumSq_iff.mp (h _ ht)).2⟩
  zero := sumSq_of_bounds hp le_rfl (fun _ => 0) (fun i hi => (hp i hi).zero) (by simp)
  add x y _ _ hx hy := sumSq_of_bounds hp (add_nonneg hx.1 hy.1)
    (fun i => (p i).norm x + (p i).norm y)
    (fun i hi => (hp i hi).add ((hp i hi).self (hx.2.1 i hi)) ((hp i hi).self (hy.2.1 i hi)))
    (add_sq_sum hx.1 hy.1 hx.2.2 hy.2.2)
  smul c x _ hx := sumSq_of_bounds hp (mul_nonneg (abs_nonneg _) hx.1)
    (fun i => |c| * (p i).norm x)
    (fun i hi => (hp i hi).smul c ((hp i hi).self (hx.2.1 i hi)))
    (by simp only [mul_pow, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg _))

theorem sumSq_norm (hp : ∀ i ∈ s, (p i).Valid) (hx : ∀ i ∈ s, (p i).mem x) :
    (sumSq p s).norm x = √(∑ i ∈ s, ((p i).norm x)^2) :=
  le_antisymm ((sumSq_valid hp).norm_le (sumSq_iff.mpr ⟨hx, le_rfl⟩))
    (sumSq_iff.mp ((sumSq_valid hp).self (sumSq_mem.mpr hx))).2

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
