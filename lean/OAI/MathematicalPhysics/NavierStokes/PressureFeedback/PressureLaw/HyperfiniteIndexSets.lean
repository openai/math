module

public import OAI.Analysis.AsymptoticField.StepCount
public import OAI.Analysis.AsymptoticField.ISum
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.KSet

/-!
# Index sets (typed hyperfinite ranges)

Each Index type is a relabeling of a nonempty hyperfinite range. Products
and disjoint unions come automatically reindexed in lex/sum order. This
lets us structure hyperfinite packages, networks and sums throughout the
pressure construction, while keeping all the needed variation hypotheses
explicit:

* `Varies` for coefficients, points etc: nearly internal on the range.
* `Change` for reindexing maps.
* `Select` for discrete choices, enabling case splits.
* `Store` for families of fields: regular in joint parameters (the family
  is given on a common chart; index dimension can be made open by working
  on a tube around the range).

Here basic definitions and API, especially branching and reindexing.
In `PressureLaw.IndexSetSummation`, tube calculus, stores, summation, commuting additive
operators.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- An enumeration by a nonempty hyperinteger range. -/
class Index (ι : Type) where
  count : StepCount
  encode : ι → 𝓡
  decode : 𝓡 → ι
  mem : ∀ i, encode i ∈ count.idx
  decode_encode : ∀ i, decode (encode i) = i
  encode_decode : ∀ x ∈ count.idx, encode (decode x) = x

attribute [simp] Index.decode_encode
open Index

variable {ι κ : Type} [Index ι] [Index κ]

section Parameter

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]

/-- Total over an index type, intended for use on varying data. -/
def total [NormedAddCommGroup E] (f : ι → E) : E :=
  (count ι).sum fun i => f (decode i)

/-- Nearly-internal after enumeration. -/
def Varies (f : ι → E) : Prop :=
  NearlyInternalOn (fun i => f (decode i)) (count ι).idx

/-- Prescription of standard discrete choices, varying jointly over an index. -/
def Select {A : Type} (f : ι → A) : Prop :=
  letI := Model.discrete A
  Varies f

/-- An index map preserving joint near-internality. -/
def Change (f : ι → κ) : Prop :=
  Varies fun i => encode (f i)

end Parameter

namespace Index

/-- Tube of little intervals about the integer indices. -/
def tube (ι : Type) [Index ι] : Set 𝓡 :=
  {x | ∃ y ∈ (count ι).idx, |x - y| < 1 / 4}

/-- Reading on the tube. -/
def tick (x : 𝓡) : ι := decode (cfloor (x + 1 / 2))

theorem near_mem {x y : 𝓡} (h : |x - y| < 1 / 4) :
    x + 1 / 2 ∈ Ioo y (y + 1) := by
  have k : |x - y| < 1 / 2 := h.trans (by norm_num)
  refine ⟨sub_lt_iff_lt_add'.mp ?_, ?_⟩
  · rw [← neg_sub]
    exact (neg_le_abs _).trans_lt k
  · exact (add_lt_add_left (sub_lt_iff_lt_add'.mp (abs_lt.mp k).2) _).trans_eq
      (by rw [add_assoc, add_halves])

theorem floor_near {x y : 𝓡} (hy : y ∈ cInt) (h : |x - y| < 1 / 4) :
    cfloor (x + 1 / 2) = y :=
  cfloor_eq_of_Ico hy (Ioo_subset_Ico_self (near_mem h))

theorem idx_tube : (count ι).idx ⊆ tube ι :=
  fun x hx => ⟨x, hx, by norm_num⟩

theorem mem_tube (i : ι) : encode i ∈ tube ι := idx_tube (mem i)

@[simp] theorem tick_encode (i : ι) : tick (encode i) = i := by
  rw [tick, floor_near (mem i).1 (by norm_num), decode_encode]

theorem isOpen_tube : IsOpen (tube ι) := by
  refine isOpen_iff_forall_mem_open.mpr fun x ⟨y, hy, g⟩ => ?_
  refine ⟨_, fun z hz => ⟨y, hy, hz⟩, isOpen_lt (continuous_abs.comp (continuous_id.sub
    continuous_const)) continuous_const, g⟩

end Index

section
variable {X E : Type} {X₀ E₀ : ℕ → Type} [Model X X₀] [Model E E₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- A jointly regular family of fields. -/
def Store (U : Set X) (f : ι → X → E) : Prop :=
  RegularOn (fun p : 𝓡 × X => f (tick p.1) p.2) (tube ι ×ˢ U)

namespace Store
variable {U : Set X} {f : ι → X → E}

theorem joint (h : Store U f) :
    RegularOn (fun p : 𝓡 × X => f (tick p.1) p.2) (tube ι ×ˢ U) := h

theorem slice (h : Store U f) (i : ι) : RegularOn (f i) U := by
  simpa using h.joint.comp ((RegularOn.const _).prod RegularOn.id) (fun _ hx => ⟨mem_tube i, hx⟩)

end Store

end

/-! ## Constructors -/

namespace Index

/-- Cardinality in 𝓡. -/
abbrev size (ι : Type) [Index ι] : 𝓡 := (count ι).n

/-- The index type of a hyperfinite count. -/
def Range (n : StepCount) : Type := n.idx

open Classical in
instance instRange (n : StepCount) : Index (Range n) where
  count := n
  encode i := i.1
  decode x := if hx : x ∈ n.idx then ⟨x, hx⟩ else ⟨0, n.zero_idx⟩
  mem i := i.2
  decode_encode i := by erw [dite_eq_left i.2]; rfl
  encode_decode x hx := by erw [dite_eq_left hx]

instance instUnit : Index Unit where
  count := ⟨1, one_mem _, le_rfl⟩
  encode _ := 0
  decode _ := ()
  mem _ := StepCount.zero_idx _
  decode_encode _ := rfl
  encode_decode _ h := le_antisymm h.2.1 (h.2.2.trans (sub_self 1).le)

private theorem unpack (i : ι) (j : κ) :
    iquot (encode i * size κ + encode j) (size κ) = encode i ∧
      irem (encode i * size κ + encode j) (size κ) = encode j :=
  iquot_irem_mul_add _ (mem i).1 (mem j)

/-- Lexicographic products. -/
instance instProd : Index (ι × κ) where
  count := (count ι).prod (count κ)
  encode x := encode x.1 * size κ + encode x.2
  decode x := (decode (iquot x (size κ)), decode (irem x (size κ)))
  mem x := mem_irange_mul_add (count κ).int (mem x.1) (mem x.2)
  decode_encode x := by
    obtain ⟨h, g⟩ := unpack x.1 x.2
    simp only [h, g, decode_encode]
  encode_decode y hy := by
    obtain ⟨h, g⟩ := (count ι).decode (count κ) hy
    rw [encode_decode, encode_decode, iquot_mul_add_irem]
    · exact g
    · exact h

theorem less (i : ι) : encode i < size ι := (count ι).lt (mem i)

/-- Disjoint unions, left before right. -/
instance instSum : Index (ι ⊕ κ) where
  count := ⟨size ι + size κ, add_mem (count ι).int (count κ).int,
    (count ι).one.trans (le_add_of_nonneg_right (count κ).pos.le)⟩
  encode := Sum.elim encode (fun i => size ι + encode i)
  decode x := if x < size ι then .inl (decode x) else .inr (decode (x - size ι))
  mem
    | .inl i => ⟨(mem i).1, (mem i).2.1, (mem i).2.2.trans
        (sub_le_sub (le_add_of_nonneg_right (count κ).pos.le) le_rfl)⟩
    | .inr i => ⟨add_mem (count ι).int (mem i).1,
        add_nonneg (count ι).pos.le (mem i).2.1,
        (add_le_add (le_refl (size ι)) (mem i).2.2).trans (add_sub_assoc ..).symm.le⟩
  decode_encode
    | .inl i => by rw [Sum.elim_inl, ite_eq_left (less i), decode_encode]
    | .inr i => by
        rw [Sum.elim_inr, ite_eq_right, add_sub_cancel_left, decode_encode]
        exact not_lt.mpr (le_add_of_nonneg_right (mem i).2.1)
  encode_decode x hx := by
    split
    · next h =>
      exact encode_decode _ ⟨hx.1, hx.2.1, le_sub_iff_add_le.mpr
        ((cInt_succ_le_iff hx.1 (count ι).int).mpr h)⟩
    · next h =>
      rw [Sum.elim_inr, encode_decode, add_sub_cancel]
      exact ⟨sub_mem hx.1 (count ι).int, sub_nonneg.mpr (not_lt.mp h),
        sub_le_iff_le_add'.mpr (hx.2.2.trans (add_sub_assoc ..).le)⟩

open Classical in
instance instFin {n : ℕ} [NeZero n] : Index (Fin n) where
  count := ⟨n, natCast_mem _ _, by exact_mod_cast NeZero.one_le⟩
  encode i := i.val
  decode := Function.invFun (fun i : Fin n => (↑i.val : 𝓡))
  mem i := ⟨natCast_mem _ _, by positivity, le_sub_iff_add_le.mpr <| by
    change _ ≤ (n : 𝓡)
    exact_mod_cast i.isLt⟩
  decode_encode := Function.leftInverse_invFun fun _ _ h => Fin.ext (Nat.cast_injective h)
  encode_decode x hx := Function.invFun_eq <|
    cInt_fin hx.1 hx.2.1 (hx.2.2.trans_lt (sub_one_lt _))

end Index

/-! ## Basic maps -/

variable {σ : Type} [Index σ]
variable {E F : Type} {E₀ F₀ : ℕ → Type} [Model E E₀] [Model F F₀]
variable {A B : Type}

namespace Index

theorem inj : Function.Injective (encode (ι := ι)) :=
  Function.LeftInverse.injective decode_encode

theorem integer (i : ι) : encode i ∈ cInt := (mem i).1

theorem nonempty : Nonempty ι := ⟨decode 0⟩

theorem idx_zero : 0 ∈ (count ι).idx := (count ι).zero_idx

theorem idx_kSet : KSet (count ι).idx := kSet_irange

theorem encode_prod (i : ι) (j : κ) :
    encode (i, j) = encode i * size κ + encode j := rfl

theorem prod_fst (p : ι × κ) :
    encode p.1 = iquot (encode p) (size κ) :=
  (unpack p.1 p.2).1.symm

theorem prod_snd (p : ι × κ) :
    encode p.2 = irem (encode p) (size κ) :=
  (unpack p.1 p.2).2.symm

theorem encode_inl (i : ι) : encode (Sum.inl i : ι ⊕ κ) = encode i := rfl

theorem encode_inr (j : κ) : encode (Sum.inr j : ι ⊕ κ) = size ι + encode j := rfl

theorem size_prod : size (ι × κ) = size ι * size κ := rfl

theorem size_sum : size (ι ⊕ κ) = size ι + size κ := rfl

theorem size_fin (n : ℕ) [NeZero n] : size (Fin n) = n := rfl

theorem size_unit : size Unit = 1 := rfl

end Index

namespace Varies

variable {f : ι → E}

theorem const (e : E) : Varies (fun _ : ι => e) := NearlyInternalOn.const _

theorem ni (hf : Varies f) : NearlyInternalOn (fun x => f (decode x)) (count ι).idx := hf

theorem joint {s : Set F} {g : F → ι} (hf : Varies f)
    (hg : NearlyInternalOn (fun x => encode (g x)) s) :
    NearlyInternalOn (fun x => f (g x)) s := by
  simpa using hf.ni.comp hg (fun x _ => mem (g x))

theorem pull {u : κ → ι} (hf : Varies f) (hu : Change u) : Varies (fun i => f (u i)) :=
  hf.joint hu

theorem comp {g : E → F} {s : Set E} (hf : Varies f) (hg : NearlyInternalOn g s) (h : ∀ i, f i ∈ s) :
    Varies (fun i => g (f i)) := hg.comp hf (fun _ _ => h _)

theorem prod {g : ι → F} (hf : Varies f) (hg : Varies g) : Varies (fun i => (f i, g i)) :=
  hf.ni.prod hg

theorem fst {g : ι → E × F} (hg : Varies g) : Varies (fun i => (g i).1) := hg.ni.fst

theorem snd {g : ι → E × F} (hg : Varies g) : Varies (fun i => (g i).2) := hg.ni.snd

theorem encode : Varies (Index.encode (ι := ι)) :=
    NearlyInternalOn.id.congr (fun x hx => encode_decode x hx)

end Varies

namespace Change

theorem const (j : κ) : Change (fun _ : ι => j) := Varies.const _

theorem varies {u : ι → κ} (hu : Change u) : Varies (fun i => encode (u i)) := hu

theorem id : Change (fun i : ι => i) := Varies.encode

theorem comp {u : κ → σ} {v : ι → κ} (hu : Change u) (hv : Change v) :
    Change (fun i => u (v i)) := hu.varies.pull hv

theorem prod {u : ι → κ} {v : ι → σ} (hu : Change u) (hv : Change v) :
    Change (fun i => (u i, v i)) :=
  (hu.varies.ni.mul (NearlyInternalOn.const _)).add hv.varies.ni

theorem fst {u : ι → κ × σ} (hu : Change u) : Change (fun i => (u i).1) := by
  unfold Change Varies
  simp only [prod_fst]
  exact ((count κ).ni_left (count σ)).comp hu.varies.ni (fun _ _ => mem _)

theorem snd {u : ι → κ × σ} (hu : Change u) : Change (fun i => (u i).2) := by
  unfold Change Varies
  simp only [prod_snd]
  exact ((count κ).ni_right (count σ)).comp hu.varies.ni (fun _ _ => mem _)

theorem inl {u : ι → κ} (hu : Change u) : Change (fun i => Sum.inl (u i) : ι → κ ⊕ σ) := hu

theorem inr {u : ι → σ} (hu : Change u) : Change (fun i => Sum.inr (u i) : ι → κ ⊕ σ) :=
  (NearlyInternalOn.const _).add hu.varies.ni

theorem decode {f : ι → 𝓡} (hf : Varies f) (h : ∀ i, f i ∈ (count κ).idx) :
    Change (fun i => decode (f i) : ι → κ) :=
  hf.ni.congr (fun _ _ => encode_decode _ (h _))

end Change

/-! ## Branching -/

namespace Select

variable {d : ι → A}

theorem const (a : A) : Select (fun _ : ι => a) := by
  let := Model.discrete A
  exact Varies.const a

theorem pull {u : κ → ι} (hd : Select d) (hu : Change u) : Select (fun i => d (u i)) := by
  let := Model.discrete A
  exact Varies.pull hd hu

private theorem branch' (hg : Model.Germ E) (hd : Select d)
    {f : A → ι → E} (hf : ∀ a, Varies (f a)) : Varies (fun i => f (d i) i) :=
  NearlyInternalOn.discrete_cases (d := fun x => d (decode x)) hg hd fun a =>
    ((hf a).ni.mono (fun _ hx => hx.1)).congr fun x hx => by simp only [hx.2]

theorem select (hd : Select d) {e : A → ι → B} (he : ∀ a, Select (e a)) :
    Select (fun i => e (d i) i) := by
  let := Model.discrete B
  exact branch' (Model.Germ.discrete _) hd he

theorem map (hd : Select d) (f : A → B) : Select (fun i => f (d i)) :=
  hd.select (e := fun a _ => f a) fun _ => const _

theorem prod {e : ι → B} (hd : Select d) (he : Select e) :
    Select (fun i => (d i, e i)) :=
  hd.select (e := fun a i => (a, e i)) fun a => he.map (fun x => (a, x))

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Branch on a discrete choice. No uniformity is required between
branches; see also `finite`. -/
theorem branch (hd : Select d) {f : A → ι → E} (hf : ∀ a, Varies (f a)) :
    Varies (fun i => f (d i) i) := branch' .mv hd hf

theorem varies (hd : Select d) (f : A → E) : Varies (fun i => f (d i)) :=
  hd.branch (f := fun a _ => f a) fun _ => Varies.const _

theorem choice (hd : Select d) (u : A → κ) : Change (fun i => u (d i)) :=
  hd.varies (encode <| u ·)

/-- Although `Select` just asks for NI (in the discrete model), the
hyperfinite range forces the use of only standard finitely many choices:
mapping them into ℕ ⊂ 𝓡 in any way, a maximum must be attained. -/
theorem finite (hd : Select d) : (Set.range d).Finite := by
  by_contra h
  let seq := Set.Infinite.natEmbedding _ h
  let f (n) : A := seq n
  let g := Function.invFun f
  have hf : Function.Injective f := fun _ _ h => seq.injective (Subtype.ext h)
  obtain ⟨x, _, m⟩ := idx_kSet.exists_isMaxOn ⟨_, idx_zero⟩
    (hd.varies (fun x => g x : A → 𝓡)).ni
  let n := g (d (decode x))
  obtain ⟨i, h⟩ := (seq (n + 1)).2
  have e : g (d i) = n + 1 := h ▸ Function.leftInverse_invFun hf (n + 1)
  have t : (g (d i) : 𝓡) ≤ n := by simpa using m (mem i)
  rw [e] at t
  exact (Nat.cast_lt (α := 𝓡) |>.mpr n.lt_succ_self).not_ge t

end Select

section
variable {f g : ι → 𝓡} (hf : Varies f) (hg : Varies g)
  (h : ∀ i, f i ∈ cInt) (k : ∀ i, g i ∈ cInt)
include hf hg h k

theorem Varies.select_int_le : Select (fun i => f i ≤ g i) :=
  hf.ni.int_le hg.ni (fun _ _ => h _) (fun _ _ => k _)

theorem Varies.select_int_lt : Select (fun i => f i < g i) :=
  hf.ni.int_lt hg.ni (fun _ _ => h _) (fun _ _ => k _)

theorem Varies.select_int_eq : Select (fun i => f i = g i) :=
  hf.ni.int_eq hg.ni (fun _ _ => h _) (fun _ _ => k _)

end

theorem Change.select_eq {u v : ι → κ} (hu : Change u) (hv : Change v) :
    Select (fun i => u i = v i) := by
  simpa only [Index.inj.eq_iff] using hu.varies.select_int_eq hv.varies
    (fun _ => integer _) (fun _ => integer _)

namespace Select

variable {p : ι → Prop} [DecidablePred p]

private theorem iteGerm (hp : Select p) (h : Model.Germ E)
    {f g : ι → E} (hf : Varies f) (hg : Varies g) :
    Varies (fun i => if p i then f i else g i) :=
  NearlyInternalOn.ni_ite (p := fun x => p (decode x)) hp h
    (hf.ni.mono fun _ h => h.1) (hg.ni.mono fun _ h => h.1)

theorem ite {f g : ι → A} (hp : Select p) (hf : Select f) (hg : Select g) :
    Select (fun i => if p i then f i else g i) := by
  let := Model.discrete A
  exact hp.iteGerm (.discrete _) hf hg

theorem switch_ite {f g : ι → κ} (hp : Select p) (hf : Change f) (hg : Change g) :
    Change (fun i => if p i then f i else g i) := by
  unfold Change
  simpa only [apply_ite encode] using hp.iteGerm .mv hf.varies hg.varies

theorem branch_ite [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f g : ι → E} (hp : Select p) (hf : Varies f) (hg : Varies g) :
    Varies (fun i => if p i then f i else g i) := hp.iteGerm .mv hf hg

end Select

/-- Change maps to a standard finite index are themselves discrete choices.
Build a decoder by cases on equality tests. -/
theorem Change.select [Finite κ] {u : ι → κ} (hu : Change u) : Select u := by
  classical
  have goal (s : Finset κ) : ∃ f : ι → κ, Select f ∧ ∀ i, u i ∈ s → f i = u i := by
    induction s using Finset.induction with
    | empty => exact ⟨_, Select.const (Index.decode 0), by simp⟩
    | insert j _ _ ih =>
        obtain ⟨f, hf, g⟩ := ih
        refine ⟨_, (hu.select_eq (Change.const j)).ite (Select.const j) hf, fun i h => ?_⟩
        split
        · exact Eq.symm ‹_›
        · exact g i ((Finset.mem_insert.mp h).resolve_left ‹_›)
  let := Fintype.ofFinite κ
  obtain ⟨f, hf, h⟩ := goal Finset.univ
  exact (funext fun i => h i (Finset.mem_univ _)) ▸ hf

theorem varies_any [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    [Finite ι] (f : ι → E) : Varies f := Change.id.select.varies f

/-! ## Disjoint unions -/

theorem select_side : Select (fun i : ι ⊕ κ => i.isLeft = true) := by
  convert Varies.encode.select_int_le (Varies.const (count ι).last) (integer (ι := ι ⊕ κ))
    (fun _ => (count ι).last_mem.1) using 1
  funext i
  cases i with
  | inl i => exact propext (iff_of_true rfl (mem i).2.2)
  | inr j =>
      simp [encode_inr]
      exact (sub_one_lt _).trans_le (le_add_of_nonneg_right (mem j).2.1)

theorem change_left (d : ι) : Change (Sum.elim id (fun _ : κ => d)) := by
  unfold Change
  convert select_side.branch_ite (Varies.encode (ι := ι ⊕ κ)) (Varies.const (encode d)) using 1
  funext i; cases i <;> simp [encode_inl]

theorem change_right (d : κ) : Change (Sum.elim (fun _ : ι => d) id) := by
  unfold Change
  have h : Varies (fun i : ι ⊕ κ => encode i - size ι) :=
    Varies.encode.ni.sub (NearlyInternalOn.const _)
  convert select_side.branch_ite (Varies.const (encode d)) h using 1
  funext i; cases i <;> simp [encode_inr]

theorem Varies.sum_elim [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : ι → E} {g : κ → E} (hf : Varies f) (hg : Varies g) :
    Varies (Sum.elim f g) := by
  convert select_side.branch_ite (hf.pull (change_left (decode 0)))
    (hg.pull (change_right (decode 0))) using 1
  funext i; cases i <;> simp

theorem Select.sum_elim {f : ι → A} {g : κ → A} (hf : Select f) (hg : Select g) :
    Select (Sum.elim f g) := by
  convert select_side.ite (hf.pull (change_left (decode 0)))
    (hg.pull (change_right (decode 0))) using 1
  funext i; cases i <;> simp

theorem Change.sum_elim {f : ι → σ} {g : κ → σ} (hf : Change f) (hg : Change g) :
    Change (Sum.elim f g) := by
  unfold Change
  convert hf.varies.sum_elim hg.varies using 1
  funext i; cases i <;> rfl

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
