module

public import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.AsymptoticField.Growth


open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace ValuationHistory
open Set Filter Topology

variable [Scale]

/-- Càdlàg histories in a model space. Evaluation at a hyperreal makes
sense under the `ModelNorm` hypothesis. -/
def MCad (X : Type) {X₀ : ℕ → Type} [Model X X₀]
    [∀ i, NormedAddCommGroup (X₀ i)] :=
  DCol fun i => Cad (X₀ i)

abbrev DCad (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] :=
  MCad (DCol E)

abbrev CCad (E : Type) [NormedAddCommGroup E] := MCad (Col E)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [∀ i, NormedAddCommGroup (X₀ i)]

namespace MCad

instance : NormedAddCommGroup (MCad X) :=
  inferInstanceAs (NormedAddCommGroup (DCol _))

instance : Model (MCad X) (fun i => Cad (X₀ i)) :=
  inferInstanceAs (Model (DCol _) _)

instance : CompleteSpace (MCad X) := inferInstanceAs (CompleteSpace (DCol _))

instance : IsUltrametricDist (MCad X) := inferInstanceAs (IsUltrametricDist (DCol _))

instance [∀ i, NormedSpace ℝ (X₀ i)] : NormedSpace 𝓡 (MCad X) :=
  inferInstanceAs (NormedSpace 𝓡 (DCol _))

instance [∀ i, NormedSpace ℝ (X₀ i)] : ModelNorm (MCad X) (fun i => Cad (X₀ i)) :=
  ⟨⟨LinearIsometryEquiv.refl 𝓡 (MCad X), fun _ _ => Iff.rfl⟩⟩

/-- Evaluation. Uses classical epsilon; under ModelNorm the desired
value exists and is unique. -/
@[no_expose]
def apply [Nonempty X] (f : MCad X) (t : Hyper ℝ) : X :=
  Classical.epsilon fun x => Represents (fun i => reprSeq f i (t.seq i)) x

instance [Nonempty X] : CoeFun (MCad X) (fun _ => Hyper ℝ → X) :=
  ⟨apply⟩

end MCad

variable [∀ i, NormedSpace ℝ (X₀ i)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]
variable {f g : MCad X} {f₀ : ∀ i, Cad (X₀ i)} {t : Hyper ℝ}

omit [Scale] in
lemma Rep.hyper_eq_seq {α : Type} {a : Hyper α}
    {a₀ : RepresentativeSequence α} (h : Represents a₀ a) :
    Ev i, a₀ i = a.seq i := Hyper.mk_eq.mp (Eq.trans h a.mk_seq.symm)

/-- Sample a model history at a hypertime by evaluating representatives. -/
lemma Rep.atCad (hf : Represents f₀ f) {t₀ : RepresentativeSequence ℝ} (ht : Represents t₀ t) :
    Represents (fun i => f₀ i (t₀ i)) (f t) := by
  have h := represents_reprSeq f
  have he : Represents (fun i => reprSeq f i (t.seq i)) (f t) :=
    Classical.epsilon_spec ((poly_iff_represents (x := fun i => reprSeq f i (t.seq i)) (X := X)).mp
      (h.poly.mono (holds_of_all fun _ => Cad.norm_apply_le ..)))
  refine he.congr_rapid (((hf.eq_iff h).mp rfl).mono ?_)
  exact (Rep.hyper_eq_seq ht).mono fun i hi => by
    simp only [Pi.sub_apply, hi]
    exact Cad.norm_apply_le (f₀ i - reprSeq f i) _

lemma Rep.atMk (hf : Represents f₀ f) (t₀ : RepresentativeSequence ℝ) :
    Represents (fun i => f₀ i (t₀ i)) (f (Hyper.mk t₀)) :=
  Rep.atCad hf rfl

lemma Rep.atSeq (hf : Represents f₀ f) (t : Hyper ℝ) :
    Represents (fun i => f₀ i (t.seq i)) (f t) :=
  Rep.atCad hf t.mk_seq

namespace MCad

section Raw
omit [Model X X₀] [∀ i, NormedSpace ℝ (X₀ i)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelNorm X X₀]

lemma growth_iff {r : RepresentativeSequence ℝ} :
    f₀ ≼ r ↔ ∀ t : RepresentativeSequence ℝ, (fun i => f₀ i (t i)) ≼ r := by
  refine ⟨fun h t => h.mono (holds_of_all fun _ => Cad.norm_apply_le ..),
    fun h ε hε => ?_⟩
  simp_rw [Cad.norm_le_iff]
  exact holds_all.mpr (fun t => h t ε hε)

lemma rapid_iff :
    Rapid f₀ ↔ ∀ t : RepresentativeSequence ℝ, Rapid (fun i => f₀ i (t i)) := by
  simp_rw [Rapid, growth_iff]
  exact forall_comm

lemma poly_iff :
    PolyGrowth f₀ ↔ ∀ t : RepresentativeSequence ℝ, PolyGrowth (fun i => f₀ i (t i)) := by
  refine ⟨fun h t => h.mono (holds_of_all fun _ => Cad.norm_apply_le ..), fun h => ?_⟩
  have ht (i) : ∃ t, ‖f₀ i‖ - 1 < ‖f₀ i t‖ :=
    exists_lt_of_lt_ciSup (sub_lt_self _ zero_lt_one)
  choose t ht using ht
  exact ((h t).mag.add (PolyGrowth.const 1)).mono' (holds_of_all fun i =>
    sub_le_iff_le_add.mp (ht i).le)

end Raw

/-- A sequence of histories represents f iff sampling gives pointwise
representatives at each hypertime. -/
lemma represents_iff :
    Represents f₀ f ↔ ∀ t : RepresentativeSequence ℝ,
      Represents (fun i => f₀ i (t i)) (f (Hyper.mk t)) := by
  refine ⟨fun h => Rep.atMk h, fun h => (represents_reprSeq f).congr_rapid
    (rapid_iff.mpr fun t => ?_)⟩
  exact ((h t).eq_iff (Rep.atMk (represents_reprSeq f) t)).mp rfl

@[ext] lemma ext (h : ∀ t, f t = g t) : f = g :=
  (represents_reprSeq f).eq (represents_iff.mpr fun t => h _ ▸ (Rep.atMk (represents_reprSeq f)) t)

lemma norm_apply_le (f : MCad X) (t : Hyper ℝ) : ‖f t‖ ≤ ‖f‖ :=
  (Rep.atSeq (represents_reprSeq f) t).norm_le_norm_of_ev (represents_reprSeq f)
    (holds_of_all fun _ => Cad.norm_apply_le ..)

lemma norm_le {m : ℝ} (h : ∀ t, ‖f t‖ ≤ m) : ‖f‖ ≤ m := by
  refine dc_le_by_exp ((norm_nonneg _).trans (h 0)) fun _ he =>
    (represents_reprSeq f).norm_le_exp_iff.mpr (growth_iff.mpr fun t => ?_)
  exact (Rep.atMk (represents_reprSeq f) t).norm_le_exp_iff.mp ((h _).trans he)

lemma norm_le_iff {m : ℝ} : ‖f‖ ≤ m ↔ ∀ t, ‖f t‖ ≤ m :=
  ⟨fun h t => (norm_apply_le _ t).trans h, norm_le⟩

@[simp] lemma zero_apply (t : Hyper ℝ) : (0 : MCad X) t = 0 :=
  (Rep.atSeq (Represents.zero (X := MCad X)) t).eq .zero

@[simp] lemma add_apply (f g : MCad X) (t : Hyper ℝ) :
    (f + g) t = f t + g t :=
  (Rep.atSeq ((represents_reprSeq f).add (represents_reprSeq g)) t).eq
    ((Rep.atSeq (represents_reprSeq f) t).add (Rep.atSeq (represents_reprSeq g) t))

@[simp] lemma neg_apply (f : MCad X) (t : Hyper ℝ) : (-f) t = - f t :=
  (Rep.atSeq (represents_reprSeq f).neg t).eq (Rep.atSeq (represents_reprSeq f) t).neg

@[simp] lemma sub_apply (f g : MCad X) (t : Hyper ℝ) :
    (f - g) t = f t - g t :=
  (Rep.atSeq ((represents_reprSeq f).sub (represents_reprSeq g)) t).eq
    ((Rep.atSeq (represents_reprSeq f) t).sub (Rep.atSeq (represents_reprSeq g) t))

@[simp] lemma smul_apply (c : 𝓡) (f : MCad X) (t : Hyper ℝ) :
    (c • f) t = c • f t :=
  (Rep.atSeq ((represents_reprSeq c).smul (represents_reprSeq f)) t).eq
    ((represents_reprSeq c).smul (Rep.atSeq (represents_reprSeq f) t))

/-- Evaluation as a continuous linear map. -/
def eval (t : Hyper ℝ) : MCad X →L[𝓡] X :=
  ({ toFun := fun f => f t
     map_add' := fun f g => add_apply f g t
     map_smul' := fun c f => smul_apply c f t } : MCad X →ₗ[𝓡] X).mkContinuous 1 fun f => by
    rw [one_mul]; exact norm_apply_le f t

@[simp] lemma eval_apply (t : Hyper ℝ) (f : MCad X) : eval t f = f t := rfl

/-- Make a history from sequences (requires polynomial growth to
use meaningfully). -/
def lift (f₀ : ∀ i, Cad (X₀ i)) : MCad X := DCol.lift f₀

omit [∀ i, NormedSpace ℝ (X₀ i)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelNorm X X₀] in
lemma represents_lift (hf : PolyGrowth f₀) : Represents f₀ (lift (X := X) f₀) :=
  DCol.represents_lift hf

lemma lift_apply (g : Hyper ℝ → X)
    (h : ∀ t : RepresentativeSequence ℝ, Represents (fun i => f₀ i (t i)) (g (Hyper.mk t))) (t) :
    lift (X := X) f₀ t = g t := by
  have hf := represents_lift (X := X) (poly_iff.mpr fun t => (h t).poly)
  exact (Rep.atSeq hf t).eq (by simpa only [Hyper.mk_seq] using h t.seq)

end MCad

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]

@[fun_prop] lemma NearlyInternalOn.atCad {S : Set Y} {f : Y → MCad X} {t : Y → Hyper ℝ}
    (hf : NearlyInternalOn f S) (ht : NearlyInternalOn t S) :
    NearlyInternalOn (fun y => f y (t y)) S := by
  obtain ⟨f₀, hf⟩ := hf
  obtain ⟨t₀, ht⟩ := ht
  exact ⟨fun i y => f₀ i y (t₀ i y), fun _ _ hy h => Rep.atCad (hf hy h) (ht hy h)⟩

end ValuationHistory

/-! ## Products, constants, families -/

namespace ValuationHistory
open Set
variable [Scale] {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
    [Model X X₀] [Model Y Y₀] [Model Z Z₀]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedAddCommGroup (Y₀ i)]

namespace MCad

/-- Pointwise pair. -/
@[no_expose]
def prod (f : MCad X) (g : MCad Y) : MCad (X × Y) :=
  lift (fun i => (reprSeq f i).prod (reprSeq g i))

/-- First coordinate. -/
@[no_expose]
def fst (f : MCad (X × Y)) : MCad X :=
  lift (fun i => (reprSeq f i).map _ continuous_fst)

/-- Second coordinate. -/
@[no_expose]
def snd (f : MCad (X × Y)) : MCad Y :=
  lift (fun i => (reprSeq f i).map _ continuous_snd)

/-- Constant history. -/
@[no_expose]
def const (x : X) : MCad X :=
  lift (fun i => .const (reprSeq x i))

end MCad

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [∀ i, NormedSpace ℝ (X₀ i)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [∀ i, NormedSpace ℝ (Y₀ i)]
  [ModelNorm X X₀] [ModelNorm Y Y₀]

namespace MCad

@[simp] lemma prod_apply (f : MCad X) (g : MCad Y) (t : Hyper ℝ) :
    f.prod g t = (f t, g t) :=
  lift_apply (fun t => (f t, g t)) (fun t =>
    (Rep.atMk (represents_reprSeq f) t).prod (Rep.atMk (represents_reprSeq g) t)) t

@[simp] lemma fst_apply (f : MCad (X × Y)) (t : Hyper ℝ) :
    f.fst t = (f t).1 :=
  lift_apply (fun t => (f t).1) (fun t => (Rep.atMk (represents_reprSeq f) t).fst) t

@[simp] lemma snd_apply (f : MCad (X × Y)) (t : Hyper ℝ) :
    f.snd t = (f t).2 :=
  lift_apply (fun t => (f t).2) (fun t => (Rep.atMk (represents_reprSeq f) t).snd) t

@[simp] lemma const_apply (x : X) (t : Hyper ℝ) : const x t = x :=
  lift_apply (fun _ => x) (fun _ => represents_reprSeq x) t

/-! ### Nearly internal families

To form an NI family of histories it suffices to give its values
jointly NI in the parameter and the hyperreal time. No extra uniformity
choosing raw history representatives is needed. Given a pointwise
representative w, we can select by saturation a history-valued representative
approximating w: impose on the output sequence the closed condition that
at every sequence of times its difference from w is rapid.
-/

lemma niOn {s : Set Z} {f : Z → MCad X}
    (h : NearlyInternalOn (fun p : Z × Hyper ℝ => f p.1 p.2) (s ×ˢ univ)) :
    NearlyInternalOn f s := by
  obtain ⟨w, hw⟩ := h
  let R (z : ∀ i, Z₀ i) (v : ∀ i, Cad (X₀ i)) :=
    ∀ t : RepresentativeSequence ℝ, Rapid (fun i => v i (t i) - w i (z i, t i))
  obtain ⟨g, hg⟩ := NClosed.selection (R := R) (by dsimp only [R]; ns_closed)
  refine ⟨g, fun {z₀} {z} hz h => ?_⟩
  have hw' (t : RepresentativeSequence ℝ) :
    Represents (fun i => w i (z₀ i, t i)) (f z (Hyper.mk t)) := by
    simpa only using hw (show (z, Hyper.mk t) ∈ _ from ⟨hz, trivial⟩)
      (h.prod (show Represents t _ from rfl))
  obtain ⟨v, hv⟩ := exists_represents (f z)
  have hr : R z₀ v := fun t => ((Rep.atMk hv t).eq_iff (hw' t)).mp rfl
  exact represents_iff.mpr fun t => (hw' t).congr_rapid (hg _ _ hr t)

lemma ni {f : Z → MCad X} (h : NearlyInternal (fun p : Z × Hyper ℝ => f p.1 p.2)) :
    NearlyInternal f := niOn (h.mono (subset_univ _))

@[fun_prop] lemma ni_prod : NearlyInternal (fun p : MCad X × MCad Y => p.1.prod p.2) := by
  apply ni
  simp only [prod_apply]
  fun_prop

@[fun_prop] lemma ni_fst : NearlyInternal (fun f : MCad (X × Y) => f.fst) := by
  apply ni
  simp only [fst_apply]
  fun_prop

@[fun_prop] lemma ni_snd : NearlyInternal (fun f : MCad (X × Y) => f.snd) := by
  apply ni
  simp only [snd_apply]
  fun_prop

@[fun_prop] lemma ni_const : NearlyInternal (fun x : X => const x) := by
  apply ni
  simp only [const_apply]
  fun_prop

@[simp] lemma norm_const (x : X) : ‖const x‖ = ‖x‖ :=
  le_antisymm (norm_le (by simp))
    (by simpa using norm_apply_le (const x) 0)

/-- Linear isometry sending x to the constant history. -/
def constₗᵢ : X →ₗᵢ[𝓡] MCad X where
  toFun := const
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by simp)
  norm_map' := norm_const

@[simp] lemma coe_constₗᵢ : ⇑constₗᵢ = (const : X → MCad X) := rfl

@[simp] lemma fst_prod (f : MCad X) (g : MCad Y) : (f.prod g).fst = f :=
  ext (by simp)

@[simp] lemma snd_prod (f : MCad X) (g : MCad Y) : (f.prod g).snd = g :=
  ext (by simp)

@[simp] lemma prod_fst_snd (f : MCad (X × Y)) : f.fst.prod f.snd = f :=
  ext (by simp)

lemma norm_fst_le (f : MCad (X × Y)) : ‖f.fst‖ ≤ ‖f‖ :=
  norm_le fun t => by rw [fst_apply]; exact (le_max_left ..).trans (f.norm_apply_le t)

lemma norm_snd_le (f : MCad (X × Y)) : ‖f.snd‖ ≤ ‖f‖ :=
  norm_le fun t => by rw [snd_apply]; exact (le_max_right ..).trans (f.norm_apply_le t)

@[simp] lemma norm_prod (f : MCad X) (g : MCad Y) : ‖f.prod g‖ = max ‖f‖ ‖g‖ := by
  refine le_antisymm (norm_le fun t => ?_) (max_le ?_ ?_)
  · rw [prod_apply]; exact max_le_max (f.norm_apply_le t) (g.norm_apply_le t)
  · simpa only [fst_prod] using norm_fst_le (f.prod g)
  · simpa only [snd_prod] using norm_snd_le (f.prod g)

end MCad

namespace Rep

lemma cadConst {x : X} {x₀ : ∀ i, X₀ i} (h : Represents x₀ x) :
    Represents (fun i => Cad.const (x₀ i)) (MCad.const x) :=
  MCad.represents_iff.mpr fun t => by rw [MCad.const_apply]; exact h

lemma cadProd {f : MCad X} {g : MCad Y} {f₀ : ∀ i, Cad (X₀ i)} {g₀ : ∀ i, Cad (Y₀ i)}
    (hf : Represents f₀ f) (hg : Represents g₀ g) :
    Represents (fun i => (f₀ i).prod (g₀ i)) (f.prod g) :=
  MCad.represents_iff.mpr fun t => by rw [MCad.prod_apply]; exact (Rep.atMk hf t).prod (Rep.atMk hg t)

end Rep
end ValuationHistory

/-! ## Integrals of cadlag histories

* `MCad.ii a b`: integral on Col endpoints (unlike sampled values, this
  factors through Col time).
* `MCad.prim a b`: variable endpoint integral, packaged as a history.
* `MCad.PrimOn f g s`: f is a primitive of g on a hypertime interval.
* `MCad.Traces`: a history traces a Col curve.
* `MCad.ofCurve`: package a Col curve on an interval (clamped).

For API see `AsymptoticField.ValuationHistory.Prim`.
-/

open Set

namespace ValuationHistory.MCad

open Hyper

variable [Scale]
variable {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

/-- A history traces a curve on the given hypertime set.
Intended for use on moderate intervals. -/
def Traces (f : MCad X) (h : 𝓡 → X) (s : Set (Hyper ℝ)) : Prop :=
  ∀ t ∈ s, f t = h t.col

/-- Trace a nearly-internal curve on an interval, clamped. -/
@[no_expose]
def ofCurve (a b : 𝓡) (h : 𝓡 → X) : MCad X :=
  Classical.epsilon fun f => ∀ t, f t = h (clipCol a b t)

/-- Oriented integral. Use with complete raw fibers (ordinary Bochner integration;
Lean returns zero on incomplete fibers; the API is intended for Banach fibers,
even though some lemmas allow dropping completeness). -/
@[no_expose]
def ii (a b : 𝓡) : MCad X →L[𝓡] X :=
  Classical.epsilon fun L => ∀ {r s} {f₀ : ∀ i, Cad (E i)} {f : MCad X},
    Represents r a → Represents s b → Represents f₀ f →
    Represents (fun i => ∫ t in r i..s i, f₀ i t) (L f)

/-- `f` is a primitive of `g` (on a set of moderate times). -/
def PrimOn (f g : MCad X) (s : Set (Hyper ℝ)) : Prop :=
  ∀ t ∈ s, ∀ u ∈ s, f u - f t = ii t.col u.col g

/-- Integral as a history. At `t`, integral from `a` to `t`
projected onto `uIcc a b`. -/
@[no_expose]
def prim (a b : 𝓡) : MCad X →L[𝓡] MCad X :=
  Classical.epsilon fun L => ∀ f t, L f t = ii a (clipCol a b t) f

/-- Bound on primitive through an interval (intended for moderate endpoints).
Equivalent to bounding on every subinterval (`IILe.ii_le`). -/
def IILe (a b : Hyper ℝ) (f : MCad X) (C : ℝ) : Prop :=
  ∀ t ∈ uIcc a b, ‖ii a.col t.col f‖ ≤ C

end ValuationHistory.MCad

end

end OAI.Analysis.AsymptoticField
