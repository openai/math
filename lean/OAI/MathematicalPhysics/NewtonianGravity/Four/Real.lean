module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

open Set Topology

section

open TopologicalSpace

variable {α β ι : Type} [Rep α] [Rep β] [Rep ι] {o : Oracle}

/-! ### Compatibility with topology -/

private theorem exists_list [Disc ι] {b : α → ι → Prop} (hb : Presents b)
    {s : Set α} (hs : ∃ o, Comp o s) {x} (hx : x ∈ s) :
    ∃ l : List ι, {y | ∀ i ∈ l, b y i} ⊆ s ∧ ∀ i ∈ l, b x i := by
  obtain ⟨q, -, h⟩ := hs.choose_spec.decomp hb
  obtain ⟨l, hq, hl⟩ := (h x).mp hx
  exact ⟨l, fun y hy => (h y).mpr ⟨l, hq, hy⟩, hl⟩

theorem TopRep.exists_topology (α : Type) [Rep α] [Based α] :
    ∃ t, @TopRep α _ t := by
  refine ⟨⟨fun s => ∃ o, Comp o s, ?_, ?_, ?_⟩, @TopRep.mk _ _ (_) (fun _ => Iff.rfl)⟩
  · exact ⟨0, (Comp.prop_val True).const⟩
  · rintro s t ⟨o, hs⟩ ⟨o', ht⟩
    exact ⟨ojoin o o', (hs.mono .ojoin_left).and (ht.mono .ojoin_right)⟩
  intro s hs
  let p (l : List ℕ) : Prop := {x | ∀ i ∈ l, obs x i} ⊆ ⋃₀ s
  obtain ⟨o, hp⟩ := Comp.exists_oracle p
  have h : Comp o (fun x : α => ∃ l, p l ∧ ∀ i ∈ l, obs x i) := by effective
  refine ⟨o, h.congr_iff fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨l, hsub, hx⟩
    exact hsub hx
  · rintro ⟨t, ht, hx⟩
    obtain ⟨l, hl, hx⟩ := exists_list Based.presents (hs t ht) hx
    exact ⟨l, hl.trans (subset_sUnion_of_mem ht), hx⟩

section

variable [TopologicalSpace α] [TopologicalSpace β]

theorem Comp.isOpen [TopRep α] {s : Set α} (hs : Comp o s) : IsOpen s :=
  (TopRep.open_iff _).mpr ⟨o, hs⟩

theorem Comp.isOpen_pred [TopRep α] {p : α → Prop} (hp : Comp o p) :
    IsOpen {x | p x} := hp.isOpen

theorem Comp.continuous [TopRep α] [TopRep β] {f : α → β} (hf : Comp o f) :
    Continuous f := by
  refine continuous_def.mpr fun s hs => ?_
  obtain ⟨o', hs⟩ := (TopRep.open_iff _).mp hs
  exact ((hs.mono .ojoin_left).comp (hf.mono .ojoin_right)).isOpen

theorem TopRep.inducing [Based β] [TopRep β] {f : α → β}
    (hf : IsInducing f) (hp : Presents f) : TopRep α := by
  refine ⟨fun s => hf.isOpen_iff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨o, ht⟩ := (TopRep.open_iff _).mp ht
    exact ⟨o, ht.comp hp.comp.lift⟩
  · rintro ⟨o, hs⟩
    obtain ⟨q, hq, h⟩ := hs.extension hp
    exact ⟨_, hq.isOpen_pred, Set.ext fun x => (h x).symm⟩

theorem TopRep.basis [Disc ι] [TopRep α] {b : α → ι → Prop} (hb : Presents b) :
    IsTopologicalBasis (Set.range fun l : List ι => {x | ∀ i ∈ l, b x i}) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨l, rfl⟩
    have hb := hb.comp
    exact Comp.isOpen_pred (o := 0) (by effective)
  · intro x s hx hs
    obtain ⟨l, hl, hx⟩ := exists_list hb ((TopRep.open_iff _).mp hs) hx
    exact ⟨_, ⟨l, rfl⟩, hx, hl⟩

/-- Criterion: check openness just for basic observations, and check that all
computable maps from any compatible space are continuous. -/
theorem TopRep.of_basis [Disc ι] {b : α → ι → Prop} (hb : Presents b)
    (hopen : ∀ i, IsOpen {x | b x i})
    (hcont : ∀ {γ : Type} [Rep γ] [TopologicalSpace γ] [TopRep γ]
      (f : γ → α), Comp 0 f → Continuous f) : TopRep α := by
  refine ⟨fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · let := Based.ofPresents hb
    obtain ⟨t, ht⟩ := TopRep.exists_topology α
    have hc := @hcont α _ t ht _ Comp.id
    exact (@TopRep.open_iff _ _ t ht _).mp (continuous_def.mp hc s hs)
  · have ho (l : List ι) : IsOpen {x | ∀ i ∈ l, b x i} := by
      induction l with
      | nil => simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, ofPred_true, isOpen_univ]
      | cons i l ih =>
        simp only [List.forall_mem_cons]
        exact (hopen i).inter ih
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨l, hl, hx⟩ := exists_list hb hs hx
    exact ⟨_, hl, ho l, hx⟩

instance (priority := low) [Disc α] [DiscreteTopology α] : TopRep α :=
  ⟨fun s => ⟨fun _ => Comp.exists_oracle s, fun _ => isOpen_discrete _⟩⟩

private theorem isOpen_obs [TopRep α] [Based α] (i : ℕ) : IsOpen {x : α | obs x i} :=
  Comp.isOpen_pred (o := 0) (by effective)

instance [TopRep α] [Based α] [TopRep β] [Based β] : TopRep (α × β) := by
  refine TopRep.of_basis ((Based.presents.prodMap Based.presents).sumElim) ?_ ?_
  · rintro (i | i)
    · exact (isOpen_obs i).preimage continuous_fst
    · exact (isOpen_obs i).preimage continuous_snd
  · intro _ _ _ _ f hf
    exact hf.fst.continuous.prodMk hf.snd.continuous

instance [TopRep α] [Based α] [Disc ι] : TopRep (ι → α) := by
  refine TopRep.of_basis Based.presents.post.uncurry ?_ ?_
  · intro i
    exact (isOpen_obs i.2).preimage (continuous_apply i.1)
  · intro _ _ _ _ f hf
    exact continuous_pi fun i => Comp.continuous (o := 0) (by effective)

instance [TopRep α] [Based α] {p : α → Prop} : TopRep (Subtype p) :=
  TopRep.inducing .subtypeVal .subtype

end

/-! ### Effective regularity -/

theorem Comp.shrink [Disc ι] [EffReg α] {p : ι → α → Prop} (hp : Comp o p) :
    ∃ q : ι → ℕ → α → Prop, Comp o q ∧ ∀ i x, p i x ↔ ∃ n, ¬q i n x := by
  have c : Comp o (fun n x => (Disc.decode n).elim False (fun i => p i x)) := by effective
  obtain ⟨q, hq, h⟩ := EffReg.shrink c
  refine ⟨fun i => q (Disc.encode i), by effective, fun i x => ?_⟩
  rw [← h, Disc.decode_encode]
  exact Iff.rfl

/-- To show effective regularity it suffices to shrink basic observations uniformly. -/
theorem EffReg.of_basis [Disc ι] {b : α → ι → Prop} (hb : Presents b)
    {κ : Type} [Rep κ] [Disc κ] (q : ι → κ → α → Prop) (hq : Comp 0 q)
    (h : ∀ i x, b x i ↔ ∃ j, ¬q i j x) : EffReg α := by
  refine ⟨?_⟩
  intro o p hp
  -- First decompose as c.e. union of finite intersections from b.
  obtain ⟨s, hs, hs'⟩ := hp.decomp₂ hb
  -- Enumerate lists in s, enriched with choices of κ-witnesses to give closed approximants.
  have c : Comp o (fun k (l : List (ι × κ)) => s k (l.map Prod.fst)) := by effective
  obtain ⟨f, hf, hf'⟩ := c.enum
  refine ⟨fun k n x => (f k n).elim True (fun l => ∃ a ∈ l, q a.1 a.2 x),
    by effective, fun k x => ?_⟩
  rw [hs']
  beta_reduce
  constructor
  · rintro ⟨l, hl, hx⟩
    have ex (a : {a // a ∈ l}) := (h a.val x).mp (hx a.val a.property)
    let t := l.attach.map fun a => (a.val, (ex a).choose)
    have ht : t.map Prod.fst = l := List.map_map.trans l.attach_map_subtype_val
    obtain ⟨n, hn⟩ := (hf' k t).mp (ht.symm ▸ hl)
    refine ⟨n, ?_⟩
    rw [hn]
    rintro ⟨a, ha, hax⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp ha
    exact (ex a).choose_spec hax
  · rintro ⟨n, hn⟩
    cases ht : f k n with
    | none =>
      rw [ht] at hn
      exact (hn trivial).elim
    | some t =>
      rw [ht] at hn
      refine ⟨_, (hf' k t).mpr ⟨n, ht⟩, List.forall_mem_map.mpr fun a ha => ?_⟩
      exact (h _ _).mpr ⟨a.2, fun hax => hn ⟨a, ha, hax⟩⟩

private theorem shrink_obs (α : Type) [Rep α] [Based α] [EffReg α] :
    ∃ q : ℕ → ℕ → α → Prop, Comp 0 q ∧ ∀ i x, obs x i ↔ ∃ n, ¬q i n x :=
  EffReg.shrink (by effective)

theorem EffReg.of_presents [Based β] [EffReg β] {f : α → β} (hf : Presents f) :
    EffReg α := by
  obtain ⟨q, hq, h⟩ := shrink_obs β
  have := hf.comp
  exact EffReg.of_basis (hf.trans Based.presents) (fun i n x => q i n (f x))
    (by effective) (fun i x => h i _)

instance (priority := low) [Sharp α] : EffReg α := by
  refine ⟨?_⟩
  intro o p hp
  obtain ⟨f, hf, h⟩ := hp.uncurry.split
  exact ⟨fun i n x => f (i, x) n ≠ true, by effective,
    fun i x => (h (i, x)).trans (exists_congr fun _ => not_not.symm)⟩

instance [EffReg α] [Based α] {p : α → Prop} : EffReg (Subtype p) :=
  EffReg.of_presents .subtype

instance [EffReg α] [Based α] [EffReg β] [Based β] : EffReg (α × β) := by
  obtain ⟨q, hq, h⟩ := shrink_obs α
  obtain ⟨r, hr, h'⟩ := shrink_obs β
  refine EffReg.of_basis ((Based.presents.prodMap Based.presents).sumElim)
    (Sum.elim (fun i n x => q i n x.1) (fun i n x => r i n x.2)) (by effective) ?_
  rintro (i | i) x
  · exact h i x.1
  · exact h' i x.2

instance [EffReg α] [Based α] [Disc ι] : EffReg (ι → α) := by
  obtain ⟨q, hq, h⟩ := shrink_obs α
  exact EffReg.of_basis Based.presents.post.uncurry (fun i n x => q i.2 n (x i.1))
    (by effective) (fun i x => h i.2 (x i.1))

end

/-!
## Real representations and order

Here we treat the effectiveness of order on the extended line with the
representation by strict cuts:

* It gives computable strict inequality (semidecision), min and max; also
  versions with one-sided cuts as inputs.
* One cut suffices to compute both cuts (for individual values, or on
  discrete inputs) if passing to the jump of the oracle.
* It is compatible with the usual topology and effectively regular.

We work simultaneously with the real line, nonnegative extended
line and full extended line via the class `CutRep`.
-/

section

open scoped ENNReal

/-- `X` has the representation of a subspace of the extended line. -/
class CutRep (X : Type) [LinearOrder X] [Rep X] [Cuts X] : Prop where
  strictMono : StrictMono (Cuts.val : X → EReal)
  presents : Presents (Cuts.val : X → EReal)

instance : Based EReal :=
  Based.via (fun x => (lower x, upper x))

instance : Based ℝ := Based.via Cuts.val
instance : Based ℝ≥0∞ := Based.via Cuts.val

instance : CutRep EReal := ⟨strictMono_id, Presents.id⟩

instance : CutRep ℝ :=
  ⟨fun _ _ h => EReal.coe_lt_coe_iff.mpr h, Presents.via _⟩

instance : CutRep ℝ≥0∞ :=
  ⟨fun _ _ h => EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h, Presents.via _⟩

theorem real_lower {x : ℝ} {q : ℚ} : lower x q ↔ q < x := EReal.coe_lt_coe_iff

theorem real_upper {x : ℝ} {q : ℚ} : upper x q ↔ x < q := EReal.coe_lt_coe_iff

section

variable {X : Type} [Cuts X] {x : X} {q : ℚ}

private theorem lt_cast {q r : ℚ} : ((q : ℝ) : EReal) < (r : ℝ) ↔ q < r :=
  EReal.coe_lt_coe_iff.trans Rat.cast_lt

theorem lower_iff_exists_not_upper : lower x q ↔ ∃ r, q < r ∧ ¬upper x r := by
  constructor
  · intro h
    obtain ⟨r, hq, hx⟩ := EReal.lt_iff_exists_rat_btwn.mp h
    exact ⟨r, lt_cast.mp hq, not_lt.mpr hx.le⟩
  · rintro ⟨r, hq, hx⟩
    exact lt_of_lt_of_le (lt_cast.mpr hq) (not_lt.mp hx)

theorem upper_iff_exists_not_lower : upper x q ↔ ∃ r, r < q ∧ ¬lower x r := by
  constructor
  · intro h
    obtain ⟨r, hx, hq⟩ := EReal.lt_iff_exists_rat_btwn.mp h
    exact ⟨r, lt_cast.mp hq, not_lt.mpr hx.le⟩
  · rintro ⟨r, hq, hx⟩
    exact lt_of_le_of_lt (not_lt.mp hx) (lt_cast.mpr hq)

end

variable {α X : Type} [Rep α] [Rep X] [LinearOrder X] [Cuts X] [CutRep X]
  {o : Oracle} {f g : α → X} {x : X}

theorem CutRep.presents_cuts : Presents (fun x : X => (lower x, upper x)) :=
  CutRep.presents.trans (Presents.via fun x : EReal => (lower x, upper x))

namespace Comp

theorem of_cuts (hl : Comp o (fun a => lower (f a))) (hu : Comp o (fun a => upper (f a))) :
    Comp o f :=
  CutRep.presents_cuts.pull (hl.pair' hu)

theorem of_cuts' (hl : Comp o (lower x)) (hu : Comp o (upper x)) : Comp o x :=
  CutRep.presents_cuts.value_iff.mpr (hl.pair hu)

theorem of_lower_jump [Disc α] (hl : Comp o (fun a => lower (f a))) :
    Comp (jump o) f := by
  have hn : Comp (jump o) (fun a q => ¬lower (f a) q) := curry hl.uncurry.jump_not
  refine of_cuts hl.toJump (of_iff₂ (fun _ _ => upper_iff_exists_not_lower) ?_)
  effective

theorem of_lower_jump' (hl : Comp o (lower x)) : Comp (jump o) x :=
  (of_lower_jump hl.const).app (Disc.comp ())

theorem of_upper_jump [Disc α] (hu : Comp o (fun a => upper (f a))) :
    Comp (jump o) f := by
  have hn : Comp (jump o) (fun a q => ¬upper (f a) q) := curry hu.uncurry.jump_not
  refine of_cuts (of_iff₂ (fun _ _ => lower_iff_exists_not_upper) ?_) hu.toJump
  effective

theorem of_upper_jump' (hu : Comp o (upper x)) : Comp (jump o) x :=
  (of_upper_jump hu.const).app (Disc.comp ())

end Comp

namespace CutRep

@[effective] theorem comp_val : Comp o (Cuts.val : X → _) := presents.comp.lift

@[effective] theorem comp_lower : Comp o (@lower X _) := presents_cuts.comp.fst.lift

@[effective] theorem comp_upper : Comp o (@upper X _) := presents_cuts.comp.snd.lift

@[effective low] theorem comp_lt_of_cuts
    (hu : Comp o (fun a => upper (f a))) (hl : Comp o (fun a => lower (g a))) :
    Comp o (fun a => f a < g a) := by
  have h (x y : X) : x < y ↔ ∃ q, upper x q ∧ lower y q :=
    strictMono.lt_iff_lt.symm.trans EReal.lt_iff_exists_rat_btwn
  exact Comp.of_iff (fun _ => h _ _) (by effective)

@[effective low] theorem comp_not_le_of_cuts
    (hu : Comp o (fun a => upper (f a))) (hl : Comp o (fun a => lower (g a))) :
    Comp o (fun a => ¬g a ≤ f a) :=
  Comp.of_iff (fun _ => not_le) (comp_lt_of_cuts hu hl)

@[effective] theorem comp_lt : Comp o (@LT.lt X _) :=
  Comp.curry (comp_lt_of_cuts (by effective) (by effective))

@[effective] theorem comp_gt : Comp o (@GT.gt X _) :=
  Comp.curry (comp_lt_of_cuts (by effective) (by effective))

@[effective] theorem comp_ne : Comp o (@Ne X) :=
  Comp.of_iff₂ (fun _ _ => ne_iff_lt_or_gt) (by effective)

@[effective low] theorem comp_lower_max
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => lower (max (f a) (g a))) := by
  have h (x y : X) (q) : lower (max x y) q ↔ lower x q ∨ lower y q := by
    rw [lower, strictMono.monotone.map_max]
    exact lt_max_iff
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective low] theorem comp_upper_max
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => upper (max (f a) (g a))) := by
  have h (x y : X) (q) : upper (max x y) q ↔ upper x q ∧ upper y q := by
    rw [upper, strictMono.monotone.map_max]
    exact max_lt_iff
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective low] theorem comp_lower_min
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => lower (min (f a) (g a))) := by
  have h (x y : X) (q) : lower (min x y) q ↔ lower x q ∧ lower y q := by
    rw [lower, strictMono.monotone.map_min]
    exact lt_min_iff
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective low] theorem comp_upper_min
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => upper (min (f a) (g a))) := by
  have h (x y : X) (q) : upper (min x y) q ↔ upper x q ∨ upper y q := by
    rw [upper, strictMono.monotone.map_min]
    exact min_lt_iff
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective] theorem comp_max : Comp o (@Max.max X _) :=
  Comp.curry (Comp.of_cuts (by effective) (by effective))

@[effective] theorem comp_min : Comp o (@Min.min X _) :=
  Comp.curry (Comp.of_cuts (by effective) (by effective))

theorem comp_lower_ite {p : α → Prop} [DecidablePred p] (hp : Comp o p)
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a)))
    (h : ∀ a, p a → g a ≤ f a) :
    Comp o (fun a => lower (if p a then f a else g a)) := by
  have e a q : lower (if p a then f a else g a) q ↔ lower (g a) q ∨ p a ∧ lower (f a) q := by
    by_cases ha : p a
    · rw [ite_eq_left ha, and_iff_right ha, or_iff_right_of_imp]
      exact fun hg => lt_of_lt_of_le hg (strictMono.monotone (h a ha))
    · simp only [ha, false_and, or_false, ↓reduceIte]
  exact Comp.of_iff₂ e (by effective)

end CutRep

/-! ### Topology -/

theorem Comp.lowerSemicontinuous [TopologicalSpace α] [TopRep α]
    (hf : Comp o (fun a => lower (f a))) : LowerSemicontinuous f := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun x => ?_
  obtain ⟨_, h⟩ := Comp.exists_oracle (upper x)
  exact (CutRep.comp_lt_of_cuts (h.const.mono .ojoin_left) (hf.mono .ojoin_right)).isOpen_pred

theorem Comp.upperSemicontinuous [TopologicalSpace α] [TopRep α]
    (hf : Comp o (fun a => upper (f a))) : UpperSemicontinuous f := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun x => ?_
  obtain ⟨_, h⟩ := Comp.exists_oracle (lower x)
  exact (CutRep.comp_lt_of_cuts (hf.mono .ojoin_left) (h.const.mono .ojoin_right)).isOpen_pred

instance : TopRep EReal := by
  refine TopRep.of_basis CutRep.presents_cuts.sumElim ?_ ?_
  · rintro (q | q)
    · exact isOpen_Ioi
    · exact isOpen_Iio
  · intro _ _ _ _ f hf
    exact continuous_iff_lower_upperSemicontinuous.mpr
      ⟨(CutRep.comp_lower.comp hf).lowerSemicontinuous,
        (CutRep.comp_upper.comp hf).upperSemicontinuous⟩

instance : EffReg EReal := by
  refine EffReg.of_basis CutRep.presents_cuts.sumElim
    (Sum.elim (fun q r x => r ≤ q ∨ upper x r) (fun q r x => q ≤ r ∨ lower x r))
    (by effective) ?_
  rintro (q | q) x
  · change lower x q ↔ ∃ r, ¬ (r ≤ q ∨ upper x r)
    rw [lower_iff_exists_not_upper]
    simp only [not_or, not_le]
  · change upper x q ↔ ∃ r, ¬ (q ≤ r ∨ lower x r)
    rw [upper_iff_exists_not_lower]
    simp only [not_or, not_le]

instance : TopRep ℝ :=
  TopRep.inducing EReal.isEmbedding_coe.isInducing CutRep.presents

instance : EffReg ℝ := EffReg.of_presents CutRep.presents

instance : TopRep ℝ≥0∞ :=
  TopRep.inducing EReal.isEmbedding_coe_ennreal.isInducing CutRep.presents

instance : EffReg ℝ≥0∞ := EffReg.of_presents CutRep.presents

end

/-! ## Real arithmetic

Basic field operations, one-sided versions for ordered arithmetic,
and approximation results (`Comp.approx_lower`, `Comp.real_iff_cauchy`).
-/

section

open Filter

variable {o : Oracle} {α ι : Type} [Rep α] [Rep ι] [Disc ι]
  {f g : α → ℝ}

namespace EffReal

@[effective] theorem comp_ratCast : Comp o (Rat.cast : ℚ → ℝ) :=
  Comp.of_cuts
    (Comp.of_iff₂ (fun _ _ => real_lower.trans Rat.cast_lt) (by effective))
    (Comp.of_iff₂ (fun _ _ => real_upper.trans Rat.cast_lt) (Comp.curry (by effective)))

@[effective] theorem comp_intCast : Comp o (Int.cast : ℤ → ℝ) :=
  (comp_ratCast.comp Comp.intCast_rat).congr Rat.cast_intCast

@[effective] theorem comp_natCast : Comp o (Nat.cast : ℕ → ℝ) :=
  (comp_ratCast.comp Comp.natCast_rat).congr Rat.cast_natCast

@[effective] theorem comp_zero : Comp o (0 : ℝ) := by
  rw [← Nat.cast_zero]
  effective

@[effective] theorem comp_one : Comp o (1 : ℝ) := by
  rw [← Nat.cast_one]
  effective

@[effective] theorem comp_ofNat (n : ℕ) [n.AtLeastTwo] : Comp o (ofNat(n) : ℝ) :=
  comp_natCast.app (Disc.comp n)

@[effective low] theorem lower_neg
    (hf : Comp o (fun a => upper (f a))) :
    Comp o (fun a => lower (-f a)) := by
  have h (x : ℝ) (q) : lower (-x) q ↔ upper x (-q) := by
    rw [real_lower, real_upper, Rat.cast_neg, lt_neg]
  exact Comp.of_iff₂ (fun _ _ => h _ _) (by effective)

@[effective low] theorem upper_neg
    (hf : Comp o (fun a => lower (f a))) :
    Comp o (fun a => upper (-f a)) := by
  have h (x : ℝ) (q) : upper (-x) q ↔ lower x (-q) := by
    rw [real_upper, real_lower, Rat.cast_neg, neg_lt]
  exact Comp.of_iff₂ (fun _ _ => h _ _) (by effective)

@[effective] theorem comp_neg : Comp o (Neg.neg : ℝ → ℝ) :=
  Comp.of_cuts (by effective) (by effective)

@[effective] theorem comp_abs : Comp o (abs : ℝ → ℝ) := by
  change Comp o (fun x => |x|)
  simp only [abs_eq_max_neg]
  effective

@[effective low] theorem lower_add
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => lower (f a + g a)) := by
  have h (x y : ℝ) (q) : lower (x + y) q ↔ ∃ r, lower x r ∧ lower y (q - r) := by
    simp only [real_lower, Rat.cast_sub]
    rw [← sub_lt_iff_lt_add]
    constructor
    · intro h
      obtain ⟨r, hr, hx⟩ := exists_rat_btwn h
      exact ⟨r, hx, sub_lt_comm.mp hr⟩
    · rintro ⟨r, hx, hr⟩
      exact lt_trans (sub_lt_comm.mp hr) hx
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective low] theorem upper_add
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => upper (f a + g a)) := by
  have h := upper_neg (lower_add (lower_neg hf) (lower_neg hg))
  simpa only [← neg_add, neg_neg] using h

@[effective] theorem comp_add : Comp o (HAdd.hAdd : ℝ → ℝ → ℝ) :=
  Comp.curry (Comp.of_cuts (by effective) (by effective))

@[effective low] theorem lower_sub
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => lower (f a - g a)) := by
  simp only [sub_eq_add_neg]
  effective

@[effective low] theorem upper_sub
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => upper (f a - g a)) := by
  simp only [sub_eq_add_neg]
  effective

@[effective] theorem comp_sub : Comp o (HSub.hSub : ℝ → ℝ → ℝ) :=
  Comp.curry (Comp.of_cuts (by effective) (by effective))

@[effective low] theorem lower_mul
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a)))
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a) :
    Comp o (fun a => lower (f a * g a)) := by
  have h {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q) :
      lower (x * y) q ↔ (q : ℝ) < 0 ∨ ∃ r : ℚ, 0 < (r : ℝ) ∧ lower x r ∧ lower y (q / r) := by
    simp only [real_lower, Rat.cast_div]
    constructor
    · intro h
      rcases lt_or_ge (q : ℝ) 0 with hq | hq
      · exact .inl hq
      · have hy' : 0 < y := pos_of_mul_pos_right (hq.trans_lt h) hx
        obtain ⟨r, hr, hrx⟩ := exists_rat_btwn ((div_lt_iff₀ hy').mpr h)
        have hr0 := (div_nonneg hq hy).trans_lt hr
        exact .inr ⟨r, hr0, hrx, (div_lt_iff₀' hr0).mpr ((div_lt_iff₀ hy').mp hr)⟩
    · rintro (hq | ⟨r, hr, hrx, h⟩)
      · exact hq.trans_le (mul_nonneg hx hy)
      · exact ((div_lt_iff₀' hr).mp h).trans_le (mul_le_mul_of_nonneg_right hrx.le hy)
  exact Comp.of_iff₂ (fun a => h (hf0 a) (hg0 a)) (by effective)

@[effective low] theorem upper_mul
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => upper (g a)))
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a) :
    Comp o (fun a => upper (f a * g a)) := by
  have h {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q) :
      upper (x * y) q ↔ ∃ r, upper x r ∧ upper y (q / r) := by
    simp only [real_upper, Rat.cast_div]
    constructor
    · intro h
      rcases eq_or_lt_of_le hy with hy | hy
      · obtain ⟨r, hr⟩ := exists_rat_gt x
        subst y
        rw [mul_zero] at h
        exact ⟨r, hr, div_pos h (hx.trans_lt hr)⟩
      · obtain ⟨r, hrx, hr⟩ := exists_rat_btwn ((lt_div_iff₀ hy).mpr h)
        exact ⟨r, hrx, (lt_div_iff₀' (hx.trans_lt hrx)).mpr ((lt_div_iff₀ hy).mp hr)⟩
    · rintro ⟨r, hr, h⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr.le hy)
        ((lt_div_iff₀' (hx.trans_lt hr)).mp h)
  exact Comp.of_iff₂ (fun a => h (hf0 a) (hg0 a)) (by effective)

@[effective] theorem comp_mul : Comp o (HMul.hMul : ℝ → ℝ → ℝ) := by
  let p (x y : ℝ) := max x 0 * max y 0
  have hp : Comp o p := by
    unfold p
    refine Comp.curry (Comp.of_cuts ?_ ?_) <;> effective <;> exact fun _ => le_max_right _ _
  have h (x y : ℝ) : x * y = (p x y - p x (-y)) - (p (-x) y - p (-x) (-y)) := by
    nth_rw 1 [← posPart_sub_negPart x]
    nth_rw 1 [← posPart_sub_negPart y]
    rw [sub_mul, mul_sub, mul_sub]
    rfl
  rw [funext (fun x => funext (h x))]
  effective

@[effective low] theorem lower_inv
    (hf : Comp o (fun a => upper (f a))) (h : ∀ a, 0 < f a) :
    Comp o (fun a => lower ((f a)⁻¹)) := by
  have hi (a) (q) : lower ((f a)⁻¹) q ↔ q ≤ 0 ∨ upper (f a) q⁻¹ := by
    rw [real_lower, real_upper, Rat.cast_inv]
    rcases le_or_gt q 0 with hq | hq
    · exact iff_of_true ((Rat.cast_nonpos.mpr hq).trans_lt (inv_pos_of_pos (h a))) (.inl hq)
    · rw [or_iff_right (not_le.mpr hq)]
      exact lt_inv_comm₀ (Rat.cast_pos.mpr hq) (h a)
  exact Comp.of_iff₂ hi (by effective)

@[effective low] theorem upper_inv
    (hf : Comp o (fun a => lower (f a))) (h : ∀ a, 0 < f a) :
    Comp o (fun a => upper ((f a)⁻¹)) := by
  have hi (a) (q) : upper ((f a)⁻¹) q ↔ 0 < (q : ℝ) ∧ lower (f a) q⁻¹ := by
    rw [real_upper, real_lower, Rat.cast_inv]
    constructor
    · intro h'
      have hq := (inv_pos_of_pos (h a)).trans h'
      exact ⟨hq, (inv_lt_comm₀ (h a) hq).mp h'⟩
    · exact fun ⟨hq, h'⟩ => (inv_lt_comm₀ (h a) hq).mpr h'
  exact Comp.of_iff₂ hi (by effective)

@[effective] theorem comp_inv (hf : Comp o f) (h : ∀ x, f x ≠ 0) :
    Comp o (fun a => (f a)⁻¹) := by
  have hsq (a) := mul_self_pos.mpr (h a)
  have hi : Comp o (fun a => (f a * f a)⁻¹) :=
    Comp.of_cuts (lower_inv (by effective) hsq) (upper_inv (by effective) hsq)
  refine ((comp_mul.comp hf).apply hi).congr fun a => ?_
  rw [mul_inv, mul_inv_cancel_left₀ (h a)]

@[effective] theorem comp_div (hf : Comp o f) (hg : Comp o g) (h : ∀ x, g x ≠ 0) :
    Comp o (fun a => f a / g a) := by
  simp only [div_eq_mul_inv]
  effective
  exact h

@[effective low] theorem lower_div
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => upper (g a)))
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 < g a) :
    Comp o (fun a => lower (f a / g a)) := by
  simp only [div_eq_mul_inv]
  exact lower_mul hf (lower_inv hg hg0) hf0 (fun a => (inv_pos_of_pos (hg0 a)).le)

@[effective low] theorem upper_div
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => lower (g a)))
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 < g a) :
    Comp o (fun a => upper (f a / g a)) := by
  simp only [div_eq_mul_inv]
  exact upper_mul hf (upper_inv hg hg0) hf0 (fun a => (inv_pos_of_pos (hg0 a)).le)

@[effective] theorem comp_pow : Comp o (HPow.hPow : ℝ → ℕ → ℝ) :=
  Comp.pow_of_mul comp_mul comp_one

@[effective] theorem comp_sqrt : Comp o (Real.sqrt) := by
  have hl (x) (q) : lower (Real.sqrt x) q ↔ (q : ℝ) < 0 ∨ (q : ℝ) ^ 2 < x := by
    rw [real_lower]
    rcases lt_or_ge (q : ℝ) 0 with h | h
    · exact iff_of_true (h.trans_le (Real.sqrt_nonneg x)) (.inl h)
    · rw [Real.lt_sqrt h, or_iff_right h.not_gt]
  have hu (x) (q) : upper (Real.sqrt x) q ↔ 0 < (q : ℝ) ∧ x < (q : ℝ) ^ 2 := by
    rw [real_upper]
    constructor
    · intro h
      have hq := (Real.sqrt_nonneg x).trans_lt h
      exact ⟨hq, (Real.sqrt_lt' hq).mp h⟩
    · exact fun ⟨hq, h⟩ => (Real.sqrt_lt' hq).mpr h
  exact Comp.of_cuts (Comp.of_iff₂ hl (by effective)) (Comp.of_iff₂ hu (by effective))

end EffReal

/-! ### Bounds, sums, and limits -/

/-- Compute sums via an auxiliary representation on the codomain. -/
theorem Comp.sum_via {M β : Type} [AddCommMonoid M] [Rep β] (b : M → β)
    (hz : Comp o (b 0))
    (h : ∀ {γ : Type} [Rep γ] {x y : γ → M},
      Comp o (fun a => b (x a)) → Comp o (fun a => b (y a)) →
      Comp o (fun a => b (x a + y a)))
    {s : α → Finset ι} {f : α → ι → M}
    (hs : Comp o s) (hf : Comp o (fun a i => b (f a i))) :
    Comp o (fun a => b (∑ i ∈ s a, f a i)) := by
  let := Rep.via b
  have ha : Comp o (HAdd.hAdd : M → M → M) :=
    curry (h (x := Prod.fst) (y := Prod.snd) prod_fst prod_snd)
  change Comp o f at hf
  exact ((finset_sum hz ha).comp hs).apply hf

namespace EffReal

@[effective low] theorem lower_sum {s : α → Finset ι} {f : α → ι → ℝ}
    (hs : Comp o s) (hf : Comp o (fun a i => lower (f a i))) :
    Comp o (fun a => lower (∑ i ∈ s a, f a i)) :=
  Comp.sum_via lower (by effective) lower_add hs hf

@[effective low] theorem upper_sum {s : α → Finset ι} {f : α → ι → ℝ}
    (hs : Comp o s) (hf : Comp o (fun a i => upper (f a i))) :
    Comp o (fun a => upper (∑ i ∈ s a, f a i)) :=
  Comp.sum_via upper (by effective) upper_add hs hf

@[effective low] theorem lower_ciSup [Nonempty ι] {f : α → ι → ℝ}
    (hf : Comp o (fun a i => lower (f a i))) (hb : ∀ a, BddAbove (Set.range (f a))) :
    Comp o (fun a => lower (⨆ i, f a i)) :=
  Comp.of_iff₂ (fun a _ => real_lower.trans (lt_ciSup_iff (hb a))) (by effective)

end EffReal

namespace Comp

/-- Computation by arbitrarily close lower (or upper) bounds, without a known convergence
rate, indexed by a discrete type. -/
theorem lower_of_bounds {s : α → ι → ℝ}
    (hs : Comp o (fun a i => lower (s a i)))
    (hle : ∀ a i, s a i ≤ f a) (ht : ∀ a ε, 0 < ε → ∃ i, f a - ε < s a i) :
    Comp o (fun a => lower (f a)) := by
  have h (a) (q) : lower (f a) q ↔ ∃ i, ↑q < s a i := by
    rw [real_lower]
    constructor
    · intro h
      simpa only [sub_sub_cancel] using ht a _ (sub_pos.mpr h)
    · exact fun ⟨i, h⟩ => h.trans_le (hle a i)
  exact of_iff₂ h (by effective)

theorem upper_of_bounds {s : α → ι → ℝ}
    (hs : Comp o (fun a i => upper (s a i)))
    (hle : ∀ a i, f a ≤ s a i) (ht : ∀ a ε, 0 < ε → ∃ i, s a i < f a + ε) :
    Comp o (fun a => upper (f a)) := by
  have h (a) (q) : upper (f a) q ↔ ∃ i, s a i < ↑q := by
    rw [real_upper]
    constructor
    · intro h
      simpa only [add_sub_cancel] using ht a _ (sub_pos.mpr h)
    · exact fun ⟨i, h⟩ => (hle a i).trans_lt h
  exact of_iff₂ h (by effective)

theorem lower_of_hasSum {f : α → ι → ℝ} {g : α → ℝ}
    (hs : ∀ a, HasSum (f a) (g a)) (hf : Comp o (fun a i => lower (f a i)))
    (nn : ∀ a i, 0 ≤ f a i) : Comp o (fun a => lower (g a)) := by
  apply Comp.lower_of_bounds (s := fun a (s : Finset ι) => ∑ i ∈ s, f a i)
  · effective
  · exact fun a s => sum_le_hasSum s (fun i _ => nn a i) (hs a)
  · intro a ε hε
    exact ((hs a).eventually (lt_mem_nhds (sub_lt_self _ hε))).exists

theorem lower_of_hasSum' {f : ι → ℝ} {t : ℝ}
    (hs : HasSum f t) (hf : Comp o (fun i => lower (f i))) (nn : ∀ i, 0 ≤ f i) :
    Comp o (lower t) :=
  (lower_of_hasSum (fun _ : Oracle => hs) hf.const (fun _ => nn)).app Comp.orcl

/-- Approximation from below. -/
theorem lower_of_tendsto {s : α → ℕ → ℝ}
    (hs : Comp o (fun a n => lower (s a n)))
    (hle : ∀ a n, s a n ≤ f a) (ht : ∀ a, Tendsto (s a) atTop (𝓝 (f a))) :
    Comp o (fun a => lower (f a)) :=
  lower_of_bounds hs hle fun a _ h =>
    ((ht a).eventually (lt_mem_nhds (sub_lt_self _ h))).exists

section
variable {p : Set (α × ι)} {s e : p → ℝ}

private theorem lower_of_error_on (hp : Comp o p) (hs : Comp o s) (he : Comp o e)
    (hb : ∀ y : p, |f y.val.1 - s y| ≤ e y)
    (ht : ∀ a ε, 0 < ε → ∃ i, ∃ h : (a, i) ∈ p, e ⟨_, h⟩ < ε) :
    Comp o (fun a => lower (f a)) := by
  have h (a) (q) : lower (f a) q ↔ ∃ i, ∃ h : (a, i) ∈ p, ↑q < s ⟨_, h⟩ - e ⟨_, h⟩ := by
    rw [real_lower]
    constructor
    · intro h
      obtain ⟨i, hi, he⟩ := ht a _ (half_pos (sub_pos.mpr h))
      let y : p := ⟨_, hi⟩
      have hgap : e y + e y < f a - q := (add_lt_add he he).trans_eq (add_halves _)
      have hlo : f a - e y ≤ s y := sub_le_comm.mp (abs_sub_le_iff.mp (hb y)).1
      refine ⟨i, hi, lt_sub_iff_add_lt.mpr (lt_of_lt_of_le ?_ hlo)⟩
      rw [lt_sub_iff_add_lt, add_assoc]
      exact lt_sub_iff_add_lt'.mp hgap
    · rintro ⟨i, hi, h⟩
      exact h.trans_le (sub_le_comm.mp (abs_sub_le_iff.mp (hb ⟨_, hi⟩)).2)
  exact of_iff₂ h (by effective)

/-- Computation by approximations with an effective guarantee. -/
theorem of_error_on (hp : Comp o p) (hs : Comp o s) (he : Comp o e)
    (hb : ∀ y : p, |f y.val.1 - s y| ≤ e y)
    (ht : ∀ a ε, 0 < ε → ∃ i, ∃ h : (a, i) ∈ p, e ⟨_, h⟩ < ε) :
    Comp o f := by
  refine of_cuts (lower_of_error_on hp hs he hb ht) ?_
  have h : Comp o (fun a => lower (-f a)) := by
    refine lower_of_error_on (s := fun y => -s y) hp (by effective) he (fun y => ?_) ht
    simpa only [← neg_sub', abs_neg] using hb y
  simpa only [neg_neg] using EffReal.upper_neg h

end

theorem of_error {s e : α → ι → ℝ}
    (hs : Comp o s) (he : Comp o e)
    (hb : ∀ a i, |f a - s a i| ≤ e a i) (ht : ∀ a ε, 0 < ε → ∃ i, e a i < ε) :
    Comp o f := by
  refine of_error_on (p := {_x | True}) (by effective) hs.uncurry.compOn he.uncurry.compOn
    (fun _ => hb _ _) (fun a ε h => ?_)
  obtain ⟨i, hi⟩ := ht a ε h
  exact ⟨i, trivial, hi⟩

/-- Monotone rational approximations from below, uniformly for sharp inputs. -/
theorem approx_lower [Sharp α] (hf : Comp o (fun a => lower (f a))) :
    ∃ s : α → ℕ → ℚ, Comp o s ∧ (∀ a, Monotone (s a)) ∧
      (∀ a n, ↑(s a n) < f a) ∧ (∀ a, Tendsto (fun n => (s a n : ℝ)) atTop (𝓝 (f a))) := by
  have hc : Comp o (fun a (q : ℚ) => ↑q < f a) := by effective
  obtain ⟨g, cg, hg, surj⟩ := hc.enumerate fun _ => exists_rat_lt _
  -- Running maximum.
  let s a : ℕ → ℚ := Nat.rec (g a 0) (fun n r => max r (g a (n + 1)))
  have mon (a) : Monotone (s a) := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have hlt (a) (n) : Rat.cast (s a n) < f a := by
    induction n with
    | zero => exact hg a 0
    | succ n ih =>
      rw [show s a (n+1) = max (s a n) (g a (n+1)) from rfl, Rat.cast_max]
      exact max_lt ih (hg ..)
  refine ⟨s, by unfold s; effective, mon, hlt, fun a => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨q, hbq, hq⟩ := exists_rat_btwn hb
    obtain ⟨n, rfl⟩ := surj a q hq
    have hn : g a n ≤ s a n := by
      cases n
      · exact le_rfl
      · exact le_max_right _ _
    exact (eventually_ge_atTop n).mono fun _ h =>
      hbq.trans_le (Rat.cast_le.mpr (hn.trans (mon a h)))
  · exact fun b hb => Eventually.of_forall fun n => (hlt a n).trans hb

theorem approx_lower' {x : ℝ} (hx : Comp o (lower x)) :
    ∃ s : ℕ → ℚ, Comp o s ∧ Monotone s ∧ (∀ n, ↑(s n) < x) ∧
      Tendsto (fun n => (s n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨s, cs, hm, hl, ht⟩ := approx_lower (α := Unit) hx.const
  exact ⟨s (), by effective, hm (), hl (), ht ()⟩

/-- On sharp inputs (in particular for discrete inputs, or a single real
with no input), computability agrees with the conventional formulation using
an algorithm to produce rational approximations with prescribed error. -/
theorem real_iff_cauchy [Sharp α] :
    Comp o f ↔ ∃ s : α → ℕ → ℚ, Comp o s ∧ ∀ a n, |f a - s a n| ≤ 2⁻¹ ^ n := by
  have c : Comp o ((2 : ℝ)⁻¹) := by
    effective
    exact fun _ => two_ne_zero
  constructor
  · intro hf
    have hc : Comp o (fun x : α × ℕ => fun q : ℚ => |f x.1 - q| < 2⁻¹ ^ x.2) := by effective
    have ex (x : α × ℕ) : ∃ q : ℚ, |f x.1 - q| < 2⁻¹ ^ x.2 := by
      have h : (0 : ℝ) < 2⁻¹ ^ x.2 := pow_pos (inv_pos_of_pos zero_lt_two) _
      obtain ⟨q, hl, hu⟩ := exists_rat_btwn (sub_lt_self (f x.1) h)
      exact ⟨q, (abs_of_pos (sub_pos.mpr hu)).trans_lt (sub_lt_comm.mp hl)⟩
    obtain ⟨s, cs, hs⟩ := hc.search ex
    exact ⟨fun a n => s (a, n), by effective, fun a n => (hs (a, n)).le⟩
  · rintro ⟨s, cs, hs⟩
    exact of_error (by effective) (by effective) hs
      (fun _ _ h => exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ one_lt_two))

end Comp

end

/-!
## Arithmetic on the extended line

Here are effectiveness results for EReal and especially ENNReal, as
used for computable measures and integration. In particular, on ENNReal we
can compute lower cuts of products from lower cuts (compatible with the convention that
in the indeterminate case the product is zero), also of infinite sums, etc.

Note: the representations are the very same along inclusions into the
extended line. Thus we can often use `Comp.id`, or transport a result by
definitional equality (e.g. computationally 0 in each type is identical).
-/

section

open scoped ENNReal

variable {o : Oracle} {α ι : Type} [Rep α] [Rep ι] [Disc ι]

namespace EffEReal

variable {f : α → EReal}

@[effective] theorem comp_coe : Comp o (Real.toEReal) :=
  CutRep.comp_val

@[effective] theorem comp_coe_enn : Comp o (ENNReal.toEReal) :=
  CutRep.comp_val

@[effective] theorem comp_top : Comp o (⊤ : EReal) :=
  Comp.of_cuts'
    (Comp.of_iff (fun _ => iff_true_intro (EReal.coe_lt_top _)) (by effective))
    (Comp.of_iff (fun _ => iff_false_intro (not_lt.mpr le_top)) (by effective))

@[effective] theorem comp_bot : Comp o (⊥ : EReal) :=
  Comp.of_cuts'
    (Comp.of_iff (fun _ => iff_false_intro (not_lt.mpr bot_le)) (by effective))
    (Comp.of_iff (fun _ => iff_true_intro (EReal.bot_lt_coe _)) (by effective))

@[effective] theorem comp_zero : Comp o (0 : EReal) :=
  EffReal.comp_zero

@[effective] theorem comp_one : Comp o (1 : EReal) :=
  EffReal.comp_one

@[effective] theorem comp_natCast : Comp o (Nat.cast : ℕ → EReal) :=
  (comp_coe.comp EffReal.comp_natCast).congr (fun _ => EReal.coe_natCast)

@[effective] theorem comp_ofNat (n : ℕ) [n.AtLeastTwo] : Comp o (ofNat(n) : EReal) :=
  comp_natCast.app (Disc.comp n)

@[effective] theorem comp_neg : Comp o (Neg.neg : EReal → EReal) := by
  have hl (x : EReal) (q) : lower (-x) q ↔ upper x (-q) := by
    rw [lower, upper, Rat.cast_neg, EReal.coe_neg]
    exact EReal.lt_neg_comm
  have hu (x : EReal) (q) : upper (-x) q ↔ lower x (-q) := by
    rw [upper, lower, Rat.cast_neg, EReal.coe_neg]
    exact EReal.neg_lt_comm
  exact Comp.of_cuts (Comp.of_iff₂ hl (by effective)) (Comp.of_iff₂ hu (by effective))

@[effective] theorem comp_toENNReal : Comp o (EReal.toENNReal) := by
  change Comp o (fun x : EReal => (x.toENNReal : EReal))
  simp only [EReal.coe_toENNReal_eq_max]
  effective

@[effective] theorem comp_toReal (hf : Comp o f) (ht : ∀ a, f a ≠ ⊤) (hb : ∀ a, f a ≠ ⊥) :
    Comp o (fun a => (f a).toReal) :=
  CutRep.presents.pull <| hf.congr fun a => (EReal.coe_toReal (ht a) (hb a)).symm

end EffEReal

/-- On ENNReal we may also express cuts using internal comparisons with `ofReal`. -/
theorem ennreal_upper {x : ℝ≥0∞} {q} :
    upper x q ↔ x < ENNReal.ofReal q := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, ← EReal.real_coe_toENNReal,
    EReal.coe_toENNReal_eq_max, lt_max_iff, or_iff_right (EReal.coe_ennreal_nonneg x).not_gt]
  exact Iff.rfl

theorem ennreal_lower {x : ℝ≥0∞} {q} :
    lower x q ↔ (q : ℝ) < 0 ∨ ENNReal.ofReal q < x := by
  rcases lt_or_ge (q : ℝ) 0 with h | h
  · have : lower (0 : ℝ) q := real_lower.mpr h
    exact iff_of_true (lt_of_lt_of_le this (EReal.coe_ennreal_nonneg x)) (.inl h)
  · rw [or_iff_right h.not_gt, ← EReal.coe_ennreal_lt_coe_ennreal_iff,
      EReal.coe_ennreal_ofReal, max_eq_left h]
    exact Iff.rfl

namespace EffENNReal

variable {f g : α → ℝ≥0∞}

@[effective] theorem comp_ofReal : Comp o (ENNReal.ofReal) :=
  (EffEReal.comp_toENNReal.comp EffEReal.comp_coe).congr EReal.real_coe_toENNReal

@[effective] theorem comp_top : Comp o (∞ : ℝ≥0∞) :=
  EffEReal.comp_top

@[effective] theorem comp_bot : Comp o (⊥ : ℝ≥0∞) :=
  EffEReal.comp_zero

@[effective] theorem comp_zero : Comp o (0 : ℝ≥0∞) :=
  EffEReal.comp_zero

@[effective] theorem comp_one : Comp o (1 : ℝ≥0∞) :=
  EffEReal.comp_one

@[effective] theorem comp_natCast : Comp o (Nat.cast : ℕ → ℝ≥0∞) :=
  (comp_ofReal.comp EffReal.comp_natCast).congr ENNReal.ofReal_natCast

@[effective] theorem comp_ofNat (n : ℕ) [n.AtLeastTwo] : Comp o (ofNat(n) : ℝ≥0∞) :=
  comp_natCast.app (Disc.comp n)

@[effective low] theorem lower_ofReal {f : α → ℝ}
    (hf : Comp o (fun a => lower (f a))) :
    Comp o (fun a => lower (ENNReal.ofReal (f a))) := by
  have h : Comp o (fun a => lower (max (f a) 0)) := by effective
  exact h.congr fun _ => congrArg (@lower EReal _) EReal.coe_ennreal_ofReal.symm

@[effective low] theorem lower_toReal
    (hf : Comp o (fun a => lower (f a))) (h : ∀ a, f a ≠ ∞) :
    Comp o (fun a => lower ((f a).toReal)) :=
  hf.congr fun a => congrArg (@lower EReal _) (EReal.coe_ennreal_toReal (h a)).symm

@[effective low] theorem upper_ofReal {f : α → ℝ}
    (hf : Comp o (fun a => upper (f a))) :
    Comp o (fun a => upper (ENNReal.ofReal (f a))) := by
  have h : Comp o (fun a => upper (max (f a) 0)) := by effective
  exact h.congr fun _ => congrArg (@upper EReal _) EReal.coe_ennreal_ofReal.symm

@[effective low] theorem upper_toReal
    (hf : Comp o (fun a => upper (f a))) (h : ∀ a, f a ≠ ∞) :
    Comp o (fun a => upper ((f a).toReal)) :=
  hf.congr fun a => congrArg (@upper EReal _) (EReal.coe_ennreal_toReal (h a)).symm

@[effective] theorem comp_toReal
    (hf : Comp o f) (h : ∀ a, f a ≠ ∞) :
    Comp o (fun a => (f a).toReal) :=
  Comp.of_cuts (lower_toReal (by effective) h) (upper_toReal (by effective) h)

@[effective low] theorem lower_iSup {f : α → ι → ℝ≥0∞}
    (hf : Comp o (fun a i => lower (f a i))) :
    Comp o (fun a => lower (⨆ i, f a i)) :=
  Comp.of_iff₂
    (fun _ _ => ennreal_lower.trans (or_congr Iff.rfl lt_iSup_iff)) (by effective)

@[effective low] theorem upper_iInf {f : α → ι → ℝ≥0∞}
    (hf : Comp o (fun a i => upper (f a i))) :
    Comp o (fun a => upper (⨅ i, f a i)) :=
  Comp.of_iff₂ (fun _ _ => ennreal_upper.trans iInf_lt_iff) (by effective)

@[effective low] theorem lower_add
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => lower (f a + g a)) := by
  have hshift (q : ℝ) (s t : EReal) : (q : EReal) < s + t ↔ q - t < s :=
    (EReal.sub_lt_iff (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).symm
  have h (x y : ℝ≥0∞) (q) : lower (x + y) q ↔ ∃ r, lower y (q - r) ∧ lower x r := by
    change (_ : EReal) < ↑(x + y) ↔ _
    rw [EReal.coe_ennreal_add, hshift, EReal.lt_iff_exists_rat_btwn]
    refine exists_congr fun r => and_congr ?_ Iff.rfl
    rw [lower, Rat.cast_sub, EReal.coe_sub, ← hshift, add_comm, hshift]
    exact Iff.rfl
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective low] theorem upper_add
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => upper (f a + g a)) := by
  have hshift {x y q : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y < q ↔ x < q - y :=
    (EReal.lt_sub_iff_add_lt (.inl hy) (.inr hx)).symm
  have h (x y : ℝ≥0∞) (q) : upper (x + y) q ↔ ∃ r, upper x r ∧ upper y (q - r) := by
    have hx := EReal.coe_ennreal_ne_bot x
    have hy := EReal.coe_ennreal_ne_bot y
    change (↑(x + y) : EReal) < _ ↔ _
    rw [EReal.coe_ennreal_add, hshift hx hy, EReal.lt_iff_exists_rat_btwn]
    refine exists_congr fun r => and_congr Iff.rfl ?_
    have hr := EReal.coe_ne_bot (r : ℝ)
    rw [upper, Rat.cast_sub, EReal.coe_sub, ← hshift hr hy, add_comm, hshift hy hr]
    exact Iff.rfl
  exact Comp.of_iff₂ (fun _ _ => h _ _ _) (by effective)

@[effective] theorem comp_add : Comp o (HAdd.hAdd : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) :=
  Comp.curry (Comp.of_cuts (by effective) (by effective))

@[effective low] theorem lower_sub
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => lower (f a - g a)) :=
  Comp.of_iff₂ (fun _ _ => ennreal_lower.trans (or_congr Iff.rfl lt_tsub_iff_right)) (by effective)

@[effective low] theorem upper_sub
    (hf : Comp o (fun a => upper (f a))) (hg : Comp o (fun a => lower (g a)))
    (hne : ∀ a, f a ≠ ∞ ∨ g a ≠ ∞) :
    Comp o (fun a => upper (f a - g a)) := by
  have h {x y : ℝ≥0∞} (hn : x ≠ ∞ ∨ y ≠ ∞) (r : ℝ≥0∞) :
      x - y < r ↔ 0 < r ∧ x < r + y := by
    constructor
    · exact fun hl => ⟨lt_of_le_of_lt zero_le hl, ENNReal.lt_add_of_sub_lt_right hn hl⟩
    · rintro ⟨hr, hx⟩
      rcases le_total x y with hy | hy
      · exact (tsub_eq_zero_of_le hy).trans_lt hr
      · exact ENNReal.sub_lt_of_lt_add hy hx
  exact Comp.of_iff₂ (fun a _ => ennreal_upper.trans (h (hne a) _)) (by effective)

private theorem invRat : Comp o (fun q : ℚ => (ENNReal.ofReal q)⁻¹) := by
  have h (q : ℚ) :
      (ENNReal.ofReal q)⁻¹ = if 0 < q then ENNReal.ofReal (q⁻¹ : ℚ) else ∞ := by
    split
    · rename_i h
      rw [Rat.cast_inv, ENNReal.ofReal_inv_of_pos (Rat.cast_pos.mpr h)]
    · rename_i h
      rw [ENNReal.ofReal_of_nonpos (Rat.cast_nonpos.mpr (not_lt.mp h)), ENNReal.inv_zero]
  rw [funext h]
  effective

@[effective low] theorem lower_inv
    (hf : Comp o (fun a => upper (f a))) :
    Comp o (fun a => lower ((f a)⁻¹)) := by
  have := invRat (o := o)
  refine Comp.of_iff₂
    (fun _ _ => ennreal_lower.trans (or_congr Iff.rfl ENNReal.lt_inv_iff_lt_inv)) ?_
  effective

@[effective low] theorem upper_inv
    (hf : Comp o (fun a => lower (f a))) :
    Comp o (fun a => upper ((f a)⁻¹)) := by
  have := invRat (o := o)
  exact Comp.of_iff₂ (fun _ _ => ennreal_upper.trans ENNReal.inv_lt_iff_inv_lt) (by effective)

@[effective] theorem comp_inv : Comp o (Inv.inv : ℝ≥0∞ → ℝ≥0∞) :=
  Comp.of_cuts (by effective) (by effective)

@[effective low] theorem lower_mul
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => lower (g a))) :
    Comp o (fun a => lower (f a * g a)) := by
  -- Both operands are suprema of finite truncations.
  have hn (x : ℝ≥0∞) (n : ℕ) : min x n ≠ ∞ :=
    (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top n)).ne
  have hs (x : ℝ≥0∞) : (⨆ n : ℕ, min x n) = x := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have h (x y : ℝ≥0∞) : x * y =
      ⨆ n : ℕ, ⨆ m : ℕ, ENNReal.ofReal ((min x n).toReal * (min y m).toReal) := by
    simp only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hn _ _),
      ← ENNReal.mul_iSup, ← ENNReal.iSup_mul, hs]
  simp only [h]
  effective <;> first | exact fun _ => hn _ _ | exact fun _ => ENNReal.toReal_nonneg

@[effective low] theorem lower_div
    (hf : Comp o (fun a => lower (f a))) (hg : Comp o (fun a => upper (g a))) :
    Comp o (fun a => lower (f a / g a)) := by
  simp only [div_eq_mul_inv]
  effective

theorem lower_prod {s : α → Finset ι} {f : α → ι → ℝ≥0∞}
    (hs : Comp o s) (hf : Comp o (fun a i => lower (f a i))) :
    Comp o (fun a => lower (∏ i ∈ s a, f a i)) :=
  Comp.sum_via (fun x : Additive ℝ≥0∞ => lower x.toMul)
    (CutRep.comp_lower.app comp_one)
    (fun h h' => lower_mul h h') (f := fun a i => .ofMul (f a i)) hs hf

theorem lower_pow {n : α → ℕ} (hf : Comp o (fun a => lower (f a))) (hn : Comp o n) :
    Comp o (fun a => lower (f a ^ n a)) := by
  have h (a) : f a ^ n a = ∏ _i ∈ Finset.range (n a), f a := by
    rw [Finset.prod_const, Finset.card_range]
  simp only [h]
  exact lower_prod (by effective) (by effective)

theorem upper_pow {n : α → ℕ} (hf : Comp o (fun a => upper (f a))) (hn : Comp o n) :
    Comp o (fun a => upper (f a ^ n a)) := by
  simpa only [← ENNReal.inv_pow, inv_inv] using upper_inv (lower_pow (lower_inv hf) hn)

@[effective] theorem comp_pow : Comp o (HPow.hPow : ℝ≥0∞ → ℕ → ℝ≥0∞) :=
  Comp.curry <| Comp.of_cuts
    (lower_pow (by effective) (by effective))
    (upper_pow (by effective) (by effective))

@[effective low] theorem lower_ite {p : α → Prop} [DecidablePred p] (hp : Comp o p)
    (hf : Comp o (fun a => lower (f a))) :
    Comp o (fun a => lower (if p a then f a else 0)) :=
  CutRep.comp_lower_ite hp hf (by effective) (fun _ _ => zero_le)

@[effective low] theorem lower_indicator {β : Type} {s : α → Set β} {x : α → β}
    {f : α → β → ℝ≥0∞}
    (hp : Comp o (fun a => x a ∈ s a)) (hf : Comp o (fun a => lower (f a (x a)))) :
    Comp o (fun a => lower ((s a).indicator (f a) (x a))) := by
  classical
  exact lower_ite hp hf

@[effective low] theorem lower_sum {s : α → Finset ι} {f : α → ι → ℝ≥0∞}
    (hs : Comp o s) (hf : Comp o (fun a i => lower (f a i))) :
    Comp o (fun a => lower (∑ i ∈ s a, f a i)) :=
  Comp.sum_via lower (by effective) lower_add hs hf

@[effective low] theorem upper_sum {s : α → Finset ι} {f : α → ι → ℝ≥0∞}
    (hs : Comp o s) (hf : Comp o (fun a i => upper (f a i))) :
    Comp o (fun a => upper (∑ i ∈ s a, f a i)) :=
  Comp.sum_via upper (by effective) upper_add hs hf

@[effective low] theorem lower_tsum {f : α → ι → ℝ≥0∞}
    (hf : Comp o (fun a i => lower (f a i))) :
    Comp o (fun a => lower (∑' i, f a i)) := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  effective

end EffENNReal
end

/-!
## Effective real special functions

We compute π via iterated square roots. We compute exp via lower bounds on
it and its reciprocal, so we needn't even estimate the convergence speed.
This also gives us log.
-/

namespace Comp

variable {α : Type} [Rep α] {o : Oracle} {f g : α → ℝ}

open Real Filter

@[effective] theorem real_pi : Comp o Real.pi := by
  have it (x) (n) : sqrtTwoAddSeries x n = (fun t => √(2 + t))^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [sqrtTwoAddSeries_succ, ih, Function.iterate_succ_apply]
  suffices c : Comp o (fun _ : Unit => Real.pi) from c.app (Disc.comp ())
  refine of_error (s := fun _ n => 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n))
    (e := fun _ n => 1 / 4 ^ n) ?_ ?_ ?_ ?_
  · simp only [it]; effective
  · effective
    exact fun _ => pow_ne_zero _ four_ne_zero
  · intro _ n
    rw [abs_of_pos (sub_pos.mpr (pi_gt_sqrtTwoAddSeries n))]
    exact (sub_lt_iff_lt_add'.mpr (pi_lt_sqrtTwoAddSeries n)).le
  · intro _ ε h
    simp only [one_div, ← inv_pow]
    exact exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ (by norm_num))

-- Use odd powers, so we need not manage positivity of the base.
private theorem lower_exp : Comp o (fun x => lower (Real.exp x)) := by
  let k (n : ℕ) := 2 * n + 1
  have hk (n) : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  refine lower_of_tendsto (s := fun x n => (1 + x / k n) ^ k n) ?_ ?_ ?_
  · unfold k
    effective
    exact fun _ => hk _
  · intro x n
    calc
      _ ≤ Real.exp (x / k n) ^ k n :=
          (odd_two_mul_add_one n).pow_le_pow.mpr ((add_comm ..).trans_le (Real.add_one_le_exp _))
      _ = Real.exp x := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (hk n)]
  · have hv : Tendsto k atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
    exact fun x => (Real.tendsto_one_add_div_pow_exp x).comp hv

@[effective] theorem real_exp : Comp o Real.exp := by
  refine of_cuts lower_exp ?_
  have h : Comp o (fun x => lower (Real.exp (-x))) := lower_exp.comp EffReal.comp_neg
  simpa only [Real.exp_neg, inv_inv] using EffReal.upper_inv h (fun _ => Real.exp_pos _)

@[effective] theorem real_log (hf : Comp o f) (h : ∀ a, f a ≠ 0) :
    Comp o (fun a => Real.log (f a)) := by
  have hp (a) := abs_pos.mpr (h a)
  suffices c : Comp o (fun a => Real.log |f a|) by simpa only [Real.log_abs] using c
  exact of_cuts
    (of_iff₂ (fun a _ => real_lower.trans (Real.lt_log_iff_exp_lt (hp a))) (by effective))
    (of_iff₂ (fun a _ => real_upper.trans (Real.log_lt_iff_lt_exp (hp a))) (by effective))

@[effective] theorem real_rpow (hf : Comp o f) (hg : Comp o g) (h : ∀ a, 0 < f a) :
    Comp o (fun a => f a ^ g a) := by
  rw [funext (fun a => Real.rpow_def_of_pos (h a) (g a))]
  effective
  exact fun a => (h a).ne'

end Comp

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
