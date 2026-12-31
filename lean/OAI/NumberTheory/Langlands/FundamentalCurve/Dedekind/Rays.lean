module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Opens

/-!
# The rational ray presentation of the frame of opens of the real line

For P2 recovery § "Coefficients and exponents". The relations are exactly for
rounded, inhabited, disjoint, located (two-sided open Dedekind) cuts. Sufficiency
uses a continuous-induction version of the chain of overlapping intervals argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind

open TopologicalSpace

/-- Two-sided Dedekind cuts with truth values in a frame. `L p` says p is strictly
below, `R q` says q strictly above. -/
@[ext]
structure Rays (Λ : Type*) [Order.Frame Λ] where
  L : ℚ → Λ
  R : ℚ → Λ
  round_L : ∀ p, L p = ⨆ r, ⨆ (_ : p < r), L r
  round_R : ∀ q, R q = ⨆ r, ⨆ (_ : r < q), R r
  inhabited_L : (⨆ p, L p) = ⊤
  inhabited_R : (⨆ q, R q) = ⊤
  disjoint : ∀ q, L q ⊓ R q = ⊥
  located : ∀ p q, p < q → L p ⊔ R q = ⊤

namespace Rays

variable {Λ : Type*} [Order.Frame Λ] (C : Rays Λ) {p q : ℚ}

/-- The standard opens are a cut. -/
def standard : Rays (Opens ℝ) where
  L p := ⟨Set.Ioi p, isOpen_Ioi⟩
  R q := ⟨Set.Iio q, isOpen_Iio⟩
  round_L p := by
    refine SetLike.ext fun x => ?_
    simp only [Opens.mem_iSup]
    constructor
    · intro h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (p : ℝ) < x from h)
      exact ⟨r, Rat.cast_lt.mp hr, hr'⟩
    · rintro ⟨r, hr, hr'⟩
      exact ((Rat.cast_lt (K := ℝ)).mpr hr).trans hr'
  round_R q := by
    refine SetLike.ext fun x => ?_
    simp only [Opens.mem_iSup]
    constructor
    · intro h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show x < (q : ℝ) from h)
      exact ⟨r, Rat.cast_lt.mp hr', hr⟩
    · rintro ⟨r, hr, hr'⟩
      exact lt_trans (show x < (r : ℝ) from hr') (Rat.cast_lt.mpr hr)
  inhabited_L := top_unique fun x _ => Opens.mem_iSup.mpr (exists_rat_lt x)
  inhabited_R := top_unique fun x _ => Opens.mem_iSup.mpr (exists_rat_gt x)
  disjoint q := bot_unique fun x h => lt_asymm (show x < (q : ℝ) from h.2) h.1
  located p q hpq := top_unique fun x _ =>
    (lt_or_ge (p : ℝ) x).imp id (fun h => h.trans_lt (Rat.cast_lt.mpr hpq))

/-- Postcomposition. -/
def map {Λ' : Type*} [Order.Frame Λ'] (f : FrameHom Λ Λ') : Rays Λ' where
  L p := f (C.L p)
  R q := f (C.R q)
  round_L p := by rw [C.round_L p]; simp only [map_iSup]
  round_R q := by rw [C.round_R q]; simp only [map_iSup]
  inhabited_L := by rw [← map_iSup, C.inhabited_L, map_top]
  inhabited_R := by rw [← map_iSup, C.inhabited_R, map_top]
  disjoint q := by rw [← map_inf, C.disjoint, map_bot]
  located p q h := by rw [← map_sup, C.located _ _ h, map_top]

theorem anti_L : Antitone C.L := by
  intro p q h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rw [C.round_L p]
  exact le_iSup₂_of_le q h le_rfl

theorem mono_R : Monotone C.R := by
  intro p q h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rw [C.round_R q]
  exact le_iSup₂_of_le p h le_rfl

theorem disjoint_of_ge (h : q ≤ p) : C.L p ⊓ C.R q = ⊥ :=
  bot_unique ((inf_le_inf_right _ (C.anti_L h)).trans_eq (C.disjoint q))

theorem shrink {U : Opens ℝ} {x : ℝ} (hx : x ∈ U) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < b ∧ Set.Icc (a : ℝ) b ⊆ U := by
  obtain ⟨_, _, ⟨h, h'⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (U.isOpen.mem_nhds hx)
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn h
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn h'
  exact ⟨a, b, hax, hxb, fun _ hy => sub ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩⟩

-- Chain step: overlap p < r.
private theorem span {a p q r : ℚ} (h : p < r) :
    C.L a ⊓ C.R q ≤ (C.L a ⊓ C.R r) ⊔ (C.L p ⊓ C.R q) := by
  calc
    _ = (C.L a ⊓ C.R q) ⊓ (C.L p ⊔ C.R r) := by rw [C.located _ _ h, inf_top_eq]
    _ ≤ _ := by
      rw [inf_sup_left]
      exact sup_le (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
        (le_sup_of_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))

-- Extend a local bound on intervals to the whole closed interval. The supremum
-- reached by overlapping good intervals can't stall.
private theorem chain {a b : ℚ} {z : Λ}
    (h : ∀ x ∈ Set.Icc (a : ℝ) b, ∃ p q : ℚ, (p : ℝ) < x ∧ x < q ∧ C.L p ⊓ C.R q ≤ z) :
    C.L a ⊓ C.R b ≤ z := by
  by_contra fail
  let S : Set ℝ := (fun r : ℚ => (r : ℝ)) '' {r | C.L a ⊓ C.R r ≤ z}
  have ha : (a : ℝ) ∈ S := ⟨a, (C.disjoint a).le.trans bot_le, rfl⟩
  have ne : S.Nonempty := ⟨_, ha⟩
  have bd : ∀ x ∈ S, x ≤ (b : ℝ) := by
    rintro _ ⟨r, hr, rfl⟩
    by_contra! gt
    exact fail ((inf_le_inf_left _ (C.mono_R (Rat.cast_lt.mp gt).le)).trans hr)
  have bdd : BddAbove S := ⟨_, fun _ hx => bd _ hx⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := h _ ⟨le_csSup bdd ha, csSup_le ne bd⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hpr⟩ := exists_lt_of_lt_csSup ne hp
  exact hq.not_ge (le_csSup bdd ⟨q, (C.span (Rat.cast_lt.mp hpr)).trans (sup_le hr hpq), rfl⟩)

variable {U W : Opens ℝ}

/-- Evaluation on arbitrary opens, using rational intervals with closed bounds. -/
def eval (U : Opens ℝ) : Λ :=
  ⨆ a : ℚ, ⨆ b : ℚ, ⨆ (_ : Set.Icc (a : ℝ) b ⊆ U), C.L a ⊓ C.R b

theorem le_eval {a b : ℚ} (h : Set.Icc (a : ℝ) b ⊆ U) : C.L a ⊓ C.R b ≤ C.eval U :=
  le_iSup₂_of_le a b (le_iSup_of_le h le_rfl)

theorem eval_le {z : Λ} (h : ∀ a b : ℚ, Set.Icc (a : ℝ) b ⊆ U → C.L a ⊓ C.R b ≤ z) :
    C.eval U ≤ z :=
  iSup₂_le fun a b => iSup_le (h a b)

theorem eval_mono (h : U ≤ W) : C.eval U ≤ C.eval W :=
  C.eval_le fun _ _ s => C.le_eval fun _ hx => h (s hx)

-- To bound a meet with a join.
private theorem eval_inf_le {z w : Λ}
    (h : ∀ a b : ℚ, Set.Icc (a : ℝ) b ⊆ U → (C.L a ⊓ C.R b) ⊓ w ≤ z) :
    C.eval U ⊓ w ≤ z := by
  simp only [eval, iSup_inf_eq]
  exact iSup₂_le fun a b => iSup_le (h a b)

/-- Extension to a frame map. -/
def extend : FrameHom (Opens ℝ) Λ where
  toFun := C.eval
  map_top' := by
    refine top_unique ?_
    calc
      (⊤ : Λ) = (⨆ a, C.L a) ⊓ (⨆ b, C.R b) := by rw [C.inhabited_L, C.inhabited_R, inf_idem]
      _ ≤ C.eval ⊤ := by
        rw [iSup_inf_eq]
        refine iSup_le fun a => ?_
        rw [inf_iSup_eq]
        exact iSup_le fun b => C.le_eval (Set.subset_univ _)
  map_inf' U W := by
    refine le_antisymm (le_inf (C.eval_mono inf_le_left) (C.eval_mono inf_le_right)) ?_
    refine C.eval_inf_le fun a b h => ?_
    rw [inf_comm]
    refine C.eval_inf_le fun p q h' => ?_
    rw [inf_inf_inf_comm, ← C.anti_L.map_sup, ← C.mono_R.map_inf]
    apply C.le_eval
    rw [Rat.cast_max, Rat.cast_min, ← Set.Icc_inter_Icc]
    exact fun _ hx => ⟨h hx.2, h' hx.1⟩
  map_sSup' S := by
    refine le_antisymm (C.eval_le fun a b h => ?_) (sSup_le ?_)
    · refine C.chain fun x hx => ?_
      obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.mp (h hx)
      obtain ⟨p, q, hp, hq, sub⟩ := shrink hxU
      exact ⟨p, q, hp, hq, (C.le_eval sub).trans (le_sSup (Set.mem_image_of_mem _ hU))⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact C.eval_mono (le_sSup hU)

theorem extend_L (p : ℚ) : C.extend (standard.L p) = C.L p := by
  refine le_antisymm (C.eval_le fun a b h => ?_) ?_
  · rcases le_total a b with hab | hab
    · have hpa : (p : ℝ) < a := h ⟨le_rfl, Rat.cast_le.mpr hab⟩
      exact inf_le_left.trans (C.anti_L (Rat.cast_lt.mp hpa).le)
    · rw [C.disjoint_of_ge hab]; exact bot_le
  · rw [C.round_L p]
    refine iSup₂_le fun a ha => ?_
    rw [← inf_top_eq (C.L a), ← C.inhabited_R, inf_iSup_eq]
    exact iSup_le fun b => C.le_eval fun _ hx => (Rat.cast_lt.mpr ha).trans_le hx.1

theorem extend_R (q : ℚ) : C.extend (standard.R q) = C.R q := by
  refine le_antisymm (C.eval_le fun a b h => ?_) ?_
  · rcases le_total a b with hab | hab
    · have hbq : (b : ℝ) < q := h ⟨Rat.cast_le.mpr hab, le_rfl⟩
      exact inf_le_right.trans (C.mono_R (Rat.cast_lt.mp hbq).le)
    · rw [C.disjoint_of_ge hab]; exact bot_le
  · rw [C.round_R q]
    refine iSup₂_le fun b hb => ?_
    rw [← top_inf_eq (C.R b), ← C.inhabited_L, iSup_inf_eq]
    exact iSup_le fun a => C.le_eval fun _ hx => hx.2.trans_lt (Rat.cast_lt.mpr hb)

theorem eval_map {Λ' : Type*} [Order.Frame Λ'] (f : FrameHom Λ Λ') (U : Opens ℝ) :
    (C.map f).eval U = f (C.eval U) := by
  simp only [eval, map_iSup, map_inf]
  rfl

theorem standard_eval (U : Opens ℝ) : standard.eval U = U := by
  refine le_antisymm (standard.eval_le fun a b h => ?_) ?_
  · rintro x ⟨(ha : (a : ℝ) < x), (hb : x < (b : ℝ))⟩
    exact h ⟨ha.le, hb.le⟩
  · intro x hx
    obtain ⟨a, b, ha, hb, sub⟩ := shrink hx
    exact standard.le_eval sub ⟨ha, hb⟩

variable (Λ) in
/-- Restriction to the two families of rational rays: frame homs on opens of ℝ
correspond exactly to Dedekind cuts. -/
def presentation : FrameHom (Opens ℝ) Λ ≃ Rays Λ where
  toFun := standard.map
  invFun := extend
  left_inv f := FrameHom.ext fun U =>
    (standard.eval_map f U).trans (congrArg f (standard_eval U))
  right_inv C := Rays.ext (funext C.extend_L) (funext C.extend_R)

end Rays

end OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind
