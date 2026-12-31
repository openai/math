module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
public import OAI.Analysis.AsymptoticField.ISum

/-!
# Summation over hyperfinite sets

First, `colNat` identifies polynomially bounded hypernaturals with
nonnegative integers in `cInt`. Then we set up sums.

The resulting version of `isum` is for arbitrary hyperfinite index sets.
As there, summands can depend on external parameters with no
`NearlyInternal` assumption whatsoever in those parameters; they only need to
be `NearlyInternalOn` in the index being summed over.

Assumptions:
* `S.card.Poly`: set has polynomially bounded size
* `NearlyInternalOn f S.carrier`: nearly-internal summand
* `ModelVectorSpace` target

Then `S.sum f` has the expected properties with estimates paying
`‖S.card.colNat‖` (≤1 if `S.card.Small`). We define it via `isum` by
enumeration; computation also works with representatives.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Hyper

/-! ## Integer indices -/

variable [Scale] {n : Hyper ℕ} {x : 𝓡}

theorem Poly.repInt (hn : n.Poly) {N : RepresentativeSequence ℕ} (h : Represents N n) :
    RepInt (fun i => N i) n.colNat := by
  simpa only [RepInt, Int.cast_natCast] using hn.represents_colNat h

theorem Poly.colNat_mem (hn : n.Poly) : n.colNat ∈ cInt :=
  (hn.repInt (show Represents n.seq n from n.mk_seq)).mem

theorem via_int {I : RepresentativeSequence ℤ} (h : RepInt I x) (p : 0 ≤ x) :
    let i := mk fun k => (I k).toNat
    i.Poly ∧ i.colNat = x := by
  have r : (mk fun k => (I k).toNat).up.ProjectsTo x := by
    refine projectsTo_mk.mpr (h.congr ?_)
    filter_upwards [(RepInt.zero.le_iff h).mp p] with k hk
    exact_mod_cast (Int.toNat_of_nonneg hk).symm
  exact ⟨r.moderate, r.col⟩

theorem exists_colNat (h : x ∈ cInt) (p : 0 ≤ x) : ∃ i : Hyper ℕ, i.Poly ∧ i.colNat = x := by
  obtain ⟨_, hi⟩ := mem_cInt_iff.mp h
  exact ⟨_, via_int hi p⟩

theorem exists_poly_colNat_norm {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : Hyper ℕ, 0 < n ∧ n.Poly ∧ ‖n.colNat‖ = r := by
  obtain ⟨z, hz, p, e⟩ := exists_int_norm r hr
  obtain ⟨n, hn, rfl⟩ := exists_colNat hz p.le
  refine ⟨n, ?_, hn, e⟩
  have n0 : 0 ≤ n := n.zero_le_nat
  exact n0.lt_of_ne fun h => p.ne (colNat_zero.symm.trans (congrArg colNat h))

end Hyperfinite.Hyper

namespace Hyperfinite

/-! ## Hyperfinite sets -/

variable {α : Type}

namespace Hyper

def card (S : Hyper (Finset α)) : Hyper ℕ := ⌜(↧S).card⌝

def range (n : Hyper ℕ) : Hyper (Finset ℕ) := ⌜Finset.range ↧n⌝

@[simp] theorem card_range (n : Hyper ℕ) : n.range.card = n := by transfer i; simp

@[simp] theorem mem_range {n k : Hyper ℕ} : k ∈ n.range ↔ k < n := by transfer i; simp

def carrier (S : Hyper (Finset α)) : Set (Hyper α) := {x | x ∈ S}

@[simp] theorem mem_carrier {S : Hyper (Finset α)} {x : Hyper α} :
    x ∈ S.carrier ↔ x ∈ S := Iff.rfl

theorem mem_iff_ev {s : RepresentativeSequence (Finset α)}
    {S : Hyper (Finset α)} (hs : Represents s S)
    {x : RepresentativeSequence α} {X : Hyper α} (hx : Represents x X) :
    X ∈ S ↔ (Ev i, x i ∈ s i) := by cases hs; cases hx; rfl

variable [Nonempty α]

/-- Arbitrary fixed enumeration in `[1, s.card]`. -/
def enumStd (s : Finset α) : ℤ → α :=
  Classical.epsilon (fun e => Set.BijOn e (Finset.Icc 1 (s.card : ℤ)) s)

theorem bijOn_enumStd (s : Finset α) :
    Set.BijOn (enumStd s) (Finset.Icc 1 (s.card : ℤ)) s := by
  let t := Finset.Icc 1 (s.card : ℤ)
  exact Classical.epsilon_spec (p := fun e : ℤ → α => Set.BijOn e t s)
    (t.finite_toSet.exists_bijOn_of_encard_eq (by simp [t, -Finset.coe_Icc]))

end Hyper

variable [Scale]

namespace Hyper

variable {n : Hyper ℕ} {S : Hyper (Finset α)}

private theorem rep_lo : RepInt 1 (cceil 1) :=
  by rw [cceil_eq_self RepInt.one.mem]; exact RepInt.one

private theorem represents_hi (h : S.card.Poly)
    {s : RepresentativeSequence (Finset α)} (hs : Represents s S) :
    RepInt (fun i => (s i).card) (cfloor S.card.colNat) := by
  have hm := h.repInt (N := fun i => (s i).card) (by cases hs; rfl)
  rwa [cfloor_eq_self hm.mem]

theorem Poly.isize (h : n.Poly) : isize 1 n.colNat = n.colNat := by
  rw [AsymptoticField.isize, cfloor_eq_self h.colNat_mem, cceil_eq_self RepInt.one.mem,
    add_sub_cancel_right, max_eq_left h.colNat_nonneg]

variable [Nonempty α]

/-- Enumeration with 1-based indices in `cInt`. -/
def enum (S : Hyper (Finset α)) (j : 𝓡) : Hyper α :=
  mk (fun i => enumStd (S.seq i) ⌊reprSeq j i + 1 / 2⌋)

theorem represents_enum {s : RepresentativeSequence (Finset α)}
    (hs : Represents s S) {J : RepresentativeSequence ℤ} {j : 𝓡} (hj : RepInt J j) :
    Represents (fun i => enumStd (s i) (J i)) (S.enum j) := by
  have he := (hj.eq_iff (repInt_round (represents_reprSeq j) hj.mem)).mp rfl
  have se := mk_eq.mp ((show mk s = S from hs).trans S.mk_seq.symm)
  apply mk_eq.mpr
  internal i [he, se]
  rw [he, se]

theorem niOn_enum (S : Hyper (Finset α)) :
    NearlyInternalOn S.enum (AsymptoticField.irange 1 S.card.colNat) :=
  ⟨fun i x => enumStd (reprSeq S i) ⌊x + 1 / 2⌋, fun _ _ hj hj' =>
    represents_enum (represents_reprSeq S) (repInt_round hj' hj.1)⟩

theorem Poly.enum_mem (h : S.card.Poly) {j}
    (hj : j ∈ AsymptoticField.irange 1 S.card.colNat) : S.enum j ∈ S := by
  obtain ⟨J, hJ⟩ := mem_cInt_iff.mp hj.1
  have hs := represents_reprSeq S
  rw [mem_iff_ev hs (represents_enum hs hJ)]
  have hm := (mem_irange_iff_ev rep_lo (represents_hi h hs) hJ).mp hj
  internal i [hm]
  exact (bijOn_enumStd _).mapsTo hm

theorem Poly.niOn_enum_comp (h : S.card.Poly)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    {f : Hyper α → E} (hf : NearlyInternalOn f S.carrier) :
    NearlyInternalOn (fun i => f (S.enum i)) (AsymptoticField.irange 1 S.card.colNat) :=
  hf.comp S.niOn_enum fun _ => h.enum_mem

end Hyper

/-! ## Summation -/

variable [Nonempty α] {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

variable {S : Hyper (Finset α)} {f g : Hyper α → E}

namespace Hyper

/-- Hyperfinite sum. Defined via `isum` by enumeration. Agrees with an
internal sum projected from any internal representative of the summand
(see `RepOn.hyperSum` for the precise hypotheses). -/
@[no_expose] def sum (S : Hyper (Finset α)) (f : Hyper α → E) : E :=
  isum 1 S.card.colNat (fun i => f (S.enum i))

omit [NormedSpace 𝓡 E] in
theorem sum_isum (S : Hyper (Finset α)) (f : Hyper α → E) :
    S.sum f = isum 1 S.card.colNat (fun i => f (S.enum i)) := Eq.symm rfl

omit [NormedSpace 𝓡 E] in
theorem sum_congr (h : S.card.Poly) (hfg : ∀ x ∈ S, f x = g x) : S.sum f = S.sum g :=
  isum_congr fun _ hi => hfg _ (h.enum_mem hi)

end Hyper

theorem RepOn.hyperSum
    [∀ i, SeminormedAddCommGroup (E₀ i)] [∀ i, NormedSpace ℝ (E₀ i)] [ModelNorm E E₀]
    {F : ∀ i, α → E₀ i} (hF : RepOn F f S.carrier) (h : S.card.Poly)
    {s : RepresentativeSequence (Finset α)} (hs : Represents s S) :
    Represents (fun i => ∑ j ∈ s i, F i j) (S.sum f) := by
  have hrep : RepOnInt (fun i j => F i (Hyper.enumStd (s i) j)) (fun j => f (S.enum j))
      (irange 1 S.card.colNat) :=
    fun _ hj _ hJ => hF (h.enum_mem hj) (Hyper.represents_enum hs hJ)
  refine (hrep.isum Hyper.rep_lo (Hyper.represents_hi h hs)).congr (holds_of_all fun i => ?_)
  have hb := Hyper.bijOn_enumStd (s i)
  exact Finset.sum_nbij _ hb.mapsTo hb.injOn hb.surjOn (fun _ _ => rfl)

namespace Hyper

theorem projectsTo_sum {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hyper (α → E)} {f : Hyper α → Col E}
    (h : S.card.Poly) (hF : ∀ j ∈ S, (F j).ProjectsTo (f j)) :
    ⌜∑ j ∈ ↧S, ↧F j⌝.ProjectsTo (S.sum f) := by
  obtain ⟨s, (rfl : mk _ = _)⟩ := exists_represents S
  obtain ⟨G, (rfl : mk _ = _)⟩ := exists_represents F
  have hg : RepOn G f (mk s).carrier := by
    rintro x j hj (rfl : mk _ = _)
    exact projectsTo_mk.mp (hF _ hj)
  exact projectsTo_mk.mpr (RepOn.hyperSum hg h (show Represents s _ from rfl))

end Hyper

variable [ModelVectorSpace E E₀]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X} {f : X → Hyper α → E}

theorem NearlyInternalOn.hyperSum_var {S : X → Hyper (Finset α)} (hS : NearlyInternalOn S s)
    (h : ∀ x ∈ s, (S x).card.Poly)
    (hf : NearlyInternalOn (fun p : X × Hyper α => f p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ S p.1}) :
    NearlyInternalOn (fun x => (S x).sum (f x)) s := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨T, hT⟩ := hS
  obtain ⟨F, hF⟩ := hf
  refine ⟨fun i x => ∑ j ∈ T i x, F i (x, j), fun a x hx ha => ?_⟩
  have hFx : RepOn (fun i j => F i (a i, j)) (f x) (S x).carrier :=
    fun _ j hj hJ => @hF _ (x, j) ⟨hx, hj⟩ (ha.prod hJ)
  exact RepOn.hyperSum hFx (h x hx) (hT hx ha)

theorem NearlyInternalOn.hyperSum (h : S.card.Poly)
    (hf : NearlyInternalOn (fun p : X × Hyper α => f p.1 p.2) (s ×ˢ S.carrier)) :
    NearlyInternalOn (fun x => S.sum (f x)) s :=
  NearlyInternalOn.hyperSum_var (NearlyInternalOn.const S) (fun _ _ => h) hf

end

namespace Hyper

theorem sum_const (h : S.card.Poly) (x : E) :
    S.sum (fun _ => x) = S.card.colNat • x := by rw [sum_isum, isum_const, h.isize]

theorem sum_zero (h : S.card.Poly) :
    S.sum (fun _ => (0 : E)) = 0 := by rw [sum_const h, smul_zero]

theorem sum_add (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier)
    (hg : NearlyInternalOn g S.carrier) :
    S.sum (fun j => f j + g j) = S.sum f + S.sum g :=
  isum_add (h.niOn_enum_comp hf) (h.niOn_enum_comp hg)

theorem sum_sub (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier)
    (hg : NearlyInternalOn g S.carrier) :
    S.sum (fun j => f j - g j) = S.sum f - S.sum g :=
  isum_sub (h.niOn_enum_comp hf) (h.niOn_enum_comp hg)

theorem sum_neg (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier) :
    S.sum (fun j => -f j) = -S.sum f :=
  isum_neg (h.niOn_enum_comp hf)

theorem sum_smul (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier) (r : 𝓡) :
    S.sum (fun j => r • f j) = r • S.sum f :=
  isum_smul (h.niOn_enum_comp hf) _

theorem sum_nonneg {f : Hyper α → 𝓡} (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier)
    (h' : ∀ j ∈ S, 0 ≤ f j) :
    0 ≤ S.sum f :=
  isum_nonneg (h.niOn_enum_comp hf) fun _ hi => h' _ (h.enum_mem hi)

theorem norm_sum_le (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier) {r : ℝ}
    (h' : ∀ j ∈ S, ‖f j‖ ≤ r) :
    ‖S.sum f‖ ≤ ‖S.card.colNat‖ * r := by
  have := norm_isum_bound (h.niOn_enum_comp hf) fun _ hi => h' _ (h.enum_mem hi)
  simpa only [sum_isum, h.isize]

theorem Small.norm_sum_le (h : S.card.Small) (hf : NearlyInternalOn f S.carrier) {r : ℝ} (hr : 0 ≤ r)
    (h' : ∀ j ∈ S, ‖f j‖ ≤ r) :
    ‖S.sum f‖ ≤ r :=
  (Hyper.norm_sum_le h.poly hf h').trans (mul_le_of_le_one_left hr h.norm_le)

theorem Small.slow_sum {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hyper (α → G)} (h : S.card.Small) (hf : ∀ i ∈ S, (f i).Slow) :
    ⌜∑ i ∈ ↧S, ↧f i⌝.Slow := by
  have mod : ∀ i ∈ S.carrier, (f i).Moderate := fun i hi => (hf i hi).moderate
  rw [(projectsTo_sum h.poly (fun i hi => (mod i hi).represents)).slow_iff]
  exact h.norm_sum_le (NearlyInternalOn.hcol
    (by ni_hyper) mod) zero_le_one fun i hi => (hf i hi).norm_le

section
variable {D : Type} {D₀ : ℕ → Type} [Model D D₀]
  [NormedAddCommGroup D] [NormedSpace 𝓡 D] [ModelVectorSpace D D₀]

theorem sum_map (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier)
    {L : E → D} (hL : NearlyInternal L)
    (hsub : ∀ x y, L (x - y) = L x - L y) :
    S.sum (fun j => L (f j)) = L (S.sum f) :=
  isum_map (h.niOn_enum_comp hf) hL hsub

theorem sum_linear [FiniteDimensional 𝓡 E] (h : S.card.Poly) (hf : NearlyInternalOn f S.carrier)
    (L : E →ₗ[𝓡] D) :
    S.sum (fun j => L (f j)) = L (S.sum f) :=
  isum_linear (h.niOn_enum_comp hf) L

end

theorem sum_comm {β : Type} [Nonempty β] {T : Hyper (Finset β)}
    (h : S.card.Poly) (ht : T.card.Poly) {f : Hyper α → Hyper β → E}
    (hf : NearlyInternalOn (fun p : Hyper α × Hyper β => f p.1 p.2) (S.carrier ×ˢ T.carrier)) :
    S.sum (fun j => T.sum (f j)) = T.sum (fun k => S.sum (fun j => f j k)) := by
  simp only [sum_isum]
  refine isum_comm (g := fun i j => f (S.enum i) (T.enum j)) ?_
  exact hf.comp ((S.niOn_enum.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)).prod
    (T.niOn_enum.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)))
    (fun _ hp => ⟨h.enum_mem hp.1, ht.enum_mem hp.2⟩)

/-! ## Reindexing -/

theorem sum_eq_single (hs : S.card.Poly)
    {f : Hyper α → E} {x : Hyper α} (hx : x ∈ S) (h : ∀ y ∈ S, y ≠ x → f y = 0) :
    S.sum f = f x := by
  classical
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨a, ha⟩ := exists_represents (f x)
  have hF : RepOn (fun i j => if j = x.seq i then a i else 0) f S.carrier := by
    rintro j _ hy (rfl : mk _ = _)
    by_cases e : mk j = x
    · rw [e]
      exact ha.congr (by transfer i [e]; exact (ite_eq_left e).symm)
    · rw [h _ hy e]
      exact Represents.zero.congr (by transfer i [e]; exact (ite_eq_right e).symm)
  refine (RepOn.hyperSum hF hs (show Represents S.seq S from S.mk_seq)).eq (ha.congr ?_)
  transfer i [hx]
  simp [hx]

/-- Reindex along internal injection, given support in its image. -/
theorem sum_inj {β : Type} [Nonempty β] {T : Hyper (Finset β)}
    (h : S.card.Poly) (ht : T.card.Poly)
    (e : Hyper (α → β)) (hm : Set.MapsTo (e ·) S.carrier T.carrier)
    (hi : Set.InjOn (e ·) S.carrier)
    {g : Hyper β → E} (hg : NearlyInternalOn g T.carrier)
    (supp : ∀ k ∈ T, (¬∃ j ∈ S, e j = k) → g k = 0)
    (hfg : ∀ j ∈ S, f j = g (e j)) :
    S.sum f = T.sum g := by
  classical
  let w j k := if e j = k then g k else 0
  have c : S.sum (fun j => T.sum (w j)) = T.sum (fun k => S.sum (fun j => w j k)) :=
    sum_comm h ht <|
      (NearlyInternalOn.cut_eq (NearlyInternalOn.happ
        (NearlyInternalOn.const e) NearlyInternalOn.id.fst) NearlyInternalOn.id.snd).ni_ite .mv
        (hg.comp NearlyInternalOn.id.snd (fun _ hp => hp.1.2)) (.const _)
  refine Eq.trans (sum_congr h ?_) (c.trans (sum_congr ht ?_))
  · intro j hj
    rw [hfg j hj, sum_eq_single ht (hm hj) (fun _ _ ne => ite_eq_right (Ne.symm ne))]
    exact (ite_eq_left rfl).symm
  · intro k hk
    by_cases hit : ∃ j ∈ S, e j = k
    · obtain ⟨j, hj, rfl⟩ := hit
      rw [sum_eq_single h hj]
      · exact ite_eq_left rfl
      · exact fun x hx ne => ite_eq_right fun e => ne (hi hx hj e)
    · refine Eq.trans (sum_congr h ?_) ((sum_zero h).trans (supp k hk hit).symm)
      exact fun j hj => ite_eq_right fun e => hit ⟨j, hj, e⟩

/-- Reindex along internal bijection. -/
theorem sum_bij {β : Type} [Nonempty β] {T : Hyper (Finset β)}
    (h : S.card.Poly) (ht : T.card.Poly)
    (e : Hyper (α → β)) (he : Set.BijOn (e ·) S.carrier T.carrier)
    {g : Hyper β → E} (hg : NearlyInternalOn g T.carrier)
    (hfg : ∀ j ∈ S, f j = g (e j)) :
    S.sum f = T.sum g :=
  sum_inj h ht e he.mapsTo he.injOn hg (fun _ hk hy => (hy (he.surjOn hk)).elim) hfg

/-! ## Range of naturals -/

section
variable {n : Hyper ℕ} {f : Hyper ℕ → E}

theorem Poly.card_range (h : n.Poly) : n.range.card.Poly := by rwa [Hyper.card_range]

theorem sum_range_sub (h : n.Poly) (hf : NearlyInternalOn f {j | j ≤ n}) :
    n.range.sum (fun j => f (j + 1) - f j) = f n - f 0 := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨F, hF⟩ := hf
  obtain ⟨N, hN⟩ := exists_represents n
  have hr : Represents (fun i => Finset.range (N i)) n.range := by cases hN; rfl
  have he : RepOn (fun i j => F i (j + 1) - F i j) (fun j => f (j + 1) - f j)
      n.range.carrier := by
    intro x j hj hx
    have ht : j < n := mem_range.mp hj
    have hx' : Represents (fun i => x i + 1) (j + 1) := by cases hx; rfl
    exact (hF (hsucc_le ht) hx').sub (hF ht.le hx)
  have h0 : Represents (fun _ => 0) (0 : Hyper ℕ) := rfl
  refine (RepOn.hyperSum he h.card_range hr).eq (((hF (le_refl n) hN).sub
    (hF n.zero_le_nat h0)).congr ?_)
  exact holds_of_all fun i => (Finset.sum_range_sub _ _).symm

theorem sum_range_add {n m : Hyper ℕ} (hn : n.Poly) (hm : m.Poly)
    {f : Hyper ℕ → E} (hf : NearlyInternalOn f (n + m).range.carrier) :
    (n + m).range.sum f = n.range.sum f + m.range.sum (fun i => f (n + i)) := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := E) (Z₀ := E₀)
  obtain ⟨F, hF⟩ := hf
  obtain ⟨N, hN⟩ := exists_represents n
  obtain ⟨M, hM⟩ := exists_represents m
  cases hN; cases hM
  have top : Represents (fun i => Finset.range (N i + M i)) (mk N + mk M).range := rfl
  have fst : RepOn F f (mk N).range.carrier :=
    fun _ j hj => hF (by transfer i [hj]; simp at hj ⊢; omega)
  have snd : RepOn (fun i x => F i (N i + x)) (fun j => f (mk N + j)) (mk M).range.carrier :=
    fun _ j hj hx => hF (by transfer i [hj]; simp at hj ⊢; exact hj) (by cases hx; rfl)
  have r₁ : Represents (fun i => Finset.range (N i)) (mk N).range := rfl
  have r₂ : Represents (fun i => Finset.range (M i)) (mk M).range := rfl
  refine (RepOn.hyperSum hF (hn.add hm).card_range top).eq
    (((RepOn.hyperSum fst hn.card_range r₁).add (RepOn.hyperSum snd hm.card_range r₂)).congr ?_)
  exact holds_of_all fun i => (Finset.sum_range_add _ _ _).symm

@[simp] theorem sum_range_one (f : Hyper ℕ → E) :
    (1 : Hyper ℕ).range.sum f = f 0 := by
  rw [sum_congr poly_one.card_range (g := fun _ => f 0) ?_, sum_const poly_one.card_range]
  · simp
  · intro j hj
    rw [show j = 0 by transfer i [hj]; simpa using hj]

theorem sum_range_succ (h : n.Poly) (hf : NearlyInternalOn f (n + 1).range.carrier) :
    (n + 1).range.sum f = n.range.sum f + f n := by
  rw [sum_range_add h poly_one hf, sum_range_one, add_zero]

@[simp] theorem sum_range_zero (f : Hyper ℕ → E) :
    (0 : Hyper ℕ).range.sum f = 0 := by
  refine (sum_congr poly_zero.card_range ?_).trans (sum_zero poly_zero.card_range)
  intro j hj; exfalso; transfer i [hj]; simp at hj

end

/-- Sum over the half-open integer range, using `colNat` to change index. -/
theorem sum_range_eq_isum {n : Hyper ℕ} {f : 𝓡 → E}
    (hn : n.Poly) (hf : NearlyInternalOn f (AsymptoticField.irange 0 (n.colNat - 1))) :
    n.range.sum (fun i => f i.colNat) = isum 0 (n.colNat - 1) f := by
  obtain ⟨g, hg, hstep, he⟩ :=
    (niOn_and_isum_half_open (zero_mem _) hn.colNat_mem hn.colNat_nonneg).mp ⟨hf, rfl⟩
  have hi : NearlyInternalOn colNat {i | i ≤ n} :=
    ⟨fun _ i => (i : ℝ), fun _ _ h => (hn.mono h).represents_colNat⟩
  have h := sum_range_sub hn (hg.comp hi fun _ h =>
    ⟨(hn.mono h).colNat_mem, (hn.mono h).colNat_nonneg, hn.colNat_mono h⟩)
  rw [colNat_zero, he] at h
  refine Eq.trans (sum_congr hn.card_range ?_) h
  intro i hi
  have lt := mem_range.mp hi
  have p := hn.mono lt.le
  rw [p.colNat_succ, hstep i.colNat ((mem_irange_sub_one hn.colNat_mem).mpr
    ⟨p.colNat_mem, p.colNat_nonneg, hn.colNat_strictMono lt⟩)]

/-! ## Telescoping -/

open Set (Icc)

variable {i j : Hyper ℕ} {f : Hyper ℕ → E}

/-- Transfer a predicate on increments across a chain, when preserved
under summation. -/
private theorem telescope (h : i ≤ j) (hj : j.Poly)
    (hf : NearlyInternalOn f (Icc i j)) {P : E → Prop}
    (step : ∀ k, i ≤ k → k < j → P (f (k + 1) - f k))
    (sum : ∀ {S : Hyper (Finset ℕ)} {d : Hyper ℕ → E}, S.card ≤ j → NearlyInternalOn d S.carrier →
      (∀ k ∈ S, P (d k)) → P (S.sum d)) :
    P (f j - f i) := by
  have hg : NearlyInternalOn (fun k => f (i + k)) {k | k ≤ j - i} := by
    refine hf.comp (by ni_hyper) fun k (hk : k ≤ j - i) => ?_
    constructor <;> transfer n [h, hk] <;> omega
  have eq := sum_range_sub (hj.sub i) hg
  rw [add_zero, add_tsub_cancel_of_le h] at eq
  rw [← eq]
  refine sum (by simp) ((hg.comp (by ni_hyper) ?_).sub (hg.mono ?_)) ?_
  · exact fun _ hk => hsucc_le (mem_range.mp hk)
  · exact fun _ hk => (mem_range.mp hk).le
  · intro k hk
    rw [← add_assoc]
    rw [mem_range] at hk
    apply step <;> transfer n [hk] <;> omega

theorem telescope_norm (h : i ≤ j) (hj : j.Small) {r : ℝ} (hr : 0 ≤ r)
    (hf : NearlyInternalOn f (Icc i j))
    (step : ∀ k, i ≤ k → k < j → ‖f (k + 1) - f k‖ ≤ r) :
    ‖f j - f i‖ ≤ r :=
  telescope h hj.poly hf (P := fun x => ‖x‖ ≤ r) step
    fun s g => (hj.mono s).norm_sum_le g hr

theorem telescope_le (h : i ≤ j) (hj : j.Poly)
    {f : Hyper ℕ → 𝓡} (hf : NearlyInternalOn f (Icc i j))
    (step : ∀ k, i ≤ k → k < j → f k ≤ f (k + 1)) :
    f i ≤ f j :=
  sub_nonneg.mp <| telescope h hj hf (fun k l r => sub_nonneg.mpr (step k l r))
    fun s g => sum_nonneg (hj.mono s) g

theorem telescope_ge (h : i ≤ j) (hj : j.Poly)
    {f : Hyper ℕ → 𝓡} (hf : NearlyInternalOn f (Icc i j))
    (step : ∀ k, i ≤ k → k < j → f (k + 1) ≤ f k) :
    f j ≤ f i :=
  neg_le_neg_iff.mp <| telescope_le h hj hf.neg (fun k l r => neg_le_neg (step k l r))

theorem telescope_eq (h : i ≤ j) (hj : j.Poly) (hf : NearlyInternalOn f (Icc i j))
    (step : ∀ k, i ≤ k → k < j → f k = f (k + 1)) :
    f i = f j := by
  symm
  rw [← sub_eq_zero]
  exact telescope h hj hf (P := fun x => x = 0) (fun k l r => sub_eq_zero.mpr (step k l r).symm)
    fun s _ h => (sum_congr (hj.mono s) h).trans (sum_zero (hj.mono s))

theorem chain_eq {n : Hyper ℕ} (hn : n.Poly)
    (hf : NearlyInternalOn f {j | j ≤ n}) (h : ∀ j < n, f j = f (j + 1)) : f 0 = f n :=
  telescope_eq n.zero_le_nat hn (hf.mono Set.Icc_subset_Iic_self) fun k _ => h k

end Hyper
end Hyperfinite

end

end OAI.Analysis.AsymptoticField
