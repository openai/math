module

public import OAI.Analysis.Langlands.Age.Profile
public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Splitting a finite family of age profiles into disjoint rays

Preparatory for D8-merger hire. For a family of nonnegative profiles with
finite signals, look at the vectors of values (of the ages of each member
at a group element) normalized by their sum. Only finitely many directions
occur. We can split the total profile into pieces with the same directions,
using lattice operations; hence the pieces are themselves age profiles, and
continuous in any external parameter (if the directions come from a fixed
finite set across all parameters).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands

open Set Age

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {X : Type} [TopologicalSpace X]

/-- Continuous family of compact nonnegative ages; continuity only in mass distance. -/
structure Gleams (f : X → Age G) : Prop where
  nn x : 0 ≤ f x
  compact x : (f x).Compact
  cont : Continuous (fun x => (f x).toProfile)

namespace Gleams

variable {f g : X → Age G}

lemma nonneg (a : Gleams f) x z : 0 ≤ f x z := a.nn x z

lemma const {h : Age G} (hn : 0 ≤ h) (hc : h.Compact) : Gleams (fun _ : X => h) :=
  ⟨fun _ => hn, fun _ => hc, continuous_const⟩

lemma zero : Gleams (fun _ : X => (0 : Age G)) := const le_rfl .zero

lemma add (a : Gleams f) (b : Gleams g) : Gleams (fun x => f x + g x) :=
  ⟨fun x => add_nonneg (a.nn x) (b.nn x), fun x => (a.compact x).add (b.compact x),
    (a.cont.add b.cont).congr (fun x => (toProfile_add (a.compact x)
      (b.compact x) (a.nn x) (b.nn x)).symm)⟩

lemma sum {ι : Type} {f : ι → X → Age G} (s : Finset ι)
    (h : ∀ i, Gleams (f i)) : Gleams (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma smul (a : Gleams f) {c : X → ℝ} (cn : ∀ x, 0 ≤ c x)
    (cc : Continuous c) : Gleams (fun x => c x • f x) := by
  let k : X → NNReal := fun x => ⟨c x, cn x⟩
  have hd : Continuous k :=
    cc.subtype_mk _
  exact ⟨fun x => smul_nonneg (cn x) (a.nn x), fun x => (a.compact x).smul _,
    (hd.smul a.cont).congr (fun x =>
      (toProfile_smul (a.compact x) ⟨c x, cn x⟩).symm)⟩

lemma scale (a : Gleams f) {c : ℝ} (hc : 0 ≤ c) : Gleams (fun x => c • f x) :=
  a.smul (fun _ => hc) continuous_const

lemma inf (a : Gleams f) (b : Gleams g) : Gleams (fun x => f x ⊓ g x) :=
  ⟨fun x => le_inf (a.nn x) (b.nn x), fun x => (a.compact x).inf (b.compact x),
    (a.cont.inf b.cont).congr (fun x => (toProfile_inf (a.compact x) (b.compact x)).symm)⟩

lemma diff (a : Gleams f) (b : Gleams g) : Gleams (fun x => (f x - g x) ⊔ 0) := by
  have hc x := ((a.compact x).sub (b.compact x)).sup Compact.zero
  refine ⟨fun _ => le_sup_right, hc, (a.cont.sub b.cont).congr fun x => ?_⟩
  ext z
  rw [Pi.sub_apply, Profile.sub_apply, toProfile_apply_of_nonneg (hc x) le_sup_right,
      toProfile_apply_of_nonneg (a.compact x) (a.nn x),
      toProfile_apply_of_nonneg (b.compact x) (b.nn x)]
  rfl

end Gleams

variable {ι : Type} [Fintype ι]

structure Palette (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (X : Type) [TopologicalSpace X] (ι : Type) where
  f : ι → X → Age G
  gleams i : Gleams (f i)
  fin i : (range fun p : X × TimeGroup G => (f i p.1).sig p.2).Finite

namespace Palette

variable (P : Palette G X ι)

def total (x : X) := ∑ i, P.f i x

lemma totalG : Gleams P.total := Gleams.sum _ P.gleams

def dir (x : X) (z : TimeGroup G) (i : ι) := P.f i x z / P.total x z

lemma d_nn x z i : 0 ≤ P.dir x z i :=
  div_nonneg ((P.gleams i).nonneg x z) (P.totalG.nonneg x z)

lemma dir_mul x z i : P.dir x z i * P.total x z = P.f i x z := by
  rcases (P.totalG.nonneg x z).eq_or_lt with h|h
  · have le : P.f i x z ≤ P.total x z := by
      rw [total, Age.sum_apply]
      exact Finset.single_le_sum (f := fun j => P.f j x z)
        (fun j _ => (P.gleams j).nonneg ..) (Finset.mem_univ i)
    rw [← h, mul_zero]
    exact le_antisymm ((P.gleams i).nonneg ..) (le.trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'

def colors : Set (ι → ℝ) :=
  {r | ∃ x z, 0 < P.total x z ∧ P.dir x z = r}

lemma finite_colors : P.colors.Finite := by
  let s (i : ι) := range fun p : X × TimeGroup G => (P.f i p.1).sig p.2
  let d (v : ι → ℝ) (i : ι) := v i / ∑ j, v j
  have fin : {v : ι → ℝ | ∀ i, v i ∈ s i}.Finite := Set.Finite.pi' (fun i => P.fin i)
  refine (fin.image d).subset ?_
  rintro _ ⟨x, z, -, rfl⟩
  refine ⟨fun i => (P.f i x).sig z, fun i => ⟨(x, z), rfl⟩, ?_⟩
  funext i
  simp only [d, sig_apply, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (rt_pos z).ne']
  simp [dir, total]

instance : Fintype P.colors := P.finite_colors.fintype

lemma nonneg (r : P.colors) i : 0 ≤ r.val i := by
  rcases r with ⟨_, x, z, -, rfl⟩
  exact P.d_nn x z i

lemma one (r : P.colors) : ∑ i, r.val i = 1 := by
  rcases r with ⟨_, x, z, h, rfl⟩
  simp only [dir, ← Finset.sum_div]
  convert div_self h.ne'
  simp [total]

lemma active (r : P.colors) : ∃ i, 0 < r.val i := by
  by_contra! h
  have : ∑ i, r.val i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
  exact not_lt_of_ge this (by rw [P.one]; exact zero_lt_one)

lemma isolate (r s : P.colors) (ne : s ≠ r) :
    ∃ p : X → Age G, Gleams p ∧
      (∀ x z, P.dir x z = r → p x z = P.total x z) ∧
      ∀ x z, P.dir x z = s → p x z = 0 := by
  obtain ⟨i, h⟩ : ∃ i, s.val i < r.val i := by
    by_contra! h
    apply ne
    apply Subtype.ext
    funext i
    by_contra hi
    have lt : r.val i < s.val i := lt_of_le_of_ne (h i) (Ne.symm hi)
    have : ∑ i, r.val i < ∑ i, s.val i :=
      Finset.sum_lt_sum (fun i _ => h i) ⟨i, Finset.mem_univ i, lt⟩
    simp [P.one] at this
  have pos := sub_pos.mpr h
  refine ⟨_, ((P.gleams i).diff (P.totalG.scale (P.nonneg s i))).scale
    (inv_nonneg.mpr pos.le), ?_, ?_⟩
  · intro x z hr
    simp only [Age.smul_apply, sup_apply, Age.sub_apply, Age.zero_apply]
    rw [← P.dir_mul, hr, ← sub_mul,
      max_eq_left (mul_nonneg pos.le (P.totalG.nonneg x z)), inv_mul_cancel_left₀ pos.ne']
  · intro x z hs
    simp only [Age.smul_apply, sup_apply, Age.sub_apply, Age.zero_apply]
    rw [← P.dir_mul, hs]
    simp

lemma separate (r : P.colors) (l : Finset P.colors) (hr : r ∉ l) :
    ∃ p : X → Age G, Gleams p ∧ (∀ x, p x ≤ P.total x) ∧
      (∀ x z, P.dir x z = r → p x z = P.total x z) ∧
      (∀ s : P.colors, s ∈ l → ∀ x z, P.dir x z = s → p x z = 0) := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨_, P.totalG, fun _ => le_rfl, fun _ _ _ => rfl, by simp⟩
  | insert s l _ ih =>
    simp only [Finset.mem_insert, not_or] at hr
    obtain ⟨p, g, b, a, h⟩ := ih hr.2
    obtain ⟨q, g', a', h'⟩ := P.isolate r s (Ne.symm hr.1)
    refine ⟨_, g.inf g', fun x => inf_le_left.trans (b x),
      fun x z e => by simp [a x z e, a' x z e], ?_⟩
    intro t ht x z e
    rw [inf_apply]
    rcases Finset.mem_insert.mp ht with he|hl
    · subst t; rw [h' x z e, min_eq_right (g.nonneg ..)]
    · rw [h t hl x z e, min_eq_left (g'.nonneg ..)]

structure Dye (P : Palette G X ι) (r : P.colors) where
  p : X → Age G
  gleams : Gleams p
  eq : ∀ x z, P.dir x z = r → p x z = P.total x z
  zero : ∀ x z, P.dir x z ≠ r → p x z = 0

lemma exists_dye (r : P.colors) : Nonempty (Dye P r) := by
  classical
  obtain ⟨p, g, b, a, h⟩ := P.separate r (Finset.univ.erase r) (by simp)
  refine ⟨p, g, a, fun x z e => ?_⟩
  rcases (P.totalG.nonneg x z).eq_or_lt with hm|hm
  · exact le_antisymm ((Age.le_iff.mp (b x) z).trans_eq hm.symm) (g.nonneg ..)
  · exact h ⟨_, x, z, hm, rfl⟩ (Finset.mem_erase.mpr
      ⟨fun he => e (congrArg Subtype.val he), Finset.mem_univ _⟩) x z rfl

def dye (r : P.colors) : Dye P r := Classical.choice (P.exists_dye r)

lemma partition (x : X) (i : ι) :
    ∑ r : P.colors, (r.val i) • (P.dye r).p x = P.f i x := by
  ext z
  simp only [Age.sum_apply, Age.smul_apply]
  rw [← P.dir_mul]
  rcases (P.totalG.nonneg x z).eq_or_lt with hm|hm
  · rw [← hm, mul_zero]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    by_cases e : P.dir x z = r
    · rw [(P.dye r).eq x z e, ← hm, mul_zero]
    · rw [(P.dye r).zero x z e, mul_zero]
  · set r : P.colors := ⟨P.dir x z, x, z, hm, rfl⟩
    rw [Finset.sum_eq_single r]
    · rw [(P.dye r).eq x z rfl]
    · intro s _ ne
      rw [(P.dye s).zero x z (fun he => ne (Subtype.ext he.symm)), mul_zero]
    · simp

lemma fragment (r : P.colors) (x : X) (i : ι) :
    (r.val i) • (P.dye r).p x ≤ P.f i x := by
  rw [← P.partition]
  exact Finset.single_le_sum (f := fun s : P.colors => s.val i • (P.dye s).p x)
    (fun s _ => smul_nonneg (P.nonneg ..) ((P.dye s).gleams.nn x)) (Finset.mem_univ r)

lemma sep (x : X) {r s : P.colors} (ne : r ≠ s) :
    (P.dye r).p x ⊓ (P.dye s).p x = 0 := by
  ext z
  rw [inf_apply, Age.zero_apply]
  by_cases e : P.dir x z = r
  · rw [(P.dye s).zero x z (fun h => ne (Subtype.ext (e.symm.trans h))),
      min_eq_right ((P.dye r).gleams.nonneg ..)]
  · rw [(P.dye r).zero x z e, min_eq_left ((P.dye s).gleams.nonneg ..)]

end Palette

end Weave

end OAI.NumberTheory.Langlands.BlochKato
