module

public import OAI.NumberTheory.Langlands.Bose.Zone

/-!
# Families of additive paths

A path is encoded by a `Fan` (nonempty list of endpoints). The profile
of a path (`low`) is the **minimum** (unlike the maximum `Fan.prof`).
A forest (all the paths we want to use) attains their **maximum**.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Forest

open Tensor Roots

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type} [Fintype J] [Nonempty J]

def low (v : Fan E) (z : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => aff (v.e i) z

theorem low_le (v : Fan E) (i : v.I) (z) : low v z ≤ aff (v.e i) z :=
  Finset.inf'_le (fun i => aff (v.e i) z) (Finset.mem_univ i)

theorem bottleneck (v : Fan E) (z) : ∃ i, low v z = aff (v.e i) z :=
  let ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => aff (v.e i) z)
  ⟨i, h⟩

theorem low_pl (v : Fan E) : IsPL (low v) := by
  unfold low
  simp_rw [Finset.inf'_univ_eq_ciInf]
  exact IsPL.iInf (u := fun i => aff (v.e i)) (fun i => .aff _)

def profile (P : J → Fan E) (z : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => low (P j) z

section
variable (P : J → Fan E)

theorem le_profile (j : J) (z) : low (P j) z ≤ profile P z :=
  Finset.le_sup' (fun j => low (P j) z) (Finset.mem_univ j)

theorem best (z) : ∃ j, profile P z = low (P j) z :=
  let ⟨j, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => low (P j) z)
  ⟨j, h⟩

theorem pl : IsPL (profile P) := by
  unfold profile
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact IsPL.iSup (u := fun j => low (P j)) (fun j => low_pl _)

end

def Path (v : Fan E) {K : Type} [Field K] (σ : Stage E K) (q : ℕ)
    {A : Type} [CommRing A] [Algebra K A] (s : Back E K A) (x : Sheet E A) (y : A) : Prop :=
  ∃ u : v.I → A, ∑ i, u i = y ∧
    (∀ i, Hidden q s (u i)) ∧ ∀ i, Taps σ s x (u i) (v.e i)

def Common (v Z : Fan E) (a : AffineEnd E) : Prop :=
  ∀ i, ∃ w ∈ Z, v.e i + w = a

variable {P : J → Fan E} {Z : Fan E}

private theorem sound {a} (j : J) (ha : Common (P j) Z a) (z) :
    aff a z ≤ profile P z + Z.prof z := by
  obtain ⟨i, hi⟩ := bottleneck (P j) z
  obtain ⟨w, hw, rfl⟩ := ha i
  rw [aff_add, ← hi]
  exact add_le_add (le_profile P j z) (Fan.le_prof hw z)

def On (P : J → Fan E) (t : Finset (AffineEnd E)) :=
  ∀ j i, (P j).e i ∈ t

/-- Union, over paths, of the intersections of all edge translates. -/
theorem common {t} (pt : On P t)
    (inj : Set.InjOn Prod.snd (t : Set (AffineEnd E)))
    (hZ : Zone Z) (fit : Z.Fits t) :
    ∃ (G : Fan E) (d : AffineEnd E), (∀ a ∈ G, ∃ j, Common (P j) Z a) ∧
      (∀ z, G.prof z = profile P z + Z.prof z) ∧ G.Peak d := by
  classical
  let s := (Finset.univ.biUnion (fun j => (P j + Z).set)).filter
    (fun a => ∃ j, Common (P j) Z a)
  have spec (a) : a ∈ s ↔ ∃ j, Common (P j) Z a := by
    refine Finset.mem_filter.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨j, hj⟩ := h
    obtain ⟨w, hw, rfl⟩ := hj (Classical.ofNonempty)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Fan.mem_set.mpr
      (Fan.mem_add.mpr ⟨_, Fan.mem .., _, hw, rfl⟩)⟩
  have hit (z) : ∃ a ∈ s, aff a z = profile P z + Z.prof z := by
    obtain ⟨j, hj⟩ := best P z
    obtain ⟨i, hi⟩ := bottleneck (P j) z
    obtain ⟨w, hw, he, h⟩ := fit z
    refine ⟨(P j).e i + w, (spec _).mpr ⟨j, fun k => ?_⟩, by rw [aff_add, hj, hi, he]⟩
    obtain ⟨v, hv, eq⟩ := h _ (pt j i) _ (pt j k) (hi ▸ low_le _ k z)
    exact ⟨_, hv, eq.symm⟩
  obtain ⟨d, hd, hfee⟩ := hit 0
  have : Nonempty (↥s) := ⟨⟨d, hd⟩⟩
  let G : Fan E := ⟨↥s, Subtype.val⟩
  have g (a) : a ∈ G → a ∈ s := by rintro ⟨i, rfl⟩; exact i.property
  have fee : d.2 = profile P 0 := by simpa [hZ.peak.fee] using hfee
  refine ⟨G, d, (fun a ha => (spec a).mp (g a ha)), fun z => ?_, G.mem ⟨_, hd⟩, ?_⟩
  · apply le_antisymm
    · refine Fan.prof_le fun a ha => ?_
      obtain ⟨j, hj⟩ := (spec a).mp (g a ha)
      exact sound j hj z
    obtain ⟨a, ha, he⟩ := hit z
    rw [← he]
    exact Fan.le_prof (G.mem ⟨_, ha⟩) z
  · have top (a) (ha : a ∈ s) (l : d.2 ≤ a.2) : a ∈ t ∧ d.2 = a.2 := by
      obtain ⟨j, hj⟩ := (spec a).mp ha
      obtain ⟨i, hi⟩ := bottleneck (P j) 0
      have le := le_profile P j 0
      rw [hi, aff_zero, ← fee] at le
      obtain ⟨w, hw, rfl⟩ := hj i
      rcases hZ.peak.lt w hw with rfl|h
      · rw [add_zero] at l ⊢
        exact ⟨pt _ _, le_antisymm l le⟩
      · exact (l.not_gt ((add_lt_of_neg_right _ h).trans_le le)).elim
    intro a ha
    rcases lt_or_ge a.2 d.2 with h|h
    · exact .inr h
    · obtain ⟨m,e⟩ := top a (g a ha) h
      exact .inl (inj m (top d hd le_rfl).1 e.symm)

end OAI.NumberTheory.Langlands.Bose.Forest
