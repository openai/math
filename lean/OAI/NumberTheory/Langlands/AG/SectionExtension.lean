module

public import OAI.NumberTheory.Langlands.AG.ClearCuts
public import OAI.NumberTheory.Langlands.AG.QC.Powers.GlobalClear

/-!
# Consequences of extension

This intermediate interface forgets multiplicative coherence.
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {j : Y ⟶ X}
variable {L : Line X} {F : QC X}

/-- For an open cut by `L`, a clearing family: eventually, the sections
have exactly this nonvanishing locus; multiplication clears denominators. -/
structure Clearing (j : Y ⟶ X) (L : Line X) (t : ∀ n : ℤ, (L.pow n).sheaf.Sec) : Prop where
  away : ∀ᶠ n in atTop, (t n).nonvanishing = Set.range (ptMap j)
  extend {F : QC X} (u : ((pull j).obj F).Sec) :
    ∀ᶠ n in atTop, ∃ v : (F.twist L n).Sec, v.pull j = u.tensor ((t n).pull j)

/-- Extension for all cuts. -/
def SectionExtension (X : Space k) : Prop :=
  ∀ {Y : Space k} {j : Y ⟶ X} {L : Line X}, OpenImm j → L.cls.Cut (Set.range (ptMap j)) →
    ∃ t, Clearing j L t

private lemma exists_int {D : ℤ → Type*} (z : ∀ i, D i)
    (t : ∀ n : ℕ, D n) : ∃ t' : ∀ i : ℤ, D i, ∀ n : ℕ, t' n = t n :=
  ⟨fun
    | .ofNat n => t n
    | .negSucc _ => z _, fun _ ↦ rfl⟩

private lemma eventually_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n, fun i hi ↦ ?_⟩
  rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega)]
  exact hn _ (by omega)

lemma clearing_of_powers [IsScheme X] [CompactSpace X.Pt] (hq : CompactOverlaps X)
    (hj : OpenImm j) {s : L.sheaf.Sec} (hr : Set.range (ptMap j) = s.nonvanishing)
    {t : ∀ n : ℕ, (L.pow n).sheaf.Sec} (ht : Powers s t)
    (ha : ∀ n, 0 < n → (t n).nonvanishing = s.nonvanishing) :
    ∃ t', Clearing j L t' := by
  obtain ⟨t', he⟩ := exists_int (D := fun i ↦ (L.pow i).sheaf.Sec) (fun _ ↦ 0) t
  refine ⟨t', eventually_int ((eventually_gt_atTop 0).mono ?_), ?_⟩
  · intro n hn
    rw [he, hr, ha n hn]
  · intro F u
    apply eventually_int
    simp only [he]
    exact ht.extend hj hr hq u

variable {t : ∀ n : ℤ, (L.pow n).sheaf.Sec}

lemma Clearing.local_cut (ht : Clearing j L t)
    (M : Line X) {V : Set Y.Pt} (hv : (M.pull j).cls.Cut V) :
    ∀ᶠ n : ℤ in atTop, ∃ W, (M.cls + n • L.cls).Cut W ∧ ptMap j ⁻¹' W = V := by
  obtain ⟨u, rfl⟩ := Pic.cut_cls.mp hv
  refine ((ht.extend (F := M.sheaf) u).and ht.away).mono ?_
  rintro n ⟨⟨v, hv⟩, ha⟩
  let N := M.mul (L.pow n)
  refine ⟨v.nonvanishing, ⟨N, v, by simp [N], rfl⟩, ?_⟩
  rw [← v.nonvanishing_pull N.isLine.isBundle, hv]
  refine (u.nonvanishing_tensor ((t n).pull j) ((L.pow n).pull j).isLine.isBundle).trans ?_
  rw [(t n).nonvanishing_pull (L.pow n).isLine.isBundle, ha,
    Set.preimage_range, Set.inter_univ]

lemma SectionExtension.clearsCuts (se : SectionExtension X) : Pic.ClearsCuts X := by
  intro Y j ξ η V hj hu hv
  induction ξ
  rename_i L
  induction η
  rename_i M
  obtain ⟨_, ht⟩ := se hj hu
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.local_cut M hv)
  refine eventually_atTop.mpr ⟨n+1, fun m hm ↦ ?_⟩
  obtain ⟨W, hw, hw'⟩ := hn (m-1) (by omega)
  have h := hw.add hu
  rw [add_assoc, sub_smul, one_smul, sub_add_cancel] at h
  rwa [← hw', Set.image_preimage_eq_inter_range]

end OAI.NumberTheory.Langlands.AG
