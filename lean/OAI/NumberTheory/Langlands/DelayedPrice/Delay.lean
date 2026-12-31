module

public import OAI.NumberTheory.Langlands.DelayDef
public import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Basic properties of delayed prices
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter Topology CategoryTheory Limits

namespace DelayedPrice

variable {C : TriCat} (D : DelayedPrice C)

/-- Filter of good approximants. -/
def near : Filter (Price C) where
  sets := {s | ∃ S : Set C, S.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ P : Price C, D.Fits P → (∀ X ∈ S, P.mass X ≤ D.mass X + ε) → P ∈ s}
  univ_sets := ⟨_, Set.finite_empty, _, zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨S, hS, ε, hε, h⟩ hts
    exact ⟨S, hS, ε, hε, fun P f m => hts (h P f m)⟩
  inter_sets := by
    rintro _ _ ⟨S, hS, ε, hε, h⟩ ⟨T, hT, δ, hδ, g⟩
    refine ⟨_, hS.union hT, _, lt_min hε hδ, fun P f m => ⟨h P f ?_, g P f ?_⟩⟩
    · exact fun X x => (m X (.inl x)).trans (by gcongr; exact min_le_left ..)
    · exact fun X x => (m X (.inr x)).trans (by gcongr; exact min_le_right ..)

lemma eventually_near_iff {p : Price C → Prop} :
    (∀ᶠ P in D.near, p P) ↔ ∃ S : Set C, S.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ P : Price C, D.Fits P → (∀ X ∈ S, P.mass X ≤ D.mass X + ε) → p P :=
  Iff.rfl

lemma frequently_near {p : Price C → Prop} (h : D.Approx p) :
    ∃ᶠ P in D.near, p P := by
  intro hn
  obtain ⟨S, hS, ε, hε, hn⟩ := D.eventually_near_iff.mp hn
  obtain ⟨P, hp, f, m⟩ := h S hS hε
  exact hn P f m hp

instance near_neBot : D.near.NeBot :=
  (frequently_true_iff_neBot _).mp (D.frequently_near D.approx)

lemma eventually_fits : ∀ᶠ P in D.near, D.Fits P :=
  D.eventually_near_iff.mpr ⟨_, Set.finite_empty, _, zero_lt_one, fun _ f _ => f⟩

lemma tendsto_mass (X : C) :
    Tendsto (fun P : Price C => P.mass X) D.near (𝓝 (D.mass X)) := by
  refine tendsto_order.2 ⟨fun _ h => ?_, fun b h => ?_⟩
  · exact D.eventually_fits.mono fun _ f => h.trans_le (f.mass X)
  · obtain ⟨ε, hε, hε'⟩ := exists_between (sub_pos.mpr h)
    exact D.eventually_near_iff.mpr ⟨_, Set.finite_singleton X, ε, hε, fun _ _ m =>
      (m X rfl).trans_lt (by linarith)⟩

private lemma tendsto_error (X : C) :
    Tendsto (fun P : Price C => D.K * Real.sqrt (P.mass X * (P.mass X - D.mass X)))
      D.near (𝓝 0) := by
  have h := D.tendsto_mass X
  simpa using (h.mul (h.sub_const (D.mass X))).sqrt.const_mul D.K

lemma tendsto_Z (X : C) :
    Tendsto (fun P : Price C => P.Z X) D.near (𝓝 (D.Z X)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (D.eventually_fits.mono fun _ f => f.charge X) (D.tendsto_error X)

lemma tendsto_r (p : ℝ) (X : C) :
    Tendsto (fun P : Price C => P.r p X) D.near (𝓝 (D.r p X)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (D.eventually_fits.mono fun _ f => f.test p X) (D.tendsto_error X)

variable {A X B Y : C}

lemma add (t : C.ext A X B) : D.Z X = D.Z A + D.Z B :=
  tendsto_nhds_unique_of_eventuallyEq (D.tendsto_Z X)
    ((D.tendsto_Z A).add (D.tendsto_Z B)) (Eventually.of_forall fun P => P.add t)

lemma isCharge : IsCharge D.Z := @D.add

lemma mass_nonneg (X : C) : 0 ≤ D.mass X :=
  ge_of_tendsto' (D.tendsto_mass X) fun P => P.mass_nonneg X

lemma mass_triangle (t : C.ext A X B) : D.mass X ≤ D.mass A + D.mass B :=
  le_of_tendsto_of_tendsto' (D.tendsto_mass X)
    ((D.tendsto_mass A).add (D.tendsto_mass B)) fun P => P.mass_triangle t

lemma mass_susp (s : C.susp X Y) : D.mass Y = D.mass X :=
  tendsto_nhds_unique_of_eventuallyEq (D.tendsto_mass Y) (D.tendsto_mass X)
    (Eventually.of_forall fun P => P.mass_susp s)

lemma mass_of_isZero (h : IsZero X) : D.mass X = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (D.tendsto_mass X) tendsto_const_nhds
    (Eventually.of_forall fun P => P.mass_of_isZero h)

lemma mass_iso (e : X ≅ Y) : D.mass X = D.mass Y :=
  tendsto_nhds_unique_of_eventuallyEq (D.tendsto_mass X) (D.tendsto_mass Y)
    (Eventually.of_forall fun P => P.mass_iso e)

lemma norm_Z_le_mass (X : C) : ‖D.Z X‖ ≤ D.mass X :=
  le_of_tendsto_of_tendsto' (D.tendsto_Z X).norm (D.tendsto_mass X)
    fun P => P.norm_Z_le_mass X

lemma r_nonneg (p : ℝ) (X : C) : 0 ≤ D.r p X :=
  ge_of_tendsto' (D.tendsto_r p X) fun P => P.r_nonneg p X

lemma r_le_mass (p : ℝ) (X : C) : D.r p X ≤ D.mass X :=
  le_of_tendsto_of_tendsto' (D.tendsto_r p X) (D.tendsto_mass X)
    fun P => P.r_le_mass p X

lemma r_triangle (p : ℝ) (t : C.ext A X B) : D.r p X ≤ D.r p A + D.r p B :=
  le_of_tendsto_of_tendsto' (D.tendsto_r p X)
    ((D.tendsto_r p A).add (D.tendsto_r p B)) fun P => P.r_triangle p t

lemma r_susp (s : C.susp X Y) (p : ℝ) : D.r (p + 1) Y = D.r p X :=
  tendsto_nhds_unique_of_eventuallyEq (D.tendsto_r _ Y) (D.tendsto_r _ X)
    (Eventually.of_forall fun P => P.r_susp s p)

lemma abs_r_sub_left (p : ℝ) (t : C.ext A X B) : |D.r p X - D.r p A| ≤ D.mass B :=
  le_of_tendsto_of_tendsto' ((D.tendsto_r p X).sub (D.tendsto_r p A)).abs (D.tendsto_mass B)
    fun P => P.abs_r_sub_left p t

lemma abs_r_sub_right (p : ℝ) (t : C.ext A X B) : |D.r p X - D.r p B| ≤ D.mass A :=
  le_of_tendsto_of_tendsto' ((D.tendsto_r p X).sub (D.tendsto_r p B)).abs (D.tendsto_mass A)
    fun P => P.abs_r_sub_right p t

end DelayedPrice
end OAI.NumberTheory.Langlands
