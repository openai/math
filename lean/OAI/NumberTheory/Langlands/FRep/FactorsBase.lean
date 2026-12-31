module

public import OAI.NumberTheory.Langlands.FRep.FRepClassSimple

/-!
# Jordan–Hölder

We construct the multiset `X.factors` of simple constituents. The uniqueness
argument uses common refinement for two short exact sequences.
-/

public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable {X Y Z} {U V : FRep k G}

theorem SES.iso_left (e : X.SES Y Z) (h : Z.dim = 0) : Y.Iso X :=
  (e.isSubquotient_left.iso_of_dim (by rw [e.dim, h, add_zero])).symm

theorem SES.iso_right (e : X.SES Y Z) (h : X.dim = 0) : Y.Iso Z :=
  (e.isSubquotient_right.iso_of_dim (by rw [e.dim, h, zero_add])).symm

/-! ### Common refinement -/

variable (Y) in
theorem exists_diamond (S T : Y.Subrep) :
    ∃ B, (Y.sub (S ⊓ T)).SES (Y.sub S) B ∧ B.SES (Y.quot T) (Y.quot (S ⊔ T)) := by
  let f : (Y.sub S).Hom (Y.quot T) := (Y.mkQ T).comp (Y.subtype S)
  let p : (Y.quot T).Hom (Y.quot (S ⊔ T)) :=
    (Y.mkQ (S ⊔ T)).liftQ T (by rw [ker_mkQ]; exact le_sup_right)
  refine ⟨(Y.quot T).sub f.range, ?_, ?_⟩
  · refine ⟨Y.inclusion inf_le_left, f.rangeRestrict,
      Y.inclusion_injective _, f.rangeRestrict_surjective, ?_⟩
    rintro ⟨x, hx⟩
    rw [Subtype.ext_iff, f.rangeRestrict_val]
    change Y.mkQ T x = 0 ↔ _
    rw [mkQ_eq_zero]
    refine ⟨fun hx' => ⟨⟨x, hx, hx'⟩, rfl⟩, ?_⟩
    rintro ⟨⟨y, _, hy⟩, h⟩
    have : y = x := congrArg Subtype.val h
    exact this ▸ hy
  · refine ⟨(Y.quot T).subtype f.range, p, subtype_injective .., ?_, ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := Y.mkQ_surjective (S ⊔ T) z
      exact ⟨Y.mkQ T x, rfl⟩
    rw [exact_iff, range_subtype]
    refine le_antisymm ?_ ?_
    · intro z hz
      obtain ⟨x, rfl⟩ := Y.mkQ_surjective T z
      change Y.mkQ (S ⊔ T) x = 0 at hz
      rw [mkQ_eq_zero, Subrepresentation.mem_sup] at hz
      obtain ⟨y, hy, w, hw, rfl⟩ := hz
      rw [map_add, (Y.mkQ_eq_zero T).mpr hw, add_zero]
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      change Y.mkQ (S ⊔ T) x = 0
      exact (Y.mkQ_eq_zero _).mpr ((le_sup_left : S ≤ S ⊔ T) hx)

/-- The four "cells" simultaneously refining the two short exact sequences. -/
theorem SES.refinement (e : X.SES Y Z) (d : U.SES Y V) :
    ∃ A B C D : FRep k G, A.SES X B ∧ C.SES Z D ∧ A.SES U C ∧ B.SES V D := by
  obtain ⟨S, hS, hS'⟩ := e.exists_sub
  obtain ⟨T, hT, hT'⟩ := d.exists_sub
  obtain ⟨B, h₁, h₂⟩ := Y.exists_diamond S T
  obtain ⟨C, h₃, h₄⟩ := Y.exists_diamond T S
  rw [inf_comm T S] at h₃
  rw [sup_comm T S] at h₄
  exact ⟨_, _, _, _, h₁.congr (.refl _) hS.symm (.refl _),
    h₄.congr (.refl _) hS' (.refl _), h₃.congr (.refl _) hT.symm (.refl _),
    h₂.congr (.refl _) hT' (.refl _)⟩

/-! ### Existence and uniqueness -/

/-- Obtain a multiset by repeatedly decomposing by short exact sequences. -/
private inductive HasFactors : FRep k G → Multiset (Irr k G) → Prop
  | zero {X : FRep k G} : X.dim = 0 → HasFactors X 0
  | simple {X : FRep k G} {i : Irr k G} : X.Iso i.out → HasFactors X {i}
  | ses {X Y Z : FRep k G} {m n} :
      X.SES Y Z → HasFactors X m → HasFactors Z n → HasFactors Y (m + n)

namespace HasFactors

variable {m n : Multiset (Irr k G)}

private theorem of_iso (e : Y.Iso X) : HasFactors X m → HasFactors Y m
  | .zero h => .zero (e.dim.trans h)
  | .simple h => .simple (e.trans h)
  | .ses d hx hz => .ses (d.congr (.refl _) e.symm (.refl _)) hx hz

private theorem of_simple (h : X.Simple) : HasFactors X {X.irr h} :=
  .simple X.out_cl.symm

private theorem exists_factors (Y : FRep k G) : ∃ m, HasFactors Y m := by
  induction Y using ses_induction with
  | zero Y h => exact ⟨_, .zero h⟩
  | step X Y Z e h ih =>
    obtain ⟨_, ih⟩ := ih
    exact ⟨_, .ses e (of_simple h) ih⟩

/-- Every decomposition can be rearranged to refine any given short exact sequence. -/
private theorem split (h : HasFactors Y m) (e : U.SES Y V) :
    ∃ a b, HasFactors U a ∧ HasFactors V b ∧ m = a + b := by
  induction h generalizing U V with
  | zero h =>
    have := e.dim
    exact ⟨_, _, .zero (by omega), .zero (by omega), by simp⟩
  | @simple Y i h =>
    rcases (h.simple.mpr i.simple_out).ses e with hx | hz
    · exact ⟨_, _, .zero hx, .simple ((e.iso_right hx).symm.trans h), by rw [zero_add]⟩
    · exact ⟨_, _, .simple ((e.iso_left hz).symm.trans h), .zero hz, by rw [add_zero]⟩
  | ses d _ _ ih₁ ih₂ =>
    obtain ⟨A, B, C, D, e₁, e₂, e₃, e₄⟩ := d.refinement e
    obtain ⟨_, _, hA, hB, rfl⟩ := ih₁ e₁
    obtain ⟨_, _, hC, hD, rfl⟩ := ih₂ e₂
    exact ⟨_, _, .ses e₃ hA hC, .ses e₄ hB hD, add_add_add_comm ..⟩

private theorem eq_zero (h : HasFactors Y m) (hy : Y.dim = 0) : m = 0 := by
  induction h with
  | zero => rfl
  | @simple _ i h => exact ((h.simple.mpr i.simple_out).dim_pos.ne' hy).elim
  | ses e _ _ ih₁ ih₂ =>
    have := e.dim
    rw [ih₁ (by omega), ih₂ (by omega), zero_add]

private theorem eq_simple (h : HasFactors Y m) {i : Irr k G} (hy : Y.Iso i.out) :
    m = {i} := by
  induction h with
  | zero h => exact ((hy.simple.mpr i.simple_out).dim_pos.ne' h).elim
  | simple h => rw [(Irr.iso_out ..).mp (h.symm.trans hy)]
  | ses e h₁ h₂ ih₁ ih₂ =>
    rcases (hy.simple.mpr i.simple_out).ses e with hx | hz
    · rw [h₁.eq_zero hx, zero_add]
      exact ih₂ ((e.iso_right hx).symm.trans hy)
    · rw [h₂.eq_zero hz, add_zero]
      exact ih₁ ((e.iso_left hz).symm.trans hy)

private theorem unique (h : HasFactors Y m) (h' : HasFactors Y n) : m = n := by
  induction h generalizing n with
  | zero h => exact (h'.eq_zero h).symm
  | simple h => exact (h'.eq_simple h).symm
  | ses e _ _ ih₁ ih₂ =>
    obtain ⟨_, _, h₁, h₂, rfl⟩ := h'.split e
    rw [ih₁ h₁, ih₂ h₂]

end HasFactors

variable (X) in
/-- The Jordan–Hölder multiset of simple factors. -/
def factors : Multiset (Irr k G) := (HasFactors.exists_factors X).choose

private theorem hasFactors (X : FRep k G) : HasFactors X X.factors :=
  (HasFactors.exists_factors X).choose_spec

/-! ### Characterizing properties -/

theorem Iso.factors (h : X.Iso Y) : X.factors = Y.factors :=
  (hasFactors X).unique ((hasFactors Y).of_iso h)

theorem SES.factors (e : X.SES Y Z) : Y.factors = X.factors + Z.factors :=
  (hasFactors Y).unique (.ses e (hasFactors X) (hasFactors Z))

@[simp] theorem factors_zero : (0 : FRep k G).factors = 0 :=
  (hasFactors _).eq_zero dim_zero

theorem Simple.factors (h : X.Simple) : X.factors = {X.irr h} :=
  (hasFactors X).unique (HasFactors.of_simple h)

@[simp] theorem Irr.factors_out (i : Irr k G) : i.out.factors = {i} :=
  (hasFactors _).eq_simple (.refl _)

@[simp] theorem factors_one : (1 : FRep k G).factors = {1} := simple_one.factors

variable (X Y) in
@[simp] theorem factors_prod : (X.prod Y).factors = X.factors + Y.factors :=
  (X.ses_prod Y).factors

/-! ### Subquotients -/

theorem IsSubquotient.factors_le (h : X.IsSubquotient Y) : X.factors ≤ Y.factors := by
  obtain ⟨_, _, _, e, d⟩ := h.exists_ses
  rw [e.factors, d.factors]
  exact le_self_add.trans' le_add_self

variable (X)

theorem mem_factors (i : Irr k G) :
    i ∈ X.factors ↔ i.out.IsSubquotient X := by
  refine ⟨?_, fun h => Multiset.mem_of_le h.factors_le (by rw [i.factors_out]; simp)⟩
  induction X using ses_induction with
  | zero X h => simp [((X.iso_zero_iff).mpr h).factors]
  | step X Y Z e h ih =>
    rw [e.factors, h.factors, Multiset.mem_add, Multiset.mem_singleton]
    rintro (rfl|h')
    · exact X.out_cl.isSubquotient.trans e.isSubquotient_left
    · exact (ih h').trans e.isSubquotient_right

theorem irr_mem_factors (h : Y.Simple) : Y.irr h ∈ X.factors ↔ Y.IsSubquotient X := by
  rw [mem_factors]
  exact ⟨Y.out_cl.symm.isSubquotient.trans, Y.out_cl.isSubquotient.trans⟩

end OAI.NumberTheory.Langlands.FRep
