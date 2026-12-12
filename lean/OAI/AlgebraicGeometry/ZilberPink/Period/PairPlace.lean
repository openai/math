module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Product
public import OAI.AlgebraicGeometry.ZilberPink.Period.Place
import OAI.NumberTheory.Transcendence.Geo.SA.Basic

/-!
# Pairs: base, sectors, markings
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

namespace AffineSystem

section
variable {i j k : Type} (e : k ≃ (i ⊕ j))

@[expose] def cutL (x : k → ℂ) : i → ℂ := x ∘ e.symm ∘ Sum.inl
@[expose] def cutR (x : k → ℂ) : j → ℂ := x ∘ e.symm ∘ Sum.inr

lemma continuous_cutL : Continuous (cutL e) := continuous_pi fun _ => continuous_apply _
lemma continuous_cutR : Continuous (cutR e) := continuous_pi fun _ => continuous_apply _

lemma cut_ext {x y} (a : cutL e x = cutL e y) (b : cutR e x = cutR e y) : x = y := by
  funext u
  obtain ⟨v,rfl⟩ := e.symm.surjective u
  rcases v with i|j
  · exact congrFun a i
  · exact congrFun b j

private lemma preconnected_cut {S T} (h : IsPreconnected S) (t : IsPreconnected T) :
    IsPreconnected {x | cutL e x ∈ S ∧ cutR e x ∈ T} := by
  let f : (i → ℂ) × (j → ℂ) → k → ℂ := fun z => Sum.elim z.1 z.2 ∘ e
  have hf : Continuous f := by
    apply continuous_pi; intro u
    dsimp [f]
    rcases e u with i|j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have a (z) : cutL e (f z) = z.1 := by funext; simp [cutL, f]
  have b (z) : cutR e (f z) = z.2 := by funext; simp [cutR, f]

  have eqn : f '' (S ×ˢ T) = {x | cutL e x ∈ S ∧ cutR e x ∈ T} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [Set.mem_ofPred, a, b]
      exact hz
    · exact fun hx => ⟨⟨cutL e x,cutR e x⟩, hx, cut_ext e (a _) (b _)⟩
  rw [← eqn]
  exact (h.prod t).image _ hf.continuousOn

lemma sa_cutL : Geo.SA ∅ (cutL e) :=
  Geo.SA.pi (fun _ => (Geo.SA.self (X := k → ℂ)).app _)

lemma norm_cutL [Fintype k] [Fintype i] (x) : ‖cutL e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun _ => norm_le_pi_norm x _)

lemma sa_cutR : Geo.SA ∅ (cutR e) :=
  Geo.SA.pi (fun _ => (Geo.SA.self (X := k → ℂ)).app _)

lemma norm_cutR [Fintype k] [Fintype j] (x) : ‖cutR e x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun _ => norm_le_pi_norm x _)

end

variable {i j k : FI} (A : AffineSystem i) (B : AffineSystem j) (e : k ≃ (i ⊕ j))
local notation "d" => duo A.H B.H

lemma pair_place_left (s) :
    cutL e ((A.pair B e).place s) = A.place ((d).left.lift s) := by
  funext u
  change (d).hall.eval s ((A.pair B e).coord _) = A.H.eval _ (A.coord u)
  erw [Function.comp_apply, pair_coord_left, (d).left.eval_lift]
  rfl

lemma pair_lift_left (p : A.patch × B.patch) (x) :
    (d).left.lift ((A.pair B e).lift p x) = A.lift p.1 (cutL e x) :=
  (d).left_mark _ (B.lift p.2 (cutR e x))

lemma pair_place_right (s) :
    cutR e ((A.pair B e).place s) = B.place ((d).right.lift s) := by
  funext u
  change (d).hall.eval s ((A.pair B e).coord _) = B.H.eval _ (B.coord u)
  erw [Function.comp_apply, pair_coord_right, (d).right.eval_lift]
  rfl

lemma pair_lift_right (p : A.patch × B.patch) (x) :
    (d).right.lift ((A.pair B e).lift p x) = B.lift p.2 (cutR e x) :=
  (d).right_mark (A.lift p.1 (cutL e x)) _

lemma pair_mem_base_iff {x} :
    x ∈ (A.pair B e).base ↔ cutL e x ∈ A.base ∧ cutR e x ∈ B.base := by
  rw [mem_base_iff, mem_base_iff, mem_base_iff]
  constructor
  · rintro ⟨s,rfl⟩
    rw [pair_place_left, pair_place_right]
    exact ⟨⟨_,rfl⟩, ⟨_,rfl⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    refine ⟨(d).mark s t, cut_ext e ?_ ?_⟩
    · rw [pair_place_left A B e ((d).mark s t), (d).left_mark, hs]
    · rw [pair_place_right A B e ((d).mark s t), (d).right_mark, ht]

lemma pair_mem_U (p : A.patch × B.patch) (x) :
    x ∈ (A.pair B e).U p ↔ cutL e x ∈ A.U p.1 ∧ cutR e x ∈ B.U p.2 := Iff.rfl

lemma pair_P (p : A.patch × B.patch) (x) :
    (A.pair B e).P p x = glSum (A.P p.1 (cutL e x), B.P p.2 (cutR e x)) := by
  unfold P
  rw [← pair_lift_left A B e p x, ← pair_lift_right A B e p x]
  rfl

lemma pair_here (s) :
    (A.pair B e).Here s ↔ A.Here ((d).left.lift s) ∧ B.Here ((d).right.lift s) := by
  constructor
  · rintro ⟨p,h,r⟩
    change A.patch × B.patch at p
    obtain ⟨l,m⟩ := (pair_mem_U ..).mp h
    constructor
    · refine ⟨p.1, ?_⟩
      rw [← pair_place_left A B e s, ← pair_lift_left A B e p]
      exact ⟨l, by rw [r]⟩
    · refine ⟨p.2, ?_⟩
      rw [← pair_place_right A B e s, ← pair_lift_right A B e p]
      exact ⟨m, by rw [r]⟩
  · rintro ⟨⟨p,l,u⟩,⟨q,m,v⟩⟩
    refine ⟨(p,q), ?_, (d).ext ?_ ?_⟩
    · rw [pair_mem_U, pair_place_left, pair_place_right]
      exact ⟨l,m⟩
    · rw [pair_lift_left, pair_place_left]
      exact u
    · rw [pair_lift_right, pair_place_right]
      exact v

variable {A B}
variable (ha : A.Good) (hb : B.Good)
include ha hb

lemma pair_isOpen (p : A.patch × B.patch) :
    IsOpen (Subtype.val ⁻¹' (A.pair B e).U p : Set (A.pair B e).base) := by
  let l (x : (A.pair B e).base) : A.base :=
    ⟨cutL e x, ((pair_mem_base_iff ..).mp x.property).1⟩
  let r (x : (A.pair B e).base) : B.base :=
    ⟨cutR e x, ((pair_mem_base_iff ..).mp x.property).2⟩
  have hl : Continuous l := ((continuous_cutL e).comp continuous_subtype_val).subtype_mk _
  have hr : Continuous r := ((continuous_cutR e).comp continuous_subtype_val).subtype_mk _
  exact ((ha.isOpen p.1).preimage hl).inter ((hb.isOpen p.2).preimage hr)

lemma pair_preconnected (p : A.patch × B.patch) :
    IsPreconnected ((A.pair B e).U p) :=
  preconnected_cut e (ha.preconnected p.1) (hb.preconnected p.2)

lemma pair_sa (p : A.patch × B.patch) :
    Geo.SA ∅ (fun x => x ∈ (A.pair B e).U p) :=
  ((ha.sa p.1).comp (sa_cutL e)).and ((hb.sa p.2).comp (sa_cutR e))

lemma pair_continuousOn (p : A.patch × B.patch) :
    ContinuousOn ((A.pair B e).lift p) ((A.pair B e).U p) := by
  have ha' : Set.MapsTo (cutL e) ((A.pair B e).U p) (A.U p.1) := fun _ h => h.1
  have hb' : Set.MapsTo (cutR e) ((A.pair B e).U p) (B.U p.2) := fun _ h => h.2
  exact (d).continuous_mark.comp_continuousOn
    (((ha.continuousOn p.1).comp (continuous_cutL e).continuousOn ha').prodMk
      ((hb.continuousOn p.2).comp (continuous_cutR e).continuousOn hb'))

lemma pair_section_lift (p : A.patch × B.patch) (x) (hx : x ∈ (A.pair B e).U p) :
    (A.pair B e).place ((A.pair B e).lift p x) = x := by
  apply cut_ext e
  · rw [pair_place_left, pair_lift_left]
    exact ha.section_lift _ _ hx.1
  · rw [pair_place_right, pair_lift_right]
    exact hb.section_lift _ _ hx.2

lemma pair_cover (x) (hx : x ∈ (A.pair B e).base) :
    ∃ p, x ∈ (A.pair B e).U p := by
  rw [pair_mem_base_iff] at hx
  obtain ⟨i,h⟩ := ha.cover _ hx.1
  obtain ⟨j,t⟩ := hb.cover _ hx.2
  exact ⟨(i,j), h, t⟩

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
