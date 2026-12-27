module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Group

/-!
# Coinduced target

A coinduced term on a cover has good deck datum. We check exactness
on maps out of arbitrary objects, thus working with the product coordinates
directly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory

universe v u
variable {D G W : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G] [Group W]
variable (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
variable (F : OpenNormalSubgroup G) (w : W →* D)

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι deg F w}

/-- Product-witnessed coinduced term, with coordinate projection. -/
structure ProductTerm (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
    (F : OpenNormalSubgroup G) (w : W →* D) (Y B : C) where
  i : B ⟶ Y
  ρ : W →* End Y
  trivial (x : W) : w x ∈ K ι deg F → ρ x = 𝟙 Y
  invariant (x : W) : i ≫ ρ x = i
  p : Y ⟶ B
  split : i ≫ p = 𝟙 B
  ext {T : C} (f g : T ⟶ Y)
    (h : ∀ x, f ≫ ρ x ≫ p = g ≫ ρ x ≫ p) : f = g
  lift {T : C} (z : W → (T ⟶ B))
    (h : ∀ k, w k ∈ K ι deg F → ∀ x, z (k*x) = z x) :
    ∃ f, ∀ x, f ≫ ρ x ≫ p = z x

namespace ProductTerm
variable {Y B : C} (P : ProductTerm ι deg F w Y B)
variable (c : Choices ι deg F w)

abbrev coord (x : W) : Y ⟶ B := P.ρ x ≫ P.p
abbrev data : Datum (J ι deg F) Y B := c.datum P.ρ P.trivial P.i

lemma move (x y : W) : P.ρ y ≫ P.coord x = P.coord (x*y) := by
  rw [coord, coord, map_mul]
  exact (Category.assoc ..).symm

open Preadditive

lemma trace [Fintype (J ι deg F)] : ∃ t, (P.data c).IsCut t := by
  classical
  let mark := Marked (J ι deg F)
  obtain ⟨t, ht⟩ := P.lift (fun x ↦ if mark (π ι F (w x)) then P.coord x else 0) (by
    intro k hk x
    rw [map_mul, map_mul, (π_one ..).mpr hk.2, one_mul]
    have h : P.ρ k = 1 := P.trivial k hk
    rw [coord, coord, map_mul, h, one_mul])
  change ∀ x, t ≫ P.coord x = _ at ht
  refine ⟨t, P.ext _ _ ?_, fun j hj ↦ P.ext _ _ (fun x ↦ ?_)⟩
  · intro x
    rw [Category.id_comp, sum_comp]
    apply sum_single (J ι deg F) (π ι F (w x))
    · intro j hj
      change ((P.data c).ρ j⁻¹ ≫ t ≫ P.ρ (c.rep j)) ≫ P.coord x = P.coord x
      rw [Category.assoc, Category.assoc, move, ht, map_mul, map_mul, c.image, _root_.ite_eq_left hj,
        ← move, ← Category.assoc]
      change ((P.data c).ρ j⁻¹ ≫ (P.data c).ρ j) ≫ _ = _
      rw [← (P.data c).mul, mul_inv_cancel, (P.data c).one, Category.id_comp]
    · intro j hj
      change (_ ≫ t ≫ P.ρ (c.rep j)) ≫ P.coord x = _
      rw [Category.assoc, Category.assoc, move, ht, map_mul, map_mul, c.image, _root_.ite_eq_right hj,
        Limits.comp_zero]
  · change (t ≫ P.ρ (c.rep j) ≫ t) ≫ P.coord x = 0 ≫ _
    rw [Limits.zero_comp, Category.assoc, Category.assoc, ht]
    split
    · rename_i hx
      rw [move, ht, map_mul, map_mul, c.image, _root_.ite_eq_right (not_marked _ _ hx j hj)]
    · rw [Limits.comp_zero, Limits.comp_zero]

lemma anti {A : Type*} [AddCommGroup A] (f : ℤ → A) :
    ∃ g : ℤ → A, ∀ n, g (n+1) - g n = f n := by
  let g (n : ℤ) := n.inductionOn' (motive := fun _ ↦ A) 0 0
    (fun k _ x ↦ f k + x) (fun k _ x ↦ x - f (k-1))
  refine ⟨g, fun n ↦ ?_⟩
  by_cases h : 0 ≤ n
  · have e : g (n+1) = f n + g n := by unfold g; rw [Int.inductionOn'_add_one h]
    rw [e, add_sub_cancel_right]
  · have e : g ((n+1)-1) = g (n+1) - f (n+1-1) := by
      unfold g; rw [Int.inductionOn'_sub_one (by omega)]
    rw [add_sub_cancel_right] at e
    rw [e, sub_sub_cancel]

variable {T : C} (f : T ⟶ Y) (hf : (P.data c).Fixed f)
include hf

lemma coord_eq (x y : W) (h : c.slope x = c.slope y) :
    f ≫ P.coord x = f ≫ P.coord y := by
  obtain ⟨j, hj⟩ := c.act_rep P.ρ P.trivial (x⁻¹ * y) (by
    rw [map_mul, map_mul, map_inv, map_inv, (c.slope_eq ..).mp h, inv_mul_cancel])
  have e : f ≫ P.ρ (c.rep j) = f := hf j
  calc
    _ = (f ≫ P.ρ (c.rep j)) ≫ P.coord x := by rw [e]
    _ = _ := by rw [Category.assoc, hj, move, mul_inv_cancel_left]

lemma solve : ∃ g, (P.data c).Fixed g ∧ (g ≫ P.ρ c.φ) - g = f := by
  obtain ⟨z, hz⟩ := anti (fun n ↦ f ≫ P.coord (c.φ ^ n))
  obtain ⟨g, hg⟩ := P.lift (fun x ↦ z (c.slope x)) (by
    intro k hk x
    apply congrArg
    rw [c.slope_eq, map_mul, map_mul, show deg (w k) = 1 from hk.1, one_mul])
  change ∀ x, g ≫ P.coord x = _ at hg
  refine ⟨g, fun j ↦ P.ext _ _ (fun x ↦ ?_), P.ext _ _ (fun x ↦ ?_)⟩
  · change (g ≫ P.ρ (c.rep j)) ≫ P.coord x = g ≫ P.coord x
    rw [Category.assoc, move, hg, hg]
    apply congrArg
    rw [c.slope_eq, map_mul, map_mul, c.inert, mul_one]
  · change _ ≫ P.coord x = f ≫ P.coord x
    rw [sub_comp, Category.assoc, move, hg, hg, c.slope_mul_φ, hz]
    exact P.coord_eq c f hf _ _ (c.slope_pow _)

lemma factor (hφ : f ≫ P.ρ c.φ = f) : ∃ g, g ≫ P.i = f := by
  let z (n : ℤ) := f ≫ P.coord (c.φ ^ n)
  have step (n : ℤ) : z (n+1) = z n := by
    unfold z
    rw [zpow_add, zpow_one, ← move, ← Category.assoc, hφ]
  have const (n : ℤ) : z n = z 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step, ih]
    | pred n ih => rw [← step, sub_add_cancel, ih]
  refine ⟨z 0, P.ext _ _ (fun x ↦ ?_)⟩
  rw [Category.assoc, ← Category.assoc P.i, P.invariant, P.split, Category.comp_id,
    ← const (c.slope x)]
  exact P.coord_eq c f hf _ _ (c.slope_pow _)

omit hf

lemma good [Fintype (J ι deg F)] : (P.data c).Good := by
  obtain ⟨t, ht⟩ := P.trace c
  have : Mono (P.i ≫ P.p) := by rw [P.split]; infer_instance
  exact (P.data c).good_hom t ht (fun j ↦ P.invariant (c.rep j)) (P.invariant c.φ)
    (mono_of_mono P.i P.p) (P.solve c) (P.factor c)

end ProductTerm

lemma IsCoinduced.zero {H : Subgroup W} {A Y : C}
    {ρ : W → (Y ⟶ Y)} {j : A ⟶ Y}
    (h : IsCoinduced H ρ j) (ha : Limits.IsZero A) : Limits.IsZero Y := by
  obtain ⟨p, _, ext, _⟩ := h
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ext _ _ fun _ ↦ ha.eq_of_tgt ..

namespace LiftAt

variable [IsTopologicalGroup D] [IsTopologicalGroup G]
variable {R : Type} [CommRing R] {M : BSD.Common.CRep R D}
variable {Ftr : ModuleCat.{0} R ⥤ C} [Ftr.Additive]
variable {laur : Prop} {N : ℤ} {X : CochainComplex C ℤ}
variable {eval : (wire Ftr).obj (M.ambient ι) ⟶ X} {h : Splits M ι F}
variable (L : LiftAt M ι deg w Ftr laur N eval F h)

variable (c : Choices ι deg F w)

abbrev target : Datum (J ι deg F) L.Y X :=
  c.datum L.ρ L.trivial L.includeMap

lemma target_good [Fintype (J ι deg F)] (n : ℤ) :
    ((L.target c).term n).Good := by
  obtain ⟨p, split, ext, lift⟩ := L.product n
  let P : ProductTerm ι deg F w (L.Y.X n) (X.X n) := {
    i := L.includeMap.f n
    ρ := ((HomologicalComplex.eval _ _ n).mapEnd L.Y).comp L.ρ
    trivial x hx := congrArg (·.f n) (L.trivial x hx)
    invariant x := congrArg (·.f n) (L.invariant x)
    p := p
    split := split
    ext := @ext
    lift := @lift
  }
  exact P.good c

end LiftAt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
