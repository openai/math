module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Displayed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SquareHigh

/-!
# High detection and quotient descent for Stack.Rel
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack

open CategoryTheory Limits Filter BSD.SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D]
  [Category* E] [Abelian E]
variable {X X₁ X₂ : Sh I T C}
variable {Y Y₁ Y₂ : Sh J U D}
variable {Z Z₁ Z₂ : Sh K V E}

variable {μ : BiAdd C D E} {τ σ ρ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {R : Stack μ σ X₁ Y₁ Z₁}
variable {d d' : T} {e e' : U} {c c' : V}
variable {f : Sat X X₁ d} {g : Sat Y Y₁ e} {k : Sat Z Z₁ c}

variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H]
  {t : RayData K H V}


set_option backward.isDefEq.respectTransparency false in
lemma rel_high (rl : ∀ x, (σ.left x).Rays s t) (rr : ∀ y, (σ.right y).Rays r t)
    (hz : t.IsWeak Z₁) (fee : Fee τ σ d e c)
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high,
      μ.map (f.Γ.app x _ le_rfl) (g.Γ.app y _ le_rfl) ≫
          (R.app (x + d) (y + e)).hom =
        (S.app x y).hom ≫ k.Γ.app (τ x y) (σ (x + d) (y + e)) (fee le_rfl le_rfl)) :
    S.Rel R f g k := by
  refine Rel.mk' fee (fun x y => ?_)
  refine ((TMap.Rays.translate r d).trans (rr (y+e))).high_ext hz (x := x) ?_
  filter_upwards [h] with x₁ hx
  intro a
  refine ((TMap.Rays.translate s e).trans (rl (x₁+d))).high_ext hz (x := y) ?_
  filter_upwards [hx] with y₁ hy
  intro b
  dsimp only [TMap.trans_apply, TMap.translate_apply, TMap₂.left_apply, TMap₂.right_apply]
  simp only [Category.assoc, ← (Γ Z₁).map_comp, homOfLE_comp]
  rw [← R.naturality (add_le_add_left a d) (add_le_add_left b e),
    μ.comp_map_assoc, f.Γ.post, g.Γ.post, k.Γ.post,
    ← f.Γ.pre (homOfLE a) le_rfl, ← g.Γ.pre (homOfLE b) le_rfl,
    ← μ.comp_map_assoc, hy, S.naturality_assoc, k.Γ.pre]

lemma natRel_high {R : Stack μ τ X₁ Y₁ Z₁}
    (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hz : t.IsWeak Z₁)
    {i : X ⟶ X₁} {j : Y ⟶ Y₁} {l : Z ⟶ Z₁}
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high,
      μ.map ((Γmap i).app x) ((Γmap j).app y) ≫ (R.app x y).hom =
        (S.app x y).hom ≫ (Γmap l).app (τ x y)) :
    S.NatRel R i j l := by
  rw [← rel_ofNat]
  apply rel_high rl rr hz (Fee.zero _)
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  simp only [Sat.Γ_ofNat, Sat.ofNat_app]
  rw [← μ.comp_map_assoc, R.naturality, ← Category.assoc, hy, Category.assoc]

lemma rel_high_left {R : Stack μ σ X Y₁ Z₁}
    (rl : ∀ x, (σ.left x).Rays s t) (rr : ∀ y, (σ.right y).Rays r t)
    (hz : t.IsWeak Z₁) (fee : Fee τ σ 0 e c)
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high,
      μ.map (𝟙 _) (g.Γ.app y _ le_rfl) ≫ (R.app x (y + e)).hom =
        (S.app x y).hom ≫ k.Γ.app (τ x y) (σ x (y + e)) (fee (by simp) le_rfl)) :
    S.Rel R (Sat.id X) g k := by
  apply rel_high rl rr hz fee
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  suffices ∀ z (hz : z = x) (a : x + 0 ≤ z),
      μ.map ((Sat.id X).Γ.app x z a) (g.Γ.app y _ le_rfl) ≫ (R.app z (y + e)).hom =
      (S.app x y).hom ≫ k.Γ.app (τ x y) (σ z (y + e)) (fee a le_rfl) from
    this _ (add_zero x) le_rfl
  rintro _ rfl a
  simpa using hy

lemma rel_of_left {R : Stack μ σ X Y₁ Z₁}
    (rl : ∀ x, (σ.left x).Rays s t) (rr : ∀ y, (σ.right y).Rays r t)
    (hz : t.IsWeak Z₁) (fee : Fee τ σ 0 e c)
    (h : ∀ᶠ x in r.high, ∃ hx : Concentrated X x, (S.left hx).Rel (R.left hx) g k) :
    S.Rel R (Sat.id X) g k := by
  apply rel_high_left rl rr hz fee
  filter_upwards [h] with x hx
  obtain ⟨hx, he⟩ := hx
  exact Eventually.of_forall (fun y => he.comm _ _ le_rfl)

lemma Rel.of_prepend {S' : Stack μ τ X₂ Y₂ Z₂}
    (rl : ∀ x, (σ.left x).Rays s t) (rr : ∀ y, (σ.right y).Rays r t)
    (hz : t.IsWeak Z₁)
    {i : X₂ ⟶ X} {j : Y₂ ⟶ Y} {l : Z₂ ⟶ Z}
    (h : S'.Rel R (f.prepend i) (g.prepend j) (k.prepend l))
    (hn : S'.NatRel S i j l)
    (hi : ∀ᶠ x in r.high, IsSplitEpi ((Γmap i).app x))
    (hj : ∀ᶠ y in s.high, IsSplitEpi ((Γmap j).app y)) :
    S.Rel R f g k := by
  apply rel_high rl rr hz h.fee
  filter_upwards [hi] with x hx
  filter_upwards [hj] with y hy
  have := μ.map_isSplitEpi ((Γmap i).app x) ((Γmap j).app y)
  rw [← cancel_epi (μ.map ((Γmap i).app x) ((Γmap j).app y)),
    μ.comp_map_assoc, hn.comm_assoc]
  simpa using h.comm x _ y _ le_rfl le_rfl

lemma Rel.of_append {R' : Stack μ σ X₂ Y₂ Z₂}
    {i : X₁ ⟶ X₂} {j : Y₁ ⟶ Y₂} {l : Z₁ ⟶ Z₂}
    (h : S.Rel R' (f.append i) (g.append j) (k.append l))
    (hn : R.NatRel R' i j l)
    (hl : ∀ z, Mono ((Γmap l).app z)) :
    S.Rel R f g k := by
  refine Rel.mk' h.fee (fun x y => ?_)
  rw [← cancel_mono ((Γmap l).app _), Category.assoc, ← hn.comm, μ.comp_map_assoc]
  simpa using h.comm x _ y _ le_rfl le_rfl

lemma Rel.of_relax {hd : d ≤ d'} {he : e ≤ e'} {hc : c ≤ c'}
    (h : S.Rel R (f.relax hd) (g.relax he) (k.relax hc))
    (fee : Fee τ σ d e c)
    (mono : ∀ x y, Mono ((Γ Z₁).map (homOfLE (σ.monotone
      (add_le_add_right hd x) (add_le_add_right he y))))) :
    S.Rel R f g k := by
  refine Rel.mk' fee (fun x y => ?_)
  rw [← cancel_mono ((Γ Z₁).map (homOfLE (σ.monotone
      (add_le_add_right hd x) (add_le_add_right he y)))), Category.assoc,
    ← R.naturality (add_le_add_right hd x) (add_le_add_right he y),
    μ.comp_map_assoc, f.Γ.post, g.Γ.post,
    Category.assoc, k.Γ.post]
  exact h.comm x _ y _ le_rfl le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
