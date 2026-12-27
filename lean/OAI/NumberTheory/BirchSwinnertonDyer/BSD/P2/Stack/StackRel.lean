module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-!
# Compatibility of homogeneous arrows with exterior comparisons
-/

@[expose] public section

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


def Fee (τ σ : TMap₂ T U V) (d : T) (e : U) (c : V) : Prop :=
  ∀ ⦃x x' : T⦄ ⦃y y' : U⦄, x + d ≤ x' → y + e ≤ y' → τ x y + c ≤ σ x' y'

lemma fee_iff : Fee τ τ d e c ↔ c ≤ τ.lin₁ d + τ.lin₂ e :=
  ⟨fun h => by
    have := h (le_refl (0+d)) (le_refl (0+e))
    rw [τ.add₂, τ.add₁, add_assoc] at this
    exact le_of_add_le_add_left this,
  fun h _ _ _ _ a b => (add_le_add_right h _).trans (by
    rw [← add_assoc, ← τ.add₁, ← τ.add₂]
    exact τ.monotone a b)⟩

lemma Fee.eq (τ : TMap₂ T U V) (d : T) (e : U) :
    Fee τ τ d e (τ.lin₁ d + τ.lin₂ e) := fee_iff.mpr le_rfl

lemma Fee.zero (τ : TMap₂ T U V) : Fee τ τ 0 0 0 := fee_iff.mpr (by simp)

omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] in
lemma Fee.comp (h : Fee τ σ d e c) (h' : Fee σ ρ d' e' c') :
    Fee τ ρ (d + d') (e + e') (c + c') := by
  intro _ _ _ _ a b
  rw [← add_assoc]
  exact (add_le_add_left (h le_rfl le_rfl) _).trans
    (h' (by rwa [add_assoc]) (by rwa [add_assoc]))

omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] in
lemma Fee.flip (h : Fee τ σ d e c) : Fee τ.flip σ.flip e d c :=
  fun _ _ _ _ a b => h b a

/-- Compatibility of arrows with exterior comparisons. -/
structure Rel (S : Stack μ τ X Y Z) (R : Stack μ σ X₁ Y₁ Z₁)
    (f : Sat X X₁ d) (g : Sat Y Y₁ e) (k : Sat Z Z₁ c) : Prop where
  fee : Fee τ σ d e c
  comm (x x' : T) (y y' : U) (a : x + d ≤ x') (b : y + e ≤ y') :
    μ.map (f.Γ.app x x' a) (g.Γ.app y y' b) ≫ (R.app x' y').hom =
      (S.app x y).hom ≫ k.Γ.app (τ x y) (σ x' y') (fee a b)

attribute [reassoc] Rel.comm

lemma Rel.mk' (fee : Fee τ σ d e c)
    (comm : ∀ x y, μ.map (f.Γ.app x _ le_rfl) (g.Γ.app y _ le_rfl) ≫
        (R.app (x + d) (y + e)).hom =
      (S.app x y).hom ≫ k.Γ.app (τ x y) (σ (x + d) (y + e)) (fee le_rfl le_rfl)) :
    S.Rel R f g k := by
  refine ⟨fee, fun x x' y y' a b => ?_⟩
  rw [← f.Γ.post le_rfl (homOfLE a), ← g.Γ.post le_rfl (homOfLE b),
    ← μ.comp_map_assoc, R.naturality, ← Category.assoc, comm,
    Category.assoc, k.Γ.post]

lemma Rel.id (S : Stack μ τ X Y Z) : S.Rel S (Sat.id X) (Sat.id Y) (Sat.id Z) :=
  ⟨Fee.zero _, fun _ _ _ _ a b => S.naturality (by simpa using a) (by simpa using b)⟩

lemma Rel.comp {R' : Stack μ ρ X₂ Y₂ Z₂}
    {f' : Sat X₁ X₂ d'} {g' : Sat Y₁ Y₂ e'} {k' : Sat Z₁ Z₂ c'}
    (h : S.Rel R f g k) (h' : R.Rel R' f' g' k') :
    S.Rel R' (f.comp f') (g.comp g') (k.comp k') := by
  refine ⟨h.fee.comp h'.fee, fun _ _ _ _ a b => ?_⟩
  rw [Sat.Γ_comp, Sat.Γ_comp, Sat.Γ_comp, Sat.comp_app', Sat.comp_app', ← μ.comp_map_assoc,
    h'.comm, h.comm_assoc, Sat.comp_app _ _ (h.fee le_rfl le_rfl)
      (h'.fee (by rwa [add_assoc]) (by rwa [add_assoc]))]

lemma Rel.flip (h : S.Rel R f g k) : S.flip.Rel R.flip g f k :=
  ⟨h.fee.flip, fun _ _ _ _ a b => h.comm _ _ _ _ b a⟩

lemma Rel.relax (h : S.Rel R f g k) (hd : d ≤ d') (he : e ≤ e') (hc : c ≤ c')
    (fee : Fee τ σ d' e' c') :
    S.Rel R (f.relax hd) (g.relax he) (k.relax hc) :=
  ⟨fee, fun _ _ _ _ a b => h.comm _ _ _ _
    ((add_le_add_right hd _).trans a) ((add_le_add_right he _).trans b)⟩

@[reassoc]
lemma NatRel.comm {R : Stack μ τ X₁ Y₁ Z₁}
    {i : X ⟶ X₁} {j : Y ⟶ Y₁} {k : Z ⟶ Z₁}
    (h : S.NatRel R i j k) (x : T) (y : U) :
    μ.map ((Γmap i).app x) ((Γmap j).app y) ≫ (R.app x y).hom =
      (S.app x y).hom ≫ (Γmap k).app (τ x y) := h x y

lemma Rel.append {R' : Stack μ σ X₂ Y₂ Z₂}
    {i : X₁ ⟶ X₂} {j : Y₁ ⟶ Y₂} {l : Z₁ ⟶ Z₂}
    (h : S.Rel R f g k) (h' : R.NatRel R' i j l) :
    S.Rel R' (f.append i) (g.append j) (k.append l) := by
  refine ⟨h.fee, fun _ _ _ _ a b => ?_⟩
  simp only [Sat.Γ_append, Sat.append_app]
  rw [← μ.comp_map_assoc, h'.comm, h.comm_assoc]

lemma Rel.prepend {S' : Stack μ τ X₂ Y₂ Z₂}
    {i : X₂ ⟶ X} {j : Y₂ ⟶ Y} {l : Z₂ ⟶ Z}
    (h : S.Rel R f g k) (h' : S'.NatRel S i j l) :
    S'.Rel R (f.prepend i) (g.prepend j) (k.prepend l) := by
  refine ⟨h.fee, fun _ _ _ _ a b => ?_⟩
  simp only [Sat.Γ_prepend, Sat.prepend_app]
  rw [← μ.comp_map_assoc, h.comm, h'.comm_assoc]

section
variable {R : Stack μ τ X₁ Y₁ Z₁} {i : X ⟶ X₁} {j : Y ⟶ Y₁} {l : Z ⟶ Z₁}

lemma NatRel.ofNat (h : S.NatRel R i j l) :
    S.Rel R (Sat.ofNat i) (Sat.ofNat j) (Sat.ofNat l) := (Rel.id R).prepend h

lemma Rel.nat {f : Sat X X₁ 0} {g : Sat Y Y₁ 0} {k : Sat Z Z₁ 0} (h : S.Rel R f g k) :
    S.NatRel R f.nat g.nat k.nat :=
  fun _ _ => h.comm _ _ _ _ (by simp) (by simp)

lemma rel_ofNat :
    S.Rel R (Sat.ofNat i) (Sat.ofNat j) (Sat.ofNat l) ↔ S.NatRel R i j l :=
  ⟨fun h => by simpa using h.nat, NatRel.ofNat⟩
end

omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] in
lemma Fee.left (h : Fee τ σ 0 e c) (x : T) : Txn.Fee (τ.left x) (σ.left x) e c :=
  fun _ _ a => h (by simp) a

@[reassoc]
lemma Rel.comm_left {R : Stack μ σ X Y₁ Z₁}
    (h : S.Rel R (Sat.id X) g k) (x : T) (y y' : U) (a : y + e ≤ y') :
    μ.map (𝟙 ((Γ X).obj x)) (g.Γ.app y y' a) ≫ (R.app x y').hom =
      (S.app x y).hom ≫ k.Γ.app (τ x y) (σ x y') (h.fee.left x a) := by
  simpa using h.comm x x y y' (by simp) a

lemma Rel.left {R : Stack μ σ X Y₁ Z₁}
    (h : S.Rel R (Sat.id X) g k) {x} (hx : Concentrated X x) :
    (S.left hx).Rel (R.left hx) g k :=
  ⟨h.fee.left x, h.comm_left x⟩

lemma Rel.right {R : Stack μ σ X₁ Y Z₁}
    (h : S.Rel R f (Sat.id Y) k) {y} (hy : Concentrated Y y) :
    (S.right hy).Rel (R.right hy) f k := h.flip.left hy


lemma Rel.relax₁ (h : S.Rel R f g k) (hd : d ≤ d') : S.Rel R (f.relax hd) g k :=
  h.relax hd le_rfl le_rfl (fun _ _ _ _ a b => h.fee ((add_le_add_right hd _).trans a) b)

lemma Rel.relax₂ (h : S.Rel R f g k) (he : e ≤ e') : S.Rel R f (g.relax he) k :=
  (h.flip.relax₁ he).flip

lemma Rel.comp_left {R : Stack μ σ X Y₁ Z₁} {R' : Stack μ ρ X Y₂ Z₂}
    {g' : Sat Y₁ Y₂ e'} {k' : Sat Z₁ Z₂ c'}
    (h : S.Rel R (Sat.id X) g k) (h' : R.Rel R' (Sat.id X) g' k') :
    S.Rel R' (Sat.id X) (g.comp g') (k.comp k') := by
  have := (h.comp h').relax₁ (add_zero _).le
  rw [Sat.comp_id, Sat.relax_relax] at this
  exact this

lemma Rel.comp_right {R : Stack μ σ X₁ Y Z₁} {R' : Stack μ ρ X₂ Y Z₂}
    {f' : Sat X₁ X₂ d'} {k' : Sat Z₁ Z₂ c'}
    (h : S.Rel R f (Sat.id Y) k) (h' : R.Rel R' f' (Sat.id Y) k') :
    S.Rel R' (f.comp f') (Sat.id Y) (k.comp k') :=
  (h.flip.comp_left h'.flip).flip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
