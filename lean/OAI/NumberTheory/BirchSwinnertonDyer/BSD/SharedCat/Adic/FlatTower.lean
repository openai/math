module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Flat reduction towers

`FlatTower p X` says that for each `i,j`, multiplication by `p ^ j`
on `X (i + j)` descends to `X i`, fitting into a short exact sequence
with final term `X j`. These towers present complete p-torsionfree
objects in a replete category; here we develop their elementary API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Category Preadditive Opposite

namespace BSD.SharedCat.Adic

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Reductions like those of a p-torsionfree object. -/
def FlatTower (p : ℕ) (X : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ i j : ℕ, ∃ f : X.obj (op i) ⟶ X.obj (op (i + j)),
    X.map (homOfLE (Nat.le_add_right i j)).op ≫ f = p ^ j • 𝟙 _ ∧
    ∃ w, (ShortComplex.mk f (X.map (homOfLE (Nat.le_add_left j i)).op) w).ShortExact

namespace FlatTower

variable {p : ℕ} {X Y : ℕᵒᵖ ⥤ C} (h : FlatTower p X)

/-- Include the i-th object into the (i + j)-th object by multiplication by p^j on lifts. -/
def ins (i j : ℕ) : X.obj (op i) ⟶ X.obj (op (i + j)) := (h i j).choose

@[reassoc]
theorem map_ins (i j : ℕ) :
    X.map (homOfLE (Nat.le_add_right i j)).op ≫ h.ins i j = p ^ j • 𝟙 _ :=
  (h i j).choose_spec.1

@[reassoc (attr := simp)]
theorem ins_map_zero (i j : ℕ) :
    h.ins i j ≫ X.map (homOfLE (Nat.le_add_left j i)).op = 0 :=
  (h i j).choose_spec.2.choose

/-- The short exact sequence of a flat tower. -/
@[simps]
def seq (i j : ℕ) : ShortComplex C := .mk _ _ (h.ins_map_zero i j)

theorem shortExact (i j : ℕ) : (h.seq i j).ShortExact := (h i j).choose_spec.2.choose_spec

instance (i j : ℕ) : Mono (h.ins i j) := (h.shortExact i j).mono_f

include h in
theorem epi {i j : ℕ} (le : i ≤ j) : Epi (X.map (homOfLE le).op) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact (h.shortExact k i).epi_g

include h in
theorem killed (i : ℕ) : p ^ i • 𝟙 (X.obj (op i)) = 0 := by
  have := h.epi (Nat.le_add_left i 0)
  rw [← cancel_epi (X.map (homOfLE (Nat.le_add_left i 0)).op), comp_nsmul, comp_id,
    ← id_comp (X.map _), ← nsmul_comp, ← h.map_ins, assoc, h.ins_map_zero, comp_zero, comp_zero]

@[reassoc]
theorem ins_naturality (k : FlatTower p Y) (f : X ⟶ Y) (i j : ℕ) :
    h.ins i j ≫ f.app (op (i + j)) = f.app (op i) ≫ k.ins i j := by
  have := h.epi (Nat.le_add_right i j)
  rw [← cancel_epi (X.map (homOfLE (Nat.le_add_right i j)).op), h.map_ins_assoc,
    nsmul_comp, id_comp, f.naturality_assoc, k.map_ins, comp_nsmul, comp_id]

@[reassoc]
theorem ins_level {i i' : ℕ} (le : i ≤ i') (j : ℕ) :
    h.ins i' j ≫ X.map (homOfLE (Nat.add_le_add_right le j)).op =
      X.map (homOfLE le).op ≫ h.ins i j := by
  have e :
      X.map (homOfLE (Nat.le_add_right i' j)).op ≫ X.map (homOfLE le).op =
      X.map (homOfLE (Nat.add_le_add_right le j)).op ≫
        X.map (homOfLE (Nat.le_add_right i j)).op := by
    rw [← X.map_comp, ← X.map_comp]
    rfl
  have := h.epi (Nat.le_add_right i' j)
  rw [← cancel_epi (X.map (homOfLE (Nat.le_add_right i' j)).op), h.map_ins_assoc,
    nsmul_comp, id_comp, ← assoc, e, assoc, h.map_ins, comp_nsmul, comp_id]

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Functoriality; only the displayed short exact sequences need to be preserved. -/
theorem map' (F : C ⥤ D) [F.Additive]
    (he : ∀ i j, ((h.seq i j).map F).ShortExact) :
    FlatTower p (X ⋙ F) := by
  intro i j
  refine ⟨F.map (h.ins i j), ?_, ((h.seq i j).map F).zero, he i j⟩
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, h.map_ins, F.map_nsmul, F.map_id]
  rfl

include h in
/-- Flat towers are preserved by exact functors. -/
theorem map (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    FlatTower p (X ⋙ F) := by
  have := F.additive_of_preserves_binary_products
  exact h.map' F fun i j => (h.shortExact i j).map_of_exact F

/-- Flatness of a tower of functors can be tested objectwise. -/
theorem of_app {J : Type*} [Category* J] {F : ℕᵒᵖ ⥤ J ⥤ C}
    (h : ∀ a, FlatTower p (F.flip.obj a)) : FlatTower p F := by
  have href : JointlyReflectIsomorphisms (fun a => (evaluation J C).obj a) :=
    ⟨fun f hf => (NatTrans.isIso_iff_isIso_app f).mpr hf⟩
  intro i j
  let f : F.obj (op i) ⟶ F.obj (op (i + j)) :=
    { app := fun a => (h a).ins i j
      naturality := fun a b g =>
        ((h a).ins_naturality (h b) (F.flip.map g) i j).symm }
  have w : f ≫ F.map (homOfLE (Nat.le_add_left j i)).op = 0 := by
    ext a
    exact (h a).ins_map_zero i j
  refine ⟨f, ?_, w, (href.shortExact_iff _).mpr fun a => (h a).shortExact i j⟩
  ext a
  rw [NatTrans.app_nsmul]
  exact (h a).map_ins i j

/-- Flipping a diagram of flat towers. -/
theorem flip {J : Type*} [Category* J] {F : J ⥤ ℕᵒᵖ ⥤ C}
    (h : ∀ a, FlatTower p (F.obj a)) : FlatTower p F.flip :=
  of_app h

theorem shortExact_of_retract {S T : ShortComplex C} (h : S.ShortExact)
    (r : Retract T S) : T.ShortExact where
  exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    exact IsZero.of_mono (r.map (ShortComplex.homologyFunctor C)).i
      (S.exact_iff_isZero_homology.mp h.exact)
  mono_f := by
    have : Mono r.i.τ₁ := inferInstanceAs (Mono (r.map ShortComplex.π₁).i)
    have := h.mono_f
    exact mono_of_mono_fac r.i.comm₁₂.symm
  epi_g := by
    have : Epi r.r.τ₃ := inferInstanceAs (Epi (r.map ShortComplex.π₃).r)
    have := h.epi_g
    exact epi_of_epi_fac r.r.comm₂₃

include h in
/-- Any retract of a flat tower is flat. -/
theorem of_retract (r : Retract Y X) : FlatTower p Y := by
  have split (a) : r.i.app a ≫ r.r.app a = 𝟙 _ := NatTrans.congr_app r.retract a
  intro i j
  let f := r.i.app (op i) ≫ h.ins i j ≫ r.r.app (op (i + j))
  have w : f ≫ Y.map (homOfLE (Nat.le_add_left j i)).op = 0 := by
    dsimp [f]
    rw [assoc, assoc, ← r.r.naturality, h.ins_map_zero_assoc, zero_comp, comp_zero]
  refine ⟨f, ?_, w, shortExact_of_retract (h.shortExact i j) ?_⟩
  · dsimp [f]
    rw [r.i.naturality_assoc, h.map_ins_assoc, nsmul_comp, id_comp, comp_nsmul, split]
  have he := h.ins_naturality h (r.r ≫ r.i) i j
  simp only [NatTrans.comp_app, assoc] at he
  have hi : r.i.app (op i) ≫ h.ins i j = f ≫ r.i.app (op (i + j)) := by
    dsimp [f]
    rw [assoc, assoc, he, ← assoc, split, id_comp]
  have hr : r.r.app (op i) ≫ f = h.ins i j ≫ r.r.app (op (i + j)) := by
    dsimp [f]
    rw [← assoc (r.i.app _), ← assoc, ← he, assoc, assoc, split, comp_id]
  exact
    { i := ShortComplex.homMk _ _ _ hi (r.i.naturality _).symm
      r := ShortComplex.homMk _ _ _ hr (r.r.naturality _).symm
      retract := by ext <;> exact split _ }

include h in
theorem of_iso (e : Y ≅ X) : FlatTower p Y := h.of_retract e.retract

@[reassoc]
theorem ins_map (i j : ℕ) :
    h.ins i j ≫ X.map (homOfLE (Nat.le_add_right i j)).op = p ^ j • 𝟙 _ := by
  have := h.epi (Nat.le_add_right i j)
  rw [← cancel_epi (X.map (homOfLE (Nat.le_add_right i j)).op), h.map_ins_assoc,
    nsmul_comp, id_comp, comp_nsmul, comp_id]

section limit

variable [HasLimit X]

@[reassoc]
theorem π_ins (i j : ℕ) :
    limit.π X (op i) ≫ h.ins i j = (p ^ j • 𝟙 _) ≫ limit.π X (op (i + j)) := by
  rw [← limit.w X (homOfLE (Nat.le_add_right i j)).op, assoc, h.map_ins,
    comp_nsmul, comp_id, nsmul_comp, id_comp]

include h

/-- Torsionfreeness of the limit. -/
theorem mono (j : ℕ) : Mono (p ^ j • 𝟙 (limit X)) where
  right_cancellation := by
    intro Z f g e
    apply limit.hom_ext
    rintro ⟨i⟩
    rw [← cancel_mono (h.ins i j), assoc, assoc, h.π_ins, ← assoc, e, assoc]

theorem pow_π (j : ℕ) : (p ^ j • 𝟙 _) ≫ limit.π X (op j) = 0 := by
  rw [nsmul_comp, id_comp, ← comp_id (limit.π _ _), ← comp_nsmul, h.killed, comp_zero]

/-- Left exactness of the sequence ending in the j-th projection. -/
theorem exact_limit (j : ℕ) : (ShortComplex.mk _ _ (h.pow_π j)).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  change IsLimit (KernelFork.ofι _ (h.pow_π j))
  have := h.mono j
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro A k hk
  have ex (i : ℕ) : ∃ l : A ⟶ X.obj (op i), l ≫ h.ins i j = k ≫ limit.π X (op (i + j)) := by
    have := (h.shortExact i j).mono_f
    have w : (k ≫ limit.π X (op (i + j))) ≫ X.map (homOfLE (Nat.le_add_left j i)).op = 0 := by
      rw [assoc, limit.w, hk]
    exact ⟨_, (h.shortExact i j).exact.lift_f _ w⟩
  choose l e using ex
  have nat {i i' : ℕ} (le : i ≤ i') : l i = l i' ≫ X.map (homOfLE le).op := by
    rw [← cancel_mono (h.ins i j), e, assoc, ← h.ins_level, ← assoc (l _), e, assoc, limit.w]
  let c : Cone X := ⟨A, {
    app := fun i => l i.unop
    naturality := fun _ _ f => (id_comp _).trans (nat (leOfHom f.unop)) }⟩
  refine ⟨limit.lift X c, ?_⟩
  apply limit.hom_ext
  rintro ⟨i⟩
  have lift : limit.lift X c ≫ limit.π X (op i) = l i := limit.lift_π c _
  rw [← limit.w X (homOfLE (Nat.le_add_right i j)).op, assoc, ← assoc (_ • _), ← h.π_ins,
    assoc, ← assoc, lift, ← assoc, e, assoc]

end limit

end FlatTower
end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
