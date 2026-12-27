module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD


/-- Finite biproducts and idempotent images, chosen. -/
structure Pack (C : Type u₀) [Category.{v} C] [Preadditive C] where
  sum {I : Type} [Finite I] (X : I → C) : C
  ι {I : Type} [Finite I] (X : I → C) (i : I) : X i ⟶ sum X
  π {I : Type} [Finite I] (X : I → C) (i : I) : sum X ⟶ X i
  ι_π_self {I : Type} [Finite I] (X : I → C) (i : I) : ι X i ≫ π X i = 𝟙 (X i)
  ι_π_ne {I : Type} [Finite I] (X : I → C) {i j : I} (h : i ≠ j) : ι X i ≫ π X j = 0
  total {I : Type} [Fintype I] (X : I → C) : ∑ i, π X i ≫ ι X i = 𝟙 (sum X)

  /-- Split the idempotent `e`. -/
  im {X : C} (e : X ⟶ X) (h : e ≫ e = e) : C
  incl {X : C} (e : X ⟶ X) (h : e ≫ e = e) : im e h ⟶ X
  proj {X : C} (e : X ⟶ X) (h : e ≫ e = e) : X ⟶ im e h
  proj_incl {X : C} (e : X ⟶ X) (h : e ≫ e = e) : proj e h ≫ incl e h = e
  incl_proj {X : C} (e : X ⟶ X) (h : e ≫ e = e) : incl e h ≫ proj e h = 𝟙 (im e h)

attribute [reassoc (attr := simp)] Pack.ι_π_self Pack.ι_π_ne Pack.proj_incl Pack.incl_proj

variable {C : Type u₀} [Category.{v} C] [Preadditive C]

namespace TameSys

/-- Closure under chosen sums and retracts. -/
class Packs (T : TameSys C) (P : Pack C) : Prop where
  sum {I} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)] {X : ∀ i, J i → C}
    (hc : Moderate u fun i => Nat.card (J i))
    (h : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2)) :
    T.GoodObj u (fun i => P.sum (X i))
  ι {I} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)] {X : ∀ i, J i → C}
    (hc : Moderate u fun i => Nat.card (J i))
    (h : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2)) :
    T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => P.ι (X p.1) p.2)
  π {I} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)] {X : ∀ i, J i → C}
    (hc : Moderate u fun i => Nat.card (J i))
    (h : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2)) :
    T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => P.π (X p.1) p.2)

  im {I} {u : I → ℝ} {X : I → C} {e : ∀ i, X i ⟶ X i}
    (h : ∀ i, e i ≫ e i = e i) (hX : T.GoodObj u X) (he : T.GoodMap u e) :
    T.GoodObj u (fun i => P.im (e i) (h i))
  incl {I} {u : I → ℝ} {X : I → C} {e : ∀ i, X i ⟶ X i}
    (h : ∀ i, e i ≫ e i = e i) (hX : T.GoodObj u X) (he : T.GoodMap u e) :
    T.GoodMap u (fun i => P.incl (e i) (h i))
  proj {I} {u : I → ℝ} {X : I → C} {e : ∀ i, X i ⟶ X i}
    (h : ∀ i, e i ≫ e i = e i) (hX : T.GoodObj u X) (he : T.GoodMap u e) :
    T.GoodMap u (fun i => P.proj (e i) (h i))

end TameSys

namespace Pack
variable (P : Pack C) {I : Type} [Finite I] {X : I → C} {Y : C}

/-- Map out of the packed sum. -/
def desc (f : ∀ i, X i ⟶ Y) : P.sum X ⟶ Y :=
  letI := Fintype.ofFinite I
  ∑ i, P.π X i ≫ f i

/-- Map to the packed sum. -/
def lift (f : ∀ i, Y ⟶ X i) : Y ⟶ P.sum X :=
  letI := Fintype.ofFinite I
  ∑ i, f i ≫ P.ι X i

@[reassoc (attr := simp)]
theorem ι_desc (f : ∀ i, X i ⟶ Y) (i : I) : P.ι X i ≫ P.desc f = f i := by
  classical
  let := Fintype.ofFinite I
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ h
  simp [h.symm]

@[reassoc (attr := simp)]
theorem lift_π (f : ∀ i, Y ⟶ X i) (i : I) : P.lift f ≫ P.π X i = f i := by
  classical
  let := Fintype.ofFinite I
  rw [lift, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ h
  simp [h]

theorem ι_ext {f g : P.sum X ⟶ Y} (h : ∀ i, P.ι X i ≫ f = P.ι X i ≫ g) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Category.id_comp g, ← P.total X]
  simp only [Preadditive.sum_comp, Category.assoc, h]

theorem π_ext {f g : Y ⟶ P.sum X} (h : ∀ i, f ≫ P.π X i = g ≫ P.π X i) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← Category.comp_id g, ← P.total X]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

instance (e : Y ⟶ Y) (h : e ≫ e = e) : IsSplitMono (P.incl e h) :=
  ⟨⟨⟨P.proj e h, P.incl_proj e h⟩⟩⟩

instance (e : Y ⟶ Y) (h : e ≫ e = e) : IsSplitEpi (P.proj e h) :=
  ⟨⟨⟨P.incl e h, P.incl_proj e h⟩⟩⟩

end Pack

namespace TameSys.Packs
variable {T : TameSys C} [T.Law] {P : Pack C} [T.Packs P]
variable {I : Type} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → C} {Y : I → C}

theorem desc {f : ∀ i j, X i j ⟶ Y i}
    (hc : Moderate u fun i => Nat.card (J i))
    (h : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2))
    (hf : T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => P.desc (f i)) := by
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  exact Law.sum (by simpa only [Nat.card_eq_fintype_card] using hc) ((π (P:=P) hc h).comp hf)

theorem lift {f : ∀ i j, Y i ⟶ X i j}
    (hc : Moderate u fun i => Nat.card (J i))
    (h : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2))
    (hf : T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => P.lift (f i)) := by
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  exact Law.sum (by simpa only [Nat.card_eq_fintype_card] using hc) (hf.comp (ι (P:=P) hc h))

end TameSys.Packs

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
