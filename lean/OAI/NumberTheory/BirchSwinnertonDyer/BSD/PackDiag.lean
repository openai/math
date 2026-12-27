module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack

/-! Diagonal morphism of sums for Pack. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Bound

universe v u₀

namespace BSD

variable {C : Type u₀} [Category.{v} C] [Preadditive C]

namespace Pack
variable (P : Pack C) {I : Type} [Finite I] {X Y Z : I → C} {A : C}

def diag (f : ∀ i, X i ⟶ Y i) : P.sum X ⟶ P.sum Y :=
  P.lift fun i => P.π X i ≫ f i

@[reassoc (attr := simp)]
theorem diag_π (f : ∀ i, X i ⟶ Y i) (i : I) :
    P.diag f ≫ P.π Y i = P.π X i ≫ f i :=
  P.lift_π _ _

@[reassoc (attr := simp)]
theorem ι_diag (f : ∀ i, X i ⟶ Y i) (i : I) :
    P.ι X i ≫ P.diag f = f i ≫ P.ι Y i := by
  apply P.π_ext
  intro j
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h]

@[simp] theorem diag_zero : P.diag (fun _ => 0) = (0 : P.sum X ⟶ P.sum Y) := by
  apply P.π_ext
  simp

@[simp] theorem diag_id : P.diag (fun i => 𝟙 (X i)) = 𝟙 _ := by
  apply P.π_ext
  simp


@[reassoc]
theorem diag_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    P.diag f ≫ P.diag g = P.diag (fun i => f i ≫ g i) := by
  apply P.π_ext
  simp

@[reassoc]
theorem diag_desc (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ A) :
    P.diag f ≫ P.desc g = P.desc (fun i => f i ≫ g i) := by
  apply P.ι_ext
  simp

@[reassoc]
theorem lift_diag (f : ∀ i, A ⟶ X i) (g : ∀ i, X i ⟶ Y i) :
    P.lift f ≫ P.diag g = P.lift (fun i => f i ≫ g i) := by
  apply P.π_ext
  simp

theorem diag_add (f g : ∀ i, X i ⟶ Y i) :
    P.diag (fun i => f i + g i) = P.diag f + P.diag g := by
  apply P.π_ext
  simp

instance diag_mono (f : ∀ i, X i ⟶ Y i) [∀ i, Mono (f i)] : Mono (P.diag f) :=
  ⟨fun g h w => P.π_ext fun i => (cancel_mono (f i)).mp (by simpa using w =≫ P.π _ i)⟩

instance diag_epi (f : ∀ i, X i ⟶ Y i) [∀ i, Epi (f i)] : Epi (P.diag f) :=
  ⟨fun g h w => P.ι_ext fun i => (cancel_epi (f i)).mp (by simpa using P.ι _ i ≫= w)⟩


instance diag_isIso (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] : IsIso (P.diag f) :=
  ⟨P.diag (fun i => inv (f i)), by simp [diag_comp], by simp [diag_comp]⟩

def diagSplitMono {f : ∀ i, X i ⟶ Y i} (s : ∀ i, SplitMono (f i)) : SplitMono (P.diag f) :=
  ⟨P.diag (fun i => (s i).retraction), by simp [diag_comp]⟩

def diagSplitEpi {f : ∀ i, X i ⟶ Y i} (s : ∀ i, SplitEpi (f i)) : SplitEpi (P.diag f) :=
  ⟨P.diag (fun i => (s i).section_), by simp [diag_comp]⟩

end Pack

namespace TameSys.Packs
variable {T : TameSys C} [T.Law] {P : Pack C} [T.Packs P]
variable {I : Type} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]
    {X Y : ∀ i, J i → C}

theorem diag {f : ∀ i j, X i j ⟶ Y i j}
    (hc : Moderate u fun i => Nat.card (J i))
    (hx : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => X p.1 p.2))
    (hy : T.GoodObj (fun p : Σ i, J i => u p.1) (fun p => Y p.1 p.2))
    (hf : T.GoodMap (fun p : Σ i, J i => u p.1) (fun p => f p.1 p.2)) :
    T.GoodMap u (fun i => P.diag (f i)) :=
  lift hc hy ((π (P:=P) hc hx).comp hf)

end TameSys.Packs

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
