module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeShuffle
import OAI.NumberTheory.Langlands.GA.SGShuffle

/-!
# Split shapes

An external binary operation on diagrams of shapes `K,L` can be evaluated
in a diagram on `M` along a shape map `M → K ⋄ₖ L`, called a split.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

variable {I J K L M N P Q R : Shape}

/-- Shapes of two inputs and one output; arrow goes backwards. -/
abbrev Spl (K L M : Shape) := M.Hom (K ⋄ₖ L)

@[instance_reducible]
def tensorSpl (σ : Spl I J K) (τ : Spl L M N) :
    Spl (I ⋄ₖ L) (J ⋄ₖ M) (K ⋄ₖ N) :=
  σ ⊗ₖ τ ≫ₖ zipK ..

scoped infixr:85 " ⊠ₖ " => DG.Shape.tensorSpl

/-- A map between split shapes. -/
def Splines (σ : Spl I J K) (τ : Spl L M N)
    (f : I.Hom L) (g : J.Hom M) (h : K.Hom N) : Prop :=
  Slide h (f ⊗ₖ g) σ τ

namespace Splines

variable {σ : Spl I J K} {τ : Spl L M N} {υ : Spl P Q R}
  {f : I.Hom L} {g : J.Hom M} {h : K.Hom N}

theorem slide (a : Splines σ τ f g h) : Slide h (f ⊗ₖ g) σ τ := a

theorem eq (a : Splines σ τ f g h) : h ≫ₖ τ = σ ≫ₖ f ⊗ₖ g := a

theorem refl (σ : Spl I J K) : Splines σ σ (𝟙ₖ I) (𝟙ₖ J) (𝟙ₖ K) := by
  rw [Splines, t_id]
  rfl

theorem seq {i : L.Hom P} {j : M.Hom Q} {k : N.Hom R}
    (a : Splines σ τ f g h) (b : Splines τ υ i j k) :
    Splines σ υ (f ≫ₖ i) (g ≫ₖ j) (h ≫ₖ k) := by
  rw [Splines, t_seq]
  exact a.slide.vert b.slide

theorem tensor {X Y Z : Shape} {ϕ : Spl X Y Z} {p : P.Hom X} {q : Q.Hom Y} {r : R.Hom Z}
    (a : Splines σ τ f g h) (b : Splines υ ϕ p q r) :
    Splines (σ ⊠ₖ υ) (τ ⊠ₖ ϕ) (f ⊗ₖ p) (g ⊗ₖ q) (h ⊗ₖ r) :=
  (a.slide.tensor b.slide).seq (.zip ..)

theorem to_id (σ : Spl I J K) (f : I.Hom L) (g : J.Hom M) :
    Splines σ (𝟙ₖ _) f g (σ ≫ₖ f ⊗ₖ g) := rfl

theorem id_to_id (f : I.Hom L) (g : J.Hom M) :
    Splines (𝟙ₖ _) (𝟙ₖ _) f g (f ⊗ₖ g) := rfl

end Splines

open GA.Route in
theorem unassoc_zip (I J L M P Q : Shape) :
    unassoc (I ⋄ₖ J) (L ⋄ₖ M) (P ⋄ₖ Q) ≫ₖ zipK I J L M ⊗ₖ 𝟙ₖ _ ≫ₖ zipK .. =
      𝟙ₖ _ ⊗ₖ zipK L M P Q ≫ₖ zipK .. ≫ₖ unassoc I L P ⊗ₖ unassoc J M Q :=
  of_sg (check
    ((a _ _ _).inv.seq (((s (.leaf (sgK I)) (.leaf J) (.leaf L) (.leaf M)).tensor
      (i (.pair (.leaf (sgK P)) (.leaf Q)))).seq (s _ _ _ _)))
    (((i _).tensor (s _ _ _ _)).seq
      ((s _ _ _ _).seq ((a _ _ _).inv.tensor (a _ _ _).inv)))
    (by rintro ((_|_)|((_|_)|(_|_))) <;> rfl))

section
variable (σ : Spl I J K) (τ : Spl L M N) (υ : Spl P Q R)

theorem tensorSpl_left :
    (σ ⊠ₖ τ) ⊠ₖ υ = (σ ⊗ₖ τ) ⊗ₖ υ ≫ₖ zipK .. ⊗ₖ 𝟙ₖ _ ≫ₖ zipK .. := by
  rw [← seq_assoc, ← t_seq, seq_id]
  rfl

theorem tensorSpl_right :
    σ ⊠ₖ τ ⊠ₖ υ = σ ⊗ₖ τ ⊗ₖ υ ≫ₖ 𝟙ₖ _ ⊗ₖ zipK .. ≫ₖ zipK .. := by
  rw [← seq_assoc, ← t_seq, seq_id]
  rfl

theorem Splines.unassocK :
    Splines (σ ⊠ₖ τ ⊠ₖ υ) ((σ ⊠ₖ τ) ⊠ₖ υ) (unassoc ..) (unassoc ..) (unassoc ..) := by
  rw [tensorSpl_right, tensorSpl_left, Splines, Slide, ← seq_assoc,
    ← unassoc_nat, seq_assoc, unassoc_zip]
  rfl

end

variable {O : Shape}

def Kite (σ : Spl I J L) (τ : Spl L K N) (υ : Spl J K M) (ϕ : Spl I M O)
    (e : N.Hom O) : Prop :=
  τ ≫ₖ σ ⊗ₖ 𝟙ₖ K ≫ₖ assoc I J K = e ≫ₖ ϕ ≫ₖ 𝟙ₖ I ⊗ₖ υ

def Coassoc (σ : Spl I J L) (τ : Spl L K N) (υ : Spl J K M) (ϕ : Spl I M N) : Prop :=
  τ ≫ₖ σ ⊗ₖ 𝟙ₖ K ≫ₖ assoc I J K = ϕ ≫ₖ 𝟙ₖ I ⊗ₖ υ

theorem Coassoc.kite {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M}
    {ϕ : Spl I M N} (p : Coassoc σ τ υ ϕ) : Kite σ τ υ ϕ (𝟙ₖ N) := p

namespace Kite

theorem taut (I J K : Shape) :
    Kite (𝟙ₖ _) (𝟙ₖ _) (𝟙ₖ _) (𝟙ₖ _) (assoc I J K) := by
  rw [Kite, t_id, t_id]
  rfl

variable {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M} {ϕ : Spl I M O}
    {e : N.Hom O} {S T U V : Shape}
    {s : Spl P Q S} {t : Spl S R U} {u : Spl Q R T} {v : Spl P T V} {d : U.Hom V}

private theorem left :
    τ ⊠ₖ t ≫ₖ (σ ⊠ₖ s) ⊗ₖ 𝟙ₖ _ =
    (τ ≫ₖ σ ⊗ₖ 𝟙ₖ _) ⊗ₖ (t ≫ₖ s ⊗ₖ 𝟙ₖ _) ≫ₖ zipK .. ≫ₖ zipK .. ⊗ₖ 𝟙ₖ _ := by
  symm
  rw [t_seq, seq_assoc, ← seq_assoc ((_ ⊗ₖ _) ⊗ₖ _),
    (Slide.zip ..).eq, seq_assoc, ← t_seq, seq_id, t_id]
  rfl

private theorem right :
    ϕ ⊠ₖ v ≫ₖ 𝟙ₖ _ ⊗ₖ (υ ⊠ₖ u) =
    (ϕ ≫ₖ 𝟙ₖ _ ⊗ₖ υ) ⊗ₖ (v ≫ₖ 𝟙ₖ _ ⊗ₖ u) ≫ₖ zipK .. ≫ₖ 𝟙ₖ _ ⊗ₖ zipK .. := by
  symm
  rw [t_seq, seq_assoc, ← seq_assoc ((_ ⊗ₖ _) ⊗ₖ _),
    (Slide.zip ..).eq, seq_assoc, ← t_seq, seq_id, t_id]
  rfl

theorem tensor (h : Kite σ τ υ ϕ e) (k : Kite s t u v d) :
    Kite (σ ⊠ₖ s) (τ ⊠ₖ t) (υ ⊠ₖ u) (ϕ ⊠ₖ v) (e ⊗ₖ d) := by
  unfold Kite at *
  rw [← seq_assoc, left, right, seq_assoc, seq_assoc, zip_assoc,
    ← seq_assoc, ← t_seq, seq_assoc, seq_assoc t, h, k, t_seq]
  rfl

theorem branch (p : Kite σ τ υ ϕ e) (f : I.Hom P) (g : J.Hom Q) (h : K.Hom R) :
    (τ ≫ₖ (σ ≫ₖ f ⊗ₖ g) ⊗ₖ h) ≫ₖ assoc P Q R =
      e ≫ₖ ϕ ≫ₖ f ⊗ₖ (υ ≫ₖ g ⊗ₖ h) := by
  unfold Kite at p
  rw [← id_seq h, t_seq, id_seq, seq_assoc, seq_assoc, assoc_nat,
    ← seq_assoc (σ ⊗ₖ _), ← seq_assoc, p,
    seq_assoc, seq_assoc, ← t_seq, id_seq]

end Kite

def Cocomm (σ : Spl I J K) (τ : Spl J I K) : Prop :=
  σ ≫ₖ swap I J = τ

theorem tensorSpl_swap {σ : Spl I J K} {τ : Spl J I K}
    (p : Cocomm σ τ) (P Q : Shape) :
    (𝟙ₖ (P ⋄ₖ Q) ⊠ₖ σ) ≫ₖ swap .. =
      swap P Q ⊗ₖ 𝟙ₖ K ≫ₖ (𝟙ₖ (Q ⋄ₖ P) ⊠ₖ τ) := by
  unfold Cocomm at p
  rw [tensorSpl, tensorSpl, seq_assoc, zip_swap, ← seq_assoc, ← t_seq, p,
    ← seq_assoc (swap P Q ⊗ₖ _), ← t_seq]
  rfl

end OAI.NumberTheory.Langlands.DG.Shape
