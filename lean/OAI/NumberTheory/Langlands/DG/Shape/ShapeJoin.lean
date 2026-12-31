module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeSplits

/-!
# External operations on parameters with splits

Suppose an argument of a binary operation is given by a diagram with
parameter `P`, read along a shape map `t : P ⋄ₖ K → X`.
Combining two arguments along a split gives another such shape map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

variable {I J K P Q R X Y Z : Shape}

@[instance_reducible]
def joinK (σ : Spl I J K) (t : (P ⋄ₖ I).Hom X) (u : (Q ⋄ₖ J).Hom Y) :
    ((P ⋄ₖ Q) ⋄ₖ K).Hom (X ⋄ₖ Y) :=
  (𝟙ₖ (P ⋄ₖ Q) ⊠ₖ σ) ≫ₖ t ⊗ₖ u

scoped notation:84 t:85 " ⋈[" σ "] " u:84 => DG.Shape.joinK σ t u

variable (σ : Spl I J K) (t : (P ⋄ₖ I).Hom X) (u : (Q ⋄ₖ J).Hom Y)

theorem splines_join :
    Splines ((𝟙ₖ _) ⊠ₖ σ) (𝟙ₖ _) t u (t ⋈[σ] u) := rfl

theorem join_post {X' Y' : Shape} (x : X.Hom X') (y : Y.Hom Y') :
    (t ⋈[σ] u) ≫ₖ x ⊗ₖ y = (t ≫ₖ x) ⋈[σ] (u ≫ₖ y) := by
  unfold joinK
  rw [t_seq]
  rfl

theorem join_inr (p : P.Obj) (q : Q.Obj) :
    K.inr (K := P ⋄ₖ Q) (p,q) ≫ₖ (t ⋈[σ] u) =
    σ ≫ₖ (I.inr p ≫ₖ t) ⊗ₖ (J.inr q ≫ₖ u) := by
  rw [joinK, tensorSpl, seq_assoc, ← seq_assoc, Hom.tensor_inr,
    seq_assoc, ← seq_assoc ((I ⋄ₖ J).inr _)]
  change σ ≫ₖ ((I ⋄ₖ J).inr (K := P ⋄ₖ Q) (p,q) ≫ₖ zipK ..) ≫ₖ _ = _
  rw [inr_zip, t_seq]

theorem join_inl (k : K.Obj) :
    (P ⋄ₖ Q).inl k ≫ₖ (t ⋈[σ] u) =
    (P.inl (L := I) (σ.obj k).1 ≫ₖ t) ⊗ₖ
    (Q.inl (L := J) (σ.obj k).2 ≫ₖ u) := by
  rw [joinK, tensorSpl, seq_assoc, ← seq_assoc, Hom.tensor_inl, id_seq, ← seq_assoc]
  rw [t_seq, ← inl_zip]

variable {I' J' K' P' Q' : Shape}

theorem join_pre {σ' : Spl I' J' K'}
    {i : I'.Hom I} {j : J'.Hom J} {k : K'.Hom K} (h : Splines σ' σ i j k)
    (p : P'.Hom P) (q : Q'.Hom Q) :
    (p ⊗ₖ q) ⊗ₖ k ≫ₖ (t ⋈[σ] u) = (p ⊗ₖ i ≫ₖ t) ⋈[σ'] (q ⊗ₖ j ≫ₖ u) :=
  (((Splines.id_to_id p q).tensor h).seq (splines_join ..)).eq

theorem join_param (p : P'.Hom P) (q : Q'.Hom Q) :
    (p ⊗ₖ q) ⊗ₖ 𝟙ₖ K ≫ₖ (t ⋈[σ] u) = (p ⊗ₖ 𝟙ₖ I ≫ₖ t) ⋈[σ] (q ⊗ₖ 𝟙ₖ J ≫ₖ u) :=
  join_pre σ t u (.refl σ) p q

/-- Compatibility between two readings; a square contravariant in parameter. -/
def Cross (i : I.Hom I') (p : P'.Hom P) (t : (P ⋄ₖ I).Hom X) (v : (P' ⋄ₖ I').Hom X) : Prop :=
  p ⊗ₖ 𝟙ₖ I ≫ₖ t = 𝟙ₖ P' ⊗ₖ i ≫ₖ v

variable {σ t u}

theorem Cross.join {i : I.Hom I'} {j : J.Hom J'} {k : K.Hom K'}
    {p : P'.Hom P} {q : Q'.Hom Q}
    {σ' : Spl I' J' K'} {v : (P' ⋄ₖ I').Hom X} {w : (Q' ⋄ₖ J').Hom Y}
    (a : Cross i p t v) (b : Cross j q u w) (h : Splines σ σ' i j k) :
    Cross k (p ⊗ₖ q) (t ⋈[σ] u) (v ⋈[σ'] w) := by
  unfold Cross at *
  rw [join_param, a, b, ← join_pre _ _ _ h, t_id]

/-- Compatibility for pullback and precomposition. -/
def Clasp (p : P'.Hom P) {X' : Shape} (x : X'.Hom X) (v : (P' ⋄ₖ I).Hom X')
    (t : (P ⋄ₖ I).Hom X) : Prop :=
  p ⊗ₖ 𝟙ₖ I ≫ₖ t = v ≫ₖ x

theorem Clasp.join (σ : Spl I J K) {X' Y' : Shape}
    {p : P'.Hom P} {q : Q'.Hom Q} {x : X'.Hom X} {y : Y'.Hom Y}
    {v : (P' ⋄ₖ I).Hom X'} {w : (Q' ⋄ₖ J).Hom Y'}
    (a : Clasp p x v t) (b : Clasp q y w u) :
    Clasp (p ⊗ₖ q) (x ⊗ₖ y) (v ⋈[σ] w) (t ⋈[σ] u) := by
  unfold Clasp at *
  rw [join_param, a, b, join_post]

theorem Coassoc.join {L M N : Shape}
    {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M} {ϕ : Spl I M N}
    (p : Coassoc σ τ υ ϕ) (t : (P ⋄ₖ I).Hom X) (u : (Q ⋄ₖ J).Hom Y) (v : (R ⋄ₖ K).Hom Z) :
    ((t ⋈[σ] u) ⋈[τ] v) ≫ₖ assoc X Y Z =
      assoc P Q R ⊗ₖ 𝟙ₖ N ≫ₖ (t ⋈[ϕ] u ⋈[υ] v) :=
  ((Kite.taut P Q R).tensor p.kite).branch t u v

theorem Cocomm.join {τ : Spl J I K} (p : Cocomm σ τ)
    (t : (P ⋄ₖ I).Hom X) (u : (Q ⋄ₖ J).Hom Y) :
    (t ⋈[σ] u) ≫ₖ swap X Y = swap P Q ⊗ₖ 𝟙ₖ K ≫ₖ (u ⋈[τ] t) := by
  rw [joinK, seq_assoc, swap_tensor, ← seq_assoc, tensorSpl_swap p]
  rfl

open one (v)

/-- Trivial split. -/
@[instance_reducible]
def diagOne : Spl one one one := one.inl v

theorem coassoc_diagOne : Coassoc diagOne diagOne diagOne diagOne :=
  one.hom_ext rfl

theorem cocomm_diagOne : Cocomm diagOne diagOne := one.hom_ext rfl

/-- Trivial reading. -/
def SimpleK (t : (P ⋄ₖ one).Hom P) : Prop :=
  P.inl v ≫ₖ t = 𝟙ₖ P

theorem SimpleK.join {t : (P ⋄ₖ one).Hom P} {u : (Q ⋄ₖ one).Hom Q}
    (a : SimpleK t) (b : SimpleK u) :
    SimpleK (t ⋈[diagOne] u) := by
  rw [SimpleK, join_inl]
  change (P.inl v ≫ₖ t) ⊗ₖ (Q.inl v ≫ₖ u) = _
  unfold SimpleK at *
  rw [a, b, t_id]

variable {I'' J'' K'' : Shape}

/-- Stack two readings. -/
@[instance_reducible]
def stackK (τ : Spl I'' I' I) (s : (P ⋄ₖ I'').Hom P') (t : (P' ⋄ₖ I').Hom X) :
    (P ⋄ₖ I).Hom X :=
  𝟙ₖ P ⊗ₖ τ ≫ₖ unassoc .. ≫ₖ s ⊗ₖ 𝟙ₖ _ ≫ₖ t

theorem stack_join {σ₂ : Spl I'' J'' K''} {σ₁ : Spl I' J' K'}
    {i : Spl I'' I' I} {j : Spl J'' J' J} {k : Spl K'' K' K}
    (h : Splines σ (σ₂ ⊠ₖ σ₁) i j k)
    (s : (P ⋄ₖ I'').Hom P') (r : (Q ⋄ₖ J'').Hom Q')
    (t : (P' ⋄ₖ I').Hom X) (u : (Q' ⋄ₖ J').Hom Y) :
    stackK k (s ⋈[σ₂] r) (t ⋈[σ₁] u) = stackK i s t ⋈[σ] stackK j r u :=
  (((Splines.refl (𝟙ₖ (P ⋄ₖ Q))).tensor h).seq
   ((Splines.unassocK ..).seq
    (((splines_join _ s r).tensor (.refl σ₁)).seq (splines_join _ t u)))).eq

end OAI.NumberTheory.Langlands.DG.Shape
