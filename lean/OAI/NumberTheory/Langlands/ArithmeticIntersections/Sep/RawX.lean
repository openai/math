module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw
public import OAI.NumberTheory.Langlands.Tensor.Format

/-!
# Raw volume on arrays with spectator formats
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

variable {S T T' T'' T''' : Type}

/-- Compatibility of a spectator reindexing. -/
def FitTape (D : Format S T) (E : Format S T') (e : T ≃ T') : Prop :=
  ∀ x a b, E.eqAt x (e a) (e b) ↔ D.eqAt x a b

namespace FitTape

variable {D : Format S T} {D' : Format S T'} {D'' : Format S T''} {e : T ≃ T'}

lemma refl (D : Format S T) : FitTape D D (.refl T) := fun _ _ _ => Iff.rfl

lemma trans {f : T' ≃ T''} (h : FitTape D D' e) (h' : FitTape D' D'' f) :
    FitTape D D'' (e.trans f) :=
  fun x a b => (h' x _ _).trans (h x a b)

lemma symm (h : FitTape D D' e) : FitTape D' D e.symm := by
  intro x a b
  rw [← h, e.apply_symm_apply, e.apply_symm_apply]

lemma prod {D''' : Format S T'''} {f : T'' ≃ T'''}
    (h : FitTape D D' e) (h' : FitTape D'' D''' f) :
    FitTape (D.prod D'') (D'.prod D''') (e.prodCongr f) :=
  fun x _ _ => and_congr (h x _ _) (h' x _ _)

end FitTape

/-- Assignment to all arrays (used only on sound arrays), positioned spectators. -/
structure RawX (F S : Type) where
  val {R T C : Type} [Fintype R] [Fintype T] [Fintype C] :
    Format S T → Tri F R T C → ℝ

variable {F : Type} [Field F]

open scoped Classical in
/-- Rules of raw volume. All affine. -/
structure RawX.Law (u : RawX F S) (τ : Tariff F) : Prop where
  reindex :
    ∀ {R B C R' B' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype B'] [Fintype C'] (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') (E : Format S B'),
      FitTape D E b →
      u.val E (X.reindex r b c) = u.val D X
  shift :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ d, u.val D (X.shift d) = u.val D X + d
  row_le :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ (M : Matrix R R F), (X.row M).Sound →
    ∀ d : ℝ, (∀ i j, τ.charge (M i j) ≤ ↑d) →
      u.val D (X.row M) ≤ u.val D X + d
  col_le :
    ∀ {R B C C'} [Fintype R] [Fintype B] [Fintype C] [Fintype C']
      (D : Format S B) {X : Tri F R B C} {Y : Tri F R B C'}, X.Sound → Y.Sound →
    ∀ M : Matrix C C' F, Y.mat = X.mat * M →
    ∀ d : ℝ, (∀ i j, τ.charge (M i j) + ↑(Y.score j) ≤ ↑(X.score i) + ↑d) →
      u.val D Y ≤ u.val D X + d
  face_le :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] (D : Format S B) {X Y : Tri F R B C},
      X.Sound → Y.Sound →
    ∀ (r : R → ℝ) (c : C → ℝ),
      (∀ i j k, X.mat (i,j) k ≠ 0 → 0 ≤ r i + c k) →
      (∀ i j k, Y.mat (i,j) k = if r i + c k = 0 then X.mat (i,j) k else 0) →
      Y.score = X.score →
      u.val D Y ≤ u.val D X
  prod :
    ∀ {R B C R' B' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype B'] [Fintype C']
      (D : Format S B) {X : Tri F R B C} {Y : Tri F R' B' C'}, X.Sound → Y.Sound →
    ∀ E, u.val (D.prod E) (X.prod Y) = u.val D X + u.val E Y
  pow :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C]
      (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ I [Fintype I] [DecidableEq I],
      u.val (.pi fun _ => D) (X.pow I) = Fintype.card I * u.val D X
  reps :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ I [Fintype I] [Nonempty I], u.val D (X.reps I) = u.val D X
  copies :
    ∀ {R B C B' I} [Fintype R] [Fintype B] [Fintype C]
      [Fintype B'] [Fintype I] [Nonempty I]
      (D : Format S B) {X : Tri F R B C}, X.Sound →
    ∀ e : I → B ≃ B', ∀ E, (∀ i, FitTape D E (e i)) →
      u.val D X ≤ u.val E (X.copies e)

/-- A reserve pays for tag operations within the given pool of spectator sites. -/
structure RawX.Reserve (u : RawX F S) (pool : Set S) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  base :
    ∀ (R B : Type) [Fintype R] [Fintype B] [Nonempty R] [Nonempty B] (D : Format S B),
      ↑D.support ⊆ pool →
      u.val D (.base F R B) ∈ Set.Icc 0 (k * Real.log (Fintype.card B))
  pair :
    ∀ {R B C R' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype C']
      (D : Format S B) {X : Tri F R B C} {Y : Tri F R' B C'}, X.Sound → Y.Sound →
      ↑D.support ⊆ pool →
      let p : ℝ := Fintype.card R / ((Fintype.card R : ℝ) + Fintype.card R')
      u.val D (X.pair Y) - (p * u.val D X + (1-p) * u.val D Y) ∈
      Set.Icc (-k * Real.log 2) (k * Real.binEntropy p)

/-- Ignore spectator placement (collapse to single-site case). -/
def Raw.unplaced (u : Raw F) : RawX F S := ⟨fun _ X => u.val X⟩

lemma Raw.Law.unplaced {u : Raw F} {τ} (h : u.Law τ) :
    (u.unplaced (S := S)).Law τ where
  reindex _ _ hs r b c _ _ := h.reindex hs r b c
  shift _ _ hs := h.shift hs
  row_le _ _ hs := h.row_le hs
  col_le _ _ _ hs := h.col_le hs
  face_le _ _ _ hs := h.face_le hs
  prod _ _ _ hs ht _ := h.prod hs ht
  pow _ _ hs := h.pow hs
  reps _ _ hs := h.reps hs
  copies _ _ hs e _ _ := h.copies hs e

lemma Raw.Law.unplaced_reserve {u : Raw F} {τ} (h : u.Law τ) :
    (u.unplaced (S := S)).Reserve Set.univ 1 where
  nonneg := by simp
  base R B _ _ _ _ _ _ := by
    have : 0 ≤ Real.log (Fintype.card B) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B))
    simpa [Raw.unplaced,h.base]
  pair _ _ _ hs ht _ := by simpa [Raw.unplaced] using h.pair hs ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
