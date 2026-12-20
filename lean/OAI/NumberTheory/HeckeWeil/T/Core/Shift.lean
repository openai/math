module
public import OAI.NumberTheory.HeckeWeil.T.Core.Continuous

/-!
# Transport and uniform costs

Isometries for pullback, translations; uniform spectator costs,
including free local operations in exact prices and stability under shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

variable {F : Type}

omit [Finite X] [NormedAddCommGroup E] in
lemma map_supp [DecidableEq E] {L : Layout F X} {s : Finset F}
    (hl : L.supp ⊆ s) (f : F → E) :
    (L.map f).supp ⊆ ↑(s.image f) := by
  rw [Layout.supp_map, Finset.coe_image]
  exact Set.image_mono hl

omit [NormedAddCommGroup E] in
lemma Fold.map [DecidableEq E] {s : Finset F} {w : ℝ} {f : F → E}
    (h : Fold p (s.image f) w) :
    Fold (p.map f) s w :=
  ⟨h.nonneg, fun hl T => h.bound (map_supp hl f) T⟩

section Price
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma Direct.map (d : Direct C p) {f : F → E} (hf : Isometry f) :
    Direct C (p.map f) where
  rule {X I} _ _ {s L T} hs hl ht := by
    rw [← width_isometry hf]
    refine d.rule (hs.image _) (map_supp hl f) ?_
    intro a ha i j x y hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ht b hb i j x y (hr b rfl)

/-- Pullback by isometry. -/
def Price.pull (P : Price E C) {f : F → E} (hf : Isometry f) : Price F C :=
  (P.rules.map fun x y => (hf.dist_eq x y).le).price (P.direct_book.map hf)

lemma Price.continuous_pull (C : Tariff K) {f : F → E} (hf : Isometry f) :
    Continuous (fun P : Price E C => P.pull hf) :=
  continuous_of_book C ((Book.continuous_map _).comp (continuous_book C))

end Price

/-- Look at prices with sites shifted by e. -/
def Book.shift (p : Book E K) (e : E) := p.map (· + e)

omit [Field K] in
lemma Book.continuous_shift (e : E) : Continuous (fun p : Book E K => p.shift e) :=
  continuous_map _

omit [Field K] in
lemma Book.shift_zero (p : Book E K) : p.shift 0 = p := by
  apply Book.ext
  intro X _ L T
  change p.val (L.map (· + 0)) T = _
  rw [show (· + 0) = (id : E → E) from funext add_zero, L.map_id]

omit [Field K] in
lemma Book.shift_add (p : Book E K) (e f : E) : p.shift (e + f) = (p.shift f).shift e := by
  apply Book.ext
  intro X _ L T
  change p.val (L.map (· + (e + f))) T = p.val ((L.map (· + e)).map (· + f)) T
  rw [← Layout.map_comp]
  simp [Function.comp_def, add_assoc]

lemma Rules.shift (h : Rules C p) (e : E) : Rules C (p.shift e) :=
  h.map (f := (· + e)) fun x y => (dist_add_right x y e).le

open scoped Kronecker

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shifted price. -/
def Price.shift (P : Price E C) (e : E) := P.pull (isometry_add_right e)

lemma Price.continuous_shift (C : Tariff K) (e : E) :
    Continuous (fun P : Price E C => P.shift e) :=
  continuous_pull _ _

namespace Price

variable {P : Price E C} {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K}
variable {c : WithBot ℝ}

lemma Cost.bound (h : P.Cost L M A c) (T) :
    P.val M (mv A T) ≤ P.val L T + c := by
  let N := Layout.subsingle E Unit
  have h1 : P.val (L.prod N) (fun i => T i.1) = P.val L T :=
    P.rules.val_iso (Equiv.prodUnique X Unit) (by simp [N]) (fun _ => rfl)
  have h2 : P.val (M.prod N) (fun i => mv A T i.1) = P.val M (mv A T) :=
    P.rules.val_iso (Equiv.prodUnique Y Unit) (by simp [N]) (fun _ => rfl)
  rw [← h1, ← h2]
  exact h N (fun i => T i.1)

lemma Cost.mono (h : P.Cost L M A c) {d} (le : c ≤ d) : P.Cost L M A d :=
  fun N T => (h N T).trans (add_le_add le_rfl le)

lemma Cost.kron_one (h : P.Cost L M A c) [DecidableEq Z] (N : Layout E Z) :
    P.Cost (L.prod N) (M.prod N) (A ⊗ₖ (1 : Matrix Z Z K)) c := by
  intro R _ O T
  simp_rw [mv_kron_one]
  let T' : X × (Z × R) → K := fun i => T ((i.1, i.2.1), i.2.2)
  have h1 : P.val ((L.prod N).prod O) T = P.val (L.prod (N.prod O)) T' :=
    P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)
  rw [h1]
  apply le_trans _ (h (N.prod O) T')
  apply le_of_eq
  exact P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)

lemma cost_local (P : Price E C) (ha : IsLocal L M A) :
    P.Cost L M A (C.feeOp A) := by
  intro Z _ N T
  rw [← mv_kron_one]
  exact (P.rules.val_mv (ha.kron (.one N)) T).trans
    (add_le_add le_rfl (C.feeOp_kron_one A))

lemma cost_move (P : Price E C) (N : Layout E Y) (a b : E) [DecidableEq (X × Y)] :
    P.Cost ((Layout.atom a X).prod N) ((Layout.atom b X).prod N) 1
      ↑(dist a b * Real.log (Nat.card X)) := by
  intro Z _ O T
  have e d : P.val (((Layout.atom d X).prod N).prod O) T =
      P.val ((Layout.atom d X).prod (N.prod O)) (T ∘ (Equiv.prodAssoc ..).symm) :=
    P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)
  simpa only [one_mv, Prod.mk.eta, ← e] using
    P.move (N.prod O) a b (T ∘ (Equiv.prodAssoc ..).symm)

end Price

lemma ExactPrice.cost_free (H : ExactPrice E K) {L : Layout E X} {M : Layout E Y}
    {A} (ha : IsLocal L M A) : H.Cost L M A 0 :=
  Price.Cost.mono (H.cost_local ha) (Tariff.cold_feeOp_nonpos _)

lemma ExactPrice.cost_shift (H : ExactPrice E K)
    {L : Layout E X} {M : Layout E Y} {A c}
    (h : H.Cost L M A c) (e : E) :
    H.Cost (L.map (· + e)) (M.map (· + e)) A c := by
  intro Z _ N T
  let N' := N.map (· - e)
  have hn : N = N'.map (· + e) := by
    rw [← Layout.map_comp, show (· + e) ∘ (· - e) = id by ext; simp, Layout.map_id]
  rw [hn, ← Layout.map_prod, ← Layout.map_prod, H.transl, H.transl]
  exact h N' T

end OAI.NumberTheory.HeckeWeil.T
