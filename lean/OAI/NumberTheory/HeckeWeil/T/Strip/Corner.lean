module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Complement

/-!
# Read the corner as a strip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Strip

open Gen

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r : ℝ} {s : Finset Plane} {k : ℕ}

variable {I O B D : Type} [Finite I] [Finite O] [Finite B] [Finite D]

variable {g : Gen K (I ⊕ O)} {h : Gen K (B ⊕ D)}

/-- Rows in the other order. -/
abbrev Corners (I O B D : Type) := (I × (B ⊕ D)) ⊕ (O × B)

/-- Strip generator. -/
def corner (g : Gen K (I ⊕ O)) (h : Gen K (B ⊕ D)) : Gen K (Corners I O B D) :=
  (g.prod h).rows stripIndex

lemma corner_full (hg : g.Full) (hh : h.Full) : (corner g h).Full := by
  refine (hg.prod hh).rows ?_
  rintro (_ | _) (_ | _) <;> simp [stripIndex, Prod.ext_iff]

/-- Transpose coordinates. -/
def turn : Corners I O B D → Corners B D I O
  | .inl (i, .inl b) => .inl (b, .inl i)
  | .inl (i, .inr d) => .inr (d, i)
  | .inr (o, b) => .inl (b, .inr o)

/-- Transposition. -/
def turning : Corners I O B D ≃ Corners B D I O where
  toFun := turn
  invFun := turn
  left_inv := by rintro (⟨_, _ | _⟩ | _) <;> rfl
  right_inv := by rintro (⟨_, _ | _⟩ | _) <;> rfl

lemma corner_swap (A : Law Site C) (r : ℝ) :
    A.total r (corner g h) = A.total r (corner h g) := by
  rw [← A.t_rows r (corner h g) turning, Law.total, Law.total]
  congr 1
  refine A.v_iso r (e := Equiv.prodComm ..) ⟨fun _ _ _ => and_comm, fun _ => add_comm .., ?_⟩
  rintro (⟨_, _ | _⟩ | _) x <;> exact mul_comm ..

variable (P) (r)

lemma rect [IsEmpty (O × B)] (hg : g.Full) (hh : h.Full) :
    μ B * P.total r g + μ D * P.total r (g.rows Sum.inl) +
      μ I * P.total r h + μ O * P.total r (h.rows Sum.inl) =
      P.total r (corner g h) := by
  have eq : P.total r (corner g h) = P.total r ((g.rows Sum.inl).prod h) :=
    (t_rows P r (corner g h) (Equiv.sumEmpty _ _).symm).symm
  rw [eq, t_product P r (hg.rows Sum.inl_injective) hh,
    show μ (B ⊕ D) = μ B + μ D by simp [μ, Nat.card_sum]]
  cases isEmpty_or_nonempty O
  · rw [show μ O = 0 by simp [μ],
      show P.total r (g.rows Sum.inl) = P.total r g from t_rows P r g (Equiv.sumEmpty ..).symm]
    ring
  cases isEmpty_or_nonempty B
  · rw [show μ B = 0 by simp [μ], t_empty P r (h.rows Sum.inl)]
    ring
  exact isEmptyElim (Classical.ofNonempty (α := O × B))

lemma rect_swap [IsEmpty (D × I)] (hg : g.Full) (hh : h.Full) :
    μ B * P.total r g + μ D * P.total r (g.rows Sum.inl) +
      μ I * P.total r h + μ O * P.total r (h.rows Sum.inl) =
      P.total r (corner g h) := by
  rw [show P.total r (corner g h) = P.total r (corner h g) from corner_swap (Law.dirac P) r,
    ← rect P r hh hg]
  ring

/-- Rows in either convention. -/
def wrap : Rows I O B D ≃ Corners I O B D where
  toFun
    | .inl (.inl i, b) => .inl (i, .inl b)
    | .inl (.inr o, b) => .inr (o, b)
    | .inr (i, d) => .inl (i, .inr d)
  invFun
    | .inl (i, .inl b) => .inl (.inl i, b)
    | .inl (i, .inr d) => .inr (i, d)
    | .inr (o, b) => .inl (.inr o, b)
  left_inv := by rintro (⟨(_ | _), _⟩ | _) <;> rfl
  right_inv := by rintro (⟨_, _ | _⟩ | _) <;> rfl

variable {P}

lemma backed (back : Backing P) (hg : g.Full) (hh : h.Full)
    (ig : g.In s) (ih : h.In s)
    (card : Nat.card h.X = Nat.card (B ⊕ D)) (tile : h.Tiled k) :
    μ B * P.total r g + μ D * P.total r (g.rows Sum.inl) +
      μ I * P.total r h + μ O * P.total r (h.rows Sum.inl) -
      1000 * fog C r s k * μ (I ⊕ O) * μ (B ⊕ D) ≤
    P.total r (corner g h) := by
  have err : 0 ≤ 1000 * fog C r s k * μ (I ⊕ O) * μ (B ⊕ D) := by
    have := fog_nn C r s k
    unfold μ; positivity
  cases isEmpty_or_nonempty O
  · exact (sub_le_self _ err).trans (rect P r hg hh).le
  cases isEmpty_or_nonempty B
  · exact (sub_le_self _ err).trans (rect P r hg hh).le
  cases isEmpty_or_nonempty D
  · exact (sub_le_self _ err).trans (rect_swap P r hg hh).le
  let := Fintype.ofFinite B
  let := Fintype.ofFinite D
  obtain ⟨q, iq, tq, e, he⟩ := square_form hh ih card tile
  let t : Cargo K I O B D (B ⊕ D) := ⟨g, q, Equiv.refl _⟩
  have w : t.Loaded s k := ⟨hg, ig, iq, tq⟩
  have iso : Iso (h.rows Sum.inl) t.head e := ⟨he.rel, he.s, fun i => he.tensor (.inl i)⟩
  have iso' : Iso ((corner g h).rows wrap) t.cargo (Equiv.prodCongr (Equiv.refl g.X) e) := by
    refine ⟨fun a x y => and_congr Iff.rfl (he.rel a x.2 y.2),
      fun x => congrArg (g.s x.1 + ·) (he.s x.2), ?_⟩
    rintro (⟨(i | o), b⟩ | ⟨i, d⟩) x
    · exact congrArg (g.T (.inl i) x.1 * ·) (he.tensor (.inl b) x.2)
    · exact congrArg (g.T (.inr o) x.1 * ·) (he.tensor (.inl b) x.2)
    · exact congrArg (g.T (.inl i) x.1 * ·) (he.tensor (.inr d) x.2)
  rw [t_iso P r he, t_iso P r iso, ← t_rows P r (corner g h) wrap, t_iso P r iso']
  exact w.strip r back

end Strip

end OAI.NumberTheory.HeckeWeil.T
