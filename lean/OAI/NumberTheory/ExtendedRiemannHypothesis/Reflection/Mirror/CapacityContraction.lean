module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec

/-!
# Contracting a restriction at a new site

In extending a plane price by one site (named `none`) we have to ensure consistency
with all restrictions. A restriction from any tensor to a tensor supported on the
old sites factors through a contraction at the new site. When the input is a product of
a diagonal on `none` plus the control sites, and a wire from `none` to `tip` (along with
an arbitrary bystander on old sites), each such contraction is exactly a controlled
vector tensor (with bystander).
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

section Generic

variable {I A X Y : Type} (L : Layout I X) (M : Layout I Y)

lemma splitPure {k : ((A × X) × Y) → K}
    (hk : (((Layout.atom none A).prod (L.map some)).prod (M.map some)).Pure k) :
    ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, k ((a, x), y) = u a * w (x, y) := by
  rcases isEmpty_or_nonempty ((A × X) × Y) with h | ⟨⟨⟨a₀, x₀⟩, y₀⟩⟩
  · exact ⟨0, 0, (L.prod M).pure_const 0, fun a x y => isEmptyElim ((a, x), y)⟩
  obtain ⟨s, c, f, hf, hk⟩ := hk
  have piece (i : Option I) : ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, f i ((a, x), y) = u a * w (x, y) := by
    cases i with
    | none =>
      refine ⟨fun a => f none ((a, x₀), y₀), _, (L.prod M).pure_const 1, fun a x y => ?_⟩
      rw [mul_one]
      exact hf _ _ _ (by simp)
    | some i =>
      refine ⟨fun _ => 1, fun z => f (some i) ((a₀, z.1), z.2), ?_, ?_⟩
      · apply Layout.At.pure (s := i)
        intro z z' h
        apply hf
        simpa using h
      · intro a x y
        rw [one_mul]
        exact hf _ _ _ (by simp)
  choose u w hw eq using piece
  refine ⟨fun a => c * ∏ i ∈ s, u i a, _, Layout.pure_prod (s := s) (fun i _ => hw i), ?_⟩
  intro a x y
  dsimp only
  rw [hk]
  simp_rw [eq, Finset.prod_mul_distrib, ← mul_assoc]

/-- Contract out one unused site in a restriction. -/
lemma contractRes [Fintype A] [Finite X] {T : A × X → K} {U : Y → K}
    (h : ((Layout.atom none A).prod (L.map some)).Res T (M.map some) U) :
    ∃ u : A → K, L.Res (fun x => ∑ a, T (a, x) * u a) M U := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨u, w, hw, hk⟩ := splitPure L M hk
  refine ⟨u, (Layout.res_iff ..).mpr ⟨w, hw, fun y => ?_⟩⟩
  rw [e, Fintype.sum_prod_type_right]
  simp_rw [hk, Finset.sum_mul, mul_assoc]

end Generic

section Controlled

variable (S : Finset Plane) (m d : Type)

def controlLayout : Layout Plane ((S → m) × d) :=
  (Layout.shared Subtype.val m).prod (Layout.atom tip d)

/-- Permute the formats to expose `none`. -/
def exposeEquiv (X : Type) :
    ((X × (Option S → m)) × (d × d)) ≃
    (m × d) × (X × ((S → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl

abbrev supply [Finite m] [Finite d] (R : Raw K Plane) : Raw K (Option Plane) :=
  Raw.of
    ((Layout.atom none (m × d)).prod ((R.lay.prod (controlLayout S m d)).map some))
    (fun ((c, k), (x, (g, j))) => if g = (fun _ => c) ∧ k = j then R.val x else 0)

lemma supply_eq [Finite m] [Finite d] (R : Raw K Plane) :
    Obj.map some R.obj *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj =
      (supply S m d R).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, ← Raw.prod_obj]
  apply Raw.obj_eq.mpr
  refine .inl ⟨exposeEquiv S m d R.X, ?_, ?_⟩
  · rintro i ⟨⟨x, f⟩, k, j⟩ ⟨⟨x', f'⟩, k', j'⟩ h
    refine ⟨fun e => Prod.ext (h.1.2 none e) (h.2.1 e), fun a ea => ?_⟩
    refine ⟨h.1.1 a ea, fun s es => h.1.2 (some s) ?_, fun e => h.2.2 ?_⟩
    · exact ea.symm.trans (congrArg some es)
    · exact ea.symm.trans (congrArg some e)
  · rintro ⟨⟨x, f⟩, k, j⟩
    change R.val x * shared _ m K f * wire d K (k, j) =
      if f ∘ some = (fun _ => f none) ∧ k = j then R.val x else 0
    have h : (∀ a b, f a = f b) ↔ f ∘ some = (fun _ => f none) := by
      constructor
      · exact fun hf => funext fun s => hf _ _
      · intro hf
        have eq (a) : f a = f none := by
          cases a with
          | none => rfl
          | some s => exact congrFun hf s
        exact fun a b => (eq a).trans (eq b).symm
    simp only [shared, wire, h, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl

/-- Contracting `none` leaves a controlled vector tensor on the plane. -/
public theorem contract [Fintype m] [Fintype d] {r x : Obj K Plane}
    (h : (Obj.map some r *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj).Res (Obj.map some x)) :
    ∃ v : m → d → K, (r * controlled S v).Res x := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨X, rfl⟩ := x.exists_rep
  rw [supply_eq, ← Raw.map_obj, Obj.res_obj] at h
  obtain ⟨u, hu⟩ := contractRes (R.lay.prod (controlLayout S m d)) X.lay h
  refine ⟨fun c j => u (c, j), ?_⟩
  change (R.lay.prod (controlLayout S m d)).Res
    (fun (x, (g, j)) => R.val x * ∑ c, if g = (fun _ => c) then u (c, j) else 0) X.lay X.val
  convert hu using 1
  funext ⟨x, g, j⟩
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change R.val x * (if g = (fun _ => c) then u (c, j) else 0) =
    ∑ k, (if g = (fun _ => c) ∧ k = j then R.val x else 0) * u (c, k)
  by_cases e : g = (fun _ => c) <;> simp [e, ite_mul]

end Controlled

lemma bits_words (n : ℕ) : bits (Fin n → Fin 2) = n := by
  rw [bits_fun]
  norm_num [bits_eq]

/-- Consistency or witness: if a lower-priced supply restricts to a higher-priced target
in the `add_point` test, there are expensive controlled vectors (even in large
dimension). To meet the dimension cutoff we first power the restriction and then add
a fixed number of padding wires, which amortizes their prescribed price into the gap. -/
public theorem of_inconsistent {S : Finset Plane} {p : Price K Plane} {M : ℝ}
    {x y : Obj K Plane} {a b : ℕ} (hx : x ≠ 0)
    (h : (Obj.map some y *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
        (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x))
    (hgap : p y + a * wid p S + b * M < p x) (N : ℕ) :
    ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
      (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
      controlled S v ≠ 0 ∧ wid p S * bits m + M * bits d ≤ p (controlled S v) := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (N * M / (p x - (p y + a * wid p S + b * M)))
  rw [div_lt_iff₀ (sub_pos.mpr hgap)] at hn
  have h' := (h.pow n).mul
    (Obj.Res.one (pow_ne_zero N (Raw.edge_ne K none (some tip) (Fin 2))))
  rw [mul_one, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, Raw.edge_pow, Raw.label_pow] at h'
  obtain ⟨v, hv⟩ := contract S _ _ h'
  refine ⟨Fin (a * n) → Fin 2, Fin (b * n + N) → Fin 2,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, v, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le)
  · exact right_ne_zero_of_mul (hv.ne (pow_ne_zero n hx))
  · have le := (p.res hv).trans (p.mul_le ..)
    rw [p.pow, p.pow] at le
    rw [bits_words, bits_words, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
