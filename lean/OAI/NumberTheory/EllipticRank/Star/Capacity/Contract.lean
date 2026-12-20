module

public import OAI.NumberTheory.EllipticRank.Star.CV
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Capacity
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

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

variable {I S : Type} (f : I → S) (tip : S) (m d : Type)

/-- Permute the formats to expose `none`. -/
def exposeEquiv (X : Type) :
    ((X × (Option I → m)) × (d × d)) ≃
    (m × d) × (X × ((I → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl

variable [Fintype I]

abbrev supply [Finite m] [Finite d] (R : Raw K S) : Raw K (Option S) :=
  Raw.of
    ((Layout.atom none (m × d)).prod ((R.lay.prod (cvLay f tip m d)).map some))
    (fun ((c, k), (x, (g, j))) => if g = (fun _ => c) ∧ k = j then R.val x else 0)

lemma supply_eq [Finite m] [Finite d] (R : Raw K S) :
    Obj.map some R.obj *
        (Raw.label K (Option.map f) m).obj *
        (Raw.edge K none (some tip) d).obj =
      (supply f tip m d R).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, ← Raw.prod_obj]
  apply Raw.obj_eq.mpr
  refine .inl ⟨exposeEquiv (I := I) m d R.X, ?_, ?_⟩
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

lemma cv_sum [Nonempty I] [Fintype m] (v : m → d → ℚ) :
    cv I v = (fun (g,j) => ∑ c, if g = (fun _ => c) then v c j else 0) := by
  funext ⟨g,j⟩
  rw [cv_eq _ _ (Classical.ofNonempty : I)]
  unfold shared
  dsimp only
  rw [Fintype.sum_eq_single (g (Classical.ofNonempty : I))]
  · simp only [ite_mul, one_mul, zero_mul]
    exact if_congr ⟨fun h => funext fun _ => h ..,
      fun h i k => (congrFun h i).trans (congrFun h k).symm⟩ rfl rfl
  · intro c hc
    exact ite_eq_right (fun h => hc (congrFun h _).symm)

/-- Contracting `none` leaves a controlled vector tensor on the old sites. -/
theorem contract [Nonempty I] [Fintype m] [Fintype d] {r x : Obj ℚ S}
    (h : (Obj.map some r *
        (Raw.label ℚ (Option.map f) m).obj *
        (Raw.edge ℚ none (some tip) d).obj).Res (Obj.map some x)) :
    ∃ v : m → d → ℚ, (r * (Raw.of (cvLay f tip m d) (cv I v)).obj).Res x := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨X, rfl⟩ := x.exists_rep
  rw [supply_eq, ← Raw.map_obj, Obj.res_obj] at h
  obtain ⟨u, hu⟩ := contractRes (R.lay.prod (cvLay f tip m d)) X.lay h
  refine ⟨fun c j => u (c, j), ?_⟩
  rw [cv_sum]
  change (R.lay.prod (cvLay f tip m d)).Res
    (fun (x, (g, j)) => R.val x * ∑ c, if g = (fun _ => c) then u (c, j) else 0) X.lay X.val
  convert! hu using 1
  funext ⟨x, g, j⟩
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change R.val x * (if g = (fun _ => c) then u (c, j) else 0) =
    ∑ k, (if g = (fun _ => c) ∧ k = j then R.val x else 0) * u (c, k)
  by_cases e : g = (fun _ => c) <;> simp [e, ite_mul]

end Controlled

end Capacity
end OAI.NumberTheory.EllipticRank.Star
