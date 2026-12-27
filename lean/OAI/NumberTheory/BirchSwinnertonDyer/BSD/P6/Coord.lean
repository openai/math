module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Matrix coordinates, format and base change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

variable {I J : Type*} {x y : I → RList} {u : I → ℝ} {w : J → ℝ}

namespace PCoord

theorem poly_i (u : I → ℝ) :
    Poly (param u) (fun e : PCoord y x => u e.i) := by
  unfold param; growth_bound

theorem moderate_dx (u : I → ℝ) :
    Moderate (param u) (fun e : PCoord y x => e.dx) := by
  unfold param; growth_bound

theorem moderate_dy (u : I → ℝ) :
    Moderate (param u) (fun e : PCoord y x => e.dy) := by
  unfold param; growth_bound

abbrev reindex (r : J → I)
    (e : PCoord (fun j => y (r j)) (fun j => x (r j))) : PCoord y x :=
  ⟨r e.i, e.row, e.col⟩

theorem poly_reindex (r : J → I) (hr : Poly w (fun j => u (r j))) :
    Poly (param w) (fun e => param u (reindex (x := x) (y := y) r e)) :=
  ((((hr.comp i).mono (poly_i _)).abs).add (moderate_dx _).ell).add (moderate_dy _).ell

theorem of_poly (r : J → PCoord y x) (hr : Poly w (fun j => u (r j).i))
    (hx : Moderate w (fun j => (r j).dx)) (hy : Moderate w (fun j => (r j).dy)) :
    Poly w (fun j => param u (r j)) :=
  (hr.abs.add hx.ell).add hy.ell

end PCoord

namespace PFormat

theorem moderate (h : PFormat u x) (n : I → ℕ) (hn : Moderate u (fun i => n i)) :
    Moderate u (fun i => Fintype.card ((x i).cut (n i))) :=
  (Moderate.comp h (fun i => (i, n i))).mono ((Poly.refl u).abs.add hn.ell)

theorem reindex (h : PFormat u x) (r : J → I) (hr : Poly w (fun j => u (r j))) :
    PFormat w (fun j => x (r j)) :=
  (Moderate.comp h (fun p : J × ℕ => (r p.1, p.2))).mono (by growth_bound)

theorem const (u : I → ℝ) (l : RList) : PFormat u (fun _ => l) := by
  unfold PFormat
  have := l.poly_card_cut
  growth_bound

theorem of_le (h : PFormat u x)
    (hy : ∀ i n, Fintype.card ((y i).cut n) ≤ Fintype.card ((x i).cut n)) :
    PFormat u y :=
  Moderate.of_le' h (fun _ => by rw [Nat.abs_cast, Nat.cast_le]; apply hy)

theorem sub (h : PFormat u x) (s : ∀ i, Set (x i)) :
    PFormat u (fun i => (x i).sub (s i)) := by
  refine h.of_le fun i n => ?_
  refine Fintype.card_le_of_injective
    (fun p => (⟨p.val.val, p.property⟩ : (x i).cut n)) ?_
  exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun p : (x i).cut n => p.val) e))

theorem mul (h : PFormat u x) (k : PFormat u y) :
    PFormat u (fun i => x i * y i) := by
  refine (Moderate.mul h k).congr fun p => ?_
  rw [← Fintype.card_congr ((x p.1).cutProd (y p.1) p.2), Fintype.card_prod, Nat.cast_mul]

theorem add (h : PFormat u x) (k : PFormat u y) :
    PFormat u (fun i => x i + y i) := by
  refine (Moderate.add h k).congr fun p => ?_
  rw [← Fintype.card_congr ((x p.1).cutSum (y p.1) p.2), Fintype.card_sum, Nat.cast_add]

theorem sigma {T : Type} [Finite T] (x : T → I → RList)
    (h : ∀ t, PFormat u (x t)) :
    PFormat u (fun i => RList.sigma (fun t => x t i)) := by
  let := Fintype.ofFinite T
  have hs (s : Finset T) : Moderate (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => ∑ t ∈ s, (Fintype.card ((x t p.1).cut p.2) : ℝ)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Moderate.const ..
    | insert t s ht ih => simp only [Finset.sum_insert ht]; exact Moderate.add (h t) ih
  refine (hs Finset.univ).congr fun p => ?_
  rw [← Fintype.card_congr (RList.cutSigma (fun t => x t p.1) p.2),
    Fintype.card_sigma, Nat.cast_sum]

end PFormat

namespace PBase
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {b : PBase W I} {c : PBase W J} {r : J → I}

theorem can_id (b : PBase W I) : b.CanReindex b id :=
  ⟨Poly.refl _, fun _ => le_rfl, ⟨1, fun _ => (one_mul _).ge⟩, ⟨1, fun _ => (one_mul _).ge⟩⟩

theorem CanReindex.bounds (hr : b.CanReindex c r) :
    ∃ K, 1 ≤ K ∧ (∀ j, b.rate (r j) ≤ K * c.rate j) ∧
      (∀ j, b.roof (r j) ≤ K * c.roof j) := by
  obtain ⟨K,hK⟩ := hr.rate
  obtain ⟨L,hL⟩ := hr.roof
  exact ⟨max 1 (max K L), le_max_left _ _,
    fun j => (hK j).trans <| mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (c.rate_pos _).le,
    fun j => (hL j).trans <| mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (c.roof_pos _).le⟩

theorem CanReindex.trans {T : Type*} {d : PBase W T} {s : T → J}
    (hr : b.CanReindex c r) (hs : c.CanReindex d s) :
    b.CanReindex d (fun t => r (s t)) := by
  obtain ⟨K,hK,hK1,hK2⟩ := hr.bounds
  obtain ⟨L,_,hL1,hL2⟩ := hs.bounds
  refine ⟨(hr.param.comp s).mono hs.param,
    fun t => (hr.supp _).trans (hs.supp t), ⟨K*L, fun t => ?_⟩, ⟨K*L, fun t => ?_⟩⟩
  · rw [mul_assoc]
    exact (hK1 _).trans (mul_le_mul_of_nonneg_left (hL1 _) (by positivity))
  · rw [mul_assoc]
    exact (hK2 _).trans (mul_le_mul_of_nonneg_left (hL2 _) (by positivity))

theorem CanReindex.of_simple [b.Simple] (hu : Poly c.u (fun j => b.u (r j)))
    (hs : ∀ j, b.S (r j) ≤ c.S j) : b.CanReindex c r := by
  obtain ⟨K,hK⟩ := b.bounded_rate
  obtain ⟨L,hL⟩ := b.bounded_roof
  refine ⟨hu, hs, ⟨K,fun j => ?_⟩, ⟨L,fun j => ?_⟩⟩
  · exact (hK _).trans <| le_mul_of_one_le_right ((b.rate_pos _).le.trans (hK (r j)))
      (c.one_le_rate _)
  · exact (hL _).trans <| le_mul_of_one_le_right ((b.roof_pos _).le.trans (hL (r j)))
      (c.one_le_roof _)

end PBase
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
