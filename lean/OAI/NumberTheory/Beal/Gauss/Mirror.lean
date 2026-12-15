module

public import OAI.NumberTheory.Beal.Gauss.Scale

/-!
## A lower bound by reflection

Slide the tap view to its reflection; the midpoint cost is zero.
Used for boundedness in empirical product formula.
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.Beal.Gauss
open Cone Body OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X : Type} [Finite X]

theorem slide_view (L : PriceModel) (V : View Plane X)
    (f g : Plane → Plane) (t : ℝ) :
    Slide t (view L (V.map f)) (view L (V.map g))
      (view L (V.map (fun x => (1-t) • f x + t • g x))) := by
  let := V.finite_supp.fintype
  have dec : V = .join (fun a : V.supp => .copy a.val (fun x => V.encode x a)) := by
    ext a x y
    rw [View.rel_join]
    constructor
    · rintro h ⟨b,_⟩ he
      change a = b at he
      subst b
      exact (V.rel_layout_encode _ _ _).mpr h
    · intro h
      by_cases ha : a ∈ V.supp
      · exact (V.rel_layout_encode _ _ _).mp (h ⟨a,ha⟩ rfl)
      · exact V.rel_of_notMem ha x y
  rw [dec]
  simp only [View.map_join, view_join, View.map_copy]
  exact slide_sum _ fun _ _ => slide_tap ..

variable {A B ν : Type} [Field A] [Field B] [Finite ν] [Costs] [Nonempty X]
variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem Trial.view_le_price :
    (view p.lab T.tap).cost T.env ≤ T.price a p w :=
  Costs.cost_mono _ (sep_view (fun _ _ => T.sep _ _)) (T.body_sep ..) (Body.le_add ..)

theorem Trial.mirror :
    - (T.scale (-1)).price a p w ≤ T.price a p w := by
  have sl := slide_view p.lab T.tap id ((-1:ℝ) • ·) (1/2)
  have mid : T.tap.map (fun _ => (0 : Plane)) = .copy 0 id := by
    ext z x y
    rw [View.rel_map, View.rel_copy]
    exact ⟨fun h hz => T.sep _ _ (fun c => h c hz.symm),
      fun h c hz => by rw [show x = y from h hz.symm]⟩
  rw [View.map_id, show (fun z : Plane => ((1:ℝ)-1/2) • id z + (1/2:ℝ) • ((-1:ℝ) • z)) =
    fun _ => 0 from funext fun _ => by norm_num, mid] at sl
  change Slide _ _ (view _ (T.scale (-1)).tap) (Body.tap _ _ _) at sl
  have h := Costs.cost_slide T.env sl (by constructor <;> norm_num)
    (sep_view (fun _ _ => T.sep _ _))
    (sep_view (fun _ _ => (T.scale (-1)).sep _ _)) (sep_tap _)
  rw [Costs.cost_tap_zero] at h
  refine (neg_le_neg ((T.scale (-1)).view_le_price a p w)).trans
    (le_trans ?_ (T.view_le_price a p w))
  rw [show (T.scale (-1)).env = T.env from rfl]
  linarith only [h]

end OAI.NumberTheory.Beal.Gauss
