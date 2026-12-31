module

public import OAI.NumberTheory.Langlands.EN.Geo.GeoPage
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Deducing page relations by tensor induction
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Geo

open Lab

variable {G H : Geo finiteKit}

theorem page_rel (P : ∀ {A}, State G A → State H A → Prop)
    (anchor' : ∀ A t, P (anchor G A t) (anchor H A t))
    (tens : ∀ {A B} {x : State G A} {y : State G B} {x' y'},
      P x x' → P y y' → P (x ⊗ₑ y) (x' ⊗ₑ y'))
    (gate : ∀ {A B} (e : Gate A B) {x x'}, P x x' → P (push e x) (push e x'))
    (A : Lab finiteKit) (z : BookPoint A) : P (G.page A z) (H.page A z) := by
  classical
  obtain ⟨_, _, p, x, rfl⟩ := z.exists_page
  rw [page_point, page_point]
  exact tensPi_induct p.parts (fun _ _ g =>
    P (g G (fun i => anchor G (p.lab i) (x i))) (g H (fun i => anchor H (p.lab i) (x i))))
    (by simpa using anchor' finiteKit.unit 0) (fun _ _ _ _ _ => tens (anchor' _ _))
    (fun _ e _ => gate e)

theorem page_induct (P : ∀ {A}, State G A → Prop)
    (anchor' : ∀ A t, P (anchor G A t))
    (tens : ∀ {A B} {x : State G A} {y : State G B}, P x → P y → P (x ⊗ₑ y))
    (gate : ∀ {A B} (e : Gate A B) {x}, P x → P (push e x))
    (A : Lab finiteKit) (z : BookPoint A) : P (G.page A z) :=
  page_rel (H := G) (fun x _ => P x) anchor' (fun hx hy => tens hx hy)
    (fun e _ _ hx => gate e hx) A z

end OAI.NumberTheory.Langlands.EN.Geo
