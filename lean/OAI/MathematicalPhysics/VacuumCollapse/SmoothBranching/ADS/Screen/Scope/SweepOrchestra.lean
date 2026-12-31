module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearMatch

/-!
# Tensor products in matching

Convenience lemmas for taking tensorial algebraic operations on
matched profiles, including the ones inserted into one side of the
profile or at its corner. See the corresponding matching interfaces.
We keep the lemmas parallel across these cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Scope

set_option autoImplicit false

public section

open ZoomCalc Wave Wave.Lab Hear
open scoped Matrix

private theorem sum_closure {X Y Z A : Type} [AddCommMonoid A]
    (p : (X → Y → Z → A) → Prop) (hz : p (fun _ _ _ => 0))
    (ha : ∀ f g, p f → p g → p (fun x y z => f x y z + g x y z))
    {ι : Type} {s : Finset ι} {f : ι → X → Y → Z → A}
    (hf : ∀ i ∈ s, p (f i)) : p (fun x y z => ∑ i ∈ s, f i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty]
  | @insert i s h ih =>
    simp_rw [Finset.sum_insert h]
    exact ha _ _ (hf i (Finset.mem_insert_self ..)) (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

variable [Request] [Design] [Block] [Loom]

variable {X RX : Type} [Reps X RX] {S : Scope X} {m : K} {j u v : ℝ}
variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {B B' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B'] [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']
variable {C C' : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C C'] [AddCommGroup C'] [Module ℝ C'] [RepsCart C C']

omit [Loom] [Prices B] [Arcs B] [Cart B] [Prices C] [Arcs C] [Cart C] in
private theorem bilin_eq (L : A →ₗ[K] B →ₗ[K] C)
    [Fintype (Cart.Index A)] (x : A) (y : B) :
    L x y = ∑ i, Cart.coord x i • L (Cart.unit i) y := by
  change L.flip y x = ∑ i, Cart.coord x i • L.flip y (Cart.unit i)
  simp_rw [← map_smul, ← map_sum, Cart.sum_coord]

omit [Loom] in
private theorem mul_price {n : ℕ} (x y : KMat n n) (hx : Price 0 x) (hy : Price 0 y) :
    Price 0 (LinearMap.mul K (KMat n n) x y) := by
  change Price 0 (x * y)
  simpa only [add_zero] using hx.mul hy

namespace Mantle

variable [HearTheory]

theorem sumB {ι : Type} {s : Finset ι} {f : ι → X → TField A}
    (hs : S.Valid j) (hm : Mass m) (hf : ∀ i ∈ s, S.Mantle m j u (f i)) :
    S.Mantle m j u (fun a t x => ∑ i ∈ s, f i a t x) :=
  sum_closure (S.Mantle m j u) (.zero hs hm) (fun _ _ h h' => h.add h' hs hm) hf

theorem bilinB {f : X → TField A} {g : X → TField B}
    (hf : S.Mantle m j u f) (hg : S.Mantle m j v g) (hs : S.Valid j) (hm : Mass m)
    (L : A →ₗ[K] B →ₗ[K] C)
    (hL : ∀ a b, Price 0 a → Price 0 b → Price 0 (L a b)) :
    S.Mantle m j (u+v) (fun a t x => L (f a t x) (g a t x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [show (fun a t x => L (f a t x) (g a t x)) = _ from
      funext fun a => funext fun t => funext fun x => bilin_eq L (f a t x) (g a t x)]
  exact sumB hs hm fun i _ => .smul (hf.coord hs hm i)
    (hg.linear hs hm (L (Cart.unit i)) (fun _ => hL _ _ (Cart.price_unit i))) hs hm

theorem mul_matB {n : ℕ} {f g : X → TField (KMat n n)}
    (hf : S.Mantle m j u f) (hg : S.Mantle m j v g) (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j (u+v) (fun a t x => f a t x * g a t x) :=
  hf.bilinB hg hs hm _ mul_price

theorem transposeB {n k : ℕ} {f : X → TField (KMat n k)}
    (hf : S.Mantle m j u f) (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j u (fun a t x => (f a t x)ᵀ) :=
  hf.linear hs hm (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    (fun _ h i j => h j i)

end Mantle

namespace FieldOK

variable [HearTheory]

theorem sumB {ι : Type} {s : Finset ι} {f : ι → X → TField A}
    (hs : S.Valid j) (hm : Mass m) (hf : ∀ i ∈ s, S.FieldOK m j u (f i)) :
    S.FieldOK m j u (fun a t x => ∑ i ∈ s, f i a t x) :=
  sum_closure (S.FieldOK m j u) (.zero hs hm) (fun _ _ h h' => h.add h' hs hm) hf

theorem bilinB {f : X → TField A} {g : X → TField B}
    (hf : S.FieldOK m j u f) (hg : S.FieldOK m j v g) (hs : S.Valid j) (hm : Mass m)
    (L : A →ₗ[K] B →ₗ[K] C)
    (hL : ∀ a b, Price 0 a → Price 0 b → Price 0 (L a b)) :
    S.FieldOK m j (u+v) (fun a t x => L (f a t x) (g a t x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [show (fun a t x => L (f a t x) (g a t x)) = _ from
      funext fun a => funext fun t => funext fun x => bilin_eq L (f a t x) (g a t x)]
  exact sumB hs hm fun i _ => .smul (hf.coord hs hm i)
    (hg.linear hs hm (L (Cart.unit i)) (fun _ => hL _ _ (Cart.price_unit i))) hs hm

theorem mul_matB {n : ℕ} {f g : X → TField (KMat n n)}
    (hf : S.FieldOK m j u f) (hg : S.FieldOK m j v g) (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j (u+v) (fun a t x => f a t x * g a t x) :=
  hf.bilinB hg hs hm _ mul_price

theorem transposeB {n k : ℕ} {f : X → TField (KMat n k)}
    (hf : S.FieldOK m j u f) (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j u (fun a t x => (f a t x)ᵀ) :=
  hf.linear hs hm (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    (fun _ h i j => h j i)

end FieldOK

namespace Root

variable [HearMatchTheory]

theorem sumB {ι : Type} {s : Finset ι} {f : ι → X → K → KV 4 → A}
    (hs : S.Valid j) (hf : ∀ i ∈ s, S.Root u (f i)) :
    S.Root u (fun a t x => ∑ i ∈ s, f i a t x) :=
  sum_closure (S.Root u) (.zero hs) (fun _ _ h h' => h.add h' hs) hf

theorem bilinB {f : X → K → KV 4 → A} {g : X → K → KV 4 → B}
    (hf : S.Root u f) (hg : S.Root v g) (hs : S.Valid j)
    (L : A →ₗ[K] B →ₗ[K] C)
    (hL : ∀ a b, Price 0 a → Price 0 b → Price 0 (L a b)) :
    S.Root (u+v) (fun a t x => L (f a t x) (g a t x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [show (fun a t x => L (f a t x) (g a t x)) = _ from
      funext fun a => funext fun t => funext fun x => bilin_eq L (f a t x) (g a t x)]
  exact sumB hs fun i _ => .smul (hf.coord hs i)
    (hg.linear hs (L (Cart.unit i)) (fun _ => hL _ _ (Cart.price_unit i))) hs

theorem mul_matB {n : ℕ} {f g : X → K → KV 4 → (KMat n n)}
    (hf : S.Root u f) (hg : S.Root v g) (hs : S.Valid j) :
    S.Root (u+v) (fun a t x => f a t x * g a t x) :=
  hf.bilinB hg hs _ mul_price

theorem transposeB {n k : ℕ} {f : X → K → KV 4 → (KMat n k)}
    (hf : S.Root u f) (hs : S.Valid j) :
    S.Root u (fun a t x => (f a t x)ᵀ) :=
  hf.linear hs (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    (fun _ h i j => h j i)

end Root

namespace Notch

variable [HearMatchTheory]

theorem sumB {ι : Type} {s : Finset ι} {f : ι → X → K → KV 4 → A}
    (hs : S.Valid j) (hf : ∀ i ∈ s, S.Notch u (f i)) :
    S.Notch u (fun a t x => ∑ i ∈ s, f i a t x) :=
  sum_closure (S.Notch u) (.zero hs) (fun _ _ h h' => h.add h' hs) hf

theorem bilinB {f : X → K → KV 4 → A} {g : X → K → KV 4 → B}
    (hf : S.Notch u f) (hg : S.Notch v g) (hs : S.Valid j)
    (L : A →ₗ[K] B →ₗ[K] C)
    (hL : ∀ a b, Price 0 a → Price 0 b → Price 0 (L a b)) :
    S.Notch (u+v) (fun a t x => L (f a t x) (g a t x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [show (fun a t x => L (f a t x) (g a t x)) = _ from
      funext fun a => funext fun t => funext fun x => bilin_eq L (f a t x) (g a t x)]
  exact sumB hs fun i _ => .smul (hf.coord hs i)
    (hg.linear hs (L (Cart.unit i)) (fun _ => hL _ _ (Cart.price_unit i))) hs

theorem mul_matB {n : ℕ} {f g : X → K → KV 4 → (KMat n n)}
    (hf : S.Notch u f) (hg : S.Notch v g) (hs : S.Valid j) :
    S.Notch (u+v) (fun a t x => f a t x * g a t x) :=
  hf.bilinB hg hs _ mul_price

theorem transposeB {n k : ℕ} {f : X → K → KV 4 → (KMat n k)}
    (hf : S.Notch u f) (hs : S.Valid j) :
    S.Notch u (fun a t x => (f a t x)ᵀ) :=
  hf.linear hs (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
    (fun _ h i j => h j i)

end Notch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Scope
