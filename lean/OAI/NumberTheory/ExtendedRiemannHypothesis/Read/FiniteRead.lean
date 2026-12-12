module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost

/-!
# Finite-read API

We isolate the core finite-read conclusions for centered tensors. All prices are
cold, and the context label type is finite nonempty at each evaluation.

Only one read has to be evaluated at a time here. In particular we only state
convexity in the single scale. A simultaneous read of many signals on a common
profile is a single read in a product alphabet.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-- Price rules for a finite read. -/
class FiniteRead : Prop where
  /-- Closed-form baseline. -/
  baseline_eq {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G]
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.baseline G s =
        Real.log (Nat.card G) *
          ((∑ᶠ i, (Profile.span (s i)).mass) - (Profile.mask s).mass)

  /-- Any representing family computes the same normalized cost. -/
  readCost_mask {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.readCost V x (Profile.mask s) = p.maskCost V x s

  readCost_nonneg {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      0 ≤ p.readCost V x f

  readCost_zero {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) :
      p.readCost V x 0 = 0

  /-- One-sided Lipschitz estimate, including monotonicity. -/
  readCost_sub_le {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f g : Profile) :
      p.readCost V x f - p.readCost V x g ≤
        Real.log (Nat.card G) * ((f ⊔ g).mass - g.mass)

  convexOn_readCost {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun a => p.readCost V x (f.scale a))

  /-- Reading a fresh value already held on a cell, with no other copies. -/
  readCost_diag {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) (f : Profile) :
      p.readCost (View.copies s (id : G → G)) id f =
        Real.log (Nat.card G) * ((f ⊔ Profile.span s).mass - (Profile.span s).mass)

  /-- Independent factors do not affect the read cost. -/
  readCost_prod_fst {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : E → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.fst) f = p.readCost V x f

  readCost_prod_snd {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : F → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.snd) f = p.readCost W x f

  /-- Swapping two reads preserves the total cost. -/
  readCost_swap {K : Type} [Field K] (p : ColdPrice K)
      {E G H : Type} [Finite E] [Nonempty E]
      [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
      (y : E → H) (t : κ → Finset Plane) :
      p.readCost V x (Profile.mask s) +
          p.readCost (V.read x s) (y ∘ Shares.base) (Profile.mask t) =
        p.readCost V y (Profile.mask t) +
          p.readCost (V.read y t) (x ∘ Shares.base) (Profile.mask s)

  /-- Nonnegativity bound for general contexts, not necessarily centered. -/
  le_cost_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (T : E → K) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base)

namespace ColdPrice

export FiniteRead (baseline_eq readCost_mask readCost_nonneg readCost_zero readCost_sub_le
  convexOn_readCost readCost_diag readCost_prod_fst readCost_prod_snd readCost_swap le_cost_read)

variable [FiniteRead]
variable {K E G : Type} [Field K] (p : ColdPrice K)
variable [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
variable (V : View Plane E) (x : E → G)

theorem readCost_mono : Monotone (p.readCost V x) := by
  intro f g h
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self, mul_zero] using p.readCost_sub_le V x f g

theorem readCost_le (f : Profile) :
    p.readCost V x f ≤ Real.log (Nat.card G) * f.mass := by
  simpa [sup_eq_left.mpr f.zero_le, p.readCost_zero] using p.readCost_sub_le V x f 0

end ColdPrice

/-- Rules for the `Valid` semantic invariant. Only the maximum rule requires a
prime-power cyclic alphabet and matching characteristic. -/
class ReadKnowledge : Prop extends FiniteRead where
  /-- Copies-and-constants rule. -/
  holds {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x : E → G} (C : Cell)
      (h : ∀ a ∈ C, V.center.Holds a x) :
      p.Valid V x C.profile

  const {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (c : G) (f : Profile) :
      p.Valid V (fun _ => c) f

  /-- A read supplies knowledge on its profile in the new context. -/
  of_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.Valid (V.read x s) (x ∘ Shares.base) (Profile.mask s)

  map {K : Type} [Field K] {p : ColdPrice K}
      {E G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {V : View Plane E} {x : E → G} {f : Profile}
      (hx : p.Valid V x f) (m : G →+ H) :
      p.Valid V (m ∘ x) f

  add {K : Type} [Field K] {p : ColdPrice K}
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x y : E → G} {f : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y f) :
      p.Valid V (x + y) f

  /-- Biadditive rule, with a resulting profile dominating infimal
  convolution by an explicit witness. -/
  biadd {K : Type} [Field K] {p : ColdPrice K}
      {E G H I : Type} [AddCommGroup G] [Finite G]
      [AddCommGroup H] [Finite H] [AddCommGroup I] [Finite I]
      {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ I) :
      ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
        ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P

  sup {K : Type} [Field K] {p : ColdPrice K}
      {q n : ℕ} [Fact q.Prime] [CharP K q] {E : Type}
      {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
      (hf : p.Valid V x f) (hg : p.Valid V x g) :
      p.Valid V x (f ⊔ g)

namespace ColdPrice.Valid

export ReadKnowledge (holds const of_read map add biadd sup)

variable {K E G : Type} [Field K] {p : ColdPrice K}
variable [AddCommGroup G] [Finite G]
variable {V : View Plane E} {x y : E → G} {f g : Profile}

theorem eq_zero [Finite E] [Nonempty E] (hx : p.Valid V x f) : p.readCost V x f = 0 :=
  hx V id le_sup_left

/-- Knowledge passes to any extension. -/
theorem pull {D : Type} {W : View Plane D} {j : D → E}
    (hx : p.Valid V x f) (hj : V.comap j ≤ W.center) :
    p.Valid W (x ∘ j) f := by
  intro _ _ _ U i hi
  exact hx U (j ∘ i) fun _ _ _ h => hj ⟨hi h, fun hs => congrArg i (h.2 hs)⟩

theorem read {ι H : Type} [Finite ι] [AddCommGroup H] (hx : p.Valid V x f)
    (y : E → H) (t : ι → Finset Plane) :
    p.Valid (V.read y t) (x ∘ Shares.base) f :=
  hx.pull ((V.comap_le_read y t).trans le_sup_left)

theorem mono [FiniteRead] (hx : p.Valid V x g) (h : f ≤ g) :
    p.Valid V x f := by
  intro _ _ _ W j hj
  exact le_antisymm ((p.readCost_mono W _ h).trans (hx W j hj).le) (p.readCost_nonneg ..)

variable [ReadKnowledge]

theorem neg (hx : p.Valid V x f) : p.Valid V (-x) f :=
  hx.map (-AddMonoidHom.id G)

theorem sub (hx : p.Valid V x f) (hy : p.Valid V y f) : p.Valid V (x - y) f :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

end ColdPrice.Valid

end OAI.NumberTheory.ExtendedRiemannHypothesis
