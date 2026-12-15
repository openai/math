module
public import OAI.NumberTheory.Beal.Cone.Price

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body Filter
open scoped Classical Topology

class Costs : Prop where
  /-- Evaluate ordinary price using any generating family. -/
  ord_eq {L : PriceModel} {X : Type} [Finite X] {b : Body L X} {t : Fam L.K X}
    (h : b.Gen t) : b.ord = L.price.real t.lay t.total

  total_ne_zero {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    {t : Fam L.K X} (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0

  ord_shift {L : PriceModel} {X : Type} [Finite X] (b : Body L X) (a : Plane) :
    (b.shift a).ord = b.ord

  ord_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord

  ord_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord

  ord_equiv {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]
    (b : Body L Y) (e : X ≃ Y) : (b.comap e).ord = b.ord

  ord_mono {L : PriceModel} {X : Type} [Finite X] [Nonempty X]
    {b c : Body L X} (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord

  /-- Rear formula and existence of limit, in any product presentation. -/
  tendsto_cost {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) :
    Tendsto (fun r => (b.backed R r).ord - r * R.base) atTop (𝓝 (b.cost R.env))

  /-- The limit is approached from above. -/
  cost_le_stage {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) {r : ℝ} (hr : 0 ≤ r) :
    b.cost R.env ≤ (b.backed R r).ord - r * R.base

  cost_shift {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a

  drift (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a

  drift_mix {X : Type} [Finite X] [Nonempty X] (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p

  cost_tap_zero (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    (tap L 0 id).cost A = 0

  cost_iso {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B

  cost_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B

  cost_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i)

  cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X)

  /-- Cost of copying, cross entropy form. -/
  cost_taps_le {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X)

  /-- Copies that don't increase support in sector directions are free. -/
  cost_taps_eq {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A

  /-- Sufficiently cold taps of the assignment are free, uniformly through
  additions and well-typed substitutions. -/
  free_low {L : PriceModel} {X : Type} [Finite X] {b : Body L X} (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A

  cost_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A

  /-- Ordinary stage convexity. -/
  ord_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord

  /-- Send a leg from its controlling tap; weighted wire cost. -/
  wire {L : PriceModel} {X Y I : Type} [Finite X] [Fintype I]
    {M : Leg L X} {f : I → X → L.K} (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    {a p : Plane} (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p)))

  /-- Discounted inclusion of legs. -/
  leg_discount {L : PriceModel} {X : Type} {M N : Leg L X}
    (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u))

  /-- The other direction for wires: extract a diagonal. -/
  ord_diag_le {L : PriceModel} {X I : Type} [Fintype X] [Nonempty X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    {a p : Plane} (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord

  /-- Lower bound allowing approximate shear. -/
  cost_ge_ord {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X)
      + (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε

  /-- Projection of a power to a subset of assignment words (with backs). -/
  ord_batch_le {L : PriceModel} {X : Type} [Finite X] [Nonempty X] (b : Body L X)
    (R : Rows X) (r : ℝ) {n : ℕ} {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord

  /-- Empirical concentration: some power projection retains all but ε
  per copy, while nonnegative assignment payoffs on every retained word
  total at most n · (1+ε) · mean. -/
  concentration {L : PriceModel} {X : Type} [Fintype X] [Nonempty X]
    {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

variable [Costs]
variable {L : PriceModel} {X Y : Type} {b c : Body L X}

theorem Body.frameLE_of_le (h : b ≤ c) : b.FrameLE c 0 := by
  intro Y _ _ f s hs
  rw [add_zero]
  exact Costs.ord_mono (hs.add_right _) (add_le_add le_rfl (comap_mono h f))

theorem Body.FrameLE.shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← Costs.ord_shift (_ + b.comap f) a, ← Costs.ord_shift (_ + c.comap f) a] at k
  simpa using k

variable [Finite X] [Nonempty X]

omit [Costs] in
theorem Body.FrameLE.stage {d : ℝ} (h : b.FrameLE c d) (R : Rows X) (r : ℝ) :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa only [comap_id, backed, add_comm (view L _)] using
    h id _ (sep_view (R.backs_separates r))

theorem Body.FrameLE.cost {d : ℝ} (h : b.FrameLE c d) (A : Env X)
    (hb : b.Sep) (hc : c.Sep) : b.cost A ≤ c.cost A + d := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (Costs.tendsto_cost R hb)
    ((Costs.tendsto_cost R hc).add_const d) ?_
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (h.stage R r) _

theorem Costs.cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  simpa using (frameLE_of_le h).cost A hb hc

theorem Costs.drift_tap (L : PriceModel) (A : Env X) (a : Plane) :
    (tap L a id).cost A = A.drift a := by
  simpa [cost_tap_zero] using cost_shift A (sep_tap (L := L) 0) a

end OAI.NumberTheory.Beal.Cone
