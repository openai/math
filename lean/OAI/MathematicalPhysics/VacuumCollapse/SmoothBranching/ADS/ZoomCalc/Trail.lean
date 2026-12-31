module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Arc variation with a margin

Price p and additional price b on differences along an arc (`Trail b p`).
A bookkeeping device for displacements of geometric data,
e.g. tracking the large mixing part of the self kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open scoped ComplexConjugate

variable [Zoom]

/-- An arc with price p whose variations have strictly better price
by margin b (typically b ≥ 0). -/
structure Trail {A : Type} [Arcs A] [Prices A] [Sub A] (b p : ℝ) (f : K → A) : Prop where
  arc : Arc f
  price ⦃t⦄ : t ∈ delta → Price p (f t)
  move ⦃t⦄ : t ∈ delta → High (b+p) (f t - f 0)

namespace Trail

variable {b p q : ℝ}

section

variable {A : Type} [Arcs A] [Prices A] [Sub A] {f g : K → A}

theorem start (h : Trail b p f) : Price p (f 0) := h.price zero_mem_delta

theorem congr (h : Trail b p f) (e : Set.EqOn f g delta) : Trail b p g where
  arc := h.arc.congr e
  price t ht := by rw [← e ht]; exact h.price ht
  move t ht := by rw [← e ht, ← e zero_mem_delta]; exact h.move ht

theorem weaken (h : Trail b p f) {b'} (le : q ≤ p) (hmove : b'+q ≤ b+p) :
    Trail b' q f :=
  ⟨h.arc, fun _ ht => (h.price ht).mono le, fun _ ht => (h.move ht).mono hmove⟩

theorem mono (h : Trail b p f) (le : q ≤ p) : Trail b q f :=
  h.weaken le (by gcongr)

end

/-! ## Algebra -/

section

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [PriceGroup A] {f g : K → A}

theorem const {x : A} (h : Price p x) : Trail b p (fun _ => x) :=
  ⟨.const x, fun _ _ => h, fun _ _ => by rw [sub_self]; exact High.zero⟩

theorem mk' (arc : Arc f) (p0 : Price p (f 0)) (hb : 0 ≤ b)
    (move : ∀ t ∈ delta, High (b+p) (f t - f 0)) : Trail b p f :=
  ⟨arc, fun t ht => by zprice [move t ht, hb, p0], fun t ht => move t ht⟩

theorem between (h : Trail b p f) {t u} (ht : t ∈ delta) (hu : u ∈ delta) :
    High (b+p) (f t - f u) := by
  simpa using (h.move ht).sub (h.move hu)

end

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f g : K → A}

theorem add (hf : Trail b p f) (hg : Trail b p g) :
    Trail b p (fun t => f t + g t) where
  arc := hf.arc.add hg.arc
  price _ ht := (hf.price ht).add (hg.price ht)
  move _ ht := by rw [add_sub_add_comm]; exact (hf.move ht).add (hg.move ht)

theorem neg (hf : Trail b p f) : Trail b p (fun t => -f t) where
  arc := hf.arc.neg
  price _ ht := (hf.price ht).neg
  move t ht := by rw [show -f t - -f 0 = -(f t - f 0) by abel]; exact (hf.move ht).neg

theorem sub (hf : Trail b p f) (hg : Trail b p g) :
    Trail b p (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul {c : K → K} (hc : Trail b p c) (hf : Trail b q f) :
    Trail b (p+q) (fun t => c t • f t) where
  arc := hc.arc.smul hf.arc
  price _ ht := (hc.price ht).smul (hf.price ht)
  move t ht := by
    rw [show c t • f t - c 0 • f 0 =
      (c t-c 0) • f t + c 0 • (f t-f 0) by rw [sub_smul, smul_sub]; abel]
    zprice [hc.move ht, hc.start, hf.price ht, hf.move ht]

end

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem linear {f : K → A} (hf : Trail b p f) (L : A →ₗ[K] B)
    (cost : ∀ {r x}, Price r x → Price r (L x)) : Trail b p (fun t => L (f t)) where
  arc := hf.arc.linear L
  price _ ht := cost (hf.price ht)
  move _ ht := by
    obtain ⟨r, hr, h⟩ := hf.move ht
    rw [← map_sub]
    exact ⟨r, hr, cost h⟩

theorem bilinear {f : K → A} {g : K → B} (hf : Trail b p f) (hg : Trail b q g)
    (M : A →ₗ[K] B →ₗ[K] C) (cost : ∀ {r s x y}, Price r x → Price s y → Price (r+s) (M x y)) :
    Trail b (p+q) (fun t => M (f t) (g t)) where
  arc := hf.arc.bilinear hg.arc M
  price _ ht := cost (hf.price ht) (hg.price ht)
  move t ht := by
    obtain ⟨r, hr, h⟩ := hf.move ht
    obtain ⟨s, hs, u⟩ := hg.move ht
    rw [show M (f t) (g t) - M (f 0) (g 0) =
      M (f t - f 0) (g t) + M (f 0) (g t - g 0) by simp [map_sub]]
    exact High.add ⟨r+q, by linarith, cost h (hg.price ht)⟩
      ⟨p+s, by linarith, cost hf.start u⟩

end

theorem mul {A : Type} [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [PriceMul A] [IsScalarTower K A A] [SMulCommClass K A A]
    {f g : K → A} (hf : Trail b p f) (hg : Trail b q g) :
    Trail b (p+q) (fun t => f t * g t) :=
  hf.bilinear hg (LinearMap.mul K A) (fun hx hy => hx.mul hy)

section

variable [ArcTheory] {A : Type} [Field A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]

theorem inv {f : K → A} (h : Trail b p f) (lo : Low q (f 0)) (room : q ≤ b+p) :
    Trail b (p-2*q) (fun t => (f t)⁻¹) := by
  have low t (ht : t ∈ delta) : Low q (f t) := by zprice [lo, room, h.move ht]
  refine ⟨h.arc.inv_of_price_sub (fun _ ht => (h.move ht).price.mono room) lo, ?_, ?_⟩
  · intro t ht
    zprice [low t ht, lo, h.start]
  · intro t ht
    rw [inv_sub_inv (low t ht).ne_zero lo.ne_zero]
    zprice [lo, low t ht, h.between zero_mem_delta ht]

theorem div {f g : K → A} (hf : Trail b p f) (hg : Trail b q g)
    {r} (lo : Low r (g 0)) (room : r ≤ b+q) :
    Trail b (p+(q-2*r)) (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv lo room)

end

theorem sqrt [ElemTheory] {f : K → K} (h : Trail b p f) (pos : 0 < f 0)
    (lo : Low q (f 0)) (room : q ≤ b+p) :
    Trail b (p-q/2) (fun t => (f t).sqrt) := by
  refine ⟨h.arc.sqrt lo (fun _ ht => (h.move ht).price.mono room), ?_, ?_⟩
  · intro t ht
    zprice [h.price ht, h.start, lo]
  · intro t ht
    have ht' : 0 < f t := by zprice +sign [pos, lo, h.move ht, room]
    have e : ((f t).sqrt - (f 0).sqrt) * ((f t).sqrt + (f 0).sqrt) = f t - f 0 := by
      linear_combination K.sq_sqrt ht'.le - K.sq_sqrt pos.le
    zprice +sign [h.move ht, lo, pos, e]

theorem ofK {f : K → K} (h : Trail b p f) : Trail b p (fun t => (f t : KC)) :=
  h.linear (Algebra.linearMap K KC) (by
    intro r x hx
    change Price r (x : KC)
    zprice [hx])

theorem star {f : K → KC} (h : Trail b p f) :
    Trail b p (fun t => conj (f t)) :=
  h.linear (starLinearEquiv K (A := KC)).toLinearMap (by
    intro r x hx
    change Price r (conj x)
    zprice [hx])

theorem re {f : K → KC} (h : Trail b p f) :
    Trail b p (fun t => (f t).re) :=
  h.linear KC.reₗ (by
    intro r x hx
    change Price r x.re
    zprice [hx])

theorem im {f : K → KC} (h : Trail b p f) :
    Trail b p (fun t => (f t).im) :=
  h.linear KC.imₗ (by
    intro r x hx
    change Price r x.im
    zprice [hx])

/-- Even if there is no bound on f itself. -/
theorem phase [ElemTheory] {f : K → K} (arc : Arc f) (hb : 0 ≤ b)
    (h : ∀ t ∈ delta, High b (f t - f 0)) :
    Trail b 0 (fun t => KC.phase (f t)) :=
  mk' (arc.phase (fun _ ht => (h _ ht).price.mono hb)) (by zprice []) hb (by
    intro t ht
    rw [add_zero]
    obtain ⟨_, hb', ht⟩ := h t ht
    exact ⟨_, hb', ht.phase_sub⟩)

section

variable {A B : Type} [Arcs A] [Prices A] [Sub A] [Arcs B] [Prices B] [Sub B]
  {f : K → A} {g : K → B} {z : K → A × B}

theorem pair (hf : Trail b p f) (hg : Trail b p g) :
    Trail b p (fun t => (f t, g t)) :=
  ⟨hf.arc.pair hg.arc, fun _ ht => ⟨hf.price ht, hg.price ht⟩,
    fun _ ht => (hf.move ht).pair (hg.move ht)⟩

theorem fst (h : Trail b p z) : Trail b p (fun t => (z t).1) :=
  ⟨h.arc.fst, fun _ ht => (h.price ht).fst, fun _ ht => (h.move ht).fst⟩

theorem snd (h : Trail b p z) : Trail b p (fun t => (z t).2) :=
  ⟨h.arc.snd, fun _ ht => (h.price ht).snd, fun _ ht => (h.move ht).snd⟩

end

section

variable {ι : Type} {A : ι → Type}
  [∀ i, Arcs (A i)] [∀ i, Prices (A i)] [∀ i, Sub (A i)]
  {f : K → ∀ i, A i}

theorem apply (h : Trail b p f) (i : ι) : Trail b p (fun t => f t i) :=
  ⟨arc_pi_iff.mp h.arc i, fun _ ht => h.price ht i, fun _ ht => (h.move ht).apply i⟩

theorem pi [Finite ι] (h : ∀ i, Trail b p (fun t => f t i)) : Trail b p f :=
  ⟨arc_pi_iff.mpr (fun i => (h i).arc), fun _ ht i => (h i).price ht,
    fun _ ht => high_pi_iff.mpr (fun i => (h i).move ht)⟩

end

end Trail

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
