module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Cyan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Helper lemmas for one-packet geometry

* `sfee` tactic for arithmetic with a `Tariff`.
* `Width` and `Quality` algebra and regularity, including in families.
* Differentiated cyan estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped Matrix

/-! ## Tariff tactic -/

theorem Tariff.Good.facts {t : Tariff} (h : t.Good) :
    0 < t.g ∧ 10^100 * t.g ≤ t.p ∧ 10^100 * t.p ≤ t.w ∧
    10^100 * t.w ≤ t.h ∧ 10^100 * t.h ≤ t.N ∧ t.R = -2 * t.h :=
  ⟨h.g_pos, h.gp, h.pw, h.wh, h.hN, rfl⟩

/-- `rarith`, appending the facts about a `Tariff` (including the definition of `R`). -/
scoped syntax &"sfee" term:max (" [" term,* "]")? : tactic

macro_rules
| `(tactic| sfee $h $[[$hs,*]]?) => do
  let hints := hs.map (·.getElems) |>.getD #[]
  let args := hints.push (← `(Tariff.Good.facts $h))
  `(tactic| rarith [$args,*])

variable [Zoom] {D : Set K4} {z : K4} {T S p q : ℝ}

/-! ## Lifting derivatives -/

section

variable [ArcTheory]
    {X Y A R : Type} [Reps X Y] [Reps A R]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] {U : Set X}

/-- For a liftable family of arcs with uniform bounds, lifting of
coefficients via interpolation. -/
theorem lifts_coef {f : X → K → A}
    (ha : ∀ ⦃x⦄, x ∈ U → Arc (f x))
    (hp : ∀ t ∈ delta, ∃ p, ∀ x ∈ U, Price p (f x t))
    (hl : ∀ t ∈ delta, LiftsOn (fun x => f x t) U) (n : ℕ) :
    LiftsOn (fun x => coeffZ (f x) n) U := by
  refine .limit fun p => ?_
  have bound t (ht : t ∈ delta) : ∃ p, ∀ x : U, Price p (f x t) :=
    let ⟨_, h⟩ := hp t ht
    ⟨_, fun x => h _ x.2⟩
  obtain ⟨_, _, _, hv, _, e⟩ := arc_interp_coeffZ (fun x : U => ha x.2) bound one_pos p n
  exact ⟨_, .sum fun i _ => .smul (.const _) (hl _ ((hv i).high one_pos)),
    fun x hx => (e ⟨x, hx⟩).sub_symm⟩

/-- Derivative at the center, given liftability separately
for each shift. -/
theorem lifts_D_center {f : X → K4 → A} {z : X → K4}
    (hw : ∀ ⦃x⦄, x ∈ U → Hol (f x) (patch T S (z x)))
    (hp : ∀ ⦃x⦄, x ∈ U → ∀ y ∈ patch T S (z x), Price p (f x y))
    (hl : ∀ a, (∀ j, High (rate T S j) (a j)) → LiftsOn (fun x => f x (z x + a)) U) (i : Fin 4) :
    LiftsOn (fun x => Cal.D i (f x) (z x)) U := by
  let b := rate T S i
  let v : K4 := mon b • Pi.single i 1
  have hv (j) : Price (rate T S j) (v j) := by
    simp only [v, Pi.smul_apply]
    by_cases h : j = i
    · rw [h, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact Price.mon _
    rw [Pi.single_eq_of_ne h, smul_zero]
    exact Price.zero
  have shift t (ht : t ∈ delta) (j) : High (rate T S j) ((t • v) j) := by
    simpa only [zero_add, Pi.smul_apply] using (mem_delta.mp ht).smul_price (hv j)
  have h := lifts_coef (fun _ hx => (hw hx).line_box hv)
    (fun t ht => ⟨_, fun _ hx => hp hx _ (fun j => add_mem_disc (shift t ht j))⟩)
    (fun t ht => hl _ (shift t ht)) 1
  refine ((LiftsOn.const (mon b)⁻¹).smul h).congr fun x hx => ?_
  dsimp only [v]
  rw [coeffZ_one, difZ_line, ((hw hx).at_box mem_box_self).difZ_dir_smul,
    inv_smul_smul₀ (mon_pos b).ne', Cal.D_zoom]

/-- Joint lifting with a parameter (e.g. phase). -/
theorem lifts_D {f : X → K4 → A} (d : Stable D T S)
    (hw : ∀ ⦃x⦄, x ∈ U → Width D T S (f x))
    (hp : ∀ ⦃x⦄, x ∈ U → ∀ ⦃z⦄, z ∈ D → Price p (f x z))
    (hl : LiftsOn (fun u => f u.1 u.2) (U ×ˢ D)) (i : Fin 4) :
    LiftsOn (fun u => Cal.D i (f u.1) u.2) (U ×ˢ D) :=
  lifts_D_center (U := U ×ˢ D) (fun _ hu => hw hu.1 hu.2)
    (fun _ hu _ hy => hp hu.1 (d hu.2 hy))
    (fun a ha => hl.comp (.pair LiftsOn.id.fst (.add LiftsOn.id.snd (.const a)))
      fun _ hu => ⟨hu.1, d hu.2 (fun j => add_mem_disc (ha j))⟩) i

theorem Quality.diff {f : K4 → A} (h : Quality D T S p f)
    (d : Stable D T S) (i : Fin 4) :
    Quality D T S (p - rate T S i) (Cal.D i f) where
  width := h.width.diff i
  lifts := lifts_D_center h.width (fun _ hz _ hy => h.price (d hz hy))
    (fun a ha => h.lifts.comp (.add .id (.const a))
      fun _ hz => d hz (fun j => add_mem_disc (ha j))) i
  price _ hz := h.width.price_D d h.price hz i

end

/-! ## Width and quality algebra -/

section

variable {A : Type} [Arcs A] {f g : K4 → A}

namespace Width

theorem const (a : A) : Width D T S (fun _ => a) :=
  fun _ _ => Hol.const a

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem neg (h : Width D T S f) : Width D T S (fun x => -f x) :=
  fun _ hz => (h hz).neg

theorem add (h : Width D T S f) (k : Width D T S g) : Width D T S (fun x => f x + g x) :=
  fun _ hz => (h hz).add (k hz)

theorem sub (h : Width D T S f) (k : Width D T S g) : Width D T S (fun x => f x - g x) :=
  fun _ hz => (h hz).sub (k hz)

theorem sum {ι : Type*} {s : Finset ι} {F : K4 → ι → A}
    (h : ∀ i ∈ s, Width D T S (fun x => F x i)) :
    Width D T S (fun x => ∑ i ∈ s, F x i) :=
  fun _ hz => .sum fun i hi => h i hi hz

theorem linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (h : Width D T S f) (L : A →ₗ[K] B) :
    Width D T S (fun x => L (f x)) :=
  fun _ hz => (h hz).linear L

end Width

namespace Quality

variable {R : Type} [Prices A] [Reps A R]

theorem const {a : A} (h : Price p a) : Quality D T S p (fun _ => a) :=
  ⟨.const _, .const _, fun _ _ => h⟩

theorem zero [AddCommGroup A] [PriceGroup A] : Quality D T S p (fun _ => (0 : A)) :=
  .const Price.zero

theorem one [One A] [PriceOne A] : Quality D T S 0 (fun _ => (1 : A)) :=
  .const Price.one

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup R] [RepsGroup A R]

theorem neg (h : Quality D T S p f) : Quality D T S p (fun x => -f x) :=
  ⟨h.width.neg, h.lifts.neg, fun _ hz => (h.price hz).neg⟩

theorem add (h : Quality D T S p f) (k : Quality D T S p g) :
    Quality D T S p (fun x => f x + g x) :=
  ⟨h.width.add k.width, h.lifts.add k.lifts, fun _ hz => (h.price hz).add (k.price hz)⟩

theorem sub (h : Quality D T S p f) (k : Quality D T S p g) :
    Quality D T S p (fun x => f x - g x) :=
  ⟨h.width.sub k.width, h.lifts.sub k.lifts, fun _ hz => (h.price hz).sub (k.price hz)⟩

theorem sum {ι : Type*} {s : Finset ι} {F : K4 → ι → A}
    (h : ∀ i ∈ s, Quality D T S p (fun x => F x i)) :
    Quality D T S p (fun x => ∑ i ∈ s, F x i) :=
  ⟨.sum (fun i hi => (h i hi).width), .sum (fun i hi => (h i hi).lifts),
    fun _ hz => .sum fun i hi => (h i hi).price hz⟩

end Quality
end

theorem Width.ofK {f : K4 → K} (h : Width D T S f) :
    Width D T S (fun x => (f x : KC)) :=
  h.linear (Algebra.linearMap K KC)

theorem Quality.ofK {f : K4 → K} (h : Quality D T S p f) :
    Quality D T S p (fun x => (f x : KC)) :=
  ⟨h.width.ofK, h.lifts.ofK, fun _ hz => (h.price hz).ofK⟩

section

variable {A R B U : Type}
    [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A] {f g : K4 → A}

section

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B] {u : K4 → B}

theorem Width.smul (h : Width D T S f) (k : Width D T S u) :
    Width D T S (fun x => f x • u x) :=
  fun _ hz => (h hz).smul' (k hz)

theorem Quality.smul [PriceSMul A B] [Reps A R] [Reps B U] [SMul R U] [RepsSMul A R B U]
    (h : Quality D T S p f) (k : Quality D T S q u) :
    Quality D T S (p + q) (fun x => f x • u x) :=
  ⟨h.width.smul k.width, h.lifts.smul k.lifts, fun _ hz => (h.price hz).smul (k.price hz)⟩

end

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem Width.mul (h : Width D T S f) (k : Width D T S g) :
    Width D T S (fun x => f x * g x) :=
  h.smul k

theorem Width.pow (h : Width D T S f) (n : ℕ) :
    Width D T S (fun x => f x ^ n) :=
  fun _ hz => (h hz).pow n

variable [PriceMul A] [Reps A R] [Mul R] [RepsMul A R]

theorem Quality.mul (h : Quality D T S p f) (k : Quality D T S q g) :
    Quality D T S (p + q) (fun x => f x * g x) :=
  ⟨h.width.mul k.width, h.lifts.mul k.lifts, fun _ hz => (h.price hz).mul (k.price hz)⟩

theorem Quality.pow [PriceOne A] (h : Quality D T S p f) (n : ℕ) :
    Quality D T S (n * p) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using (Quality.one (A := A))
  | succ n ih =>
    simp only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.mul h

end

section

variable {A R : Type} [CommRing A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {ι : Type*} {s : Finset ι} {F : K4 → ι → A}

theorem Width.prod (h : ∀ i ∈ s, Width D T S (fun x => F x i)) :
    Width D T S (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

theorem Quality.prod [PriceMul A] [PriceOne A] [Reps A R] [Mul R] [RepsMul A R] {r : ι → ℝ}
    (h : ∀ i ∈ s, Quality D T S (r i) (fun x => F x i)) :
    Quality D T S (∑ i ∈ s, r i) (fun x => ∏ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact .one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end

section

variable {A R : Type} [Field A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
    [ArcTheory] {f : K4 → A}

theorem Width.inv (h : Width D T S f) (d : Stable D T S)
    (hp : ∀ ⦃z⦄, z ∈ D → ExactPrice p (f z)) : Width D T S (fun x => (f x)⁻¹) :=
  fun _ hz => (h hz).inv (fun _ hx => hp (d hz hx))

theorem Quality.inv [Reps A R] [Inv R] [RepsInv A R]
    (h : Quality D T S p f) (d : Stable D T S)
    (hp : ∀ ⦃z⦄, z ∈ D → Low p (f z)) : Quality D T S (-p) (fun x => (f x)⁻¹) :=
  ⟨h.width.inv d (fun _ hz => ⟨h.price hz, hp hz⟩), h.lifts.inv (fun _ hz => (hp hz).ne_zero),
    fun _ hz => (hp hz).inv⟩

end

section

variable {ι : Type} {A R : ι → Type} [∀ i, Arcs (A i)] {f : K4 → ∀ i, A i}

theorem Width.pi_iff : Width D T S f ↔ ∀ i, Width D T S (fun x => f x i) :=
  ⟨fun h i _ hz => (h hz).apply i, fun h _ hz => hol_pi_iff.mpr fun i => h i hz⟩

theorem Width.apply (h : Width D T S f) (i : ι) :
    Width D T S (fun x => f x i) :=
  Width.pi_iff.mp h i

variable [∀ i, Prices (A i)] [∀ i, Reps (A i) (R i)]

theorem Quality.apply (h : Quality D T S p f) (i : ι) :
    Quality D T S p (fun x => f x i) :=
  ⟨h.width.apply i, h.lifts.apply i, fun _ hz => (h.price hz).apply i⟩

theorem Quality.pi_iff : Quality D T S p f ↔ ∀ i, Quality D T S p (fun x => f x i) :=
  ⟨Quality.apply, fun h => ⟨Width.pi_iff.mpr (fun i => (h i).width), .pi (fun i => (h i).lifts),
    fun _ hz => price_pi_iff.mpr fun i => (h i).price hz⟩⟩

end

section

variable {ι κ A R : Type} [Arcs A] {f : K4 → Matrix ι κ A}

theorem Width.matrix_iff : Width D T S f ↔ ∀ i j, Width D T S (fun x => f x i j) :=
  (Width.pi_iff (f := fun x i j => f x i j)).trans
    (forall_congr' fun _ => Width.pi_iff)

theorem Width.entry (h : Width D T S f) (i : ι) (j : κ) :
    Width D T S (fun x => f x i j) :=
  Width.matrix_iff.mp h i j

variable [Prices A] [Reps A R]

theorem Quality.matrix_iff :
    Quality D T S p f ↔ ∀ i j, Quality D T S p (fun x => f x i j) :=
  (Quality.pi_iff (f := fun x i j => f x i j)).trans
    (forall_congr' fun _ => Quality.pi_iff)

theorem Quality.entry (h : Quality D T S p f) (i : ι) (j : κ) :
    Quality D T S p (fun x => f x i j) :=
  Quality.matrix_iff.mp h i j

end

/-! ## Differentiated stencil estimates -/

theorem cyan_D [ArcTheory] {ι A : Type} [Fintype ι]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {s : Swatch ι} {f : ι → K4 → A}
    (d : Stable D T S) (hw : ∀ t, Width D T S (f t))
    (hp : ∀ ⦃z⦄, z ∈ D → Cyan s p (fun t => f t z)) (hz : z ∈ D) (i : Fin 4) :
    Cyan s (p - rate T S i) (fun t => Cal.D i (f t) z) := by
  intro j
  let F x := s.coef (fun t => f t x) j
  have e : Cal.D i F z = s.coef (fun t => Cal.D i (f t) z) j := by
    simp_rw [Cal.D_zoom]
    exact (HasDifZ.sum fun t _ => (((hw t).atZ hz).hasDifZ _).const_smul _).difZ
  have w : Width D T S F := .sum fun t _ => (Width.const _).smul (hw t)
  rw [← e, sub_add_eq_add_sub]
  exact w.price_D d (fun _ hx => hp hx j) hz i

/-! ## Compatibility with spot jets -/

open EE.Spot

section

variable {κ ρ A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [ArcTheory] {f : K4 → κ → A} {g : K4 → Matrix κ ρ A}

section
variable [Finite κ]

theorem dv_D (h : HolAt f z) (i : Fin 4) : dv f z i = Cal.D i f z :=
  funext fun j => ((h.hasDifZ _).apply j).difZ

theorem dm_D [Finite ρ] (h : HolAt g z) (i : Fin 4) : dm g z i = Cal.D i g z :=
  Matrix.ext fun j k => (((h.hasDifZ _).apply j).apply k).difZ

end

theorem Width.dv (h : Width D T S f) : Width D T S (EE.Spot.dv f) :=
  Width.pi_iff.mpr fun _ => Width.pi_iff.mpr fun _ => (h.apply _).diff _

theorem Width.dm (h : Width D T S g) : Width D T S (EE.Spot.dm g) :=
  Width.pi_iff.mpr fun _ => Width.matrix_iff.mpr fun _ _ => (h.entry ..).diff _

theorem Width.ddm (h : Width D T S g) : Width D T S (EE.Spot.ddm g) :=
  Width.pi_iff.mpr fun i => Width.pi_iff.mpr fun j => (h.dm.apply j).dm.apply i

omit [Zoom] [ArcTheory] in
theorem rate_le (e : T ≤ S) (i : Fin 4) : rate T S i ≤ S := by
  unfold rate; split
  · exact le_rfl
  · exact e

section

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Quality.dv (h : Quality D T S p f) (d : Stable D T S) (e : T ≤ S) :
    Quality D T S (p - S) (EE.Spot.dv f) :=
  Quality.pi_iff.mpr fun i => Quality.pi_iff.mpr fun j =>
    ((h.apply j).diff d i).mono (sub_le_sub_left (rate_le e i) _)

theorem Quality.dm (h : Quality D T S p g) (d : Stable D T S) (e : T ≤ S) :
    Quality D T S (p - S) (EE.Spot.dm g) :=
  Quality.pi_iff.mpr fun i => Quality.matrix_iff.mpr fun j k =>
    ((h.entry j k).diff d i).mono (sub_le_sub_left (rate_le e i) _)

theorem Quality.ddm (h : Quality D T S p g) (d : Stable D T S) (e : T ≤ S) :
    Quality D T S (p - S - S) (EE.Spot.ddm g) :=
  Quality.pi_iff.mpr fun i => Quality.pi_iff.mpr fun j =>
    (((h.dm d e).apply j).dm d e).apply i

end

variable {ι : Type} [Fintype ι] {s : Swatch ι}
    {F : ι → K4 → κ → A} {G : ι → K4 → Matrix κ ρ A}

theorem cyan_dv (d : Stable D T S) (e : T ≤ S) (hw : ∀ t, Width D T S (F t))
    (hp : ∀ ⦃z⦄, z ∈ D → Cyan s p (fun t => F t z)) (hz : z ∈ D) :
    Cyan s (p - S) (fun t => dv (F t) z) :=
  Cyan.pi_iff.mpr fun i => Cyan.pi_iff.mpr fun j =>
    (cyan_D d (fun t => (hw t).apply j) (fun _ hx => (hp hx).apply j) hz i).mono
      (sub_le_sub_left (rate_le e i) _)

theorem cyan_dm (d : Stable D T S) (e : T ≤ S) (hw : ∀ t, Width D T S (G t))
    (hp : ∀ ⦃z⦄, z ∈ D → Cyan s p (fun t => G t z)) (hz : z ∈ D) :
    Cyan s (p - S) (fun t => dm (G t) z) :=
  Cyan.pi_iff.mpr fun i => Cyan.matrix_iff.mpr fun j k =>
    (cyan_D d (fun t => (hw t).entry j k) (fun _ hx => (hp hx).entry j k) hz i).mono
      (sub_le_sub_left (rate_le e i) _)

theorem cyan_ddm (d : Stable D T S) (e : T ≤ S) (hw : ∀ t, Width D T S (G t))
    (hp : ∀ ⦃z⦄, z ∈ D → Cyan s p (fun t => G t z)) (hz : z ∈ D) :
    Cyan s (p - S - S) (fun t => ddm (G t) z) :=
  Cyan.pi_iff.mpr fun i => Cyan.pi_iff.mpr fun j =>
    (cyan_dm d e (fun t => (hw t).dm.apply j)
      (fun _ hx => (cyan_dm d e hw hp hx).apply j) hz).apply i

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
