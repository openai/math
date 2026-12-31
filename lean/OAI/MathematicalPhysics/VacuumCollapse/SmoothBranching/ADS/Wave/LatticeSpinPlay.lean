module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Gauze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Plays: sampling calculus

Part of the reflecting proof; see `Lattice.Play`. Clock exponents p are
normally positive; the larger the slower. We give:

* construction rules for `Plays`, by arc mapping on the interpolants,
* uniqueness, bounds, and interpolation of arcs from play samples,
* preservation of liftability in auxiliary variables,
* closure of `Plays` under uniform approximation and discrete antidifference.

The analytic facts are contracts (`PlayLaw`). Geometrically, on **each**
closed subdisc not too small, integer samples approximate Gauss valuation
test sets for arbitrarily large finite degrees, so determine the arc norm
exactly there. Even infinitely many standard multiples of a single step
determine the arc by continuation.

Typical use: `h : Plays p f` or `h : PlaysAt p i X`.
Then e.g. `h.add`, `h.congr` (change on samples), `h.weaken`,
`h.price` (bound on `playArc`), `h.price_sub` (sample modulus),
`h.closed` (closed linear constraints), `h.unique` (compare arcs).
Combinators like `h.map` let one apply the full arc calculus on
`playArc`: `h.arc` gives its regularity and `h.samples` its values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set

local macro "∀gauze " E:ident ", " t:term : term =>
  `(∀ {$E : Type} [AddCommGroup $E] [Module K $E] [Prices $E] [Arcs $E] [Gauze $E], $t)

/-- Sampling and interpolation theorems. -/
class PlayLaw : Prop where
  /-- Identity theorem: all standard multiples of one small nonzero step
  already determine an arc. -/
  arc_unique : ∀ [Zoom], ∀gauze E, ∀ {a b : K → E} {z : K},
    Arc a → Arc b → z ≠ 0 → z ∈ delta →
    (∀ n : ℕ, a (z*n) = b (z*n)) → EqOn a b delta
  /-- Norming from integer samples at the clock scale. -/
  arc_price : ∀ [Zoom], ∀gauze E, ∀ {a : K → E} {p r : ℝ},
    Arc a → 0 < p →
    (∀ n, IntK n → High (-p) n → Price r (a (mon p * n))) →
    ∀ t ∈ delta, Price r (a t)
  /-- Approximate interpolation weights from finitely many samples,
  independent of the space and arc. -/
  interp : ∀ [Zoom] {p : ℝ} {t : K}, 0 < p → t ∈ delta → ∀ r q : ℝ,
    ∃ (k : ℕ) (n w : Fin k → K),
      (∀ j, IntK (n j)) ∧ (∀ j, High (-p) (n j)) ∧ (∀ j, Price 0 (w j)) ∧
      (∑ j, w j) = 1 ∧
      ∀gauze E, ∀ {f : K → E}, Plays p f →
        (∀ n, IntK n → High (-p) n → Price r (f n)) →
        Price q (playArc p f t - ∑ j, w j • f (n j))
  /-- Windows are open: test at all slightly weaker clock exponents. -/
  shrink : ∀ [Zoom], ∀gauze E, ∀ {p : ℝ} {f : K → E},
    0 < p → (∀ q, 0 < q → q < p → Plays q f) → Plays p f
  /-- Uniform closure. No uniform price bound needed. -/
  of_approx : ∀ [Zoom], ∀gauze E, ∀ {f : K → E} {p : ℝ},
    0 < p →
    (∀ q : ℝ, ∃ g, Plays p g ∧ ∀ n, IntK n → High (-p) n → Price q (f n - g n)) →
    Plays p f
  /-- Preserve liftability of a family, at any fixed arc parameter. -/
  lift : ∀ [Zoom] {A E R S : Type} [Reps A R] [Reps E S]
      [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
      [AddCommGroup S] [Module ℝ S] [RepsCart E S]
      {f : A → K → E} {U : Set A} {p r : ℝ} {t : K},
    0 < p → (∀ x ∈ U, Plays p (f x)) →
    (∀ x ∈ U, ∀ n, IntK n → High (-p) n → Price r (f x n)) →
    (∀ n, IntK n → High (-p) n → LiftsOn (fun x => f x n) U) →
    t ∈ delta → LiftsOn (fun x => playArc p (f x) t) U
  /-- Antidifference on the integer window. -/
  difference : ∀ [Zoom] {p : ℝ} {f : K → K}, 0 < p →
    LiftsOn f {n | IntK n ∧ High (-p) n} →
    Plays p (fun n => f (n+1) - f n) → Plays p f

/-! ## Elementary operations -/

section
variable [Zoom] {E F : Type} {p q r : ℝ} {a t : K}

theorem playTick (ha : High (-p) a) : mon p * a ∈ delta := by
  change High 0 _
  simpa using (Price.mon p).mul_high ha

namespace Plays

export PlayLaw (of_approx interp shrink)

section
variable [Arcs E] [Arcs F] {f g : K → E}

theorem const (x : E) : Plays p (fun _ => x) :=
  ⟨_, .const _, fun _ _ _ => rfl⟩

theorem congr (hf : Plays p f) (h : ∀ n, IntK n → High (-p) n → f n = g n) :
    Plays p g :=
  ⟨_, hf.arc, fun n i hi => (hf.samples n i hi).trans (h n i hi)⟩

theorem zero (hf : Plays p f) : playArc p f 0 = f 0 := by
  simpa using hf.samples 0 .zero .zero

theorem map (hf : Plays p f) (φ : E → F)
    (ha : Arc (fun t => φ (playArc p f t))) : Plays p (fun n => φ (f n)) :=
  ⟨_, ha, fun n i hi => congrArg φ (hf.samples n i hi)⟩

theorem hol {φ : E → F} {U : Set E} (hf : Plays p f)
    (hφ : Hol φ U) (h : MapsTo (playArc p f) delta U) :
    Plays p (fun n => φ (f n)) :=
  hf.map φ (hφ.arc hf.arc h)

/-- For use via `apply hf.map₂ hg (· ... ·)`. -/
theorem map₂ {G : Type} [Arcs G] {g : K → F}
    (hf : Plays p f) (hg : Plays p g) (φ : E → F → G)
    (ha : Arc (fun t => φ (playArc p f t) (playArc p g t))) :
    Plays p (fun n => φ (f n) (g n)) :=
  ⟨_, ha, fun n i hi => congrArg₂ φ (hf.samples n i hi) (hg.samples n i hi)⟩

theorem pair {g : K → F} (hf : Plays p f) (hg : Plays p g) :
    Plays p (fun n => (f n, g n)) :=
  hf.map₂ hg Prod.mk (hf.arc.pair hg.arc)

theorem fst {f : K → E × F} (h : Plays p f) : Plays p (fun n => (f n).1) :=
  h.map Prod.fst h.arc.fst

theorem snd {f : K → E × F} (h : Plays p f) : Plays p (fun n => (f n).2) :=
  h.map Prod.snd h.arc.snd

end

section
variable {ι : Type} {A : ι → Type} [∀ i, Arcs (A i)] {f : K → ∀ i, A i}

theorem apply (h : Plays p f) (i : ι) : Plays p (fun n => f n i) :=
  h.map (· i) (h.arc.apply i)

theorem of_apply (h : ∀ i, Plays p (fun n => f n i)) : Plays p f :=
  ⟨fun t i => playArc p (fun n => f n i) t,
    fun i => (h i).arc,
    fun n hn hh => funext fun i => (h i).samples n hn hh⟩

end

theorem id : Plays p (fun n => n) :=
  ⟨_, .mul (.const (mon p)⁻¹) .id, fun _ _ _ => inv_mul_cancel_left₀ (mon_pos p).ne' _⟩

/-! ## Linear operations -/

section
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable {f g : K → E}

theorem add (hf : Plays p f) (hg : Plays p g) :
    Plays p (fun n => f n + g n) := by
  apply hf.map₂ hg (· + ·)
  refine Gauze.arc fun e => ?_
  simp only [e.add]
  exact (e.arc hf.arc).add (e.arc hg.arc)

theorem neg (hf : Plays p f) : Plays p (fun n => -f n) := by
  apply hf.map (-·)
  refine Gauze.arc fun e => ?_
  simp only [e.neg]
  exact (e.arc hf.arc).neg

theorem sub (hf : Plays p f) (hg : Plays p g) :
    Plays p (fun n => f n - g n) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul {a : K → K} (ha : Plays p a) (hf : Plays p f) :
    Plays p (fun n => a n • f n) := by
  apply ha.map₂ hf (· • ·)
  refine Gauze.arc fun e => ?_
  simp only [e.smul]
  exact ha.arc.smul (e.arc hf.arc)

theorem sum {ι : Type*} {s : Finset ι} {f : K → ι → E}
    (h : ∀ i ∈ s, Plays p (fun n => f n i)) : Plays p (fun n => ∑ i ∈ s, f n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

theorem linear
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
    {f : K → E} (hf : Plays p f) (L : E →ₗ[K] F) :
    Plays p (fun n => L (f n)) :=
  hf.map L (hf.arc.linear L)

section
variable [Ring E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable {f g : K → E}

theorem smul'
    [AddCommGroup F] [Module K F] [Module E F] [Prices F] [Arcs F] [Cart F]
    [IsScalarTower K E F] [SMulCommClass K E F]
    {g : K → F} (hf : Plays p f) (hg : Plays p g) :
    Plays p (fun n => f n • g n) :=
  hf.map₂ hg (· • ·) (hf.arc.smul' hg.arc)

variable [IsScalarTower K E E] [SMulCommClass K E E]

theorem mul (hf : Plays p f) (hg : Plays p g) :
    Plays p (fun n => f n * g n) :=
  hf.map₂ hg (· * ·) (hf.arc.mul hg.arc)

theorem pow (hf : Plays p f) (k : ℕ) : Plays p (fun n => f n ^ k) :=
  hf.map (· ^ k) (hf.arc.pow k)

end

/-! ## Changes of clock -/

section
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable [ArcTheory] {f : K → E}

private theorem arc_comp {g : K → K} (hf : Arc f) (hg : Arc g)
    (d : MapsTo g delta delta) : Arc (fun t => f (g t)) :=
  Gauze.arc fun e => (e.arc hf).comp hg d

theorem weaken (h : Plays p f) (hq : q ≤ p) : Plays q f := by
  refine ⟨fun t => playArc p f (mon (p-q) * t),
    arc_comp h.arc (.mul (.const _) .id) (fun _ ht => ?_), fun n hn hh => ?_⟩
  · change High 0 _
    have hm := (Price.mon (p-q)).mono (sub_nonneg.mpr hq)
    simpa using hm.mul_high (show High 0 _ from ht)
  · beta_reduce
    rw [← mul_assoc, ← mon_add, sub_add_cancel]
    exact h.samples n hn (hh.mono (neg_le_neg hq))

theorem shift (h : Plays p f) (ha : IntK a) (ha' : High (-p) a) :
    Plays p (fun n => f (a + n)) := by
  refine ⟨fun t => playArc p f (mon p * a + t),
    arc_comp h.arc (.add (.const _) .id) (fun _ ht => High.add (playTick ha') ht),
    fun n hn hh => ?_⟩
  beta_reduce
  rw [← mul_add]
  exact h.samples _ (ha.add hn) (ha'.add hh)

/-- Time rescaling, including reversal. -/
theorem scale (h : Plays p f) (ha : IntK a) (ha' : Price (q-p) a) :
    Plays q (fun n => f (a * n)) := by
  let b := mon (p-q) * a
  have hb : Price 0 b := by simpa using (Price.mon (p-q)).mul ha'
  refine ⟨fun t => playArc p f (b * t),
    arc_comp h.arc (.mul (.const _) .id) (fun _ ht => ?_), fun n hn hh => ?_⟩
  · change High 0 _
    simpa using hb.mul_high (show High 0 _ from ht)
  · have e : b * (mon q * n) = mon p * (a * n) := by
      unfold b
      rw [mul_mul_mul_comm, ← mon_add, sub_add_cancel]
    have hz := ha'.mul_high hh
    rw [show q - p + -q = -p by ring] at hz
    beta_reduce
    rw [e]
    exact h.samples _ (ha.mul hn) hz

end

/-! ## Bounds -/

variable [PlayLaw]

section
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable {f : K → E}

theorem unique (h : Plays p f) (hp : 0 < p) {g : K → E}
    (hg : Arc g) (hs : PlaySamples p f g) :
    EqOn (playArc p f) g delta := by
  apply PlayLaw.arc_unique h.arc hg (mon_pos p).ne' ((Price.mon p).high hp)
  intro n
  have hn := (Price.natCast (A := K) n).high (neg_neg_of_pos hp)
  exact (h.samples _ (.natCast n) hn).trans (hs _ (.natCast n) hn).symm

theorem price (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n)) (ht : t ∈ delta) :
    Price r (playArc p f t) := by
  refine PlayLaw.arc_price h.arc hp ?_ t ht
  intro n hn hh
  rw [h.samples n hn hh]
  exact hr n hn hh

theorem price_center (h : Plays p f) (hp : 0 < p) {x : E}
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n - x)) (ht : t ∈ delta) :
    Price r (playArc p f t - x) := by
  refine PlayLaw.arc_price (a := fun t => playArc p f t - x) ?_ hp ?_ t ht
  · refine Gauze.arc fun e => ?_
    simp only [e.sub]
    exact (e.arc h.arc).sub (.const _)
  · intro n hn hh
    simpa only [h.samples n hn hh] using hr n hn hh

variable [ArcTheory] {u m n : K}

theorem price_arc_sub (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n))
    (ht : t ∈ delta) (hu : u ∈ delta) (hq : Price q (t - u)) :
    Price (r + q) (playArc p f t - playArc p f u) := by
  refine Gauze.price fun e => ?_
  rw [e.sub]
  exact (e.arc h.arc).price_sub (fun _ hz => e.price (h.price hp hr hz)) ht hu hq

theorem price_sub (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n))
    (hm : IntK m) (hm' : High (-p) m)
    (hn : IntK n) (hn' : High (-p) n) (hq : Price q (m - n)) :
    Price (r + (p + q)) (f m - f n) := by
  rw [← h.samples m hm hm', ← h.samples n hn hn']
  apply h.price_arc_sub hp hr (playTick hm') (playTick hn')
  rw [← mul_sub]
  exact (Price.mon p).mul hq

theorem price_sub_zero (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n))
    (hn : IntK n) (hn' : High (-p) n) (hq : Price q n) :
    Price (r + (p + q)) (f n - f 0) :=
  h.price_sub hp hr hn hn' .zero .zero (by simpa only [sub_zero])

end

/-! ## Inversion -/

section
variable [ArcTheory]
variable [Field E] [Module K E] [Prices E] [Arcs E] [Cart E]
variable [IsScalarTower K E E] [SMulCommClass K E E] [PriceOne E] [PriceMul E] [PriceInv E]
variable {f g : K → E}

theorem inv (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n)) (hl : Low r (f 0)) :
    Plays p (fun n => (f n)⁻¹) :=
  h.map (·⁻¹) (h.arc.inv (fun _ hz => h.price hp hr hz) (h.zero.symm ▸ hl))

theorem inv_of_price_sub (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n - f 0)) (hl : Low r (f 0)) :
    Plays p (fun n => (f n)⁻¹) := by
  apply h.map (·⁻¹)
  apply h.arc.inv_of_price_sub _ (h.zero.symm ▸ hl)
  rw [h.zero]
  exact fun _ hz => h.price_center hp hr hz

theorem div (hf : Plays p f) (hg : Plays p g) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (g n)) (hl : Low r (g 0)) :
    Plays p (fun n => f n / g n) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hp hr hl)

end

/-! ## Closed linear constraints -/

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
variable {f : K → E}

theorem closed (h : Plays p f) (hp : 0 < p)
    (hr : ∀ n, IntK n → High (-p) n → Price r (f n)) {P : E → Prop}
    (hadd : ∀ ⦃x y⦄, P x → P y → P (x + y))
    (hsmul : ∀ ⦃a : K⦄ ⦃x⦄, Price 0 a → P x → P (a • x))
    (hlim : ∀ ⦃s x⦄, Convs s x → (∀ n, P (s n)) → P x)
    (hP : ∀ n, IntK n → High (-p) n → P (f n)) (ht : t ∈ delta) :
    P (playArc p f t) := by
  have h0 : P 0 := by
    simpa only [zero_smul] using hsmul Price.zero (hP 0 .zero .zero)
  have step (m : ℕ) : ∃ x, P x ∧ Price m (x - playArc p f t) := by
    obtain ⟨k, n, w, hi, hn, hw, _, eval⟩ := PlayLaw.interp hp ht r m
    exact ⟨_, Finset.sum_induction _ P (@hadd) h0
      (fun j _ => hsmul (hw j) (hP _ (hi j) (hn j))), (eval h hr).sub_symm⟩
  choose s hs he using step
  refine hlim ?_ hs
  intro q
  obtain ⟨m, hm⟩ := exists_nat_gt q
  exact (Filter.eventually_ge_atTop m).mono fun n hn =>
    (he n).mono (le_trans hm.le (Nat.cast_le.mpr hn))

theorem wallet (h : Plays p f) (hp : 0 < p) {W : Wallet E}
    (hW : ∀ n, IntK n → High (-p) n → W r (f n)) (ht : t ∈ delta) :
    W r (playArc p f t) :=
  h.closed hp (fun n hn hn' => (hW n hn hn').price)
    (fun _ _ => Wallet.val.add)
    (fun _ _ => Wallet.val.smul0)
    (fun _ _ hs hw => Wallet.val.limit hs (Filter.Eventually.of_forall hw))
    hW ht

end Plays

end

/-! ## Site windows -/

open Ultra

variable [Request] [Design] [Block] [Loom]

namespace Site

variable {i : Site} {m n : K}

theorem pick_coe_ok (hn : IntK n) (hl : 0 ≤ n) (hr : n ≤ Loom.N) :
    (pick n : K) = n := by
  rw [pick, dite_eq_left ⟨hn, hl, hr⟩]

theorem pick_missing (hn : ¬ (0 ≤ n ∧ n ≤ Loom.N)) : pick n = 0 := by
  rw [pick, dite_eq_right (fun h => hn h.2)]

theorem offset_coe_ok (hn : IntK n) (hl : 0 ≤ (i : K) + n) (hr : (i : K) + n ≤ Loom.N) :
    (i.offset n : K) = (i : K) + n :=
  pick_coe_ok (i.int.add hn) hl hr

theorem offset_sub (i j : Site) : i.offset ((j : K) - (i : K)) = j := by
  rw [offset, add_sub_cancel, pick_val]

theorem offset_assoc (h : (i.offset m : K) = (i : K) + m) (n : K) :
    (i.offset m).offset n = i.offset (m + n) := by
  rw [offset, h, add_assoc]; rfl

theorem offset_coe_high {r : ℝ}
    (hl : mon r ≤ (i : K)) (hr : (i : K) + mon r ≤ Loom.N)
    (hn : IntK n) (hh : High r n) :
    (i.offset n : K) = (i : K) + n := by
  have he := hh.abs_lt (ExactPrice.mon r).low
  rw [abs_of_pos (mon_pos r), abs_lt] at he
  exact offset_coe_ok hn (neg_le_iff_add_nonneg'.mp ((neg_le_neg hl).trans he.1.le))
    ((add_le_add le_rfl he.2.le).trans hr)

theorem liftsOn_pick : LiftsOn pick {n | IntK n} := by
  let N : Hy ℤ := round (rep Loom.N)
  have hN : Reads Loom.N (↑N) := round_reads Loom.N_int (.rep _)
  refine ⟨fun x => if 0 ≤ round x ∧ round x ≤ N then x else 0, fun n hn x hx => ?_⟩
  have h0 : Reads (0 : K) (↑(0 : ℤ)) := by simpa using Reads.zeroK
  have hx' := round_reads hn hx
  have hp : (0 ≤ n ∧ n ≤ Loom.N) ↔ Ev (0 ≤ round x ∧ round x ≤ N) :=
    ((h0.le_int_iff hx').and (hx'.le_int_iff hN)).trans ev_and.symm
  apply reads_iff.mpr
  by_cases h : 0 ≤ n ∧ n ≤ Loom.N
  · rw [pick_coe_ok hn h.1 h.2]
    exact hx.congr ((hp.mp h).mono (fun e => (ite_eq_left e).symm))
  · rw [pick_missing h, coe_zero]
    exact Reads.zeroK.congr ((ev_not.mpr (hp.not.mp h)).mono fun e => (ite_eq_right e).symm)

theorem liftsOn_offset : LiftsOn (fun x : Site × K => x.1.offset x.2) {x | IntK x.2} :=
  let ⟨g, hg⟩ := liftsOn_pick
  ⟨fun x => g (x.1 + x.2), fun x hn _ hx =>
    hg (x.1.int.add hn) ((reads_iff.mp hx.fst).add hx.snd)⟩

theorem lifts_offset (hn : IntK n) : Lifts (fun i : Site => i.offset n) :=
  let ⟨g, hg⟩ := liftsOn_offset
  ⟨fun x => g (x, rep n), fun i _ _ hx => hg (a := (i, n)) hn (hx.pair (.rep _))⟩

end Site

namespace PlaysAt

variable {E : Type} {i j : Site} {p : ℝ}

/-- Changing centre within the window. The statement doesn't even
require an internal window: both functions use exactly the same fallback. -/
theorem recentre [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
    [ArcTheory] {f : Site → E} (h : PlaysAt p i f)
    (hj : High (-p) ((j : K) - (i : K))) : PlaysAt p j f := by
  apply (h.shift (j.int.sub i.int) hj).congr
  intro n _ _
  simp only [Site.offset, ← add_assoc, add_sub_cancel]

variable [PlayLaw]

theorem lift_delta [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {R : Type} [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]
    {f : Site → E} {U : Set Site} {r : ℝ} {t : K}
    (hp : 0 < p) (h : ∀ i ∈ U, PlaysAt p i f)
    (hr : Price r f) (hl : Lifts f) (ht : t ∈ delta) :
    LiftsOn (fun i => playArc p (fun n => f (i.offset n)) t) U := by
  refine PlayLaw.lift hp h (fun _ _ _ _ _ => hr _) ?_ ht
  intro n hn _
  obtain ⟨g, hg⟩ := hl
  obtain ⟨k, hk⟩ := Site.lifts_offset hn
  exact ⟨fun x => g (k x), fun _ _ _ hx => hg (mem_univ _) (hk (mem_univ _) hx)⟩

theorem difference {f : Site → K} (hp : 0 < p)
    (hi : ∀ n, IntK n → High (-p) n → (i.offset n : K) = (i : K) + n)
    (hl : Lifts f)
    (hd : PlaysAt p i (fun j => f (j.offset 1) - f j)) :
    PlaysAt p i f := by
  apply PlayLaw.difference hp
  · obtain ⟨g, hg⟩ := hl
    obtain ⟨k, hk⟩ := Site.liftsOn_offset
    exact ⟨fun x => g (k (rep i, x)), fun n hn _ hx =>
      hg (mem_univ _) (hk (a := (i, n)) hn.1 (.pair (.rep _) hx))⟩
  · exact hd.congr fun n hn hh => by simp only [Site.offset_assoc (hi n hn hh)]

end PlaysAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
