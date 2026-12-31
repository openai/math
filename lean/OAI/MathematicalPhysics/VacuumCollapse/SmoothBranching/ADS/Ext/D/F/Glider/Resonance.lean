module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Registry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Track

/-!
# Comparing with the glider probe: a graded module rule

We compare the clean field with the fictitious field used for probing at
a single positive glider and a single sideband in the two clocks.

Use bands offset by the chosen glider; because its cost is one,
the probe's detuning labels have precisely one less cost than the
corresponding labels in the actual run. Only these labels need to be
compared. For nonlinearities we further test against **raw** detuning
labels. Their cost uses extended code as usual. This does two things:

* It introduces no further information: raw tests follow from the tests
  at normal forms by a static phase correction. Through the payload
  cutoff only labels up to the stated payload matter.
* It gives a graded module rule: comparison is preserved by multiplying
  by a detuning field, increasing payload. Indeed this factor expands
  in finitely many raw phases with static coefficients above a given
  spatial point. Each term just shifts raw labels.

No classification of other emissions or other output bands is needed in
this comparison.

A certificate at trial frequencies (including a probed impedance)
will be built using detuning-background waves. Here we deduce the
response of the actual fields in a wave run reusing that background.

For a primary, project at any potentially audible sideband of the two
clocks, with first component zero. The trial shifts by a small amount.
On the band centered at the primary, winding leaves exactly the input
to the narrow slot used in the probe, scaled by the pin coefficient (if
all earlier bands needed for comparison matched). On other bands of
interest, use mixed uniqueness. This gets the comparison for the next
multi-degree, and ultimately the tail response through the cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-! ## The graded module rule -/

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Time

structure Trackback (f : Gateway) where
  j : f.Glider
  n : Pair
  r : Place → KC

namespace Trackback

variable {f : Gateway} (ψ : Trackback f) {δ ℓ : f.register.Label} {p q : Place} {m : ℕ}

def center : f.register.Label := .primary ψ.j 1
def mark (δ : f.register.Label) := δ + ψ.center
def halo (p : Place) : Prop := f.c.Halo (f.road.xSlot (f.road.home ψ.j)) p.2.1

abbrev live (p : Place) (δ : f.register.Label) := ED.Cell f.road (ψ.mark δ) p

/-! ## Labels to compare -/

structure Test (f : Gateway) (m : ℕ) (δ : f.register.Label) : Prop where
  det : f.Det δ
  clear : δ.Clear
  cost : f.pay.cost δ + 1 ≤ m
  size : 2 * m ≤ f.c.wall

lemma markD (δ) : (ψ.mark δ).D = δ.D := by simp [mark, center]

lemma E (δ) : (ψ.mark δ).E = δ.E := by simp [mark, center]

lemma color (δ) : (ψ.mark δ).color = δ.color := by
  ext; exact Register.Label.color_congr (fun _ => by rw [markD])

lemma code (δ) : f.pay.code (ψ.mark δ) = ψ.mark (f.pay.code δ) := by
  unfold mark
  rw [Payee.code_add, Payee.code_of_D _ (show ψ.center.D = 0 from rfl)]

lemma G (d : f.Det δ) : (ψ.mark δ).G = .single ψ.j 1 := by
  simp [mark, center, d.g]

lemma G_ne (d : f.Det δ) : (ψ.mark δ).G ψ.j ≠ 0 := by rw [ψ.G d]; simp

lemma cost (d : f.Det δ) : f.pay.cost (ψ.mark δ) = f.pay.cost δ + 1 := by
  rw [Payee.cost, Payee.cost, code, Register.Label.size, Register.Label.size, markD, E,
    ψ.G d.code, d.code.g, J.Word.len_single, J.Word.len_zero, Nat.add_zero]
  rfl

lemma test_zero (lo : 1 ≤ m) (hi : 2 * m ≤ f.c.wall) : Test f m 0 :=
  ⟨.zero, by simp, by simpa, hi⟩

lemma mark_allowed (d : f.Det δ) (c : δ.Clear) (b : f.pay.cost δ + 1 ≤ m) :
    f.pay.Allowed m (ψ.mark δ) :=
  ⟨by unfold Register.Label.Clear; rwa [color], by rwa [ψ.cost d],
    fun h => (h (by rw [code, E, d.code.e]; rfl)).elim⟩

lemma det_allowed (d : f.Det δ) (c : δ.Clear) (b : f.pay.cost δ ≤ m) :
    f.pay.Allowed m δ :=
  ⟨c, b, fun h => (h (by rw [d.code.e]; rfl)).elim⟩

namespace Test
variable (d : Test f m δ)
include d

lemma budget : f.pay.cost δ + 1 ≤ f.c.wall :=
  d.cost.trans (by have := d.size; omega)

lemma ticket : f.road.Tickets δ :=
  det_allowed d.det d.clear ((Nat.le_succ _).trans d.budget)

lemma target : f.road.Tickets (ψ.mark δ) :=
  ψ.mark_allowed d.det d.clear d.budget

lemma target_halo (z : ψ.live p δ) : ψ.halo p := z.halo (ψ.G_ne d.det)

lemma coupon {l i} (hl : δ.D l ≠ 0) : f.pay.coupon l.1 i = 0 := by
  rcases l with ⟨_ | b, j⟩
  · rfl
  · exact (hl (d.det.beam _ _)).elim

lemma forth (e : p.2 = q.2) (z : ED.Cell f.road δ p) (h : ψ.halo q) :
    ψ.live q δ where
  toAllowed := d.target ψ
  inner i := (i (by
    change (f.pay.code _).E _ = 0
    rw [code, E, d.det.code.e]; rfl)).elim
  outer i := (i (by rw [E, d.det.e]; rfl)).elim
  tube l := by
    rw [markD] at l
    rw [← e]; exact z.tube l
  coupon l i := (i (d.coupon (by rwa [markD] at l))).elim
  halo {j} i := by
    rw [ψ.G d.det] at i
    by_cases hj : j = ψ.j
    · subst j; exact h
    · exact (i (Finsupp.single_eq_of_ne hj)).elim

lemma back (z : ψ.live p δ) : ED.Cell f.road δ p where
  toAllowed := d.ticket
  inner i := (i (show (f.pay.code δ).E _ = 0 by rw [d.det.code.e]; rfl)).elim
  outer i := (i (by rw [d.det.e]; rfl)).elim
  tube l := z.tube (by rwa [markD])
  coupon l i := (i (d.coupon l)).elim
  halo i := (i (by rw [d.det.g]; rfl)).elim

lemma static (e : p.2 = q.2) (z : ψ.live p δ) : ψ.live q δ :=
  d.forth ψ e (d.back ψ z) (by unfold halo; rw [← e]; exact d.target_halo ψ z)

end Test

variable
  {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]
  {W : Type} [AddCommGroup W] [Module K W] [Prices W] [Arcs W] [Cart W] [Module KC W]
  {x y : Cyl → V}

def matchBand (p : Place) (δ : f.register.Label) (x y : Cyl → V) : Prop :=
  sweep f.c ψ.n (f.road.band (ψ.mark δ) x) p =
    ψ.r p • f.road.band δ y p

def Fiber (p : Place) (m : ℕ) (x y : Cyl → V) : Prop :=
  ∀ δ, f.Det δ → f.pay.cost δ + m + 1 ≤ f.c.wall → ψ.matchBand p δ x y

/-- Comparison relation at grade m across all relevant detuning labels. -/
def Cross (m : ℕ) (x y : Cyl → V) : Prop :=
  ∀ p ∈ f.bench, ψ.Fiber p m x y

variable {ψ}

lemma Cross.band (g : ψ.Cross m x y) (d : Test f m δ) (hp : p ∈ f.bench) :
    ψ.matchBand p δ x y :=
  g p hp δ d.det (by have := d.size; have := d.cost; omega)

/-! ## Graded module calculus -/

namespace Fiber

lemma zero : ψ.Fiber p m (fun _ => (0 : V)) (fun _ => 0) := by
  intro δ _ _
  unfold matchBand sweep orbit Road.band
  simp only [fourierCoeffZ_zero, smul_zero]

lemma add {x' y'} (g : ψ.Fiber p m x y) (g' : ψ.Fiber p m x' y') :
    ψ.Fiber p m (fun z => x z + x' z) (fun z => y z + y' z) := by
  intro δ d b
  unfold matchBand
  rw [Road.band_add, Road.band_add, sweep_add, g _ d b, g' _ d b, smul_add]

lemma linear [IsScalarTower K KC V] [IsScalarTower K KC W]
    (L : V →ₗ[KC] W) (g : ψ.Fiber p m x y) :
    ψ.Fiber p m (fun z => L (x z)) (fun z => L (y z)) := by
  intro δ d b
  unfold matchBand
  rw [Road.band_linear, Road.band_linear, sweep_linear, g _ d b, map_smul]

lemma sum {ι : Type} {s : Finset ι} {a b : ι → Cyl → V}
    (h : ∀ i ∈ s, ψ.Fiber p m (a i) (b i)) :
    ψ.Fiber p m (fun z => ∑ i ∈ s, a i z) (fun z => ∑ i ∈ s, b i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma congr {x' y'} (g : ψ.Fiber p m x y)
    (ex : ∀ z : Cyl, z.2.2.2 = p.2 → x z = x' z)
    (ey : ∀ z : Cyl, z.2.2.2 = p.2 → y z = y' z) :
    ψ.Fiber p m x' y' := by
  intro δ d b
  unfold matchBand
  have eq : ∀ t, f.road.band (ψ.mark δ) x (rot f.c t p) =
      f.road.band (ψ.mark δ) x' (rot f.c t p) :=
    fun t => Road.band_congr (A := {y | y.2 = p.2}) (fun _ => ex _) _ (rot_snd ..)
  rw [← sweep_congr _ _ eq, g _ d b]
  rw [Road.band_congr (R := f.road) (A := {y | y.2 = p.2}) (fun _ => ey _) δ (show p.2 = p.2 from rfl)]

variable [IsScalarTower K KC V]

lemma modulate (k : f.road.Keyed) (ℓ δ) (x : Cyl → V) :
    f.road.band δ (fun z => KC.phase (f.road.arg ℓ z) • x z) =
      f.road.band (δ + -ℓ) x := by
  funext p
  have e (s) : KC.phase (f.road.arg ℓ (f.road.spin (origin p) s)) =
      KC.phase (f.road.arg ℓ (origin p)) * waveZ (f.road.pairFreq ℓ) s := by
    rw [k.arg_spin, KC.phase_add]; rfl
  unfold Road.band
  simp_rw [e, mul_smul]
  rw [fourierCoeffZ_smul, fourierCoeffZ_modulate, ← mul_smul, ← KC.phase_add,
    k.pair_add, k.pair_neg, k.arg_add, k.arg_neg, neg_add, neg_neg, sub_eq_add_neg]

lemma shift (k : f.road.Keyed) (d : f.Det ℓ) {m'} (e : m + f.pay.cost ℓ ≤ m')
    (g : ψ.Fiber p m x y) :
    ψ.Fiber p m' (fun z => KC.phase (f.road.arg ℓ z) • x z)
      (fun z => KC.phase (f.road.arg ℓ z) • y z) := by
  intro δ h b
  unfold matchBand
  rw [modulate k, modulate k, show ψ.mark δ + -ℓ = ψ.mark (δ + -ℓ) from
    add_right_comm ..]
  apply g _ (h.add d.neg)
  have t := f.pay.cost_add_le δ (-ℓ)
  rw [Payee.cost_neg] at t
  omega

end Fiber

section

variable [FourierTheory] {SV : Type} [Reps V SV] [AddCommGroup SV]
  [Module ℝ SV] [RepsCart V SV] [IsScalarTower K KC V]

open Finset

private lemma expansion (b : f.Benched) (hp : p ∈ f.bench)
    (h : f.Detunes m x) (hm : m ≤ f.c.wall) :
    ∃ (s : Finset f.register.Label) (v : f.register.Label → V),
      (∀ ℓ ∈ s, f.Det ℓ ∧ f.pay.cost ℓ ≤ m) ∧
      ∀ z : Cyl, z.2.2.2 = p.2 → x z = ∑ ℓ ∈ s, KC.phase (f.road.arg ℓ z) • v ℓ := by
  classical
  let v ℓ := f.road.band ℓ x p
  have k := b.chamber hp
  refine ⟨(f.road.roll p).filter (v · ≠ 0), v, ?_, ?_⟩
  · intro ℓ hl
    obtain ⟨hl, e⟩ := mem_filter.mp hl
    exact ⟨h.det (k.tickets hl) hp e, ((h.wheels.bands k.toKeyed hm).plays
      (k.tickets hl) hp e).cost⟩
  · intro z hz
    rw [sum_subset (filter_subset _ _) (fun ℓ a n => by
      rw [show v ℓ = 0 from not_ne_iff.mp (fun e => n (mem_filter.mpr ⟨a, e⟩)), smul_zero])]
    obtain ⟨s, e⟩ := k.exists_spin z
    rw [← e]
    change f.road.wheel x z.2.2 s = _
    rw [congrFun ((h.hums_back b hm hp hz.symm).expand k hm) s]
    refine sum_congr rfl fun ℓ a => ?_
    unfold v
    rw [Road.chime_sound (f.road.tuning (origin z.2.2)), ← Road.band_sound,
      h.still (k.tickets a) hp hz.symm, k.arg_spin, KC.phase_add, mul_comm, mul_smul]
    rfl

variable {ι : Type} [IsScalarTower K KC W]
variable (b : f.Benched) (hp : p ∈ f.bench)
include b hp

private lemma insert_factors (B : MultilinearMap KC (fun _ : ι => V) W)
    {m : ι → ℕ} {j : ι} {u v : Cyl → ι → V}
    (hj : ψ.Fiber p (m j) (fun z => u z j) (fun z => v z j))
    (agr : ∀ i, i ≠ j → ∀ z, u z i = v z i)
    (S : Finset ι) (sj : j ∉ S)
    (vary : ∀ i ∈ S, f.Detunes (m i) (fun z => u z i) ∧ m i ≤ f.c.wall)
    (fix : ∀ i, i ≠ j → i ∉ S → ∀ z, u z i = u 0 i) :
    ψ.Fiber p (m j + ∑ i ∈ S, m i) (fun z => B (u z)) (fun z => B (v z)) := by
  classical
  induction S using Finset.induction generalizing u v with
  | empty =>
    rw [sum_empty, add_zero]
    apply (hj.linear (B.toLinearMap (u 0) j)).congr
    all_goals
      intro z _
      rw [MultilinearMap.toLinearMap_apply]
      apply congrArg B
      funext i
      by_cases h : i = j
      · subst i; rw [Function.update_self]
      rw [Function.update_of_ne h, ← fix _ h (notMem_empty _) z]
    exact agr i h z
  | insert i S notin ih =>
    rw [mem_insert, not_or] at sj
    obtain ⟨s, a, e, g⟩ := expansion b hp (vary i (mem_insert_self ..)).1
      (vary i (mem_insert_self ..)).2
    let set (w : Cyl → ι → V) ℓ z := Function.update (w z) i (a ℓ)
    have crossed (ℓ) : ψ.Fiber p (m j + ∑ k ∈ S, m k)
        (fun z => B (set u ℓ z)) (fun z => B (set v ℓ z)) := by
      refine ih ?_ ?_ sj.2 ?_ ?_
      · simpa only [set, Function.update_of_ne sj.1]
      · intro k h z
        by_cases t : k = i
        · subst k; simp [set]
        · simp only [set, Function.update_of_ne t, agr k h]
      · intro k hk
        have t : k ≠ i := by rintro rfl; contradiction
        simp only [set, Function.update_of_ne t]
        exact vary k (mem_insert_of_mem hk)
      · intro k h hk z
        by_cases t : k = i
        · subst k; simp [set]
        · simp only [set, Function.update_of_ne t]
          exact fix k h (by simp [t, hk]) z
    have id (w : Cyl → ι → V) (eq : ∀ z, u z i = w z i) (z : Cyl) (hz : z.2.2.2 = p.2) :
        ∑ ℓ ∈ s, KC.phase (f.road.arg ℓ z) • B (set w ℓ z) = B (w z) := by
      change ∑ ℓ ∈ s, KC.phase (f.road.arg ℓ z) • B.toLinearMap (w z) i (a ℓ) = _
      simp_rw [← map_smul, ← map_sum, ← g z hz, eq z]
      rw [MultilinearMap.toLinearMap_apply, Function.update_eq_self]
    apply Fiber.congr (Fiber.sum (s := s) (fun ℓ hl =>
      Fiber.shift (b.chamber hp).toKeyed (e ℓ hl).1 (by
        rw [sum_insert notin]; have := (e ℓ hl).2; omega) (crossed ℓ)))
    · exact id u (fun _ => rfl)
    · exact id v (agr i (Ne.symm sj.1))

lemma Fiber.vertex [Fintype ι] (B : MultilinearMap KC (fun _ : ι => V) W)
    {m : ι → ℕ} {j : ι} {u v : Cyl → ι → V}
    (hj : ψ.Fiber p (m j) (fun z => u z j) (fun z => v z j))
    (agr : ∀ i, i ≠ j → ∀ z, u z i = v z i)
    (vary : ∀ i, i ≠ j → f.Detunes (m i) (fun z => u z i) ∧ m i ≤ f.c.wall) :
    ψ.Fiber p (∑ i, m i) (fun z => B (u z)) (fun z => B (v z)) := by
  classical
  rw [← add_sum_erase _ m (mem_univ j)]
  exact insert_factors b hp B hj agr _ (by simp)
    (fun i hi => vary i (mem_erase.mp hi).1)
    (fun i h n => (n (mem_erase.mpr ⟨h, mem_univ _⟩)).elim)

end

/-! ## Criterion: it suffices to test normal forms up to payload -/

variable (b : f.Benched) (hp : p ∈ f.bench)
include b hp

variable [IsScalarTower K KC V]

lemma of_see (g : ψ.matchBand p (f.pay.see δ) x y) :
    ψ.matchBand p δ x y := by
  have k := (b.chamber hp).toKeyed
  let s := f.pay.see δ
  have pair : f.road.pairFreq s = f.road.pairFreq δ := k.pair_see _
  have tone : f.road.tone s = f.road.tone δ := b.tone.see _
  let r := f.road.space s p.2 - f.road.space δ p.2
  have arg {q : Place} (e : q.2 = p.2) :
      -f.road.arg δ (origin q) = r + -f.road.arg s (origin q) := by
    simp [Road.arg_def, origin, tone, r, e]
    ring
  have right : f.road.band δ y p = KC.phase r • f.road.band s y p := by
    unfold Road.band; rw [arg rfl, pair, KC.phase_add, mul_smul]
  have left (q : Place) (e : q.2 = p.2) : f.road.band (ψ.mark δ) x q =
      KC.phase r • f.road.band (ψ.mark s) x q := by
    unfold Road.band mark
    rw [k.arg_add, k.arg_add, neg_add, neg_add, arg e, add_assoc, k.pair_add,
      k.pair_add, pair, KC.phase_add r, mul_smul]
  unfold matchBand
  rw [right, sweep_congr _ _ (g := fun q => KC.phase r • f.road.band (ψ.mark s) x q)
    (fun _ => left _ (rot_snd ..)), sweep_smul]
  change ψ.matchBand p s x y at g
  rw [g, smul_comm]

omit b in
lemma rot_bench (t) : rot f.c t p ∈ f.bench := by
  change f.road.Act _
  rw [rot_snd]; exact hp

variable {S : Type} [Reps V S]

lemma criterion (mx : 1 ≤ m) (mb : 2 * m ≤ f.c.wall)
    (hx : f.road.Wheels f.bench .regular m x)
    (hy : f.road.Wheels f.bench .glow (m - 1) y)
    (halo : ∀ z : Cyl, z.2.2 = p → y z ≠ 0 → ψ.halo p)
    (g : ∀ δ, Test f m δ → ψ.live p δ → ψ.matchBand p δ x y) :
    ψ.Fiber p m x y := by
  intro δ d budget
  apply of_see b hp
  let s := f.pay.see δ
  change ψ.matchBand p s x y
  have ds : f.Det s := d.see
  have c : s.Clear := Payee.clear_see ..
  have w : f.pay.cost s + 1 ≤ f.c.wall := by unfold s; rw [Payee.cost_see]; omega
  by_cases ok : Test f m s ∧ ψ.live p s
  · exact g s ok.1 ok.2
  have mw : m ≤ f.c.wall := by omega
  have mw' : m - 1 ≤ f.c.wall := by omega
  have k := b.chamber hp
  have left (t) : f.road.band (ψ.mark s) x (rot f.c t p) = 0 := by
    by_contra nz
    have h := rot_bench hp t
    have plays := (hx.bands k.toKeyed mw).plays (ψ.mark_allowed ds c w) h nz
    have test : Test f m s := ⟨ds, c, (ψ.cost ds) ▸ plays.cost, mb⟩
    have ch := b.chamber h
    exact ok ⟨test, test.static ψ (rot_snd ..) (ch.mem.mp (ch.mem_of plays mw))⟩
  have right : f.road.band s y p = 0 := by
    by_contra nz
    have plays := (hy.bands k.toKeyed mw').plays
      (det_allowed ds c ((Nat.le_succ _).trans w)) hp nz
    have test : Test f m s := ⟨ds, c, (by have : f.pay.cost s ≤ _ := plays.cost; omega), mb⟩
    apply ok
    refine ⟨test, test.forth ψ rfl (k.mem.mp (k.mem_of plays mw')) ?_⟩
    by_contra nh
    apply nz
    unfold Road.band
    rw [show (fun t => y (f.road.spin (origin p) t)) = fun _ => 0 from
      funext fun _ => not_ne_iff.mp (fun e => nh (halo _ rfl e)),
      fourierCoeffZ_zero, smul_zero]
  unfold matchBand
  rw [sweep_congr _ _ (g := fun _ => 0) left, sweep_zero, right, smul_zero]

end Trackback

/-! ## Differentiating the comparison

Abstract the phase change multiplying the probe fields by `r`. At the marked
label it conjugates the momentum jet to the corresponding probe jet, which
uses an auxiliary momentum A plus the detuning momentum.
-/

namespace Trackback
open Filter Road Ext.Stage Road.Stage

variable {f : Gateway} {p : Place} {ψ : Trackback f}
    {δ : f.register.Label} {m : ℕ}

local notation "cell" => f.road.hood GaugeWidth.regular

def plus (f : Gateway) (A : Chance.Covector) (δ) := f.road.momentum δ + A

abbrev rotate (ψ : Trackback f) (x : ED.Lane) (p : Place) := ψ.r p • x p

structure Bridge (ψ : Trackback f) (A : Chance.Covector) : Prop where
  bounded : ∃ g, ∀ p, Price g (ψ.r p)
  hol {p : Place} : p ∈ f.bench → ψ.halo p → Hol ψ.r (cell p)
  pack {p : Place} {m : ℕ} {δ : f.register.Label} {x} : p ∈ f.bench → Test f m δ → ψ.live p δ → HolAt x p →
    f.c.pack (f.road.momentum (ψ.mark δ)) (ψ.rotate x) p =
      ψ.r p • f.c.pack (plus f A δ) x p

lemma static (f : Gateway) (δ p t) :
    f.road.momentum δ (rot f.c t p) = f.road.momentum δ p := by
  unfold momentum Chance.momentum
  rw [rot_snd]

lemma rot_cell (t) : Set.MapsTo (rot f.c t) (cell p) (cell (rot f.c t p)) := by
  intro q z
  unfold hood; rw [rot_snd]
  refine ⟨?_, by rw [rot_snd]; exact z.2⟩
  rw [mem_disc, rot, rot, Prod.fst_add, Prod.fst_add, add_sub_add_right_eq_sub]
  exact z.1

variable {A : Chance.Covector} {x y : Cyl → KM} (b : f.Benched)
include b

lemma tube [FourierTheory] (h : f.Tunes m x)
    (hp : p ∈ f.bench) (t : f.road.Tickets δ) :
    Tube f.c (cell p) (f.road.band δ x) where
  lift := (h.lift_lane b δ).comp
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (lift_rot _))
    (fun _ z => rot_bench ((b.stage _).closed _ hp z.1) _)
  hol s := (h.wheels.hol _ (rot_bench hp s) δ t).comp
    (Hol.id.add (Hol.const _)) (rot_cell s)

lemma momentum_at [ArcTheory] (hp : p ∈ f.bench) (z : ψ.live p δ) :
    HolAt (f.road.momentum (ψ.mark δ)) p :=
  ((b.stage .regular).hol_momentum hp z).atZ hood_near

lemma Cross.jet [FourierTheory] [ArcTheory] [ElemTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory]
    (g : ψ.Cross m x y) (br : Bridge ψ A)
    (mx : 1 ≤ m) (mb : 2 * m ≤ f.c.wall)
    (hx : f.Tunes m x) (hy : f.Detunes (m - 1) y)
    {j} (v : f.Detunes (m - 1) j)
    (halo : ∀ z ∈ f.onBench, j z ≠ 0 → ψ.halo z.2.2)
    (pack : ∀ δ, Test f m δ → ∀ p ∈ f.bench,
      f.road.band δ j p = f.c.pack (plus f A δ) (f.road.band δ y) p) :
    ψ.Cross m (f.c.jet x) j := by
  obtain ⟨w, e⟩ := hx.wheels.jet (b.stage _) (show m ≤ f.c.wall by omega)
  intro p hp
  apply criterion b hp mx mb w v.wheels
  · rintro z rfl; exact halo z hp
  intro δ d z
  let a := f.road.band (ψ.mark δ) x
  let c := f.road.band δ y
  have germ : sweep f.c ψ.n a =ᶠ[nhdsZ p] ψ.rotate c :=
    mem_of_superset (show NearZ p (cell p) from hood_near)
      fun _ q => g.band d ((b.stage _).closed _ hp q)
  have hc : HolAt c p := (hy.wheels.hol _ hp δ d.ticket).atZ hood_near
  unfold matchBand
  rw [sweep_congr _ _ (fun t => e _ (d.target ψ) (rot_bench hp t)),
    (tube b hx hp (d.target ψ)).sweep_pack _ hood_near (static f _) (momentum_at b hp z),
    f.c.pack_congr germ (EventuallyEq.refl ..), br.pack hp d z hc, pack δ d p hp]

/-! ## Mixed detuning/glider band

Commutation with the time projection; match the small-region
equation using uniqueness through the bench.
-/

open ED

section
omit b [Request] [Design] [Forecast]

private def condition (g : Gauge) : KM →ₗ[KC] KM × SW.Vec KC where
  toFun a := (aᵀ - a, a *ᵥ Pit.back g.E)
  map_add' a b := Prod.ext (by dsimp; rw [Matrix.transpose_add, add_sub_add_comm])
    (Matrix.add_mulVec a b (Pit.back g.E))
  map_smul' c a := Prod.ext (by dsimp; rw [smul_sub])
    (Matrix.smul_mulVec c a (Pit.back g.E))

private lemma slice_eq (g : Gauge) (a) : g.slice a ↔ condition g a = 0 := by
  rw [Prod.ext_iff]
  change _ ↔ aᵀ - a = 0 ∧ _
  rw [sub_eq_zero]; rfl

private def detect (g : Gauge) : KM →ₗ[KC] KM where
  toFun := g.test
  map_add' a b := by
    unfold Gauge.test SW.test SW.symm
    rw [Matrix.transpose_add, add_add_add_comm a, smul_add, mul_add, add_mul]
  map_smul' c a := by
    unfold Gauge.test SW.test SW.symm
    rw [Matrix.transpose_smul, ← smul_add, smul_comm _ c, Matrix.mul_smul, Matrix.smul_mul]
    rfl

end

omit b in
private lemma rot_gauge (c : Chance) (p t) :
    gauge c true (rot c t p) = gauge c true p := by
  simp [ED.gauge, Chance.met, Chance.gp, Chance.volume, mid]

variable {Λ : KC}
abbrev hard (c : Chance) (p : Place) (Λ : KC) (P : Chance.Covector) (h g : ED.Lane) :=
  (gauge c true p).slice (h p) ∧
  (gauge c true p).test (c.lin Λ P h p + g p) = 0

variable {h g h' g' : ED.Lane} {P : Chance.Covector}

local notation "mom" δ => f.road.momentum (ψ.mark δ)

omit b in
private lemma hard_iff (c : Chance) :
    hard c p Λ P h g ↔ condition (gauge c true p) (h p) = 0 ∧
      detect (gauge c true p) (c.lin Λ P h p + g p) = 0 := by
  rw [hard, slice_eq]; rfl

omit b in
private lemma hard_rotate (br : Bridge ψ A) (d : Test f m δ) (hp : p ∈ f.bench)
    (z : ψ.live p δ) (hr : HolAt h p)
    (hh : hard f.c p Λ (plus f A δ) h g) :
    hard f.c p Λ (mom δ) (ψ.rotate h) (ψ.rotate g) := by
  rw [hard_iff] at hh ⊢
  have s : f.c.lin Λ (mom δ) (ψ.rotate h) p = ψ.r p • f.c.lin Λ (plus f A δ) h p :=
    (congrArg (bar f.c Λ p) (br.pack hp d z hr)).trans (map_smul ..)
  rw [s]
  unfold rotate
  rw [← smul_add, map_smul, map_smul, hh.1, hh.2, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

omit b in
private lemma hard_sub [ArcTheory] (c : Chance)
    (a : hard c p Λ P h g) (a' : hard c p Λ P h' g')
    (hh : HolAt h p) (hh' : HolAt h' p) (hp : HolAt P p) (eq : g p = g' p) :
    hard c p Λ P (h - h') 0 := by
  rw [hard_iff] at a a' ⊢
  have ht : HolAt (h - h') p := hh.sub hh'
  have e := congrArg (bar c Λ p) (c.pack_add ht hh' hp)
  rw [show (fun q => (h - h') q + h' q) = h from sub_add_cancel .., map_add] at e
  have s : c.lin Λ P (h - h') p = c.lin Λ P h p - c.lin Λ P h' p :=
    eq_sub_of_add_eq e.symm
  rw [Pi.sub_apply, map_sub, a.1, a'.1, s, Pi.zero_apply, add_zero,
    ← add_sub_add_right_eq_sub _ _ (g' p), map_sub, a'.2, ← eq, a.2, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

omit b in
private lemma hard_sweep [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    (c : Chance) (n : Pair)
    (st : ∀ q t, P (rot c t q) = P q) (hp : HolAt P p)
    {B : Set Place} (hu : Tube c B h) (hn : NearZ p B)
    (a : ∀ t, hard c (rot c t p) Λ P h g) :
    hard c p Λ P (sweep c n h) (sweep c n g) := by
  simp_rw [hard_iff, rot_gauge] at a
  rw [hard_iff, ← hu.sweep_lin n hn st hp, ← sweep_add, ← sweep_linear, ← sweep_linear]
  constructor
  · exact (sweep_congr _ _ (fun t => (a t).1)).trans (sweep_zero ..)
  · exact (sweep_congr _ _ (fun t => (a t).2)).trans (sweep_zero ..)

private lemma unique [ArcTheory] (sharp : Sharp f Λ)
    (d : Test f m δ) (nz : δ ≠ 0)
    (a : Driven f.road (ψ.mark δ) Λ h g)
    (a' : Driven f.road (ψ.mark δ) Λ h' g')
    (eq : f.bench.EqOn g g') :
    f.bench.EqOn h h' := by
  have hh (q) (hq : Here f.road (ψ.mark δ) q) :
      hard f.c q Λ (mom δ) (h - h') 0 :=
    hard_sub f.c ⟨a.slice q hq, a.test q hq⟩ ⟨a'.slice q hq, a'.test q hq⟩
      ((a.hol q hq.1).atZ hood_near) ((a'.hol q hq.1).atZ hood_near)
      (momentum_at b hq.1 hq.2) (eq hq.1)
  have r : Driven f.road (ψ.mark δ) Λ (h - h') 0 := by
    refine ⟨a.allowed, fun q t => (a.hol q t).sub (a'.hol q t), ?_, ?_,
      fun q t => (hh q t).1, fun q t => (hh q t).2⟩
    · intro q hq
      contrapose!
      intro ne
      rw [Pi.sub_apply, not_ne_iff.mp (mt (a.live q hq) ne),
        not_ne_iff.mp (mt (a'.live q hq) ne), sub_zero]
    · obtain ⟨i, ai⟩ := a.rich
      obtain ⟨j, aj⟩ := a'.rich
      exact ⟨_, fun q t => ((ai q t).mono (min_le_left i j)).sub
        ((aj q t).mono (min_le_right i j))⟩
  have no : ¬(ψ.mark δ).PureD :=
    fun e => ψ.G_ne d.det (by rw [(Register.Label.pureD_iff.mp e).2.2]; rfl)
  have hard : (ψ.mark δ).D ≠ 0 :=
    fun e => nz (Register.Label.ext (by rwa [markD] at e) d.det.e d.det.g)
  exact fun q t => sub_eq_zero.mp (sharp.unique r hard
    (fun e => (no e).elim) (fun e => (no e).elim) q t)

private lemma driven_sweep [FourierTheory] [ArcTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory]
    (d : Test f m δ) (a : Driven f.road (ψ.mark δ) Λ h g)
    (u : ∀ p ∈ f.bench, Tube f.c (cell p) h) :
    Driven f.road (ψ.mark δ) Λ (sweep f.c ψ.n h) (sweep f.c ψ.n g) := by
  have hh (p) (hp : Here f.road (ψ.mark δ) p) :
      hard f.c p Λ (mom δ) (sweep f.c ψ.n h) (sweep f.c ψ.n g) := by
    refine hard_sweep _ _ (static f _) (momentum_at b hp.1 hp.2) (u p hp.1) hood_near ?_
    intro t
    have s := d.static ψ (rot_snd f.c t p).symm hp.2
    exact ⟨a.slice _ ⟨rot_bench hp.1 t, s⟩, a.test _ ⟨rot_bench hp.1 t, s⟩⟩
  refine ⟨a.allowed, fun p t => (u p t).hol_sweep _, ?_, ?_,
      fun q t => (hh q t).1, fun q t => (hh q t).2⟩
  · intro p hp
    contrapose!
    intro no
    refine (sweep_congr _ _ (g := fun _ => 0) ?_).trans (sweep_zero ..)
    exact fun t => not_ne_iff.mp (fun nz => no (d.static ψ (rot_snd ..)
      (a.live _ (rot_bench hp t) nz)))
  · obtain ⟨i, t⟩ := a.rich
    refine ⟨i, fun p hp => price_fourierCoeffZ
      (((u p hp).cycle self_mem).mono (Set.subset_univ _))
      (fun s _ => t _ (rot_bench hp s)) ψ.n⟩

private lemma driven_rotate (br : Bridge ψ A)
    (d : Test f m δ)
    (hol : ∀ p ∈ f.bench, Hol h (cell p))
    (rich : ∃ i, Cheap i h f.road.Act)
    (live : ∀ p ∈ f.bench, h p ≠ 0 → ψ.live p δ)
    (a : ∀ p ∈ f.bench, ψ.live p δ → hard f.c p Λ (plus f A δ) h g) :
    Driven f.road (ψ.mark δ) Λ (ψ.rotate h) (ψ.rotate g) := by
  have hh (p) (hp : Here f.road (ψ.mark δ) p) :=
    hard_rotate br d hp.1 hp.2 ((hol p hp.1).atZ hood_near) (a p hp.1 hp.2)
  have active (p) (hp : p ∈ f.bench) (n : ψ.rotate h p ≠ 0) :=
    live p hp (fun z => n (by rw [rotate, z, smul_zero]))
  refine ⟨d.target ψ, ?_, active, ?_, fun q t => (hh q t).1, fun q t => (hh q t).2⟩
  · intro p hp
    by_cases z : ψ.live p δ
    · exact (br.hol hp (d.target_halo ψ z)).smul' (hol p hp)
    · have k := b.stage .regular
      refine (Hol.const 0).congr (fun q hq => Eq.symm (not_ne_iff.mp (fun n => z
        ((k.stable hp hq le_rfl).mpr (active q (k.closed p hp hq) n)))))
  · obtain ⟨i, g⟩ := rich
    obtain ⟨j, l⟩ := br.bounded
    exact ⟨_, fun p hp => (l p).smul (g p hp)⟩

/-- Mixed equations used of the probe. At probe grade m-1,
these are the nonzero detuning labels. -/
def Mixed (f : Gateway) (Λ : KC) (A : Chance.Covector) (m : ℕ) (y s : Cyl → KM) : Prop :=
  ∀ δ, Test f m δ → δ ≠ 0 → ∀ p ∈ f.bench,
    hard f.c p Λ (plus f A δ) (f.road.band δ y) (f.road.band δ s)

omit b in
lemma Mixed.reload {s} (a : Mixed f Λ A m y s) (g e) :
    Mixed (f.reload g e) Λ A m y s := by
  intro δ d nz p hp
  have h : Test f m δ := ⟨d.det, d.clear, d.cost, d.size⟩
  unfold plus
  rw [f.momentum_reload g e h.det, f.band_det_reload g e h.det,
    f.band_det_reload g e h.det]
  exact a δ h nz p hp

lemma respond [FourierTheory] [ArcTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory]
    (sharp : Sharp f Λ) (br : Bridge ψ A)
    (mx : 1 ≤ m) (mb : 2 * m ≤ f.c.wall)
    (hx : f.Tunes m x) (hy : f.Detunes (m - 1) y)
    (halo : ∀ z ∈ f.onBench, y z ≠ 0 → ψ.halo z.2.2)
    (rich : ∃ p, ∀ z ∈ f.onBench, Price p (y z))
    {s t} (u : ψ.Cross m s t)
    (a : ∀ ℓ, f.road.Tickets ℓ → ℓ.D ≠ 0 →
      Driven f.road ℓ Λ (f.road.band ℓ x) (f.road.band ℓ s))
    (mix : Mixed f Λ A m y t)
    (center : ∀ p ∈ f.bench, ψ.halo p → ψ.matchBand p 0 x y) :
    ψ.Cross m x y := by
  intro p hp
  apply criterion b hp mx mb hx.wheels hy.wheels
  · rintro z rfl; exact halo z hp
  intro δ d z
  by_cases nz : δ = 0
  · subst δ; exact center _ hp (d.target_halo ψ z)
  have hard : (ψ.mark δ).D ≠ 0 :=
    fun e => nz (Register.Label.ext (by rwa [markD] at e) d.det.e d.det.g)
  have actual := driven_sweep b d (a _ (d.target ψ) hard)
    (fun q hq => tube b hx hq (d.target ψ))
  have hol q hq := (hy.regular b).wheels.hol q hq δ d.ticket
  have live q (hq : q ∈ f.bench) (n : f.road.band δ y q ≠ 0) : ψ.live q δ := by
    have ch := b.chamber hq
    have w : m - 1 ≤ f.road.c.wall := le_trans (by omega) mb
    have plays := (hy.wheels.bands ch.toKeyed w).plays d.ticket hq n
    refine d.forth ψ rfl (ch.mem.mp (ch.mem_of plays w)) ?_
    by_contra nh
    apply n
    unfold band
    rw [show (fun s => y (f.road.spin (origin q) s)) = fun _ => 0 from
      funext fun _ => not_ne_iff.mp (fun e => nh (halo _ hq e)),
      fourierCoeffZ_zero, smul_zero]
  obtain ⟨l, r⟩ := rich
  have probe := driven_rotate b br d hol
    ⟨l, fun _ hq => hy.wheels.band_price hq (fun _ _ => r _ hq)⟩ live
    (fun q hq _ => mix _ d nz q hq)
  exact unique b sharp d nz actual probe (fun _ hq => u.band d hq) hp

end Trackback

/-! ## Forcing in probed degrees -/

namespace Echoes
open Wave Fees Finset
open Trackback

variable {σ : Type}

section
variable {c : Chance} {d : Index c σ}

lemma probePin : Probe (token (c := c) (σ := σ) .pin) :=
  ⟨0, ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩, (add_zero _).symm⟩

lemma clean (p : Probe d) : Clean d :=
  let ⟨_, e, h⟩ := p
  h.symm ▸ (clean_token _).add e.1

lemma one (p : Probe d) : pins d = 1 := by
  obtain ⟨e, g, rfl⟩ := p
  have : e (.inl .pin) = 0 := not_ne_iff.mp (g.2 .pin)
  simp [pins, this, token]

lemma nz (p : Probe d) : d ≠ 0 := fun z =>
  Nat.zero_ne_one (one (z ▸ p : Probe (0 : Index c σ)))

lemma nondet (p : Probe d) : ¬ Det d :=
  fun h => h.2 .pin ((one p).trans_ne one_ne_zero)

lemma banned (p : Probe d) : ¬ Uses Ambient d := by
  intro a
  rcases a.2 .pin ((one p).trans_ne one_ne_zero) with h | ⟨_, h⟩ <;> cases h

variable [Finite σ] {n : ℕ} {u : Fin n → Index c σ}

lemma load_pos (h : d ≠ 0) : 1 ≤ payload d :=
  Nat.mul_pos (MI.size_pos.mpr h) (c.m.pos (by decide +kernel))

structure Cast (u : Fin n → Index c σ) (d : Index c σ) (j : Fin n) : Prop where
  nz (i) : u i ≠ 0
  small (i) : (u i).size < d.size
  probe : Probe (u j)
  det (i) : i ≠ j → Det (u i)
  load : ∑ i, payload (u i) = payload d

lemma cast (p : Probe d) (hn : 2 ≤ n) (e : u ∈ Bare.splits d n) : ∃ j, Cast u d j := by
  obtain ⟨s, h⟩ := Bare.mem_splits.mp e
  have unf (j) : u j + ∑ i ∈ univ.erase j, u i = d :=
    (add_sum_erase _ u (mem_univ _)).trans s
  have sp : (∑ i, pins (u i)) ≠ 0 := by
    unfold pins
    rw [← Finset.sum_apply, s]
    exact (one p).trans_ne one_ne_zero
  obtain ⟨j, _, pj⟩ := exists_ne_zero_of_sum_ne_zero sp
  have le : token .pin ≤ u j := by
    intro a
    by_cases g : a = .inl .pin
    · subst a; simp [token]; exact Nat.pos_of_ne_zero pj
    · rw [token, MI.basis_ne g]; exact Nat.zero_le _
  obtain ⟨r, rj⟩ := exists_add_of_le le
  obtain ⟨x, dx, ex⟩ := p
  have dr : Uses Token.det (r + ∑ i ∈ univ.erase j, u i) := by
    have a := unf j
    rw [rj, add_assoc, ex] at a
    rwa [add_left_cancel a]
  have sub {i t} (n : i ≠ t) : u i ≤ ∑ l ∈ univ.erase t, u l :=
    single_le_sum (fun _ _ => bot_le) (mem_erase.mpr ⟨n, mem_univ i⟩)
  refine ⟨j, h, ?_, ⟨r, dr.mono (le_add_of_nonneg_right bot_le), rj⟩,
    fun i n => dr.mono ((sub n).trans (le_add_of_nonneg_left bot_le)), ?_⟩
  · have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
    intro i
    obtain ⟨l, k⟩ := exists_ne i
    rw [← unf i, MI.size_add]
    exact Nat.lt_add_of_pos_right ((MI.size_pos.mpr (h l)).trans_le (MI.size_mono (sub k)))
  · let L : Index c σ →+ ℕ := ⟨⟨payload, payload_zero⟩, payload_add⟩
    exact (map_sum L u univ).symm.trans (congrArg L s)

end

/-- Projecting the forcing to symmetric part; for actual clean fields this
changes nothing. -/
def smooth : KM →ₗ[KC] KM where
  toFun x := (2 : KC)⁻¹ • (x + xᵀ)
  map_add' _ _ := by rw [Matrix.transpose_add, add_add_add_comm, smul_add]
  map_smul' c a := by rw [Matrix.transpose_smul, ← smul_add, smul_comm]; rfl

omit [Request] [Design] [Forecast] in
lemma smooth_self {x : KM} (h : x.IsSymm) : smooth x = x := by
  change (2 : KC)⁻¹ • (x + xᵀ) = x
  rw [h, ← two_smul KC, inv_smul_smul₀ (by norm_num : (2 : KC) ≠ 0)]

variable [Finite σ]

def force (c : Chance) (Λ : KC) (g : Index c σ → Cyl → Bare.Jet)
    (d : Index c σ) (z : Cyl) : KM :=
  smooth (∑ n ∈ Icc 2 d.size, ∑ u ∈ Bare.splits d n,
    c.voice Λ (fun i => g (u i)) z)

lemma force_congr {c : Chance} {Λ : KC} {g g' : Index c σ → Cyl → Bare.Jet}
    {d z} (p : Probe d)
    (e : ∀ i : Index c σ, i.size < d.size → (Det i ∨ Probe i) → g i z = g' i z) :
    force c Λ g d z = force c Λ g' d z := by
  refine congrArg smooth (sum_congr rfl fun n hn => sum_congr rfl fun u hu => ?_)
  obtain ⟨j, a⟩ := cast p (mem_Icc.mp hn).1 hu
  unfold Chance.voice
  refine congrArg (c.vertex Λ _) (funext fun i => e _ (a.small i)
    (by by_cases h : i = j; subst i; exact .inr a.probe; exact .inl (a.det i h)))

lemma force_pin (c Λ) (g : Index c σ → Cyl → Bare.Jet) :
    force c Λ g (token .pin) = 0 := by
  funext z; simp [force, token]

variable {f : Gateway} {s : Sheet f σ} {d : Index f.c σ}
    {cap : ℕ} {Λ : KC} {q : Book f} {a : Rail f}

abbrev score (s : Sheet f σ) (d) := f.c.jet (s.M d)

section
variable (run : s.Ready cap Λ q a)
include run

lemma m_field (p : Probe d) (sz : d.size ≤ cap) :
    f.onBench.EqOn (s.M d) (s.y d) := by
  intro z hz
  have e := ((run.row sz).clear (clean p)).bg
  rw [Sheet.M, Pi.add_apply, not_ne_iff.mp (mt (e.source hz) (banned p)), zero_add]

lemma m_jet (p : Probe d) (sz : d.size ≤ cap) :
    f.onBench.EqOn (score s d) (f.c.jet (s.y d)) :=
  fun _ hz => f.c.jet_congr (Filter.mem_of_superset (run.prepped.benched.wide.near hz)
    (fun _ h => m_field run p sz h))

variable [Bare.Theory]

lemma demand (p : Probe d) (sz : d.size ≤ cap) :
    f.onBench.EqOn (s.S d) (force f.c Λ (score s) d) := by
  intro z hz
  have h := run.row sz
  have e := h.clear (clean p)
  rw [← smooth_self (h.S.symm hz), e.equation (nz p) z hz,
    not_ne_iff.mp (mt (e.issue.source hz) (banned p)), add_zero]
  have t : EE.IsMetric (s.jets z 0).1 := by
    rw [run.spot hz]
    exact run.prepped.usable.rig.rock.metric (run.prepped.benched.rock hz)
  rw [Bare.expansion _ _ t (nz p), run.spot hz]
  rfl

variable {ψ : Trackback f} [FourierTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

lemma drive (p : Probe d) (sz : d.size ≤ cap)
    (g : Index f.c σ → Cyl → Bare.Jet)
    (eq : ∀ i : Index f.c σ, i.size < d.size → Det i →
      f.onBench.EqOn (score s i) (g i))
    (cross : ∀ i : Index f.c σ, i.size < d.size → Probe i →
      ψ.Cross (payload i) (f.c.jet (s.y i)) (g i)) :
    ψ.Cross (payload d) (s.S d) (force f.c Λ g d) := by
  intro x hx
  have bench (z : Cyl) (hz : z.2.2.2 = x.2) : z ∈ f.onBench := by
    change f.road.Act _
    rw [hz]; exact hx
  refine Fiber.congr (x := force f.c Λ (score s) d)
    (y := force f.c Λ g d) ?_
    (fun z h => (demand run p sz (bench z h)).symm) (fun _ _ => rfl)
  unfold force
  refine Fiber.linear smooth (Fiber.sum (fun n hn => Fiber.sum fun u hu => ?_))
  obtain ⟨j, r⟩ := cast p (mem_Icc.mp hn).1 hu
  have b := run.prepped.benched
  obtain ⟨B, hB⟩ := run.prepped.usable.rig.rock.multilinear (n := n) Λ (b.rock hx)
  have size i := (r.small i).le.trans sz
  let Y (z) (i) := score s (u i) z
  let W (z) (i) := if i = j then g (u i) z else Y z i
  have cj : ψ.Fiber x (payload (u j)) (fun z => Y z j) (fun z => W z j) :=
    (cross _ (r.small j) r.probe x hx).congr
      (fun z hz => (m_jet run r.probe (size j) (bench z hz)).symm)
      (fun _ _ => by simp [W])
  rw [← r.load]
  refine (Fiber.vertex b hx B (m := fun i => payload (u i))
    (u := Y) (v := W) cj (fun i h _ => (ite_eq_right h).symm) (fun i h => ?_)).congr ?_ ?_
  · have row := run.row (size i)
    exact ⟨(row.detunes (r.det i h)).jet b row.wall, row.wall⟩
  · intro z hz
    unfold Chance.voice
    rw [f.c.vertex_eq Λ hz, hB]
  · intro z hz
    unfold Chance.voice
    rw [f.c.vertex_eq Λ hz, hB]
    refine congrArg B (funext fun i => ?_)
    unfold W
    split
    · rfl
    · rename_i w; exact eq _ (r.small i) (r.det i w) (bench z hz)

end

end Echoes

end
/-! ## Sideband response to the primary -/

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Wave Fees Trackback

namespace Osc
open scoped XPay

variable {f : Gateway}

local notation "k" => f.toKiosk
local notation "c" => f.c
local notation "B" => f.c.y.pos

def carrier (f : Gateway) (i : f.Stop) (l : Label) : Chance.Covector :=
  fun p => f.sound i l p.2

section Prepare
open Time

variable {o : Folio f.toKiosk} (j : f.Glider) (n : Pair) (a : KC)

def slowPhase (p : Place) :=
  2 * K.pi * pairZ n (dial c p.1) + sideband c n * f.refrain j.1 p.2

def path : Trackback f := ⟨j, n, fun p => a * KC.phase (slowPhase j n p)⟩

lemma path_mark : (path j n a).mark 0 = .primary j 1 := zero_add _

lemma path_r (p) :
    (path j n a).r p = waveZ n (dial c p.1) * catchUp j.1 (sideband c n) p.2 * a := by
  dsimp [path]
  rw [slowPhase, KC.phase_add, mul_comm a]; rfl

variable [ArcTheory] {j n} (h : Lit f o) {p : Place}
include h

local notation "halo" => f.c.Halo (f.xSlot (Prod.fst j))
local notation "w" => f.road.hood GaugeWidth.regular

lemma modulation (m : halo p.2.1) (t : Plays c n) :
    Hol (slowPhase j n) (w p) ∧
      ∀ q ∈ w p, Price 0 (slowPhase j n q - slowPhase j n p) := by
  have x : Price f.c.dfee p.2.1 := (h.halo_near (u := mid p) _ m).mono (by xpay B [])
  have g := ((h.refrain_reg j.1).const_smul t.1 (by xpay B [])).mono
    (v := 0.01 * f.c.ω) (by xpay B [])
  have sub : Set.MapsTo Prod.snd (w p) (disc (0.01 * f.c.ω) p.2) := by
    rw [h.halo_hood m]
    exact fun _ z => mem_disc.mpr (((mem_disc.mp z.2.1).mono
      (by simp only [Planted.extra]; xpay B [h.fee_bounds])).pair
      ((mem_disc.mp z.2.2).mono (by xpay B [h.fee_bounds])))
  unfold slowPhase
  simp_rw [dial_dual, mul_div_cancel₀ _ tau_price.ne_zero]
  refine ⟨(((Hol.const _).mul Hol.id.fst.fst).add
      ((Hol.const _).mul Hol.id.fst.snd)).add ((g.hol p.2 x).comp Hol.id.snd sub), ?_⟩
  intro q z
  rw [add_sub_add_comm, add_sub_add_comm (sideband c n * q.1.1), ← mul_sub, ← mul_sub]
  have b := (mem_disc.mp z.1).price
  exact ((t.1.mul b.fst).add (t.2.mul b.snd) |>.mono (by rw [neg_add_cancel])).add
    (g.diff p.2 x _ (sub z)).price

open Road.Stage Filter
variable (t : Plays f.c n)
include t

lemma phase_hol [ElemTheory] (m : halo p.2.1) :
    Hol (fun q => KC.phase (slowPhase j n q)) (w p) := by
  have g := modulation h m t
  intro _ v z
  exact (g.1 v z).phase (fun _ x => by
    simpa only [sub_sub_sub_cancel_right] using ((g.2 _ (z x)).sub (g.2 _ (z zero_mem_delta))))

local notation "e" => Register.Label.primary (r := f.register) j 1
local notation "A" => carrier f (Prod.fst j) (pitch (Prod.fst j) (o.lab j) n)

omit t in
lemma primary_space (m : halo p.2.1) : HolAt (f.road.space e) p.2 :=
  h.space (u := mid p) (Address.primary j) (by rw [desk_primary]; exact m)

/-- Momentum of the sideband-shifted station pitch. -/
lemma relative (m : halo p.2.1) (i) :
    A p i = f.road.momentum e p i + f.c.dp i (slowPhase j n) p := by
  let u := mid p
  let b := sky (origin p)
  let θ := Lit.rest f e n b
  let z := eval c θ b u
  have cut : z.2.2 = p := congrArg (fun y : Cyl => y.2.2) (eval_sky c (origin p))
  let χ := f.road.chirp e
  have sp : HolAt χ.space z.2.2.2 := by rw [cut]; exact primary_space h m
  have sy : HolAt (slowPhase j n) z.2.2 :=
    by rw [cut]; exact (modulation h m t).1.atZ hood_near

  rw [show f.road.momentum e p i = dx c i (χ.arg 1) z from
        by rw [χ.dx_arg c _ sp, cut]; rfl,
      show f.c.dp i (slowPhase j n) p = dx c i (fun y => slowPhase j n y.2.2) z from
        by rw [dx_place, cut],
      dx, dx, ← (χ.holAt_arg 1 sp).difZ_add (HolAt.comp (f := fun y : Cyl => y.2.2) (x := z) sy HolAt.id.snd.snd)]
  let l := pitch j.1 (o.lab j) n
  let G y := χ.arg 1 y + slowPhase j n y.2.2
  have r : (fun v => G (eval c θ b v)) =ᶠ[nhdsZ u] f.song j.1 l := by
    refine (persist (u := u) m).mono ?_
    intro v mv
    have hr := h.harmony (u := v) (Address.primary j) (by rw [desk_primary]; exact mv) b n
    rw [desk_primary, motif_primary, neg_mul] at hr
    change (f.road.chirp e).arg _ (eval c (Lit.rest f e n b) b v) +
      (2 * K.pi * pairZ n (dial c (f.c.place b v).1) + _) = _
    rw [← add_assoc, hr, add_assoc]
    exact congrArg (f.song j.1 l v + ·) (neg_add_cancel _) |>.trans (add_zero _)
  change _ = dx c i G z
  rw [dx_eval, difZ_congr r, h.dif_song _ (h.halo_near (u := u) _ m), dotProduct_single, mul_one]
  rfl

variable [ElemTheory]
local notation "ψ" => path j n a

lemma bridge (b : f.Benched) : Bridge ψ A where
  bounded := by
    obtain ⟨v, r⟩ := exists_price a
    exact ⟨_, fun _ => r.mul (Price.phase _)⟩
  hol _ m := (Hol.const _).mul (phase_hol h t m)
  pack {p _ δ x} hp d z hx := by
    have m : halo p.2.1 := d.target_halo ψ z
    let P := f.road.momentum ((ψ).mark δ)
    let C := plus f A δ
    have add : ∀ᶠ q in nhdsZ p, ∀ i, C q i = P q i + f.c.dp i (slowPhase j n) q := by
      have s := b.stage .regular
      refine mem_of_superset (show NearZ p (w p) from hood_near) ?_
      intro q hq i
      have v := s.closed p hp hq
      have z' := (s.stable hp hq le_rfl).mp (d.back ψ z)
      have m' := m.trans (h.hood_halo hq)
      change f.road.momentum δ q i + A q i = f.road.momentum (δ + e) q i + _
      rw [relative h t m', f.road.momentum_add _ _
        (s.spaceAt v ((b.chamber v).mem.mpr z')) (primary_space h m'), Pi.add_apply, add_assoc]
    have s := (modulation h m t).1.atZ hood_near
    have v := (phase_hol h t m).atZ hood_near
    have hP : HolAt P p := momentum_at b hp z
    have hC : HolAt C p :=
      holAt_pi_iff.mpr fun i => ((hP.apply i).add (s.holAt_difZ_const _)).congr
        (add.mono fun _ g => (g i).symm)

    change f.c.pack P (fun q => (a * KC.phase (slowPhase j n q)) • x q) p =
      (a * KC.phase (slowPhase j n p)) • f.c.pack C x p
    simp only [mul_smul]
    rw [f.c.pack_const_smul (v.smul' hx) hP, f.c.pack_phase hx hC s add]

end Prepare

/-! ## Response certificate at all trial frequencies -/

open Echoes
variable {σ : Type}

open Classical in
def bit {t : Chance} (d : Index t σ) : KC :=
  if d = token .pin then 1 else 0

abbrev halo (f : Gateway) (i : f.Stop) (x) := f.c.Halo (f.xSlot i) x

def Small (f : Gateway) (i : f.Stop) {V : Type} [Zero V] (y : Cyl → V) : Prop :=
  ∀ z ∈ f.onBench, y z ≠ 0 → halo f i z.2.2.2.1

structure Atom (f : Gateway) (Λ : K) (i : f.Stop) (l : Label)
    (m : ℕ) (v : KC) (s y : Cyl → KM) (g : Cyl → Bare.Jet) (b : Cloth) (r : KC) : Prop where
  size : m ≤ f.c.wall
  small : Small f i y
  rich : ∃ p, ∀ z ∈ f.onBench, Price p (y z)
  voice : f.Detunes (m - 1) y
  jet : f.Detunes (m - 1) g
  support : Small f i g
  pack (δ) : Test f m δ → f.bench.EqOn (f.road.band δ g)
    (f.c.pack (plus f (carrier f i l) δ) (f.road.band δ y))
  mixed : Mixed f Λ (carrier f i l) m y s
  base (z) : b z ≠ 0 → halo f i z.1
  input : f.bench.EqOn (f.road.band 0 s) (b ∘ Prod.snd)
  output : f.bench.EqOn (f.road.band 0 y) (f.castNet i Λ l true false (b, v) ∘ Prod.snd)
  ring : r = f.ring i Λ l true (b, v)

variable [Finite σ]

structure Sequence (Λ : K) (s : Sheet f σ) (cap : ℕ) (i : f.Stop) (l : Label)
    (g : Index f.c σ → Cyl → Bare.Jet) (r : Index f.c σ → KC) : Prop where
  det {d} : d.size ≤ cap → Det d → f.onBench.EqOn (score s d) (g d)
  probe {d} : d.size ≤ cap → Probe d → ∃ y b,
    Atom f Λ i l (payload d) (bit d) (force f.c Λ g d) y (g d) b (r d)

abbrev charge (c' : Chance) := c'.f * c'.m.v 220

def domain (f : Gateway) : Set (f.Stop × Label) := {x | Trial f.toKiosk x.1 x.2}

structure Ohmic (Λ : K) (d : Index f.c σ) (r : f.Stop × Label → KC) : Prop where
  lift : LiftsOn r (domain f)
  arc {i} {l : K → Label} : (∀ t ∈ delta, Trial k i (l t)) → Arc l → Arc (fun t => r (i, l t))
  price {i l} : Trial k i l → Price (-100 * f.c.ω) (r (i, l))
  base {i l} : Trial k i l → Price (charge c) (r (i, l) - bit d * (f.ohm i Λ l : KC))

/-- Sequences trial-wise, with arc, price and lift control on the readings. -/
structure Certificate (Λ : K) (s : Sheet f σ) (cap : ℕ)
    (R : Index f.c σ → f.Stop × Label → KC) : Prop where
  cap_pos : 0 < cap
  ohm {d} : d.size ≤ cap → Probe d → Ohmic (f := f) Λ d (R d)
  script {i l} : Trial k i l → ∃ g, Sequence Λ s cap i l g (fun d => R d (i, l))

variable {Λ : K}

lemma Atom.reload {i l m v s y g b r} (h : Atom f Λ i l m v s y g b r)
    {n e} (u : (f.reload n e).Benched) :
    Atom (f.reload n e) Λ i l m v s y g b r := by
  have w := (Nat.sub_le m 1).trans h.size
  refine ⟨h.size, h.small, h.rich, h.voice.reload n e w u, h.jet.reload n e w u, h.support,
    ?_, h.mixed.reload n e, h.base, ?_, ?_, h.ring⟩
  · intro δ d
    have t : Test f m δ := ⟨d.det, d.clear, d.cost, d.size⟩
    unfold plus
    rw [f.band_det_reload n e t.det, f.band_det_reload n e t.det, f.momentum_reload n e t.det]
    exact h.pack δ t
  · rw [f.band_det_reload n e .zero]; exact h.input
  · rw [f.band_det_reload n e .zero]; exact h.output

variable {N : ℕ} {s : Sheet f σ} {R : Index f.c σ → f.Stop × Label → KC}

lemma Certificate.reload (h : Certificate Λ s N R)
    {n e} {s'} (b : (f.reload n e).Benched) (a : s.AccordDet N (g := n) (e := e) s') :
    Certificate Λ s' N R where
  cap_pos := h.cap_pos
  ohm sz p := let t := h.ohm sz p; ⟨t.lift, t.arc, t.price, t.base⟩
  script t := by
    obtain ⟨g, j⟩ := h.script t
    refine ⟨g, ?_, fun sz p => let ⟨_, _, u⟩ := j.probe sz p
                               ⟨_, _, u.reload b⟩⟩
    exact fun sz d _ z => (f.c.jet_congr (Filter.mem_of_superset (b.wide.near z)
      (a.M sz d).symm)).trans (j.det sz d z)

lemma to_bench (h : Planted k) {p : Place} {i} (m : halo f i p.2.1) : p ∈ f.bench :=
  let v := h.middle m
  ⟨v.bed, v.range⟩

/-! ## Primary-band comparison -/

open Time (coef slow Plays)
def harmonic (c' : Chance) (n : Pair) (a : Rhythm) := coef c' (slow c' a) n

variable {o : Folio f.toKiosk} (j : f.Glider) {n : Pair} (w : CartInt n)

local notation "p₀" => Register.Label.primary (r := f.register) j 1
local notation "i" => Prod.fst j
local notation "l" => pitch i (o.lab j) n

section
open Time
variable [FourierTheory]
include w

lemma frame_iff (h : f.c.Valid) (a : KC) {x} (e : Legal k i true x) (p) (y : KM) :
    sweep c n x.1 p = (path j n a).r p • y ↔
      linFrame k i n x p.2 = a • y := by
  rw [legal_sweep h e w, path_r, mul_smul, mul_smul,
    (smul_right_injective _ (show waveZ n (dial c p.1) ≠ 0 from KC.phase_ne_zero _)).eq_iff]
  change _ ↔ catchUp i (-sideband c n) p.2 • (pieces c n x).1 p.2 = _
  rw [catchUp, catchUp, neg_mul, KC.phase_neg]
  exact (inv_smul_eq_iff₀ (KC.phase_ne_zero _)).symm
end

variable {a : Rail f} {d : Index f.c σ}
local notation "a₀" => harmonic c n (a.pin j)
local notation "ψ" => path j n a₀

def loadAt (s : Sheet f σ) (a : Rail f) (d : Index f.c σ) : Pairing :=
  (s.gli d p₀, a.gl d p₀)

local notation "loadHere" => loadAt j s a d

omit [Finite σ] in
lemma load_bit :
    (pieces c n loadHere).2 = a₀ • bit d := by
  change harmonic c n (a.gl d _) = _
  classical
  rw [a.gl_primary, ite_eq_left rfl, bit]
  split
  · rw [smul_eq_mul, mul_one]
  · rw [smul_zero]
    exact fourierCoeffZ_zero _

variable (h : Mounted f Λ o) (run : s.Ready N Λ (binder f Λ o) a)

section
variable [FourierTheory] {y S g b r}
  (u : Atom f Λ j.1 (pitch j.1 (o.lab j) n) (payload d) (bit d) S y g b r)
  (source : (path j n (harmonic f.c n (a.pin j))).Cross (payload d) (s.S d) S)
  (pos : 1 ≤ payload d)
include h w u source pos

lemma frame_input (e : Legal k i true loadHere) (size : 2 * payload d ≤ f.c.wall) :
    (linFrame k i n loadHere, (pieces c n loadHere).2) = a₀ • (b, bit d) := by
  refine Prod.ext (funext fun z => ?_) (load_bit j)
  let p : Place := (0, z)
  apply (frame_iff j w h.toValid _ e p (b z)).mp
  change Time.sweep c n (s.gli d p₀) p = _
  unfold Sheet.gli
  by_cases hp : p ∈ f.bench
  · rw [Time.sweep_congr _ _ (g := s.sl d p₀)
      (fun _ => Set.indicator_of_mem (rot_bench hp _) _)]
    have a' := source.band (test_zero pos size) hp
    rw [matchBand, path_mark, u.input hp] at a'
    exact a'

  · have z₀ : b z = 0 := by_contra fun nz => hp (to_bench h.toPlanted (u.base z nz))
    have nh t : Time.rot c t p ∉ f.bench := by change ¬ f.road.Act _; rw [Time.rot_snd]; exact hp
    rw [Time.sweep_congr _ _ (g := fun _ => (0 : KM)) (fun t => Set.indicator_of_notMem (nh t) _),
      Time.sweep_zero, z₀, smul_zero]

variable [ArcTheory] [ElemTheory] (sz : d.size ≤ N) (z : n.1 = 0)
include run sz z

lemma primary_band :
    (∀ p ∈ f.bench, (ψ).matchBand p 0 (s.y d) y) ∧
    harmonic c n (s.tail d j) = a₀ * r := by
  have v := run.row sz
  have test := (test_zero pos v.size).target ψ
  rw [path_mark] at test
  have q := (v.slot test).glide (Address.primary j).toGliding
  have e : Legal k i true loadHere := h.pin_legal j q.ask
  have input := frame_input j w h u source pos e v.size
  have m := h.primary_rows j
  let x := machine k Λ i (o.lab j) true false .solve loadHere
  have pin : hold true n = true := by simp [hold, z]
  constructor
  · intro p hp
    have eq : f.bench.EqOn (f.road.band p₀ (s.y d)) x.1 := by
      have t := q.get
      rwa [Mounted.get_primary] at t
    rw [matchBand, path_mark, Time.sweep_congr _ _ (fun _ => eq (rot_bench hp _))]
    apply (frame_iff j w h.toValid _ (h.legal false .solve m e) p _).mpr
    rw [h.frame_solve _ m e w, input, pin, map_smul, u.output hp]; rfl

  · rw [q.tail rfl, Mounted.ring_primary]
    change (pieces c n x).2 = _
    unfold x
    rw [h.ring _ m e w, input, pin, map_smul, u.ring]
    rfl

end

section
variable [ArcTheory] [ElemTheory] [FourierTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [Bare.Theory]
variable (sharp : ED.Sharp f Λ) (z : n.1 = 0) (t : Plays f.c n)
include h run sharp z t w

lemma Sequence.trace {g r}
    (seq : Sequence Λ s N i l g r)
    (sz : d.size ≤ N) (p : Probe d) :
    (ψ).Cross (payload d) (f.c.jet (s.y d)) (g d) ∧
      harmonic c n (s.tail d j) = a₀ * r d := by
  induction d using (measure (fun d : Index c σ => d.size)).wf.induction with
  | h d ih =>
    have source : (ψ).Cross (payload d) (s.S d) (force c Λ g d) :=
      drive run p sz g (fun _ lt => seq.det (lt.le.trans sz))
        (fun _ lt e => (ih _ lt (lt.le.trans sz) e).1)
    have pos := load_pos (nz p)
    obtain ⟨y, b, u⟩ := seq.probe sz p
    obtain ⟨center, resp⟩ := primary_band j w h run u source pos sz z
    have v := run.row sz
    have b := run.prepped.benched
    have br := bridge (j := j) a₀ h.toLit t b
    have x := respond b sharp br pos v.size v.y.tunes u.voice u.small u.rich source
      (fun _ e => (v.slot e).driven) u.mixed (fun _ hp _ => center _ hp)
    exact ⟨x.jet b br pos v.size v.y.tunes u.voice u.jet u.support
      (fun _ e _ hp => u.pack _ e hp), resp⟩

lemma Certificate.echo (u : Certificate Λ s N R) (sz : d.size ≤ N) (p : Probe d) :
    harmonic c n (s.tail d j) = a₀ * R d (i, l) := by
  have tr : Trial k i l :=
    h.primary_steady j _ ((t.shift h.toValid z).mono (by xpay B []))
  obtain ⟨g, v⟩ := u.script tr
  exact (v.trace j w h run sharp z t sz p).2

end

/-! ## Slow dependence on the harmonic and aggregate estimate -/

namespace Certificate

local notation "ω" => f.c.ω

section
open scoped ZoomCalc.ZMove
variable (u : Certificate Λ s N R) (sz : d.size ≤ N) (p : Probe d)
include h u sz p
variable [ArcTheory]

lemma change_price (z : n.1 = 0) (t : Plays c n) :
    Price (save c) (R d (i, l) - R d (i, o.lab j)) := by
  let y := Time.sideband c n / mon ω
  have py : Price (shiftPrice c - ω) y := (t.shift h.toValid z).div (ExactPrice.mon _).low
  have my : y ∈ delta := py.high (by xpay B [])
  let D x := pushTone i (o.lab j) (x * mon ω)
  have tr x (m : x ∈ delta) : Trial k i (D x) := h.primary_steady j _ (by
    simpa using (show High 0 x from m).price.mul (Price.mon ω))
  have arc : Arc D := by
    unfold D; simp only [pushTone_eq]; zmove
  have e := u.ohm sz p
  have g := (e.arc tr arc).price_sub (fun x m => e.price (tr x m))
    my zero_mem_delta (q := shiftPrice c - ω) (by rwa [sub_zero])
  simp only [D, y, div_mul_cancel₀ _ (mon_pos ω).ne', zero_mul, pushTone_zero] at g
  exact g.mono (by xpay B [])

variable [ElemTheory] [FourierTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [Bare.Theory]
variable (sharp : ED.Sharp f Λ)
include run sharp

local notation "err" => s.tail d j - R d (i, o.lab j) • a.pin j

lemma error (x) :
    Price (f.c.p0 + 2 * f.c.detCash) (s.tail d j x - a.pin j x * R d (i, o.lab j)) := by
  have P := run.funded.pin j
  have V := h.toValid
  have dff : Beats c (err) := ((Legal.call («k» := f.toKiosk) («i» := i)
    ((run.row sz).seals.tail j)).sub ((Legal.call P).smul _)).beats
  have ck := Time.slow_clock V dff
  rw [mul_comm (a.pin j x)]
  change Price _ ((err) x)
  rw [← Time.slow_zero («c» := f.c) (err)]
  refine (ck.price_of_coef V (q := fund f .pin + save c) ?_ (0, x)).mono (by
    simp only [fund, Token.gross]
    xpay B [])
  intro n m
  by_cases no : coef c (slow c (err)) n = 0
  · rw [no]; exact .zero
  have t := (ck.sheet V).data m no
  have z : n.1 = 0 := by_contra fun hz => no ((Time.coef_slow dff m).trans (ite_eq_right hz))
  change Price _ (coef c (slow c (s.tail d j) - R d (i, o.lab j) • slow c (a.pin j)) n)
  rw [Time.coef_sub, Time.coef_smul, smul_eq_mul, mul_comm,
    ← harmonic, u.echo j m h run sharp z t sz p, ← harmonic, ← mul_sub]
  exact ((Time.slow_clock V P).price_coef (fun _ => run.funded.pin_price j _) n).mul
    (u.change_price j h sz p z t)

end

open Finset

open Classical in
def set (c' : Chance) (σ' : Type) [Finite σ'] (N : ℕ) : Finset (Index c' σ') :=
  (MI.cap N).filter Probe

/-- The real probe score. -/
def total (t : Kiosk) (N : ℕ) (R : Index t.c σ → t.Stop × Label → KC)
    (r : t.Stop) (y : Label) : K :=
  (∑ d ∈ set t.c σ N, R d (r, y)).re

local notation "D" => total k N R

lemma mem_set : d ∈ set c σ N ↔ d.size ≤ N ∧ Probe d := by
  classical
  rw [set, mem_filter, MI.mem_cap]

variable (u : Certificate Λ s N R)
include u

lemma member (e : d ∈ set c σ N) : Ohmic (f := f) Λ d (R d) :=
  let w := mem_set.mp e
  u.ohm w.1 w.2

lemma bias {r y} (t : Trial k r y) :
    Price (charge c) (D r y - f.ohm r Λ y) := by
  have p := Price.sum (fun _ m => (u.member m).base t)
  have b : ∑ d ∈ set c σ N, bit d = 1 := by
    classical
    have e : token .pin ∈ set c σ N :=
      mem_set.mpr ⟨by rw [token, MI.size_basis]; exact u.cap_pos, probePin⟩
    simp [bit, e]
  rw [sum_sub_distrib, ← sum_mul, b, one_mul] at p
  simpa [total] using p.re

lemma guard (g : Arsenal k Λ) : Guard k D where
  lifts := (LiftsOn.sum (fun _ m => (u.member m).lift)).re
  arc t v := (Arc.sum (fun _ m => (u.member m).arc t v)).re
  estimate {r y} t := by
    have z := g.guard.estimate t
    dsimp only
    rw [← sub_add_sub_cancel (D r y) (f.ohm r Λ y)]
    exact ⟨((u.bias t).mono (by xpay B [])).add z.1,
      fun m => ((u.bias t).mono (by xpay B [])).add (z.2 m)⟩

lemma tiny (v : o.Vivid) (e : o.Tuned D) : Tiny k Λ o := by
  intro r
  simpa using (((e r).mono (by xpay B [])).sub (u.bias (v.trial r)))

include h run

lemma tuned [ArcTheory] [ElemTheory] [FourierTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [Bare.Theory]
    (sharp : ED.Sharp f Λ) (e : o.Tuned D) (real : ∀ r x, (a.pin r x).im = 0) :
    Tuned s N := by
  intro r x
  have v := (Price.sum (s := set c σ N) (fun _ m => u.error r h run
    (mem_set.mp m).1 (mem_set.mp m).2 sharp x)).re
  rw [sum_sub_distrib, ← mul_sum, KC.sub_re, KC.mul_re, real, zero_mul, sub_zero] at v
  have p := ((run.funded.pin_price r x).re).mul (e r)
  unfold total at p
  have d := v.add (p.mono (by simp only [fund, Token.gross]; xpay B []))
  rw [sub_add_cancel] at d
  exact d

end Certificate
end Osc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider
