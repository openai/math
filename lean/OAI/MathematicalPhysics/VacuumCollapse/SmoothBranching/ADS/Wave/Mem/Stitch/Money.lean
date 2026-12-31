module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Price accounting for patches

ADS hmem: local interaction prices and passage back to
longitude averages.

* `hot`, `danger`: inverse-distance weights, integral price zero.
* `Loan`: a technique for cost gaining with a localized
  input. Prove a patch bound that works with *local multipliers*;
  use that one can afford a multiplier of order ℓ⁻¹
  apart from angles near the localization center.
* `Spool.rope_paid`: the prices on coarse patches, with
  multipliers factored in. Used for the scatter estimate
  as well as paired interactions.
* `Spool.arc_rope`: analyticity on coarse patches along
  energy-matched motions used here.
* `lag`: the chirp in local slots after taking out a phase and tone.
  Its role in analyticity along motions.
* `Spool.scatter`, `arc_scatter`: scattering different frequencies
  in one ruling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

/-! ## Single angle -/

section

variable {ℓ : K}

/-- Integrable inverse-distance weight. -/
def hot (ℓ t : K) := (ℓ + |wrapAngle t|)⁻¹

theorem hot_pos (h : 0 < ℓ) (t : K) : 0 < hot ℓ t :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg h (abs_nonneg _))

theorem hot_lifts (h : 0 < ℓ) : Lifts (hot ℓ) :=
  ((LiftsOn.const ℓ).add lifts_abs_wrapAngle).inv
    (fun _ _ => (add_pos_of_pos_of_nonneg h (abs_nonneg _)).ne')

theorem hot_per (ℓ : K) : PeriodicAngle (hot ℓ) :=
  periodicAngle_wrapAngle.post (fun x => (ℓ + |x|)⁻¹)

theorem hot_low (h : 0 < ℓ) (h' : Price 0 ℓ) (t : K) : Low 0 (hot ℓ t) := by
  unfold hot
  zprice +sign [h,h',price_wrapAngle t]

variable [IntegrationTheory] [ElemTheory]

theorem hot_integral (h : 0 < ℓ) : Price 0 (integralZ circleZ (hot ℓ)) := by
  let f := fun x => (ℓ + |x|)⁻¹
  have fl : Lifts f := ((LiftsOn.const ℓ).add LiftsOn.id.abs).inv
    (fun _ _ => (add_pos_of_pos_of_nonneg h (abs_nonneg _)).ne')
  have e : (2*K.pi) • integralZ circleZ (hot ℓ) =
      integralZ (boxZ (-K.pi) K.pi) f :=
    circleZ_wrapAngle (fl.restrict _) (by simp [f])
  rw [← boxZ_add_k (b := 0) (fl.restrict _)] at e
  have d : integralZ (boxZ (-K.pi) 0) f = integralZ (boxZ 0 K.pi) f := by
    have e := boxZ_scale (a := K.pi) (b := 0) (c := -1) (fl.restrict _)
    have d : Nat.card (Cart.Index K) = 1 := Nat.card_unique (α := Unit)
    simp only [d, pow_one, neg_one_smul, f, abs_neg, neg_zero] at e
    rw [← e, boxZ_symm_k (fl.restrict _), neg_neg]
  rw [d] at e
  have n : ∀ x ∈ Set.uIcc 0 K.pi, 0 ≤ x := by
    rw [Set.uIcc_of_le K.pi_pos.le]; exact fun _ hx => hx.1
  have hn x hx := (add_pos_of_pos_of_nonneg h (n x hx)).ne'
  rw [integralZ_eq_sub (((LiftsOn.const ℓ).add .id).log hn) (fl.restrict _)] at e
  · zprice [e,Price.log (ℓ+K.pi),Price.log (ℓ+0)]
  · intro x hx
    have hx' : x ∈ Set.uIcc 0 K.pi := ⟨hx.1.le,hx.2.le⟩
    simpa only [f, abs_of_nonneg (n x hx'), zero_add, one_div] using
      ((HasDifZ.const (v := 1) ℓ).add .id).log (hn x hx')

end

/-! ## Averaging over two angles -/

abbrev Spin := K × K

section
variable {B S : Type}
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

def avg (f : Spin → B) : B :=
  ∫ᶻ α, (∫ᶻ β, f (α,β) ∂circleZ) ∂circleZ

theorem avg_add (f g : Spin → B) :
    avg (fun z => f z + g z) = avg f + avg g := by
  simp only [avg, integralZ_add]

theorem avg_sub (f g : Spin → B) :
    avg (fun z => f z - g z) = avg f - avg g := by
  simp only [avg, integralZ_sub]

theorem avg_smul (a : K) (f : Spin → B) :
    avg (fun z => a • f z) = a • avg f := by
  simp only [avg, integralZ_smul]

theorem avg_const (b : B) : avg (fun _ => b) = b := by
  simp only [avg, circleZ_const]

variable [IntegrationTheory] [GenericTheory]

theorem avg_swap {f : Spin → B} (hf : Lifts f) :
    avg f = avg (fun z => f (z.2,z.1)) :=
  integralZ_swap_finite (hf.restrict _)

end

structure Weight (w : Spin → K) : Prop where
  pos (z : Spin) : 0 < w z
  lifts : Lifts w
  avg_price : Price 0 (avg w)

theorem Weight.add {w v : Spin → K} (h : Weight w) (g : Weight v) :
    Weight (fun z => w z + v z) where
  pos _ := add_pos (h.pos _) (g.pos _)
  lifts := h.lifts.add g.lifts
  avg_price := by rw [avg_add]; exact h.avg_price.add g.avg_price

section

variable [IntegrationTheory] [GenericTheory]

private theorem bound_avg {f : Spin → KC} {g : Spin → K}
    (hf : Lifts f) (hg : Lifts g) (h : ∀ z, (f z).abs ≤ g z) :
    (avg f).abs ≤ avg g := by
  have half {a : K → KC} {b : K → K} (ha : Lifts a) (hb : Lifts b)
      (hi : ∀ t, (a t).abs ≤ b t) :
      (integralZ circleZ a).abs ≤ integralZ circleZ b :=
    (norm_integralZ_le_integralZ_norm (ha.integrableZ circleZ)).trans
      (integralZ_mono (Lifts.integrableZ ha.norm circleZ) (hb.integrableZ circleZ) (fun t _ => hi t))
  refine half (.integralZ_finite (hf.restrict _)) (.integralZ_finite (hg.restrict _)) fun α =>
    half ((LiftsOn.pair (.const α) .id).post hf)
      ((LiftsOn.pair (.const α) .id).post hg) (fun β => h _)

theorem Weight.bound {w : Spin → K} {p : ℝ} (hw : Weight w)
    {f : Spin → KC} (hf : Lifts f) (h : ∀ z, Price p ((w z)⁻¹ • f z)) :
    Price p (avg f) := by
  rw [← price_norm_iff, price_mon_all_iff]
  intro q hq
  obtain ⟨s,hs,hp⟩ := exists_between hq
  have hb := bound_avg hf ((LiftsOn.const (mon s)).smul hw.lifts) fun z => by
    change (f z).abs ≤ mon s * w z
    rw [← div_le_iff₀ (hw.pos z)]
    zprice +sign [hp, hw.pos z,h z]
  rw [avg_smul] at hb
  rw [abs_of_nonneg (KC.abs_nonneg _)]
  refine hb.trans_lt ?_
  zprice +sign [hs,hw.avg_price]

end

/-! ## Combining singularities -/

structure Hot (w : K → K) : Prop where
  pos (t : K) : 0 < w t
  low (t : K) : Low 0 (w t)
  lifts : Lifts w
  per : PeriodicAngle w
  total : Price 0 (integralZ circleZ w)

namespace Hot

theorem one : Hot (fun _ => 1) where
  pos _ := zero_lt_one
  low _ := by zprice []
  lifts := .const _
  per := .const _
  total := by rw [circleZ_const]; zprice []

variable {w v : K → K}

theorem add (h : Hot w) (g : Hot v) : Hot (fun t => w t + v t) where
  pos t := add_pos (h.pos t) (g.pos t)
  low t := by zprice +sign [h.low t,h.pos t,g.pos t]
  lifts := h.lifts.add g.lifts
  per := h.per.add g.per
  total := by rw [integralZ_add]; exact h.total.add g.total

variable [IntegrationTheory]

theorem shift (h : Hot w) (a : K) : Hot (fun t => w (t-a)) := by
  simp only [sub_eq_add_neg]
  exact ⟨fun _ => h.pos _,fun _ => h.low _, (LiftsOn.id.add (.const _)).post h.lifts,
    h.per.translate _, by rw [circleZ_translate _ h.per h.lifts]; exact h.total⟩

theorem reverse (h : Hot w) : Hot (fun t => w (-t)) :=
  ⟨fun _ => h.pos _,fun _ => h.low _, LiftsOn.id.neg.post h.lifts,
    h.per.comp_neg, by rw [circleZ_neg h.per h.lifts]; exact h.total⟩

theorem hit [ElemTheory] {ℓ : K} (h : 0 < ℓ) (h' : Price 0 ℓ) (a : K) :
    Hot (fun t => hot ℓ (t-a)) :=
  shift ⟨hot_pos h,hot_low h h',hot_lifts h,hot_per _,hot_integral h⟩ a

theorem left (h : Hot w) (g : Hot v) : Weight (fun z => w z.1 * v (z.2-z.1)) where
  pos _ := mul_pos (h.pos _) (g.pos _)
  lifts := (LiftsOn.id.fst.post h.lifts).mul ((LiftsOn.id.snd.sub (.fst .id)).post g.lifts)
  avg_price := by
    simp only [avg, integralZ_const_mul, sub_eq_add_neg,
      circleZ_translate _ g.per g.lifts, integralZ_mul_const]
    zprice [h.total,g.total]

variable [GenericTheory]

private theorem swap {w : Spin → K} (h : Weight w) :
    Weight (fun z => w (z.2,z.1)) :=
  ⟨fun _ => h.pos _, (LiftsOn.id.snd.pair (.fst .id)).post h.lifts,
    by rw [← avg_swap h.lifts]; exact h.avg_price⟩

theorem one_side (h : Hot w) (g : Hot v) {s : Spin → K}
    (hs : s = Prod.fst ∨ s = Prod.snd) :
    Weight (fun z => w (s z) * v (z.1-z.2)) := by
  rcases hs with rfl|rfl
  · simpa only [neg_sub] using left h g.reverse
  · exact swap (left h g)

theorem delta_weight (h : Hot w) : Weight (fun z => w (z.1-z.2)) := by
  simpa only [one_mul] using one.one_side h (.inl rfl)

end Hot

/-- Weight allowing grazing at parallel and antiparallel longitudes
and at a simple root. -/
def danger (ℓ root θ : K) : K :=
  hot ℓ (θ-0) + hot ℓ (θ-K.pi) + hot ℓ (θ-root)

variable {r m : ℝ} {ℓ : K}

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem price_zero : Price 0 ℓ := by
  zprice [l.price, l.room, l.active]

variable [Rack]

theorem hot_at (a : K) : Hot (fun t => hot ℓ (t-a)) :=
  Hot.hit l.pos l.price_zero a

theorem danger_hot (root : K) : Hot (danger ℓ root) :=
  ((l.hot_at _).add (l.hot_at _)).add (l.hot_at _)

end Spool

/-! ## Localization gains

A localized factor (a slot or a frequency direction) will be
rescalable on each choice of patches by a multiplier `k` reflecting
its local smallness. We abstract combination rules for getting the
extra order `ℓ` upon averaging over patches.
-/

/-- Admissible multipliers, patch-by-patch. -/
abbrev Stake := Spin → K → Prop

def stakeMul (a b : Stake) : Stake :=
  fun z k => ∃ s t, a z s ∧ b z t ∧ k = s*t

/-- Financing rule for an estimate using localized factors.

No `Lifts` is needed for choosing the multiplier on a patch in the
estimate itself. Here we ensure there's a multiplier giving a
liftable majorant with good average.
-/
structure Loan (ℓ : K) (loc : Prop) (a : Stake) : Prop where
  plain (z : Spin) : a z 1
  claim : loc → ∃ c : Spin → K,
    (∀ w, Hot w → Weight (fun z => c z * w (z.1-z.2))) ∧
    (∀ z, a z (ℓ⁻¹ / c z))

def Save (r p : ℝ) (loc : Prop) (x : KC) : Prop :=
  Price p x ∧ (loc → Price (p+r) x)

namespace Loan
variable {a b : Stake} {loc loc' : Prop}

theorem mono (h : Loan ℓ loc a) (h1 : loc' → loc) (h2 : ∀ z k, a z k → b z k) :
    Loan ℓ loc' b where
  plain z := h2 _ _ (h.plain z)
  claim l :=
    let ⟨_,g,e⟩ := h.claim (h1 l)
    ⟨_,g,fun z => h2 _ _ (e z)⟩

theorem mul (h : Loan ℓ loc a) (g : Loan ℓ loc' b) :
    Loan ℓ (loc ∨ loc') (stakeMul a b) where
  plain z := ⟨_,_,h.plain z,g.plain z,(mul_one _).symm⟩
  claim := by
    rintro (p|p)
    · obtain ⟨_,g',e⟩ := h.claim p
      exact ⟨_,g',fun z => ⟨_,_,e z,g.plain z,(mul_one _).symm⟩⟩
    · obtain ⟨_,g',e⟩ := g.claim p
      exact ⟨_,g',fun z => ⟨_,_,h.plain z,e z,(one_mul _).symm⟩⟩

theorem save [Rack] (h : Loan ℓ loc a) (l : Spool r m ℓ) {p : ℝ}
    {f : Spin → KC} {w : K → K} (hw : Hot w) (hf : Lifts f)
    (bill : ∀ z k, a z k → Price p ((w (z.1-z.2))⁻¹ • k • f z)) :
    Save r p loc (avg f) := by
  refine ⟨hw.delta_weight.bound hf fun z => ?_, fun g => ?_⟩
  · simpa only [one_smul] using bill z _ (h.plain z)
  · obtain ⟨c,we,e⟩ := h.claim g
    refine (we w hw).bound hf fun z => ?_
    have b := bill z _ (e z)
    rw [div_eq_mul_inv, mul_smul, smul_comm _ ℓ⁻¹, smul_smul _ (c z)⁻¹,
      ← mul_inv_rev] at b
    zprice [l.price,b]

end Loan

namespace Save
variable {loc loc' : Prop} {p q : ℝ} {x y : KC}

theorem mono (h : Save r p loc x) (hp : q ≤ p) (hl : loc' → loc) :
    Save r q loc' x :=
  ⟨h.1.mono hp,fun g => (h.2 (hl g)).mono (by price [hp])⟩

theorem add (h : Save r p loc x) (g : Save r p loc y) :
    Save r p loc (x+y) :=
  ⟨h.1.add g.1,fun k => (h.2 k).add (g.2 k)⟩

theorem sub (h : Save r p loc x) (g : Save r p loc y) :
    Save r p loc (x-y) :=
  ⟨h.1.sub g.1,fun k => (h.2 k).sub (g.2 k)⟩

end Save

/-! ### Paying for a localized factor -/

/-- Width for evaluating affordable factors. Beyond the tent canopy.
-/
abbrev reachW (m : ℝ) := tick m 23

section

variable {B : Type} [Prices B] [AddCommGroup B] [Module K B]

/-- A multiplier maintaining a mild bound on the factor `u` throughout
the patch centered at `α`. -/
structure Tender (m : ℝ) (ℓ : K) (u : K → B) (α k : K) : Prop where
  ne : k ≠ 0
  bound (t : K) : Price (-(reachW m)) t → Price (-(tick m 24)) (k • u (α+ℓ*t))

namespace Spool

variable (l : Spool r m ℓ) {u : K → B}
include l

theorem tender_one (h : Price (-m) u) (α : K) : Tender m ℓ u α 1 :=
  ⟨one_ne_zero, fun _ _ => by rw [one_smul]; exact (h _).mono (by price [l.active])⟩

variable [Rack] [PriceSMul K B]

theorem tender_via (h : Price (-m) u) (loc : Pinched r m u) :
    ∃ w : K → K, Hot w ∧
      ∀ α c, w α ≤ c → Tender m ℓ u α (ℓ⁻¹/c) := by
  obtain ⟨β,e⟩ := loc
  have w := l.hot_at β
  refine ⟨_,w,fun α c hc => ⟨
    (div_pos (inv_pos.mpr l.pos) ((w.pos α).trans_le hc)).ne',
    fun t ht => ?_⟩⟩
  rcases e (α+ℓ*t) with g | g
  · have : Price (r-reachW m) (wrapAngle (α-β)) := by
      rw [← add_sub_cancel_right α (ℓ*t), sub_right_comm]
      exact (g.mono (by price [l.active])).wrapAngle_sub
        ((l.price.price.mul ht).wrap_angle)
    unfold hot at hc
    have hp : Price (-(reachW m)) (ℓ⁻¹/c) := by
      zprice +sign [l.pos,l.price,l.active,hc,this]
    exact (hp.smul (h _)).mono (by price [l.active])
  · have hp : Price (-r) (ℓ⁻¹/c) := by zprice +sign [w.low α,w.pos α,hc,l.price]
    exact (hp.smul g).mono (by price [l.active])

theorem loan (h : Price (-m) u) {s : Spin → K} (hs : s = Prod.fst ∨ s = Prod.snd) :
    Loan ℓ (Pinched r m u) (fun z => Tender m ℓ u (s z)) where
  plain _ := l.tender_one h _
  claim loc :=
    let ⟨_,w,g⟩ := l.tender_via h loc
    ⟨_,fun _ hv => w.one_side hv hs, fun _ => g _ _ le_rfl⟩

theorem loan_pair {v : K → B} (hu : Price (-m) u) (hv : Price (-m) v)
    {s : Spin → K} (hs : s = Prod.fst ∨ s = Prod.snd) :
    Loan ℓ (Pinched r m u ∧ Pinched r m v)
      (fun z k => Tender m ℓ u z.1 k ∧ Tender m ℓ v (s z) k) where
  plain _ := ⟨l.tender_one hu _, l.tender_one hv _⟩
  claim loc := by
    obtain ⟨a,ha,ea⟩ := l.tender_via hu loc.1
    obtain ⟨b,hb,eb⟩ := l.tender_via hv loc.2
    refine ⟨fun z => a z.1 + b (s z),fun w hw => ?_,fun z => ?_⟩
    · simp only [add_mul]
      exact (ha.one_side hw (.inl rfl)).add (hb.one_side hw hs)
    · exact ⟨ea _ _ (le_add_of_nonneg_right (hb.pos _).le),
        eb _ _ (le_add_of_nonneg_left (ha.pos _).le)⟩

end Spool

end

/-! ## Local prices in the coarse sector

Here we allow four possibly different post frequencies
(for the scatter estimate). Use the collinear laws with all tiles
normalized, via homogeneity.
-/

open Hunt

/-- Main width (for EdgeTheory, the larger parameter n). -/
abbrev bigW (m : ℝ) := tick m 30

/-- Amplitude with the multiplier `k` factored in. -/
structure Paid (n : ℝ) (a : Arrow) (k : K) : Prop where
  mild : a.Mild n
  price : Price (-n) (k • a.tile)

def dyeReal (k : K) (a : Arrow) : Arrow := { a with tile := k • a.tile }

theorem vector_scale (p : Post) (ℓ : K) (j : Fin 2) (k : K) (u : Tile) :
    p.vector ℓ j (k • u) = k • p.vector ℓ j u := by
  simpa only [IsScalarTower.algebraMap_smul] using
    p.vector_smul ℓ j (algebraMap K KC k) u

theorem signal_scale (ℓ k : K) (a : Arrow) :
    (dyeReal k a).signal ℓ = k • a.signal ℓ :=
  vector_scale ..

theorem nice_scale {x : Rad} (hx : RadNice x) (k : K) : RadNice (k • x) := by
  simpa only [IsScalarTower.algebraMap_smul] using nice_smul hx (algebraMap K KC k)

theorem scale_four {A : Form} {a b c d : Rad} (g : BoxCore A)
    (ha : RadNice a) (hb : RadNice b) (hc : RadNice c) (hd : RadNice d) (x y z w : K) :
    A (x • a) (y • b) (z • c) (w • d) =
      (x*z*(y*w)) • A a b c d := by
  have by' := nice_scale hb y
  have cz := nice_scale hc z
  have dw := nice_scale hd w
  rw [(g.fst by' cz dw).smulK ha, (g.snd ha cz dw).smulK hb, (g.third ha hb dw).smulK hc,
      (g.fourth ha hb hc).smulK hd, mul_mul_mul_comm, mul_smul, mul_smul, mul_smul]

variable {n : ℝ} {a b c d : Arrow} {kx ky kz kw : K}

theorem scale_band {u : Tile} (h : Band n u) (k : K) : Band n (k • u) := by
  simpa only [IsScalarTower.algebraMap_smul] using! h.const_smul (algebraMap K KC k)

theorem mild_scale (h : a.Mild n) (k : K) : (dyeReal k a).Mild n :=
  ⟨h.1, scale_band h.2 _⟩

structure Ready (n : ℝ) (a : Arrow) : Prop where
  mild : a.Mild n
  price : Price 0 a.tile

theorem Paid.ready (h : Paid n a kx) : Ready n (dyeReal (mon n * kx) a) := by
  refine ⟨mild_scale h.mild _,?_⟩
  change Price 0 ((_ * _) • _)
  rw [mul_smul]
  zprice [h.price]

def rope (r m : ℝ) (ℓ : K) (a b c d : Arrow) : KC :=
  fan ℓ • dotFour (coarse r m) ℓ a b c d

def Seated (a b : Arrow) : Prop :=
  a.post.L = b.post.L ∧ a.post.α = b.post.α

def Bunch (a b c d : Arrow) : Prop :=
  Seated a b ∧ Seated a c ∧ Seated a d

def Bonus (n : ℝ) (a b c d : Arrow) : Prop :=
  a.hel ≠ c.hel ∨ b.hel ≠ d.hel ∨ Low n (a.post.f - c.post.f)

namespace StackAux

/-- Turning tuples into the `Stack` convention for using Dispatch. -/
def quad {X : Type} (P Q S T : X) : Fin 4 → X := ![P,Q,S,T]

omit [Zoom] in
theorem quad_all {X : Type} {P Q S T : X} {F : X → Prop}
    (h1 : F P) (h2 : F Q) (h3 : F S) (h4 : F T) :
    ∀ i, F (quad P Q S T i) := by
  intro i; fin_cases i
  exacts [h1,h2,h3,h4]

def asStack (a b c d : Arrow) : Stack :=
  ⟨a.post.L,a.post.α,
    fun i => (quad a b c d i).post.f, fun i => (quad a b c d i).tile⟩

def helic (a b c d : Arrow) (i : Fin 4) : Fin 2 := (quad a b c d i).hel

theorem post (s : Bunch a b c d) (i : Fin 4) :
    (asStack a b c d).post i = (quad a b c d i).post :=
  have h : Seated a (quad a b c d i) :=
    quad_all (F := Seated a) ⟨rfl,rfl⟩ s.1 s.2.1 s.2.2 i
  Post.ext h.1 h.2 rfl

theorem mild (s : Bunch a b c d) (ha : a.Mild n) (hb : b.Mild n)
    (hc : c.Mild n) (hd : d.Mild n) : (asStack a b c d).Mild n := by
  intro i
  rw [post s]
  exact quad_all (F := fun x : Arrow => x.Mild n) ha hb hc hd i

theorem result (s : Bunch a b c d) (r m : ℝ) (ℓ : K) :
    (asStack a b c d).result ℓ (knife r m) (helic a b c d) =
      dotFour (coarse r m) ℓ a b c d := by
  simp only [Stack.result, Stack.vector, post s]
  rfl

end StackAux

open StackAux

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

theorem big_rays : RayLaws r (bigW m) (cutIndex r m) ℓ (knife r m) :=
  l.rays (by price [l.active]) (by price [l.active])

theorem big_stage : Stage r (bigW m) ℓ :=
  l.stage (by price [l.active]) (by price [l.active])

theorem big (h : a.Mild (bigW m)) : RadNice (a.signal ℓ) :=
  (l.big_stage.posts.band h).nice

theorem dot_scale {A : Form} (g : BoxCore A)
    (ha : a.Mild (bigW m)) (hb : b.Mild (bigW m))
    (hc : c.Mild (bigW m)) (hd : d.Mild (bigW m)) (x y z w : K) :
    dotFour A ℓ (dyeReal x a) (dyeReal y b) (dyeReal z c) (dyeReal w d) =
      (x*z*(y*w)) • dotFour A ℓ a b c d := by
  simp only [dotFour, signal_scale]
  exact scale_four g (l.big ha) (l.big hb) (l.big hc) (l.big hd) ..

omit [Rack] in
theorem fan_price : ExactPrice (-r) (fan ℓ) := by
  unfold fan
  zprice [l.price]

private theorem rope_ready (s : Bunch a b c d)
    (ha : Ready (bigW m) a) (hb : Ready (bigW m) b)
    (hc : Ready (bigW m) c) (hd : Ready (bigW m) d) :
    Save r (4*r - tick m 38) (Bonus (bigW m) a b c d)
      (dotFour (coarse r m) ℓ a b c d) := by
  obtain ⟨h,g⟩ := l.big_rays.collinear _ (helic a b c d)
    (mild s ha.mild hb.mild hc.mild hd.mild)
    (quad_all (F := fun a : Arrow => Price 0 a.tile) ha.price hb.price hc.price hd.price)
  rw [← result s]
  exact ⟨h.mono (by price []),fun e => (g e).mono (by price [])⟩

theorem rope_paid (s : Bunch a b c d)
    (ha : Paid (bigW m) a kx) (hb : Paid (bigW m) b ky)
    (hc : Paid (bigW m) c kz) (hd : Paid (bigW m) d kw) :
    Save r (3*r - tick m 39) (Bonus (bigW m) a b c d)
      ((kx*kz*(ky*kw)) • rope r m ℓ a b c d) := by
  have g := l.rope_ready (by exact s) ha.ready hb.ready hc.ready hd.ready
  rw [l.dot_scale (boxCore_coarse ..) ha.mild hb.mild hc.mild hd.mild] at g
  let j := mon (bigW m)
  rw [show j*kx*(j*kz)*(j*ky*(j*kw)) = j^4*(kx*kz*(ky*kw)) by ring, mul_smul] at g
  rw [rope, smul_comm]
  have j' : ExactPrice (bigW m) j := ExactPrice.mon (bigW m)
  exact ⟨by zprice [l.fan_price,l.active,j',g.1],
    fun e => by zprice [l.fan_price,l.active,j',g.2 e]⟩

end Spool

/-- Motion condition at scale n. No phase of any epoch
included: these are local patches. -/
structure Pull (n : ℝ) (x : K → Arrow) : Prop where
  mild : ∀ t ∈ delta, (x t).Mild n
  post : Post.Move (fun t => (x t).post) (10^8*n)
  tile : Arc (fun t => (x t).tile)
  hel : ∀ t ∈ delta, (x t).hel = (x 0).hel

theorem move_mono {p : K → Post} (h : Post.Move p m) (hn : n ≤ m) :
    Post.Move p n :=
  ⟨h.arc,fun _ e => (h.frm _ e).mono hn,fun _ e => (h.time _ e).mono hn,
    fun _ e => (h.radius _ e).mono hn,fun _ e => (h.angle _ e).mono hn,
    fun _ e => (h.freq _ e).mono hn⟩

theorem move_congr {p q : K → Post} (h : Post.Move p n)
    (e : ∀ t ∈ delta, p t = q t) : Post.Move q n := by
  have e0 := e 0 zero_mem_delta
  refine ⟨h.arc.congr e,?_,?_,?_,?_,?_⟩ <;> intro t ht <;> rw [← e t ht, ← e0]
  exacts [h.frm t ht,h.time t ht,h.radius t ht,h.angle t ht,h.freq t ht]

def InTune (a b c d : Arrow) : Prop :=
  a.post.f + b.post.f = c.post.f + d.post.f

theorem Spool.arc_rope [Rack] (l : Spool r m ℓ) {x y z w : K → Arrow}
    (hx : Pull (bigW m) x) (hy : Pull (bigW m) y)
    (hz : Pull (bigW m) z) (hw : Pull (bigW m) w)
    (g : ∀ t ∈ delta, Bunch (x t) (y t) (z t) (w t) ∧ InTune (x t) (y t) (z t) (w t))
    (gap : Low (bigW m) ((x 0).post.f - (z 0).post.f) ∨
      ∀ t ∈ delta, High (r+10^8*bigW m)
        (((x t).post.f-(z t).post.f)-((x 0).post.f-(z 0).post.f))) :
    Arc (fun t => rope r m ℓ (x t) (y t) (z t) (w t)) := by
  let q t := asStack (x t) (y t) (z t) (w t)
  let j t := helic (x t) (y t) (z t) (w t)
  have pull (i : Fin 4) : Pull (bigW m) (fun t => quad (x t) (y t) (z t) (w t) i) := by
    fin_cases i
    exacts [hx,hy,hz,hw]
  have he (t) (ht : t ∈ delta) : (q t).total = 0 :=
    sub_eq_zero.mpr (g t ht).2
  have h : Tracked r (bigW m) q :=
    { mild := fun t ht => mild (g t ht).1
        (hx.mild t ht) (hy.mild t ht) (hz.mild t ht) (hw.mild t ht)
      post := fun i => move_congr (pull i).post fun _ ht => (post (g _ ht).1 _).symm
      tile := fun i => (pull i).tile
      total := by rw [he _ zero_mem_delta]; zprice []
      totalChange := fun t ht => by rw [he t ht, he _ zero_mem_delta]; zprice []
      gap := gap.imp (fun h => h) (fun h => ⟨r,.inl rfl,h⟩) }
  refine (Arc.const (fan ℓ)).smul
    ((l.big_rays.arc_result h (j 0)).congr fun t ht => ?_)
  have e : j t = j 0 := funext fun i => (pull i).hel t ht
  rw [← e]
  exact result (g t ht).1 ..

end

open ZoomCalc Pack Hunt
open scoped ComplexConjugate

variable [Zoom]

/-! ## The residual phase -/

/-- Integral over the patch interval, returning an action whose phase
gives the relative stamp (before taking out the tone). -/
def advance (ℓ : K) (g : K → K) (α t : K) :=
  (primitive g (α+ℓ*t) - primitive g α)/ℓ

def lag (ℓ : K) (g : K → K) (α t : K) :=
  (advance ℓ g α t - g α * t)/ℓ

theorem chirp_eq (ℓ : K) (g : K → K) (α t : K) :
    chirp ℓ g α t = KC.phase (lag ℓ g α t) := by
  unfold lag advance chirp stamp
  rw [KC.conj_phase, ← KC.phase_add, ← KC.phase_add]
  congr 1
  rw [sub_div, sq, ← div_div, ← div_div, sub_div, sub_div]
  simp only [sub_eq_add_neg]

theorem chirp_price (ℓ : K) (g : K → K) (α t : K) :
    Price 0 (chirp ℓ g α t) := by
  rw [chirp_eq]; zprice []

variable {p q r m : ℝ} {ℓ : K}

theorem advance_sub (ℓ : K) (g h : K → K) (α t : K) :
    advance ℓ (g-h) α t = advance ℓ g α t - advance ℓ h α t := by
  have e : primitive (g-h) = primitive g - primitive h := map_sub primitiveLinear g h
  rw [advance, e, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, sub_div]
  rfl

theorem lag_sub (ℓ : K) (g h : K → K) (α t : K) :
    lag ℓ (g-h) α t = lag ℓ g α t - lag ℓ h α t := by
  rw [lag,advance_sub,Pi.sub_apply,sub_mul,sub_sub_sub_comm,sub_div]
  rfl

section

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [RibbonTheory] {g : K → K}

theorem lag_price (he : ℓ ≠ 0) (hl : ExactPrice r ℓ) (hg : Ribbon m g)
    (h : ∀ x, Price p (difZ g x 1)) (α : K) {t : K} (ht : Price q t) :
    Price (p + 2*q) (lag ℓ g α t) := by
  let β := α+ℓ*t
  have hg' : Price (r+q) (β-α) := by rw [add_sub_cancel_left]; zprice [ht,hl]
  have hi : Price ((r+q)+(p+(r+q))) (∫ᶻ x in α..β, g x - g α) := by
    refine price_integralZ_finite (by rwa [boxZ_mass_k])
      ((hg.lifts.sub (.const _)).restrict _) (fun x hx => ?_)
    rw [boxZ_set_k] at hx
    obtain ⟨a,_,e⟩ := slope_witness (f' := fun a => difZ g a 1) hg.lifts
      (fun a => ((hg.hol a).atZ (.disc ..)).hasDifZ 1) x α
    rw [e]
    exact (h a).mul (hg'.of_abs_le (Set.abs_sub_left_of_mem_uIcc hx))
  rw [integralZ_sub, ← hg.primitive_sub, integralZ_const, boxZ_mass_k,
    smul_eq_mul, add_sub_cancel_left] at hi
  rw [lag, advance]
  have e : g α * t = (ℓ*t*g α)/ℓ := by rw [mul_assoc,mul_div_cancel_left₀ _ he,mul_comm]
  rw [e, ← sub_div]
  dsimp only [β] at hi
  zprice [hl,hi]

end

/-! ## Path widths -/

/-- Cost for glides in the proof. -/
abbrev glideCost (m : ℝ) := tick m 75

variable {x : Leaf} {k : Taper}

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

section

variable {u : K → Leaf} (hu : ∀ t ∈ delta, (u t).Mild r m ℓ) (h : Glides (glideCost m) u)
include hu h

theorem post_fixed (α : K) :
    Post.Move (fun t => (u t).post α) (tick m 70) := by
  have vr t ht := (hu t ht).carrier.valid.radius
  have e : tick m 70 < glideCost m := by price [l.active]
  have ha : LeafPath u := h.arc
  refine ⟨⟨ha.line, .const α, (ha.g α).div ha.line.2.2
      (fun t ht => (vr t ht).price) (vr _ zero_mem_delta).low⟩,
    fun t ht => (h.frame t ht).high e,
    fun t ht => (h.time t ht).high e, fun t ht => (h.rad t ht).high e,
    fun t _ => ?_, fun t ht => ?_⟩
  · change High _ (α-α); rw [sub_self]; zprice []
  · show High _ ((u t).g α / (u t).L.β - (u 0).g α / (u 0).L.β)
    have hp : Price _ ((u t).g α - (u 0).g α) := h.slope t ht α
    have hb := vr 0 zero_mem_delta
    have low := (hu 0 zero_mem_delta).carrier.freq α
    have d {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
        a/b - c/d = ((a-c)-(b-d)*(c/d))/b := by
      field_simp
      ring
    rw [d (vr t ht).ne_zero hb.ne_zero]
    zprice [hp, h.rad t ht, hb, vr t ht, low.price, l.active]

variable [RibbonTheory]

theorem arc_chirp_fixed (α : K) {s : K} (hs : Price (-(awning m)) s) :
    Arc (fun t => chirp ℓ (u t).g α s) := by
  have ha : LeafPath u := h.arc
  have rib t ht := (hu t ht).carrier.ribbon
  simp only [chirp_eq]
  refine Arc.phase ?_ ?_
  · have p := arc_primitive rib ha.g
    simp only [lag, advance, div_eq_mul_inv]
    exact .mul (.sub (.mul (.sub (p _) (p _)) (.const _)) (.mul (ha.g _) (.const _))) (.const _)
  · intro t ht
    rw [← lag_sub]
    exact (lag_price l.pos.ne' l.price ((rib t ht).sub (rib _ zero_mem_delta))
      (h.lip t ht) α hs).mono (by price [l.active])

theorem arc_tile_fixed (α : K) (hk : Band (awning m) k) :
    Arc (fun t => (u t).tile ℓ α k) := by
  have ha : LeafPath u := h.arc
  rintro ⟨s,y⟩
  simp only [Leaf.tile]
  by_cases hn : k s = 0
  · simp only [hn,zero_mul]; exact .const _
  exact ((Arc.const _).mul (l.arc_chirp_fixed hu h α (hk.support _ hn))).mul (ha.u _ _)

end

end Spool

/-! ## Window widths -/

structure Shade (m : ℝ) (k : Taper) : Prop where
  band : Band (awning m) k
  price : Price (-(awning m)) k

abbrev wide (m : ℝ) := tent (awning m)
abbrev dartB (m : ℝ) (ℓ : K) (x : Leaf) := dart ℓ x (wide m)

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

theorem thin : Shade m thread :=
  have h : 0 ≤ awning m := by price [l.active]
  ⟨thread_band.mono h h,fun _ => (thread_price _).mono (neg_nonpos.mpr h)⟩

theorem broad : Shade m (wide m) :=
  ⟨tent_band (by price [l.active]),tent_price _⟩

section

variable (hx : x.Mild r m ℓ) (hk : Shade m k)
include hx hk

theorem slot_law : Leaf.SlotLaw (awning m) ℓ x k :=
  l.slot hx hk.band (by price [l.active]) (by price [l.active])

theorem mild_dart (α : K) : (dart ℓ x k α).Mild (bigW m) :=
  have hz : 100*awning m ≤ bigW m := by price [l.active]
  ⟨(hx.post α).mono (by price [l.active]),((l.slot_law hx hk).band_tile α).mono hz hz⟩

omit [Rack] hx in
theorem paid_tile {α c : K} (h : Tender m ℓ x.U α c) :
    Price (-(tick m 25)) (c • x.tile ℓ α k) := by
  rintro ⟨t,y⟩
  show Price _ (c • (k t * chirp ℓ x.g α t * x.U (α+ℓ*t) y))
  rw [← mul_smul_comm]
  by_cases hn : k t = 0
  · rw [hn,zero_mul,zero_mul]; zprice []
  have hu : Price _ (c • x.U (α+ℓ*t) y) :=
    h.bound t ((hk.band.support t hn).mono (by price [l.active])) y
  zprice [hu,chirp_price ℓ x.g α t,hk.price t,l.active]

theorem paid_dart {α c : K} (h : Tender m ℓ x.U α c) :
    Paid (bigW m) (dart ℓ x k α) c :=
  ⟨l.mild_dart hx hk α,(l.paid_tile hk h).mono (by price [l.active])⟩

end

theorem pull_dart [RibbonTheory] {u : K → Leaf}
    (hu : ∀ t ∈ delta, (u t).Mild r m ℓ)
    (h : Glides (glideCost m) u) (hk : Shade m k) (α : K) :
    Pull (bigW m) (fun t => dart ℓ (u t) k α) where
  mild t ht := l.mild_dart (hu t ht) hk _
  post := move_mono (l.post_fixed hu h _) (by price [l.active])
  tile := l.arc_tile_fixed hu h _ hk.band
  hel := (show LeafPath u from h.arc).hel

end Spool

/-! ## The coarse center -/

/-- Stamp balance and common ruling, for the coarse-sector interaction. -/
structure Tie (x y z w : Leaf) : Prop where
  same_y : x.L = y.L
  same_z : x.L = z.L
  same_w : x.L = w.L
  balance : x.g + y.g = z.g + w.g

def coarsePoint (r m : ℝ) (ℓ : K) (x y z w : Leaf) (α : K) : KC :=
  rope r m ℓ (dartN ℓ x α) (dartB m ℓ y α) (dartB m ℓ z α) (dartB m ℓ w α)

variable {y z w : Leaf}

theorem Tie.tune (h : Tie x y z w) (α : K) :
    x.f α + y.f α = z.f α + w.f α := by
  rw [Leaf.f,Leaf.f,Leaf.f,Leaf.f,← h.same_y,← h.same_z,← h.same_w,← add_div,← add_div]
  exact congrArg (· / _) (congrFun h.balance α)

private theorem stamp_balance (ℓ : K) (h : Tie x y z w) (α : K) :
    (stamp ℓ x.g α * conj (stamp ℓ z.g α)) *
      (stamp ℓ y.g α * conj (stamp ℓ w.g α)) = 1 := by
  have e : stamp ℓ x.g α * stamp ℓ y.g α = stamp ℓ z.g α * stamp ℓ w.g α := by
    rw [← Pi.mul_apply, ← stamp_add, h.balance, stamp_add, Pi.mul_apply]
  rw [mul_mul_mul_comm,e,mul_comm,mul_mul_mul_comm,conj_stamp_mul_self,conj_stamp_mul_self,
    one_mul]

theorem tie_scatter (h : Scatter r m ℓ x y z w) : Tie x y z w :=
  ⟨h.y_line.symm,h.z_line.symm,h.w_line.symm,h.stamp_balance⟩

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

section
variable (hx : x.Mild r m ℓ) (hy : y.Mild r m ℓ) (hz : z.Mild r m ℓ)
  (hw : w.Mild r m ℓ)
include hx hy hz hw

theorem unstrip {A : Form} (g : BoxCore A) {ky kz kw : Taper}
    (hk : Shade m k) (hky : Shade m ky) (hkz : Shade m kz) (hkw : Shade m kw)
    {α β γ δ : K}
    (e : stamp ℓ x.g α * conj (stamp ℓ z.g γ) *
      (stamp ℓ y.g β * conj (stamp ℓ w.g δ)) = 1) :
    A (strip ℓ x k α) (strip ℓ y ky β) (strip ℓ z kz γ) (strip ℓ w kw δ) =
      dotFour A ℓ (dart ℓ x k α) (dart ℓ y ky β) (dart ℓ z kz γ) (dart ℓ w kw δ) :=
  (pull_four g (l.big (l.mild_dart hx hk α)) (l.big (l.mild_dart hy hky β))
    (l.big (l.mild_dart hz hkz γ)) (l.big (l.mild_dart hw hkw δ)) _ _ _ _).trans (by
      rw [e,one_mul]; rfl)

variable (h : Tie x y z w)
include h

theorem coarsePoint_eq (α : K) :
    coarsePoint r m ℓ x y z w α =
      fan ℓ • coarse r m (stripN ℓ x α) (stripB m ℓ y α)
        (stripB m ℓ z α) (stripB m ℓ w α) :=
  congrArg (fan ℓ • ·) (l.unstrip hx hy hz hw (boxCore_coarse ..)
    l.thin l.broad l.broad l.broad (stamp_balance ℓ h α)).symm

theorem coarsePoint_lifts : Lifts (coarsePoint r m ℓ x y z w) := by
  rw [funext (l.coarsePoint_eq hx hy hz hw h)]
  exact (LiftsOn.const _).smul (lifts_form (boxCore_coarse ..)
    ((l.window hx).narrow _) ((l.window hy).broad _) ((l.window hz).broad _)
    ((l.window hw).broad _))

theorem integrate_coarse :
    cell (coarse r m) ℓ x y z w =
      integralZ circleZ (coarsePoint r m ℓ x y z w) := by
  have G : x.L.With x.L := ⟨rfl,.inl rfl⟩
  rw [l.coarse_cell hx hy hz hw (twin_of_pair G hx.carrier.valid) (.inl rfl)
    (.inl h.same_y.symm) (.inl h.same_z.symm) (.inl h.same_w.symm)]
  rw [funext (l.coarsePoint_eq hx hy hz hw h),integralZ_smul]
  rfl

end

/-! ## Scatter (with positive width) -/

theorem scatter_entry (h : Scatter r m ℓ x y z w) :
    Fabric.through.entry ℓ x y z w = 0 ∧
    Fabric.flat.entry ℓ x y z w =
      integralZ circleZ (coarsePoint r m ℓ x y z w) := by
  have hx := h.xEasy.toMild
  have hy := h.yEasy.toMild
  have hz := h.zEasy.toMild
  have hw := h.wEasy.toMild
  have zero := l.no_fine hx hy hz hw (by rw [h.z_line])
    (by rw [h.y_line,h.w_line]) h.gap
  rw [entry_split ℓ r m, zero, zero_add]
  exact ⟨zero .through, l.integrate_coarse hx hy hz hw (tie_scatter h)⟩

theorem scatter (h : Scatter r m ℓ x y z w) (f : Fabric) :
    Save r (4*r - tick m 39)
      (Pinched r m x.U ∨ Pinched r m y.U ∨ Pinched r m z.U ∨ Pinched r m w.U)
      (f.entry ℓ x y z w) := by
  cases f with
  | through =>
    rw [(l.scatter_entry h).1]
    exact ⟨by zprice [], fun _ => by zprice []⟩
  | flat =>
    let F (s : Spin) := coarsePoint r m ℓ x y z w s.1
    rw [(l.scatter_entry h).2, ← show avg F =
      integralZ circleZ (coarsePoint r m ℓ x y z w) by simp only [avg,F,circleZ_const]]
    have g := tie_scatter h
    have hx := h.xEasy.toMild
    have hy := h.yEasy.toMild
    have hz := h.zEasy.toMild
    have hw := h.wEasy.toMild
    have hf : Lifts F := LiftsOn.id.fst.post (l.coarsePoint_lifts hx hy hz hw g)
    have lx := l.loan h.xEasy.amp (.inl rfl)
    have ly := l.loan h.yEasy.amp (.inl rfl)
    have lz := l.loan h.zEasy.amp (.inl rfl)
    have lw := l.loan h.wEasy.amp (.inl rfl)
    refine (((lx.mul lz).mul (ly.mul lw)).save l Hot.one hf ?_).mono le_rfl ?_
    · rintro ⟨α,_⟩ k ⟨_,_,⟨a,c,ta,tc,rfl⟩,⟨b,d,tb,td,rfl⟩,rfl⟩
      have gap : Low (bigW m) (x.f α-z.f α) := (h.gap α).mono (by price [l.active])
      have s := l.rope_paid (by
        exact ⟨⟨g.same_y,rfl⟩,⟨g.same_z,rfl⟩,
          ⟨g.same_w,rfl⟩⟩)
        (l.paid_dart hx l.thin ta) (l.paid_dart hy l.broad tb)
        (l.paid_dart hz l.broad tc) (l.paid_dart hw l.broad td)
      rw [inv_one,one_smul]
      exact (s.2 (.inr (.inr gap))).mono (by price [])
    · rintro (p|p|p|p)
      exacts [.inl (.inl p),.inr (.inl p),.inl (.inr p),.inr (.inr p)]

theorem arc_scatter [RibbonTheory] {u v s t : K → Leaf}
    (h : ∀ a ∈ delta, Scatter r m ℓ (u a) (v a) (s a) (t a))
    (gu : Glides (glideCost m) u) (gv : Glides (glideCost m) v)
    (gs : Glides (glideCost m) s) (gt : Glides (glideCost m) t)
    (f : Fabric) :
    Arc (fun a => f.entry ℓ (u a) (v a) (s a) (t a)) := by
  cases f with
  | through => exact (Arc.const 0).congr fun _ ha => (l.scatter_entry (h _ ha)).1.symm
  | flat =>
    have g a ha := tie_scatter (h a ha)
    have hu a ha := (h a ha).xEasy.toMild
    have hv a ha := (h a ha).yEasy.toMild
    have hs a ha := (h a ha).zEasy.toMild
    have ht a ha := (h a ha).wEasy.toMild
    refine (arc_integralZ_finite ?_ (fun a ha => (l.coarsePoint_lifts
      (hu a ha) (hv a ha) (hs a ha) (ht a ha) (g a ha)).restrict _)).congr
      fun _ ha => (l.scatter_entry (h _ ha)).2.symm
    intro α _
    refine l.arc_rope (l.pull_dart hu gu l.thin α) (l.pull_dart hv gv l.broad α)
      (l.pull_dart hs gs l.broad α) (l.pull_dart ht gt l.broad α) ?_ ?_
    · intro a ha
      have e := g a ha
      exact ⟨⟨⟨e.same_y,rfl⟩,⟨e.same_z,rfl⟩,⟨e.same_w,rfl⟩⟩,e.tune _⟩
    · exact .inl (((h _ zero_mem_delta).gap α).mono (by price [l.active]))

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
