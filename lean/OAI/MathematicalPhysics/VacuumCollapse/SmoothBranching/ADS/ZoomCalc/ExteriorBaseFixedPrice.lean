module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Fixed points by price contraction

* `fixedZ f S`: generic choice of a fixed point in a prescribed set
  (if it exists).
* `BasinZ f S`: hypotheses of Banach's fixed point theorem in prices.
  Applies also to function spaces, including cases where the structure
  or pricing is relevant only for differences in the set.
* `arc_fixedZ`: analytic dependence (price contraction case).
* Gain in prices by testing on lines, often reducing the contraction
  check to simple price bookkeeping on values.

Here we don't need raw representatives. Likewise this doesn't require
order or size estimates on any representatives, or uniformity of the
rates of convergence across parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Filter Function Set

variable {A B : Type}

section Fixed

variable [Zero A] {f : A → A} {S : Set A}

open Classical in
/-- Choose a fixed point of `f` in `S` if possible, and zero otherwise.
No uniqueness is needed to use this choice; in practice we often prove
existence and uniqueness together. -/
def fixedZ (f : A → A) (S : Set A) : A :=
  if h : ∃ x ∈ S, f x = x then h.choose else 0

theorem fixedZ_spec (h : ∃ x ∈ S, f x = x) :
    fixedZ f S ∈ S ∧ f (fixedZ f S) = fixedZ f S := by
  rw [fixedZ, dite_eq_left h]
  exact h.choose_spec

theorem fixedZ_fallback (h : ¬∃ x ∈ S, f x = x) :
    fixedZ f S = 0 := by
  rw [fixedZ, dite_eq_right h]

theorem fixedZ_eq {x : A} (hx : x ∈ S) (he : f x = x)
    (hu : ∀ y ∈ S, f y = y → y = x) : fixedZ f S = x :=
  let h := fixedZ_spec ⟨x, hx, he⟩
  hu _ h.1 h.2

end Fixed

/-! ## Complete sets -/

/-- Sequential completeness in prices. -/
@[expose] def CompleteZ [Sub A] [Prices A] (S : Set A) : Prop :=
  ∀ ⦃s : ℕ → A⦄, (∀ n, s n ∈ S) → PriceCauchy s → ∃ x ∈ S, Convs s x

namespace CompleteZ

variable [Prices A] {S T : Set A}

section
variable [Sub A]

theorem univ [PriceComplete A] : CompleteZ (univ : Set A) :=
  fun _ _ h =>
    let ⟨x, hx⟩ := h.complete
    ⟨x, trivial, hx⟩

theorem of_subset (h : CompleteZ S) (hs : T ⊆ S)
    (hc : ∀ ⦃s x⦄, (∀ n, s n ∈ T) → Convs s x → x ∈ S → x ∈ T) : CompleteZ T :=
  fun _ hm g =>
    let ⟨x, hx, h⟩ := h (fun n => hs (hm n)) g
    ⟨x, hc hm h hx, h⟩

theorem of_closed [PriceComplete A] (hc : ∀ ⦃s x⦄, (∀ n, s n ∈ S) → Convs s x → x ∈ S) :
    CompleteZ S :=
  univ.of_subset (subset_univ _) fun _ _ hm h _ => hc hm h

end

variable [AddCommGroup A] [PriceGroup A]

theorem closed (h : CompleteZ S) {s : ℕ → A} {x}
    (hm : ∀ n, s n ∈ S) (g : Convs s x) : x ∈ S :=
  let ⟨_, hx, h⟩ := h hm g.cauchy
  h.uniq g ▸ hx

theorem inter (h : CompleteZ S) (g : CompleteZ T) : CompleteZ (S ∩ T) :=
  h.of_subset inter_subset_left fun _ _ hm c hx => ⟨hx, g.closed (fun n => (hm n).2) c⟩

variable [PriceComplete A]

theorem price (p : ℝ) : CompleteZ {x : A | Price p x} :=
  of_closed fun _ _ hm h => h.price (Eventually.of_forall hm)

theorem price_sub (p : ℝ) (x : A) : CompleteZ {y | Price p (y - x)} :=
  of_closed fun _ _ hm h => h.sub_price (Eventually.of_forall hm)

theorem disc (p : ℝ) (x : A) : CompleteZ (disc p x) :=
  of_closed fun _ _ hm h =>
    let ⟨n, hn⟩ := (h.limZ.high p).exists
    hn.sub_symm.sub_trans (hm n)

end CompleteZ

/-! ## Price Lipschitz constants -/

/-- On the given set, improves all prices of differences by `d`.
Allows also negative `d`. -/
@[expose] def PriceLip [Sub A] [Sub B] [Prices A] [Prices B]
    (d : ℝ) (f : A → B) (S : Set A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p, Price p (x - y) → Price (p + d) (f x - f y)

variable {S : Set A} {d p q : ℝ} {x y : A}

namespace PriceLip

section
variable [Sub A] [Sub B] [Prices A] [Prices B] {f : A → B}

theorem price (h : PriceLip d f S) (hx : x ∈ S) (hy : y ∈ S)
    (hp : Price p (x-y)) : Price (p+d) (f x - f y) := h x hx y hy p hp

theorem high (h : PriceLip d f S) (hx : x ∈ S) (hy : y ∈ S)
    (hp : High p (x-y)) : High (p+d) (f x - f y) :=
  let ⟨_, _, hp⟩ := hp
  (h.price hx hy hp).high (by gcongr)

theorem mono (h : PriceLip d f S) {T : Set A} (hT : T ⊆ S) : PriceLip d f T :=
  fun x hx y hy => h x (hT hx) y (hT hy)

theorem weaken (h : PriceLip d f S) {d' : ℝ} (hd : d' ≤ d) : PriceLip d' f S :=
  fun _ hx _ hy _ hp => (h.price hx hy hp).mono (by gcongr)

theorem congr (h : PriceLip d f S) {g} (he : EqOn f g S) : PriceLip d g S :=
  fun _ hx _ hy _ hp => he hx ▸ he hy ▸ h.price hx hy hp

theorem comp {C : Type} [Sub C] [Prices C] {d'} {g : B → C} {T}
    (hg : PriceLip d' g T) (hf : PriceLip d f S) (hm : MapsTo f S T) :
    PriceLip (d+d') (fun x => g (f x)) S :=
  fun _ hx _ hy _ hp => by
    rw [← add_assoc]
    exact hg.price (hm hx) (hm hy) (hf.price hx hy hp)

theorem convs (h : PriceLip d f S) {s : ℕ → A} (hm : ∀ n, s n ∈ S)
    (hx : x ∈ S) (hc : Convs s x) : Convs (fun n => f (s n)) (f x) :=
  fun p => (hc (p-d)).mono fun n hp => (sub_add_cancel p d) ▸ h.price (hm n) hx hp

theorem iterate {f : A → A} (h : PriceLip d f S) (hm : MapsTo f S S) (n : ℕ) :
    PriceLip (n*d) (f^[n]) S := by
  induction n with
  | zero =>
    intro x _ y _ p hp
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact hp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, iterate_succ']
    exact h.comp ih (hm.iterate n)

theorem pi {ι : Type} {C : ι → Type} [∀ i, Sub (C i)] [∀ i, Prices (C i)]
    {f : A → ∀ i, C i} (h : ∀ i, PriceLip d (fun x => f x i) S) :
    PriceLip d f S :=
  fun _ hx _ hy _ hp i => (h i).price hx hy hp

end

variable [AddCommGroup A] [Prices A] [PriceGroup A] {f : A → A}

theorem mapsTo_disc (h : PriceLip d f (disc p x)) (hd : 0 ≤ d) (hx : f x ∈ disc p x) :
    MapsTo f (disc p x) (disc p x) :=
  fun _ hy => disc_subset hx ((h.high hy mem_disc_self hy).mono (le_add_of_nonneg_right hd))

theorem mapsTo_price_sub (h : PriceLip d f {y | Price p (y-x)}) (hd : 0 ≤ d)
    (hx : Price p (f x - x)) : MapsTo f {y | Price p (y-x)} {y | Price p (y-x)} := by
  have hx' : Price p (x-x) := by simp
  exact fun _ hy =>
    ((h.price hy hx' hy).mono (le_add_of_nonneg_right hd)).sub_trans hx

/-- The residual is an isometry for prices, on pairs with finite price. -/
theorem price_iff (h : PriceLip d f S) (hd : 0 < d)
    (hx : x ∈ S) (hy : y ∈ S) (hb : ∃ q, Price q (x-y)) :
    Price p (x-y) ↔ Price p ((f x - x) - (f y - y)) := by
  rw [sub_sub_sub_comm]
  by_cases he : x = y
  · simp [he]
  obtain ⟨_, hlo⟩ := exists_low (sub_ne_zero.mpr he)
  obtain ⟨_, hb⟩ := hb
  obtain ⟨q, hq⟩ := between hb hlo
  have e := (hq.sub ((h.price hx hy hq.price).high (lt_add_of_pos_right q hd))).neg
  rw [neg_sub] at e
  rw [hq.price_iff, e.price_iff]

end PriceLip

/-! ## Price contraction -/

/-- A basin of contraction.

The finiteness assumption excludes different components at infinite price-distance.
In particular, this causes no restriction for finite `Cart` shapes. -/
structure BasinZ [Sub A] [Prices A] (f : A → A) (S : Set A) : Prop where
  nonempty : S.Nonempty
  complete : CompleteZ S
  finite : ∀ x ∈ S, ∀ y ∈ S, ∃ p, Price p (x-y)
  mapsTo : MapsTo f S S
  contraction : ∃ d, 0 < d ∧ PriceLip d f S

theorem priceCauchy_of_succ [AddCommGroup A] [Prices A] [PriceGroup A] {s : ℕ → A}
    (h : ∀ p, ∀ᶠ n in atTop, Price p (s (n+1) - s n)) : PriceCauchy s := by
  intro p
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h p)
  have g (m) (hm : n ≤ m) : Price p (s m - s n) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m h ih => exact (hn m h).sub_trans ih
  exact ⟨n, fun _ i _ j => (g _ i).sub_trans (g _ j).sub_symm⟩

namespace BasinZ

variable [AddCommGroup A] [Prices A] [PriceGroup A] {f : A → A}

theorem price_iff (h : BasinZ f S) (hx : x ∈ S) (hy : y ∈ S) :
    Price p (x-y) ↔ Price p ((f x - x) - (f y - y)) :=
  let ⟨_, hd, hl⟩ := h.contraction
  hl.price_iff hd hx hy (h.finite x hx y hy)

theorem uniq (h : BasinZ f S) (hx : x ∈ S) (hy : y ∈ S)
    (ex : f x = x) (ey : f y = y) : x = y :=
  eq_of_price fun _ => (h.price_iff hx hy).mpr (by simp [ex, ey])

theorem eq (h : BasinZ f S) (hx : x ∈ S) (ex : f x = x) : fixedZ f S = x :=
  fixedZ_eq hx ex fun _ hy ey => h.uniq hy hx ey ex

theorem convs_exists (h : BasinZ f S) (hx : x ∈ S) :
    ∃ y ∈ S, f y = y ∧ Convs (fun n => f^[n] x) y := by
  obtain ⟨d, hd, hl⟩ := h.contraction
  have hc : PriceCauchy (fun n => f^[n] x) := by
    obtain ⟨p, hp⟩ := h.finite _ (h.mapsTo hx) _ hx
    apply priceCauchy_of_succ
    intro q
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((q-p)/d))] with n hn
    exact ((hl.iterate h.mapsTo n).price (h.mapsTo hx) hx hp).mono
      (sub_le_iff_le_add'.mp ((div_le_iff₀ hd).mp hn))
  have hm (n) : f^[n] x ∈ S := h.mapsTo.iterate n hx
  obtain ⟨y, hy, hc⟩ := h.complete hm hc
  refine ⟨y, hy, (hl.convs hm hy hc).uniq ?_, hc⟩
  simpa only [iterate_succ_apply'] using (hc.limZ.comp (tendsto_add_atTop_nat 1)).convs

theorem convs (h : BasinZ f S) (hx : x ∈ S) :
    Convs (fun n => f^[n] x) (fixedZ f S) :=
  let ⟨_, hy, ey, hc⟩ := h.convs_exists hx
  (h.eq hy ey).symm ▸ hc

theorem spec (h : BasinZ f S) : fixedZ f S ∈ S ∧ f (fixedZ f S) = fixedZ f S :=
  let ⟨_, hx⟩ := h.nonempty
  let ⟨_, hy, ey, _⟩ := h.convs_exists hx
  fixedZ_spec ⟨_, hy, ey⟩

theorem mem (h : BasinZ f S) : fixedZ f S ∈ S := h.spec.1

theorem fixed (h : BasinZ f S) : f (fixedZ f S) = fixedZ f S := h.spec.2

theorem existsUnique (h : BasinZ f S) : ∃! x, x ∈ S ∧ f x = x :=
  ⟨_, h.spec, fun _ hx => (h.eq hx.1 hx.2).symm⟩

theorem price_fixed_iff (h : BasinZ f S) (hx : x ∈ S) :
    Price p (fixedZ f S - x) ↔ Price p (f x - x) := by
  rw [h.price_iff h.mem hx, h.fixed, sub_self, zero_sub, price_neg_iff]

theorem high_fixed_iff (h : BasinZ f S) (hx : x ∈ S) :
    High p (fixedZ f S - x) ↔ High p (f x - x) := by
  simp only [High, h.price_fixed_iff hx]

theorem price_iterate (h : BasinZ f S) (hl : PriceLip d f S) (hx : x ∈ S)
    (hp : Price p (f x - x)) (n : ℕ) :
    Price (p + n*d) (fixedZ f S - f^[n] x) := by
  have g := (hl.iterate h.mapsTo n).price h.mem hx ((h.price_fixed_iff hx).mpr hp)
  rwa [(IsFixedPt.iterate h.fixed n).eq] at g

omit [PriceGroup A] in
theorem subset (h : BasinZ f S) {T} (hs : T ⊆ S) (hn : T.Nonempty)
    (hc : CompleteZ T) (hm : MapsTo f T T) : BasinZ f T :=
  let ⟨_, hd, hl⟩ := h.contraction
  ⟨hn, hc, fun _ hx _ hy => h.finite _ (hs hx) _ (hs hy), hm, _, hd, hl.mono hs⟩

theorem eq_of_subset (h : BasinZ f S) {T} (g : BasinZ f T) (hs : T ⊆ S) :
    fixedZ f S = fixedZ f T :=
  h.eq (hs g.mem) g.fixed

variable [PriceComplete A]

theorem of_disc (hl : PriceLip d f (disc p x)) (hd : 0 < d)
    (hx : f x ∈ disc p x) : BasinZ f (disc p x) :=
  ⟨⟨x, mem_disc_self⟩, .disc p x,
   fun _ hy _ hz => ⟨p, ((mem_disc.mp hy).sub_trans (mem_disc.mp hz).sub_symm).price⟩,
   hl.mapsTo_disc hd.le hx, _, hd, hl⟩

theorem of_price_sub (hl : PriceLip d f {y | Price p (y-x)}) (hd : 0 < d)
    (hx : Price p (f x - x)) : BasinZ f {y | Price p (y-x)} :=
  ⟨⟨x, by simp⟩, .price_sub p x,
   fun _ hy _ hz => ⟨p, Price.sub_trans hy (Price.sub_symm hz)⟩,
   hl.mapsTo_price_sub hd.le hx, _, hd, hl⟩

end BasinZ

/-! ## Parameter dependence -/

/-- Induction with parameters restricted to `U`. -/
theorem fixedZ_induction [AddCommGroup A] [Prices A] [PriceGroup A]
    {I : Type*} {U : Set I} {f : I → A → A} {S : I → Set A}
    (h : ∀ i ∈ U, BasinZ (f i) (S i))
    (P : (I → A) → Prop)
    (seed : ∃ x, P x ∧ ∀ i ∈ U, x i ∈ S i)
    (step : ∀ x, P x → (∀ i ∈ U, x i ∈ S i) → P (fun i => f i (x i)))
    (lim : ∀ (s : ℕ → I → A) y, (∀ n, P (s n)) → (∀ n i, i ∈ U → s n i ∈ S i) →
      (∀ i ∈ U, Convs (fun n => s n i) (y i)) → P y) :
    P (fun i => fixedZ (f i) (S i)) := by
  obtain ⟨x, hx, hm⟩ := seed
  have hm' (n i) (hi : i ∈ U) : (f i)^[n] (x i) ∈ S i :=
    (h i hi).mapsTo.iterate n (hm i hi)
  refine lim (fun n i => (f i)^[n] (x i)) _ ?_ hm' (fun i hi => (h i hi).convs (hm i hi))
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact step _ ih (hm' n)

variable [Zoom]

/-- Closure under pointwise limits on the delta set. -/
class ArcLimitZ (A : Type) [Sub A] [Prices A] [Arcs A] : Prop where
  arc {s : ℕ → K → A} {f : K → A} : (∀ n, Arc (s n)) →
    (∀ t ∈ delta, Convs (fun n => s n t) (f t)) → Arc f

instance (priority := 5) [ArcTheory]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] : ArcLimitZ A where
  arc := arc_of_convs

instance [Sub A] [Prices A] [Arcs A] [ArcLimitZ A]
    [Sub B] [Prices B] [Arcs B] [ArcLimitZ B] : ArcLimitZ (A × B) where
  arc hs h :=
    ⟨ArcLimitZ.arc (fun n => (hs n).fst) fun t ht p => (h t ht p).mono fun _ hp => hp.1,
     ArcLimitZ.arc (fun n => (hs n).snd) fun t ht p => (h t ht p).mono fun _ hp => hp.2⟩

instance {ι : Type} {C : ι → Type} [∀ i, Sub (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] [∀ i, ArcLimitZ (C i)] : ArcLimitZ (∀ i, C i) where
  arc hs h i := ArcLimitZ.arc (fun n => (hs n).apply i)
    fun t ht p => (h t ht p).mono fun _ hp => hp i

section Param

variable [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A] [ArcLimitZ A]

/-- If the basin and map vary along arcs (in the sense of `seed`, `step`),
so does the fixed point. -/
theorem arc_fixedZ {f : K → A → A} {S : K → Set A}
    (h : ∀ t ∈ delta, BasinZ (f t) (S t))
    (seed : ∃ x, Arc x ∧ ∀ t ∈ delta, x t ∈ S t)
    (step : ∀ x, Arc x → (∀ t ∈ delta, x t ∈ S t) → Arc (fun t => f t (x t))) :
    Arc (fun t => fixedZ (f t) (S t)) :=
  fixedZ_induction h Arc seed step fun _ _ hs _ => ArcLimitZ.arc hs

theorem hol_fixedZ [Arcs B] {f : B → A → A} {S : B → Set A} {U : Set B}
    (h : ∀ i ∈ U, BasinZ (f i) (S i))
    (seed : ∃ x, Hol x U ∧ ∀ i ∈ U, x i ∈ S i)
    (hf : Hol (fun z : B × A => f z.1 z.2) {z | z.1 ∈ U ∧ z.2 ∈ S z.1}) :
    Hol (fun i => fixedZ (f i) (S i)) U := by
  obtain ⟨x, hx, hx'⟩ := seed
  intro g hg hm
  exact arc_fixedZ (fun _ ht => h _ (hm ht))
    ⟨_, hx hg hm, fun _ ht => hx' _ (hm ht)⟩
    (fun _ hy hy' => hf (hg.pair hy) fun _ ht => ⟨hm ht, hy' _ ht⟩)

/-- Constant domain case. -/
theorem hol_fixedZ_prod [Arcs B] {f : B → A → A} {U : Set B}
    (h : ∀ i ∈ U, BasinZ (f i) S)
    (hf : Hol (fun z : B × A => f z.1 z.2) (U ×ˢ S)) :
    Hol (fun i => fixedZ (f i) S) U := by
  intro g hg hm
  obtain ⟨x, hx⟩ := (h _ (hm zero_mem_delta)).nonempty
  exact hol_fixedZ h ⟨_, .const x, fun _ _ => hx⟩ hf hg hm

end Param

/-! ## Analytic criterion for Lipschitz constants -/

variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A]

section

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {r : ℝ}

/-- Lines in the domain obtained by scaling up a difference. If the values
have a price bound, and are analytic along each such line, then the values
satisfy the corresponding Lipschitz estimate. -/
theorem priceLip_of_line (hp : ∀ x ∈ S, Price p (f x))
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ s : ℝ, 0 < s → Price (r+s) (x-y) →
      (∀ t ∈ delta, y + t • mon (-s) • (x-y) ∈ S) ∧
      Arc (fun t => f (y + t • mon (-s) • (x-y)))) :
    PriceLip (p-r) f S := by
  intro x hx y hy q hq
  rw [← add_sub_assoc, add_comm q, add_sub_assoc]
  rcases le_or_gt (q-r) 0 with hs|hs
  · exact ((hp _ hx).sub (hp _ hy)).mono (add_le_of_nonpos_right hs)
  obtain ⟨hm, ha⟩ := hl x hx y hy (q-r) hs (by rwa [add_sub_cancel])
  have h := ha.price_sub (fun _ ht => hp _ (hm _ ht)) ((Price.mon (q-r)).high hs)
    zero_mem_delta (q := q-r) (by rw [sub_zero]; exact .mon _)
  rwa [zero_smul, add_zero, mon_neg, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] at h

variable [Arcs A] [Cart A]

theorem Hol.priceLip_disc (hf : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y)) :
    PriceLip (p-r) f (disc r x) :=
  fun _ hy _ hz q hq => by
    rw [← add_sub_assoc, add_comm q]
    exact hf.price_sub_disc hp hy hz hq

theorem Hol.priceLip_disc_sub (hf : Hol f (disc r x)) {c}
    (hp : ∀ y ∈ disc r x, Price p (f y - c)) :
    PriceLip (p-r) f (disc r x) :=
  fun _ hy _ hz _ hq => by
    simpa only [sub_sub_sub_cancel_right] using
      ((hf.sub (.const c)).priceLip_disc hp).price hy hz hq

end

/-- Gain in the bound on images gives contractivity by analyticity. -/
theorem BasinZ.of_hol [Arcs A] [Cart A] {f : A → A} {r : ℝ}
    (hf : Hol f (disc r x)) (hp : ∀ y ∈ disc r x, Price p (f y - x)) (hr : r < p) :
    BasinZ f (disc r x) :=
  .of_disc (hf.priceLip_disc_sub hp) (sub_pos.mpr hr) ((hp x mem_disc_self).high hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
