module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Analytic dependence from an implicit estimate

For a contraction making gains in price, analytic dependence follows
by iteration (see `arc_fixedZ`). Sometimes, though, there is **no** such
gain. Here we give a direct method for obtaining analytic dependence once
an appropriate stability estimate is available.

We state the argument in some generality (`ArcImplicitZ`), as it applies
also to solutions taking values in a function space. See `arc_implicit`
for an easy corollary.

Suppose we are solving some equations (parameter `t` in `delta`), we have
the solution `x`, and want to show that it's an arc. We have some class of
trial arcs, on which the residuals (quantities that would be zero for a
solution) are arcs, and small residuals imply closeness to `x` in the price
sense. The idea is a Newton **interpolation**, not necessarily a Newton
iteration for the equations:

* Start with a trial arc that agrees with `x` at zero.
* If it agrees with `x` at a finite set of nodes, each residual is small at
  any new node, gaining the price of the product of the differences with
  the old nodes, by a Schwarz lemma.
* So the same product controls the difference to `x`. Thus we can make an
  interpolation correction within the trial class.
* Using many nodes, the trial arcs approximate `x` arbitrarily closely.

No compactness or raw representatives needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Set Filter

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

/-! ## Multiple zeros -/

namespace Arc

variable [ArcTheory] [Cart A] {f : K → A} {p : ℝ} {s : Finset K}

/-- Factor off linear factors without losing price. -/
theorem exists_factor_finset (hf : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (hs : ∀ u ∈ s, u ∈ delta) (hz : ∀ u ∈ s, f u = 0) :
    ∃ g, Arc g ∧ (∀ t ∈ delta, Price p (g t)) ∧ ∀ t, f t = (∏ u ∈ s, (t-u)) • g t := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, hp, fun _ => by rw [Finset.prod_empty, one_smul]⟩
  | @insert a s ha ih =>
    have had := mem_delta.mp (hs a (Finset.mem_insert_self ..))
    -- Factor at a using shiftZ after translation.
    let F (t) := f (t+a)
    let b (t) := shiftZ F (t-a)
    have hb (t) : f t = (t-a) • b t := by
      unfold b
      rw [smul_shiftZ]
      simp only [F, sub_add_cancel, zero_add, hz a (Finset.mem_insert_self ..), sub_zero]
    have plus : MapsTo (fun t => t+a) delta delta := fun _ ht => (mem_delta.mp ht).add had
    have minus : MapsTo (fun t => t-a) delta delta := fun _ ht => (mem_delta.mp ht).sub had
    have hF : Arc F := hf.comp (.add .id (.const _)) plus
    have hb' : Arc b := hF.shift.comp (.sub .id (.const _)) minus
    have bp : ∀ t ∈ delta, Price p (b t) :=
      fun _ ht => hF.price_shift (fun _ ht => hp _ (plus ht)) _ (minus ht)
    have bz : ∀ u ∈ s, b u = 0 := by
      intro u hu
      have e := hz u (Finset.mem_insert_of_mem hu)
      rw [hb, smul_eq_zero] at e
      exact e.resolve_left fun he => ha ((sub_eq_zero.mp he) ▸ hu)
    obtain ⟨g, hg, gp, e⟩ := ih hb' bp (fun u hu => hs u (Finset.mem_insert_of_mem hu)) bz
    exact ⟨g, hg, gp, fun t => by rw [hb, e, Finset.prod_insert ha, mul_smul]⟩

/-- If an arc with a price bound has several zeros, its value gains the
price of the product of the differences from those zeros. -/
theorem price_finset (hf : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (hs : ∀ u ∈ s, u ∈ delta) (hz : ∀ u ∈ s, f u = 0)
    {t : K} (ht : t ∈ delta) {q : ℝ} (hq : Price q (∏ u ∈ s, (t-u))) :
    Price (p+q) (f t) := by
  obtain ⟨g, _, gp, e⟩ := hf.exists_factor_finset hp hs hz
  rw [e, add_comm]
  exact hq.smul (gp t ht)

end Arc

/-! ## Implicit interpolation -/

variable {E I : Type*} [AddCommGroup E] [Module K E]

/-- An implicit problem with:

* solution `x` depending on one parameter in `delta`;
* a class `T` of trial arcs, stable by small steps in directions belonging
  to `U`;
* residual tests `F` vanishing on solutions, arc-regular on trials, with
  price bounds `p`;
* an inverse estimate: a price gain in residuals implies closeness to
  the solution, in terms of `U` scaled down with this very gain.

`T` needn't use the specific notion `Arc` of the API. For example, `E`
might be a space of functions, with `T` requiring pointwise analyticity
on the parts of interest in addition to liftability or bounds, and `U`
likewise restricting directions by such conditions.

Use with a finite shape as residual target (`Cart A`). The index set `I`
is unrestricted. -/
structure ArcImplicitZ (x : K → E) (U : Set E) (T : (K → E) → Prop)
    (F : I → K → E → A) (p : I → ℝ) : Prop where
  seed : ∃ y, T y ∧ y 0 = x 0
  step : ∀ y, T y → ∀ v ∈ U, ∀ a : K → K, Arc a → MapsTo a delta delta → a 0 = 0 →
    T (fun t => y t + a t • v)
  solution : ∀ i, ∀ t ∈ delta, F i t (x t) = 0
  residual : ∀ y, T y → ∀ i, Arc (fun t => F i t (y t))
  price : ∀ y, T y → ∀ i, ∀ t ∈ delta, Price (p i) (F i t (y t))
  inverse : ∀ y, T y → ∀ t ∈ delta, ∀ q : ℝ, 0 < q →
    (∀ i, Price (p i + q) (F i t (y t))) → mon (-q) • (x t - y t) ∈ U

namespace ArcImplicitZ

private theorem arc_prod (s : Finset K) : Arc (fun t => ∏ u ∈ s, (t-u)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const _
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact .mul (.sub .id (.const _)) ih

private theorem price_prod {s : Finset K} {r : ℝ} (hs : ∀ u ∈ s, Price r u)
    {t} (ht : Price r t) : Price (s.card * r) (∏ u ∈ s, (t-u)) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    Price.prod (s := s) (fun u hu => ht.sub (hs u hu))

variable [ArcTheory] [Cart A] {x : K → E} {U : Set E} {T : (K → E) → Prop}
    {F : I → K → E → A} {p : I → ℝ} {s : Finset K}

/-- How close an interpolating trial is to the solution. -/
theorem close (h : ArcImplicitZ x U T F p) (hs : ∀ u ∈ s, u ∈ delta)
    {y} (hy : T y) (he : ∀ u ∈ s, y u = x u)
    {t} (ht : t ∈ delta) {q : ℝ} (hq : 0 < q)
    (hp : Price q (∏ u ∈ s, (t-u))) :
    mon (-q) • (x t - y t) ∈ U := by
  refine h.inverse y hy t ht q hq fun i =>
    (h.residual y hy i).price_finset (h.price y hy i) hs ?_ ht hp
  intro u hu
  rw [he u hu, h.solution i u (hs u hu)]

-- Add one more node.

private theorem extend (h : ArcImplicitZ x U T F p) (hs : ∀ u ∈ s, u ∈ delta)
    (h0 : 0 ∈ s) {y} (hy : T y) (he : ∀ u ∈ s, y u = x u) {t} (ht : t ∈ delta) :
    ∃ y, T y ∧ (∀ u ∈ s, y u = x u) ∧ y t = x t := by
  by_cases hm : t ∈ s
  · exact ⟨y, hy, he, he t hm⟩
  let b (z : K) := ∏ u ∈ s, (z-u)
  have bn : b t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hu =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hu hm).symm
  have bz (u) (hu : u ∈ s) : b u = 0 := Finset.prod_eq_zero hu (sub_self _)
  have ba : Arc b := arc_prod s
  have bp : ∀ z ∈ delta, Price 0 (b z) := by
    intro z hz
    simpa only [mul_zero] using price_prod (s := s)
      (fun u hu => (mem_delta.mp (hs u hu)).price) (mem_delta.mp hz).price
  have bh : ∀ z ∈ delta, High 0 (b z) := by
    intro _ hz
    simpa only [bz 0 h0, sub_zero] using ba.high_sub bp hz zero_mem_delta
  obtain ⟨q, hq⟩ := exists_exact bn
  -- The product price determines the scaling of the correction vector.
  let v := mon (-q) • (x t - y t)
  have hv : v ∈ U := h.close hs hy he ht ((bh _ ht).lt hq.low) hq.price
  let a (z) := mon q / b t * b z
  have ha : Arc a := .mul (.const _) ba
  have az (u) (hu : u ∈ s) : a u = 0 := by unfold a; rw [bz u hu, mul_zero]
  have am : MapsTo a delta delta := by
    intro _ hz
    simpa only [a, mem_delta, sub_self, add_zero] using
      ((Price.mon q).div hq.low).mul_high (bh _ hz)
  refine ⟨_, h.step y hy v hv a ha am (az 0 h0), ?_, ?_⟩
  · intro u hu
    rw [az u hu, zero_smul, add_zero, he u hu]
  · unfold a v
    rw [div_mul_cancel₀ _ bn, mon_neg, smul_inv_smul₀ (mon_pos q).ne', add_sub_cancel]

/-- Any finite set of values can be interpolated exactly. -/
theorem interpolate (h : ArcImplicitZ x U T F p) (hs : ∀ u ∈ s, u ∈ delta) :
    ∃ y, T y ∧ y 0 = x 0 ∧ ∀ u ∈ s, y u = x u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy, h0⟩ := h.seed
    exact ⟨y, hy, h0, by simp⟩
  | @insert t s _ ih =>
    have hs' : ∀ u ∈ s, u ∈ delta := fun u hu => hs u (Finset.mem_insert_of_mem hu)
    obtain ⟨y, hy, h0, he⟩ := ih hs'
    obtain ⟨z, hz, he, ht⟩ := h.extend (s := insert 0 s)
      ((Finset.forall_mem_insert ..).mpr ⟨zero_mem_delta, hs'⟩)
      (Finset.mem_insert_self ..) hy ((Finset.forall_mem_insert ..).mpr ⟨h0, he⟩)
      (hs t (Finset.mem_insert_self ..))
    obtain ⟨h0, he⟩ := (Finset.forall_mem_insert ..).mp he
    exact ⟨z, hz, h0, (Finset.forall_mem_insert ..).mpr ⟨ht, he⟩⟩

/-- Uniform approximation on smaller discs. -/
theorem approx (h : ArcImplicitZ x U T F p) :
    ∃ y : ℕ → K → E, (∀ n, T (y n)) ∧
      ∀ r : ℝ, 0 < r → ∀ q : ℝ, 0 < q →
        ∀ᶠ n in atTop, ∀ t, Price r t → mon (-q) • (x t - y n t) ∈ U := by
  classical
  -- Interpolate on n nodes of price at least 1.
  let u (i : ℕ) := mon (i+1)
  have hu : Function.Injective u := by
    intro i j e
    exact_mod_cast (add_left_inj (1:ℝ)).mp (mon_strictAnti.injective e)
  let nodes (n) := (Finset.range n).image u
  have card (n) : (nodes n).card = n :=
    (Finset.card_image_of_injective _ hu).trans (Finset.card_range _)
  have hp (n) : ∀ z ∈ nodes n, Price 1 z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (Price.mon (i+1)).mono (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hd (n) : ∀ z ∈ nodes n, z ∈ delta := fun z hz => (hp n z hz).high zero_lt_one
  choose y hy h0 he using fun n => h.interpolate (hd n)
  refine ⟨y, hy, fun r hr q hq => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (q / min r 1))] with n hn
  intro t ht
  apply h.close (hd n) (hy n) (he n) (ht.high hr) hq
  apply (price_prod (fun z hz => (hp n z hz).mono (min_le_right r 1))
    (ht.mono (min_le_left r 1))).mono
  rw [card]
  exact (div_le_iff₀ (lt_min hr zero_lt_one)).mp hn

variable {B : Type}

/-- Observation of the solution is analytic, given analyticity on trials
and continuity with respect to the closeness estimate. -/
theorem arc [Sub B] [Prices B] [Arcs B] [ArcLimitZ B] (h : ArcImplicitZ x U T F p)
    (G : K → E → B) (ha : ∀ y, T y → Arc (fun t => G t (y t)))
    (hc : ∀ t ∈ delta, ∀ r, ∃ q : ℝ, 0 < q ∧ ∀ y, T y →
      mon (-q) • (x t - y t) ∈ U → Price r (G t (y t) - G t (x t))) :
    Arc (fun t => G t (x t)) := by
  obtain ⟨y, hy, he⟩ := h.approx
  apply ArcLimitZ.arc (fun n => ha _ (hy n))
  intro t ht r
  obtain ⟨q, hq, hc⟩ := hc t ht r
  obtain ⟨s, hs, ht⟩ := mem_delta.mp ht
  exact (he s hs q hq).mono fun n hn => hc _ (hy n) (hn _ ht)

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
  [PriceGroup B] [PriceSMul K B] [ArcLimitZ B]

/-- Linear observation bounded on the allowed directions. -/
theorem arc_linear (h : ArcImplicitZ x U T F p)
    (G : E →ₗ[K] B) (ha : ∀ y, T y → Arc (fun t => G (y t)))
    {r} (hr : ∀ v ∈ U, Price r (G v)) :
    Arc (fun t => G (x t)) := by
  refine h.arc (fun _ => G) ha (fun t _ b => ?_)
  obtain ⟨q, hq, hb⟩ := (exists_gt (max 0 (b-r))).imp fun _ => max_lt_iff.mp
  refine ⟨q, hq, fun y _ hd => ?_⟩
  have he := (Price.mon q).smul (hr _ hd)
  rw [map_smul, mon_neg, smul_inv_smul₀ (mon_pos q).ne', map_sub] at he
  exact he.sub_symm.mono (sub_le_iff_le_add.mp hb.le)

end ArcImplicitZ

variable [ArcTheory] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Analyticity of an implicitly defined function `x`, in a tube
of width `r` centered on an arc `c`, with residual `F` at scale `p`.
The key hypotheses are that the residual preserves arcs within the tube,
and closeness to zero implies closeness to the solution **with the same
gain in price**.

Interestingly, it is enough to assume that the solution lies in the tube
at time zero. Indeed it will then lie in it everywhere on `delta`;
here we only state the analyticity conclusion. -/
theorem arc_implicit (r p : ℝ) (F : K → B → A)
    {x c : K → B} (hc : Arc c) (hx : x 0 ∈ disc r (c 0))
    (hs : ∀ t ∈ delta, F t (x t) = 0)
    (hf : ∀ y : K → B, Arc y → (∀ t ∈ delta, y t ∈ disc r (c t)) →
      Arc (fun t => F t (y t)))
    (hp : ∀ t ∈ delta, ∀ z ∈ disc r (c t), Price p (F t z))
    (hi : ∀ t ∈ delta, ∀ z ∈ disc r (c t), ∀ q : ℝ, 0 < q →
      Price (p+q) (F t z) → Price (r+q) (x t - z)) :
    Arc x := by
  let U := {v : B | Price r v}
  let T (y) := Arc y ∧ ∀ t ∈ delta, y t ∈ disc r (c t)
  have h : ArcImplicitZ x U T (fun _ : Unit => F) (fun _ => p) := {
    seed := by
      refine ⟨fun t => c t + (x 0 - c 0),
        ⟨hc.add (.const _), fun _ _ => add_mem_disc hx⟩, add_sub_cancel ..⟩
    step := by
      intro y hy v hv a ha am _
      refine ⟨hy.1.add (ha.smul (.const v)), fun t ht =>
        disc_subset (hy.2 t ht) (add_mem_disc ?_)⟩
      simpa only [zero_add] using (mem_delta.mp (am ht)).smul_price (show Price r v from hv)
    solution := fun _ => hs
    residual := fun y hy _ => hf y hy.1 hy.2
    price := fun _ hy _ t ht => hp t ht _ (hy.2 t ht)
    inverse := by
      intro y hy t ht q hq hr
      have hd := (Price.mon (-q)).smul (hi t ht _ (hy.2 t ht) q hq (hr ()))
      rw [add_comm r, ← add_assoc, neg_add_cancel, zero_add] at hd
      exact hd }
  exact h.arc_linear LinearMap.id (fun _ hy => hy.1) (r := r) (fun _ hv => hv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
