module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Calculus of discs

This is an API (contract `ArcTheory`) for the analytic arc calculus. It
turns the single test of preserving analytic arcs into a supply of
differentials and estimates.

* For a finite vector shape, `Arc f` is polynomial approximation on
  closed subdiscs of `delta`; `delta` is the unit **open** disc.
* `Hol f S` says that `f` sends arcs landing in `S` to arcs. Only the
  values for parameter in `delta` matter. It is in general a **global**
  condition even if `S` is open.
* `HolAt` is its germ variant. We get an ordinary local calculus with
  chain rule and symmetry; the derivative `difZ f x v` was defined
  simply by directional limits.
* The global test also persists under differentiation on uniformly
  open sets. Price bounds automatically differentiate by a Schwarz
  principle with the relevant directional width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Filter Set

/-- The coefficient shift, or division by the variable after removing the
constant term. -/
abbrev shiftZ [Zoom] {A : Type} [Sub A] [SMul K A] [Prices A] (f : K → A) :=
  slopeZ f 0 1

local macro "∀cart " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

/-! ## Contract -/

/-- Analytic arc calculus for finite vector shapes. -/
class ArcTheory : Prop where
  /-- There is a simultaneous Gauss maximum point for any countable family of
  arcs on a closed subdisc. -/
  arc_exists_test : ∀ [Zoom], ∀cart A,
    ∀ {ι : Type} [Countable ι] {f : ι → K → A} {r : ℝ}, (∀ i, Arc (f i)) → 0 < r →
    ∃ t, ExactPrice r t ∧ ∀ i p, Price p (f i t) → ∀ u, Price r u → Price p (f i u)
  /-- A pointwise bounded family of arcs is bounded on every closed subdisc. -/
  arc_uniform_price : ∀ [Zoom], ∀cart A,
    ∀ {ι : Type} {f : ι → K → A} {r : ℝ}, (∀ i, Arc (f i)) →
    (∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t)) → 0 < r →
    ∃ p, ∀ t, Price r t → ∀ i, Price p (f i t)
  /-- Closure under pointwise sequential limits. -/
  arc_of_limZ : ∀ [Zoom], ∀cart A,
    ∀ {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
      {g : ι → K → A} {f : K → A},
    (∀ᶠ i in l, Arc (g i)) → (∀ t ∈ delta, LimZ l (fun i => g i t) (f t)) → Arc f
  hol : ∀ [Zoom], ∀cart A, ∀ {f : K → A}, Arc f → Hol f delta

  shift : ∀ [Zoom], ∀cart A, ∀ {f : K → A}, Arc f → Arc (shiftZ f)
  price_shift_of_bound : ∀ [Zoom], ∀cart A, ∀ {f : K → A} {p r : ℝ},
    Arc f → 0 < r → (∀ t, Price r t → Price p (f t)) →
    ∀ t, Price r t → Price (p-r) (shiftZ f t)

  price_shift : ∀ [Zoom], ∀cart A, ∀ {f : K → A} {p : ℝ},
    Arc f → (∀ t ∈ delta, Price p (f t)) →
    ∀ t ∈ delta, Price p (shiftZ f t)
  coeffZ_shift : ∀ [Zoom], ∀cart A, ∀ {f : K → A},
    Arc f → ∀ n, coeffZ (shiftZ f) n = coeffZ f (n+1)
  price_sub_sum_range_of_bound : ∀ [Zoom], ∀cart A, ∀ {f : K → A} {p r s : ℝ} {t : K},
    Arc f → 0 < r → (∀ t, Price r t → Price p (f t)) → r ≤ s → Price s t →
    ∀ n : ℕ, Price (p+n*(s-r)) (f t - ∑ i ∈ Finset.range n, t^i • coeffZ f i)
  convs_sum_range : ∀ [Zoom], ∀cart A, ∀ {f : K → A} {t : K},
    Arc f → t ∈ delta →
    Convs (fun n => ∑ i ∈ Finset.range n, t^i • coeffZ f i) (f t)

  /-- Uniform interpolation on a closed subdisc. -/
  arc_interp : ∀ [Zoom], ∀cart A, ∀ {ι : Type} {f : ι → K → A} {r : ℝ},
    (∀ i, Arc (f i)) → (∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t)) → 0 < r →
    ∀ p, ∃ (n : ℕ) (u : Fin n → K) (P : Fin n → Polynomial K),
      (∀ j, Price r (u j)) ∧
      (∀ j t, Price r t → Price 0 ((P j).eval t)) ∧
      ∀ i t, Price r t → Price p (f i t - ∑ j, (P j).eval t • f i (u j))

  /-- Separate analyticity suffices for the diagonal. -/
  arc_diag : ∀ [Zoom], ∀cart A, ∀ (f : K → K → A),
    (∀ t ∈ delta, Arc (f t)) → (∀ u ∈ delta, Arc (fun t => f t u)) →
    Arc (fun t => f t t)
  /-- Test holomorphy by straight lines on a disc. -/
  hol_of_line : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {r : ℝ} {x : A},
    (∀ y ∈ disc r x, ∀ v, Price r v → Arc (fun t => f (y + t • v))) →
    Hol f (disc r x)
  /-- Bounded on smaller closed discs. -/
  exists_price : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {r s : ℝ} {x : A},
    Hol f (disc r x) → r < s → ∃ p, ∀ y, Price s (y-x) → Price p (f y)
  /-- Schwarz difference estimate. -/
  price_sub_disc : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {r p q : ℝ} {x y z : A},
    Hol f (disc r x) → (∀ y ∈ disc r x, Price p (f y)) →
    y ∈ disc r x → z ∈ disc r x → Price q (y-z) → Price (p+q-r) (f y - f z)

  contAtZ : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {x : A},
    HolAt f x → ContAtZ f x
  hasDifZ : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {x : A},
    HolAt f x → ∀ v, HasDifZ f x v (difZ f x v)
  difZ_dir_add : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {x : A},
    HolAt f x → ∀ v w, difZ f x (v+w) = difZ f x v + difZ f x w
  difZ_comm : ∀ [Zoom], ∀cart A, ∀cart B, ∀ {f : A → B} {x : A},
    HolAt f x → ∀ v w,
    difZ (fun y => difZ f y w) x v = difZ (fun y => difZ f y v) x w
  /-- Chain rule; the inner function only needs the directional derivative. -/
  hasDifZ_comp : ∀ [Zoom], ∀cart A, ∀cart B,
    ∀ {X : Type} [Add X] [SMul K X] {g : A → B} {f : X → A} {x v : X} {a : A},
    HolAt g (f x) → HasDifZ f x v a →
    HasDifZ (fun x => g (f x)) x v (difZ g (f x) a)

export ArcTheory (arc_exists_test arc_uniform_price arc_of_limZ arc_interp arc_diag hol_of_line)

namespace Arc
export ArcTheory (hol shift price_shift_of_bound price_shift coeffZ_shift
  price_sub_sum_range_of_bound convs_sum_range)
end Arc

namespace Hol
export ArcTheory (exists_price price_sub_disc)
end Hol

namespace HolAt
export ArcTheory (contAtZ hasDifZ difZ_dir_add difZ_comm hasDifZ_comp)
end HolAt

/-! ## Some line notation -/

variable [Zoom] {A B X : Type} {p q r : ℝ}

theorem smul_shiftZ [AddCommGroup A] [Module K A] [Prices A] (f : K → A) (t : K) :
    t • shiftZ f t = f t - f 0 := by
  simpa only [zero_add, smul_eq_mul, mul_one] using smul_slopeZ f 0 1 t

theorem slopeZ_eq_shiftZ [AddCommGroup X] [Module K X]
    [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A] (f : X → A) (x v : X) :
    slopeZ f x v = shiftZ (fun t => f (x + t • v)) := by
  funext t
  unfold shiftZ
  by_cases ht : t = 0
  · rw [ht, slopeZ_zero, slopeZ_zero, difZ_line]
  rw [slopeZ_of_ne _ _ _ ht, slopeZ_of_ne _ _ _ ht, smul_eq_mul, mul_one, zero_add,
    zero_smul, add_zero]

theorem mapsTo_line_disc [AddCommGroup A] [Module K A] [Prices A] [PriceSMul K A]
    (x : A) {v : A} (hv : Price r v) :
    MapsTo (fun t => x + t • v) delta (disc r x) :=
  fun _ ht => add_mem_disc (by simpa only [zero_add] using (mem_delta.mp ht).smul_price hv)

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem Arc.line (x v : A) : Arc (fun t => x + t • v) :=
  .add (.const _) (.smul .id (.const _))

variable [Arcs B] {f : A → B} {x y v : A}

theorem Hol.line (h : Hol f (disc r x)) (hv : Price r v) :
    Arc (fun t => f (x + t • v)) :=
  h (.line x v) (mapsTo_line_disc x hv)

end

section
variable [AddCommGroup A] [Prices A] [PriceGroup A] [Arcs A] [Arcs B] {f : A → B} {x y : A}

theorem Hol.center (h : Hol f (disc r x)) (hy : y ∈ disc r x) : Hol f (disc r y) :=
  h.mono (disc_subset hy)

theorem Hol.at_disc (h : Hol f (disc r x)) (hy : y ∈ disc r x) : HolAt f y :=
  ⟨_, h.center hy⟩

end

variable [ArcTheory]

/-! ## One variable -/

section

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : K → A} {t u : K}

theorem Arc.comp {g : K → K} (h : Arc f) (hg : Arc g) (d : MapsTo g delta delta) :
    Arc (fun t => f (g t)) :=
  h.hol hg d

theorem Arc.atZ (h : Arc f) (ht : t ∈ delta) : HolAt f t :=
  h.hol.atZ (WideZ.delta.near ht)

theorem Arc.hasDifZ (h : Arc f) (ht : t ∈ delta) (v : K) :
    HasDifZ f t v (difZ f t v) :=
  (h.atZ ht).hasDifZ v

theorem Arc.price_coeffZ_of_bound (h : Arc f) (hr : 0 < r)
    (hp : ∀ t, Price r t → Price p (f t)) (n : ℕ) :
    Price (p-n*r) (coeffZ f n) := by
  induction n generalizing f p with
  | zero =>
    simpa using hp 0 .zero
  | succ n ih =>
    rw [← h.coeffZ_shift, Nat.cast_succ, add_mul, one_mul, add_comm _ r, ← sub_sub]
    exact ih h.shift (h.price_shift_of_bound hr hp)

theorem Arc.price_coeffZ (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t)) (n : ℕ) :
    Price p (coeffZ f n) := by
  induction n generalizing f with
  | zero =>
    rw [coeffZ_zero]
    exact hp 0 zero_mem_delta
  | succ n ih =>
    rw [← h.coeffZ_shift]
    exact ih h.shift (h.price_shift hp)

theorem Arc.price_sub_sum_range (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (hr : 0 < r) (ht : Price r t) (n : ℕ) :
    Price (p+n*r) (f t - ∑ i ∈ Finset.range n, t^i • coeffZ f i) := by
  refine (h.convs_sum_range (ht.high hr)).sub_price ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Finset.sum_Ico_eq_sub _ hm]
  refine .sum fun i hi => ?_
  rw [add_comm]
  exact ((ht.pow i).smul (h.price_coeffZ hp i)).mono (by
    gcongr
    exact (Finset.mem_Ico.mp hi).1)

theorem Arc.price_sub (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (ht : t ∈ delta) (hu : u ∈ delta) (hd : Price q (t-u)) :
    Price (p+q) (f t - f u) := by
  have h := h.hol
  rw [delta_eq_disc] at h hp ht hu
  simpa only [sub_zero] using h.price_sub_disc hp ht hu hd

theorem Arc.high_sub (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    (ht : t ∈ delta) (hu : u ∈ delta) : High p (f t - f u) :=
  let ⟨_, hq, hd⟩ := (mem_delta.mp ht).sub hu
  (h.price_sub hp ht hu hd).high (lt_add_of_pos_right _ hq)

theorem Arc.high_sub_zero (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t - f 0))
    (ht : t ∈ delta) : High p (f t - f 0) := by
  simpa only [sub_self, sub_zero] using (h.sub (.const _)).high_sub hp ht zero_mem_delta

theorem Arc.eqOn_of_coeffZ (hf : Arc f) (hg : Arc g) (e : ∀ n, coeffZ f n = coeffZ g n) :
    EqOn f g delta := by
  intro t ht
  have h := hf.convs_sum_range ht
  simp_rw [e] at h
  exact h.uniq (hg.convs_sum_range ht)

theorem Arc.eqOn_of_eventuallyEq (hf : Arc f) (hg : Arc g) (e : f =ᶠ[nhdsZ 0] g) :
    EqOn f g delta :=
  hf.eqOn_of_coeffZ hg (coeffZ_congr e)

theorem Arc.eqOn_of_difZ (hf : Arc f) (hg : Arc g) (e₀ : f 0 = g 0)
    (e : ∀ᶠ t in nhdsZ 0, difZ f t 1 = difZ g t 1) : EqOn f g delta := by
  apply hf.eqOn_of_coeffZ hg
  rintro (_|n)
  · simpa using e₀
  rw [coeffZ, coeffZ, iterZ_succ', iterZ_succ', iterZ_congr]
  exact e

theorem Arc.eq_of_difZ_zero (h : Arc f) (e : ∀ t ∈ delta, difZ f t 1 = 0) (ht : t ∈ delta) :
    f t = f 0 := by
  apply h.eqOn_of_difZ (.const _) rfl _ ht
  have hd : delta ∈ nhdsZ 0 := mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)
  filter_upwards [hd] with t ht
  rw [difZ_const, e t ht]

theorem arc_of_convs {g : ℕ → K → A} (hg : ∀ n, Arc (g n))
    (h : ∀ t ∈ delta, Convs (fun n => g n t) (f t)) : Arc f :=
  arc_of_limZ (Eventually.of_forall hg) h

end

/-- A bounded linear operation on samples preserves arcs. Here boundedness is
stated directly in terms of finite linear combination relations, so the
operation need not be defined on the entire family space. -/
theorem arc_of_linear
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {ι : Type} {f : ι → K → A} {g : K → B}
    (hf : ∀ i, Arc (f i)) (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t))
    (h : ∀ p : ℝ, ∃ q, ∀ (n : ℕ) (t : K) (u c : Fin n → K),
      t ∈ delta → (∀ j, u j ∈ delta) → (∀ j, Price 0 (c j)) →
      (∀ i, Price q (f i t - ∑ j, c j • f i (u j))) →
      Price p (g t - ∑ j, c j • g (u j))) :
    Arc g := by
  apply arc_of_approx
  intro r hr p
  obtain ⟨q, h⟩ := h p
  obtain ⟨n, u, P, hu, hP, e⟩ := arc_interp hf hb hr q
  refine ⟨fun t => ∑ j, (P j).eval t • g (u j),
    .sum (fun _ _ => .smul (.poly _) (.const _)), fun t ht => ?_⟩
  exact h n t u _ (ht.high hr) (fun j => (hu j).high hr) (fun j => hP j t ht) (fun i => e i t ht)

/-! ## Local calculus -/

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {x : A}

theorem HolAt.difZ_dir_smul (h : HolAt f x) (c : K) (v : A) :
    difZ f x (c • v) = c • difZ f x v :=
  ((h.hasDifZ v).dir_smul c).difZ

/-- Bundle the derivative as a linear map. -/
@[expose] def HolAt.difZLinear (h : HolAt f x) : A →ₗ[K] B where
  toFun := difZ f x
  map_add' := h.difZ_dir_add
  map_smul' := h.difZ_dir_smul

theorem HolAt.difZLinear_apply (h : HolAt f x) (v : A) :
    h.difZLinear v = difZ f x v := rfl

theorem HolAt.difZ_dir_neg (h : HolAt f x) (v : A) : difZ f x (-v) = -difZ f x v :=
  map_neg h.difZLinear v

theorem HolAt.difZ_dir_sub (h : HolAt f x) (v w : A) :
    difZ f x (v-w) = difZ f x v - difZ f x w :=
  map_sub h.difZLinear v w

theorem HolAt.difZ_dir_sum (h : HolAt f x) {ι : Type*} (s : Finset ι) (v : ι → A) :
    difZ f x (∑ i ∈ s, v i) = ∑ i ∈ s, difZ f x (v i) :=
  map_sum h.difZLinear v s

theorem HolAt.difZ_eq_sum [Fintype (Cart.Index A)] (h : HolAt f x) (v : A) :
    difZ f x v = ∑ i, Cart.coord v i • difZ f x (Cart.unit i) := by
  simp_rw [← h.difZ_dir_smul, ← h.difZ_dir_sum, Cart.sum_coord]

theorem HolAt.difZ_eq_smul {f : K → A} {x} (h : HolAt f x) (v : K) :
    difZ f x v = v • difZ f x 1 := by
  simpa only [smul_eq_mul, mul_one] using h.difZ_dir_smul v 1

theorem HasDifZ.comp [Add X] [SMul K X] {f : X → A} {g : A → B} {x v : X} {a : A}
    (hf : HasDifZ f x v a) (hg : HolAt g (f x)) :
    HasDifZ (fun x => g (f x)) x v (ZoomCalc.difZ g (f x) a) :=
  hg.hasDifZ_comp hf

variable {C : Type} [Arcs C] {g : B → C}

theorem HolAt.comp (hg : HolAt g (f x)) (hf : HolAt f x) :
    HolAt (fun x => g (f x)) x :=
  hg.comp_of_cont hf hf.contAtZ

theorem HolAt.difZ_comp [AddCommGroup C] [Module K C] [Prices C] [Cart C]
    (hg : HolAt g (f x)) (hf : HolAt f x) (v : A) :
    difZ (fun x => g (f x)) x v = difZ g (f x) (difZ f x v) :=
  ((hf.hasDifZ v).comp hg).difZ

end

/-! ## Parameter principles -/

section

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Separate to joint on a product set. -/
theorem hol_prod [Arcs A] [Arcs X] {f : A × X → B} {S : Set A} {T : Set X}
    (hl : ∀ x ∈ S, Hol (fun y => f (x,y)) T) (hr : ∀ y ∈ T, Hol (fun x => f (x,y)) S) :
    Hol f (S ×ˢ T) :=
  fun g hg d => arc_diag (fun t u => f ((g t).1, (g u).2))
    (fun _ ht => hl _ (d ht).1 hg.snd (fun _ hu => (d hu).2))
    (fun _ hu => hr _ (d hu).2 hg.fst (fun _ ht => (d ht).1))

variable [AddCommGroup A] [Module K A]

/-- Preservation of arc dependence under directional differentiation.
Here the hypothesis on the samples with fixed small scalar is uniform in
the parameter (a single neighbourhood suffices). -/
theorem arc_of_hasDifZ {f : K → A → B} {x v : K → A} {g : K → B}
    (h : ∀ t ∈ delta, HasDifZ (f t) (x t) (v t) (g t))
    (ha : ∀ᶠ s in nhdsZ (0 : K), Arc (fun t => f t (x t + s • v t))) :
    Arc g := by
  refine arc_of_limZ ?_ (fun t ht => (h t ht).limZ)
  have ha₀ := of_eventually_nhdsZ ha
  simp only [zero_smul, add_zero] at ha₀
  filter_upwards [ha.filter_mono puncturedZ_le] with s hs
  exact .smul (.const _) (hs.sub ha₀)

theorem hasDifZ_of_arc {f : A → B} {x v : A}
    (h : Arc (fun t => f (x + t • v))) : HasDifZ f x v (difZ f x v) := by
  have h' := h.hasDifZ zero_mem_delta 1
  rw [difZ_line, hasDifZ_line_iff] at h'
  exact h'

theorem arc_difZ {f : K → A → B} {x v : K → A}
    (hl : ∀ t ∈ delta, Arc (fun u => f t (x t + u • v t)))
    (hr : ∀ u ∈ delta, Arc (fun t => f t (x t + u • v t))) :
    Arc (fun t => difZ (f t) (x t) (v t)) := by
  refine arc_of_hasDifZ (fun t ht => hasDifZ_of_arc (hl t ht)) ?_
  filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)] with u hu
  exact hr u hu

theorem arc_slopeZ {f : K → A → B} {x v : K → A}
    (hl : ∀ t ∈ delta, Arc (fun u => f t (x t + u • v t)))
    (hr : ∀ u ∈ delta, Arc (fun t => f t (x t + u • v t)))
    {s : K → K} (hs : Arc s) (d : MapsTo s delta delta) :
    Arc (fun t => slopeZ (f t) (x t) (v t) (s t)) := by
  apply arc_diag (fun t u => slopeZ (f t) (x t) (v t) (s u))
  · intro t ht
    rw [slopeZ_eq_shiftZ]
    exact (hl t ht).shift.comp hs d
  · intro u hu
    by_cases e : s u = 0
    · simp only [e, slopeZ_zero]
      exact arc_difZ hl hr
    · have h₀ := hr 0 zero_mem_delta
      simp only [zero_smul, add_zero] at h₀
      simp only [slopeZ_of_ne _ _ _ e]
      exact .smul (.const _) ((hr _ (d hu)).sub h₀)

variable [Prices A] [Arcs A] [Cart A] {f : A → B} {S : Set A}

theorem Hol.hol_difZ_const (h : Hol f S) (hw : WideZ S) (v : A) :
    Hol (fun x => difZ f x v) S := by
  intro g hg d
  refine arc_of_hasDifZ (fun t ht => (h.atZ (hw.near (d ht))).hasDifZ v) ?_
  obtain ⟨r, hw⟩ := hw
  obtain ⟨q, hq⟩ := ZoomCalc.exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (r-q)] with s hs
  rw [sub_zero] at hs
  refine h (hg.add (.const _)) (fun _ ht => hw _ (d ht) ?_)
  have hv := hs.smul_price hq
  rw [sub_add_cancel] at hv
  exact add_mem_disc hv

/-- Joint dependence of the derivative on position and vector. The uniform
openness hypothesis allows testing fixed small increments along *whole*
arcs. -/
theorem Hol.hol_difZ (h : Hol f S) (hw : WideZ S) :
    Hol (fun z : A × A => difZ f z.1 z.2) (S ×ˢ univ) := by
  apply hol_prod
  · intro x hx
    let hx' := h.atZ (hw.near hx)
    exact Hol.id.linear hx'.difZLinear
  · exact fun v _ => h.hol_difZ_const hw v

theorem Hol.arc_difZ (h : Hol f S) (hw : WideZ S) {x v : K → A}
    (hx : Arc x) (hv : Arc v) (d : MapsTo x delta S) :
    Arc (fun t => difZ f (x t) (v t)) :=
  h.hol_difZ hw (hx.pair hv) fun _ ht => ⟨d ht, trivial⟩

theorem HolAt.holAt_difZ {x} (h : HolAt f x) (v : A) :
    HolAt (fun z : A × A => difZ f z.1 z.2) (x,v) :=
  let ⟨_, h⟩ := h
  (h.hol_difZ (.disc _ _)).atZ ((NearZ.disc ..).prod .univ)

theorem HolAt.holAt_difZ_const {x} (h : HolAt f x) (v : A) :
    HolAt (fun y => difZ f y v) x :=
  let ⟨_, h⟩ := h
  ⟨_, h.hol_difZ_const (.disc _ _) v⟩

theorem HolAt.slope_scale {x} (h : HolAt f x) (v) {c : K} (hc : c ≠ 0) (t) :
    slopeZ f x v t = c⁻¹ • slopeZ f x (c • v) (t/c) := by
  by_cases ht : t = 0
  · rw [ht, zero_div, slopeZ_zero, slopeZ_zero, h.difZ_dir_smul, inv_smul_smul₀ hc]
  rw [slopeZ_of_ne _ _ _ ht, slopeZ_of_ne _ _ _ (div_ne_zero ht hc),
    ← mul_smul (t/c), div_mul_cancel₀ _ hc,
    inv_div, div_eq_mul_inv, ← mul_smul, inv_mul_cancel_left₀ hc]

theorem Hol.hol_slopeZ {x} (h : Hol f (disc r x)) :
    Hol (fun z : A × A × K => slopeZ f z.1 z.2.1 z.2.2)
      (disc r x ×ˢ ({v | Price r v} ×ˢ delta)) := by
  intro z hz d
  refine arc_slopeZ ?_ ?_ hz.snd.snd fun _ ht => (d ht).2.2
  · exact fun _ ht => (h.center (d ht).1).line (d ht).2.1
  · intro u hu
    refine h (hz.fst.add (.smul (.const u) hz.snd.fst)) fun _ ht =>
      disc_subset (d ht).1 (mapsTo_line_disc _ (d ht).2.1 hu)

/-- Division of the first difference by the scalar step is regular jointly,
including at step zero. -/
theorem HolAt.holAt_slopeZ {x} (h : HolAt f x) (v : A) :
    HolAt (fun z : A × A × K => slopeZ f z.1 z.2.1 z.2.2) (x,v,0) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨q, hq⟩ := exists_price v
  let c := mon (r-q)
  have hc : ExactPrice (r-q) c := .mon _
  have near : NearZ (x,v,(0 : K))
      (disc r x ×ˢ (disc q v ×ˢ disc (r-q) 0)) :=
    .prod (.disc ..) (.prod (.disc ..) (.disc ..))
  refine Hol.atZ ?_ near
  intro z hz d
  have ha : Arc (fun t => slopeZ f (z t).1 (c • (z t).2.1) ((z t).2.2 / c)) := by
    simp only [div_eq_mul_inv]
    refine h.hol_slopeZ
      (hz.fst.pair ((Arc.smul (.const c) hz.snd.fst).pair (hz.snd.snd.mul (.const _)))) ?_
    intro t ht
    refine ⟨(d ht).1, ?_, ?_⟩
    · have hb := (mem_disc.mp (d ht).2.1).price.add hq
      rw [sub_add_cancel] at hb
      have e := hc.price.smul hb
      rw [sub_add_cancel] at e
      exact e
    · have hb := mem_disc.mp (d ht).2.2
      rw [sub_zero] at hb
      have e := hb.mul_price hc.low.inv
      rw [add_neg_cancel] at e
      exact e
  exact ((Arc.const c⁻¹).smul ha).congr fun _ ht =>
    ((h.at_disc (d ht).1).slope_scale _ hc.ne_zero _).symm

end

/-! ## Reciprocals -/

section

variable [Field A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]

/-- Invert an arc whose variation has at least the price of the central
value (hence by Schwarz is strictly smaller in size everywhere). -/
theorem Arc.inv_of_price_sub {f : K → A} (h : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t - f 0)) (hl : Low p (f 0)) :
    Arc (fun t => (f t)⁻¹) := by
  let g t := (f 0 - f t) * (f 0)⁻¹
  have hg : Arc g := ((Arc.const _).sub h).mul (.const _)
  let G (n : ℕ) t := (∑ i ∈ Finset.range n, (g t)^i) * (f 0)⁻¹
  refine arc_of_convs (g := G) (fun _ => .mul (.sum fun i _ => hg.pow i) (.const _)) ?_
  intro t ht a
  have hs := h.high_sub_zero hp ht
  have ht' := hl.add hs
  rw [add_sub_cancel] at ht'
  have e : High 0 (g t) := by
    simpa only [add_neg_cancel] using hs.sub_symm.mul_price hl.inv
  obtain ⟨q, hq, hg⟩ := e
  obtain ⟨n, hn⟩ := Archimedean.arch (a+p) hq
  rw [nsmul_eq_mul] at hn
  filter_upwards [eventually_ge_atTop n] with m hm
  have eq : (f 0)⁻¹ * f t = 1 - g t := by
    unfold g
    rw [sub_mul, mul_inv_cancel₀ hl.ne_zero, sub_sub_cancel, mul_comm]
  have err : G m t - (f t)⁻¹ = -((g t)^m * (f t)⁻¹) := by
    apply mul_right_cancel₀ ht'.ne_zero
    dsimp only [G]
    rw [sub_mul, inv_mul_cancel₀ ht'.ne_zero, mul_assoc, eq, geom_sum_mul_neg,
      neg_mul, mul_assoc, inv_mul_cancel₀ ht'.ne_zero, mul_one]
    abel
  rw [err]
  refine ((hg.pow m).mul ht'.inv).neg.mono (by
    rw [← sub_eq_add_neg, le_sub_iff_add_le]
    apply hn.trans
    gcongr)

theorem Arc.inv {f : K → A} (h : Arc f)
    (hp : ∀ t ∈ delta, Price p (f t)) (hl : Low p (f 0)) :
    Arc (fun t => (f t)⁻¹) :=
  h.inv_of_price_sub (fun _ ht => (hp _ ht).sub (hp _ zero_mem_delta)) hl

theorem Arc.div {f g : K → A} (hf : Arc f) (hg : Arc g)
    (hp : ∀ t ∈ delta, Price p (g t)) (hl : Low p (g 0)) :
    Arc (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hp hl)

theorem Hol.inv [Arcs X] {f : X → A} {S : Set X} (h : Hol f S)
    (hp : ∀ x ∈ S, ExactPrice p (f x)) : Hol (fun x => (f x)⁻¹) S :=
  fun _ hg d => (h hg d).inv (fun _ ht => (hp _ (d ht)).price) (hp _ (d zero_mem_delta)).low

theorem Hol.div [Arcs X] {f g : X → A} {S : Set X} (hf : Hol f S) (hg : Hol g S)
    (hp : ∀ x ∈ S, ExactPrice p (g x)) : Hol (fun x => f x / g x) S := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hp)

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {x : X} {f g : X → A}

theorem HolAt.inv (h : HolAt f x) (hne : f x ≠ 0) : HolAt (fun y => (f y)⁻¹) x := by
  obtain ⟨p, hp⟩ := exists_exact hne
  obtain ⟨q, hq⟩ := h.contAtZ p
  obtain ⟨r, h⟩ := h
  refine ⟨max q r, (h.mono (disc_anti (le_max_right ..))).inv (p := p) ?_⟩
  intro y hy
  have e := hp.add (mem_disc.mp (hq (disc_anti (le_max_left ..) hy)))
  rwa [add_sub_cancel] at e

theorem HolAt.div (hf : HolAt f x) (hg : HolAt g x) (hne : g x ≠ 0) :
    HolAt (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

end

/-! ## Width estimates -/

section
variable [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {x y v : A}

/-- If the line pullback is an arc of bounded price, the direction
derivative inherits that price. -/
theorem price_difZ_of_arc (h : Arc (fun t => f (x + t • v)))
    (hp : ∀ t : K, t ∈ delta → Price p (f (x + t • v))) :
    Price p (difZ f x v) := by
  have e := h.price_coeffZ hp 1
  rwa [coeffZ_one, difZ_line] at e

/-- Estimate on the line with vector scaled up by `mon (-q)` to gain
`q` (no sign constraint for `q`). -/
theorem price_difZ_of_arc_scaled (h : Arc (fun t => f (x + t • mon (-q) • v)))
    (hp : ∀ t : K, t ∈ delta → Price p (f (x + t • mon (-q) • v))) :
    Price (p+q) (difZ f x v) := by
  have e := ((hasDifZ_of_arc h).dir_smul (mon q)).difZ
  rw [mon_neg, smul_inv_smul₀ (mon_pos q).ne', ← mon_neg] at e
  rw [e, add_comm]
  exact (Price.mon q).smul (price_difZ_of_arc h hp)

variable [Prices A] [Arcs A] [Cart A] {S : Set A}

theorem Hol.price_difZ_line (h : Hol f S) (hp : ∀ y ∈ S, Price p (f y))
    (hv : ∀ t ∈ delta, x + t • v ∈ S) : Price p (difZ f x v) :=
  price_difZ_of_arc (h (.line _ _) (fun _ ht => hv _ ht)) (fun _ ht => hp _ (hv _ ht))

theorem Hol.price_difZ_scaled (h : Hol f S) (hp : ∀ y ∈ S, Price p (f y))
    (hv : ∀ t ∈ delta, x + t • mon (-q) • v ∈ S) : Price (p+q) (difZ f x v) :=
  price_difZ_of_arc_scaled (h (.line _ _) (fun _ ht => hv _ ht)) (fun _ ht => hp _ (hv _ ht))

theorem Hol.price_sub_scaled (h : Hol f S) (hp : ∀ z ∈ S, Price p (f z))
    (hx : x ∈ S) (hy : y ∈ S)
    (hv : ∀ t ∈ delta, y + t • mon (-q) • (x-y) ∈ S) :
    Price (p+q) (f x - f y) := by
  rcases le_or_gt q 0 with hq|hq
  · exact ((hp _ hx).sub (hp _ hy)).mono (add_le_of_nonpos_right hq)
  have ha := h (.line y (mon (-q) • (x-y))) fun _ ht => hv _ ht
  have e := ha.price_sub (fun t ht => hp _ (hv t ht))
    ((Price.mon q).high hq) zero_mem_delta (q := q) (by rw [sub_zero]; exact .mon q)
  rwa [zero_smul, add_zero, mon_neg, smul_inv_smul₀ (mon_pos q).ne', add_sub_cancel] at e

theorem Hol.price_difZ_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) (hy : y ∈ disc r x) (hv : Price q v) :
    Price (p+q-r) (difZ f y v) := by
  rw [add_sub_assoc]
  refine h.price_difZ_scaled hp fun t ht =>
    disc_subset hy (mapsTo_line_disc _ ?_ ht)
  have e := (Price.mon (-(q-r))).smul hv
  rwa [neg_sub, sub_add_cancel, ← neg_sub] at e

theorem Hol.high_sub_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) {z}
    (hy : y ∈ disc r x) (hz : z ∈ disc r x) (hd : High q (y-z)) :
    High (p+q-r) (f y - f z) :=
  let ⟨_, _, hd⟩ := hd
  (h.price_sub_disc hp hy hz hd).high (by gcongr)

theorem Hol.mapsTo_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) :
    MapsTo f (disc r x) (disc p (f x)) := by
  intro y hy
  have e := h.high_sub_disc hp hy mem_disc_self (mem_disc.mp hy)
  rwa [add_sub_cancel_right] at e

theorem Hol.high_difZ_disc (h : Hol f (disc r x))
    (hp : ∀ y ∈ disc r x, Price p (f y)) (hy : y ∈ disc r x) (hv : High q v) :
    High (p+q-r) (difZ f y v) :=
  let ⟨_, _, hv⟩ := hv
  (h.price_difZ_disc hp hy hv).high (by gcongr)

theorem Arc.price_difZ {f : K → B} (h : Arc f) (hp : ∀ t ∈ delta, Price p (f t))
    {t v : K} (ht : t ∈ delta) (hv : Price q v) :
    Price (p+q) (difZ f t v) := by
  have h := h.hol
  rw [delta_eq_disc] at h hp ht
  simpa only [sub_zero] using h.price_difZ_disc hp ht hv

end

/-! ## Boxes -/

section
variable {ι : Type} {A : ι → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]

section
omit [ArcTheory]

/-- Linear change from box widths to width zero. -/
def boxScale (r : ι → ℝ) : (∀ i, A i) ≃ₗ[K] (∀ i, A i) where
  toFun x i := (mon (r i))⁻¹ • x i
  invFun x i := mon (r i) • x i
  left_inv _ := funext fun _ => smul_inv_smul₀ (mon_pos _).ne' _
  right_inv _ := funext fun _ => inv_smul_smul₀ (mon_pos _).ne' _
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

theorem boxScale_apply (r) (x : ∀ i, A i) (i) :
    boxScale r x i = (mon (r i))⁻¹ • x i := by rw [boxScale]; rfl

theorem boxScale_symm_apply (r) (x : ∀ i, A i) (i) :
    (boxScale r).symm x i = mon (r i) • x i := by rw [boxScale]; rfl

variable [∀ i, Prices (A i)] [∀ i, PriceSMul K (A i)]
    {r : ι → ℝ} {x y v : ∀ i, A i}

theorem price_boxScale :
    Price q (boxScale r v) ↔ ∀ i, Price (r i + q) (v i) := by
  constructor
  · intro h i
    have e := (Price.mon (r i)).smul (h.apply i)
    rwa [boxScale_apply, smul_inv_smul₀ (mon_pos _).ne'] at e
  · intro h i
    rw [boxScale_apply]
    have e := (ExactPrice.mon (r i)).low.inv.smul (h i)
    rwa [neg_add_cancel_left] at e

theorem high_boxScale [Finite ι] :
    High q (boxScale r v) ↔ ∀ i, High (r i + q) (v i) := by
  constructor
  · intro h i
    have e := (Price.mon (r i)).smul_high (h.apply i)
    rwa [boxScale_apply, smul_inv_smul₀ (mon_pos _).ne'] at e
  · intro h
    refine high_pi_iff.mpr fun i => ?_
    rw [boxScale_apply]
    have e := (ExactPrice.mon (r i)).low.inv.smul_high (h i)
    rwa [neg_add_cancel_left] at e

theorem boxScale_mem_disc [Finite ι] :
    boxScale r y ∈ disc 0 (boxScale r x) ↔ y ∈ box r x := by
  simp only [mem_disc, ← map_sub, high_boxScale, add_zero, Pi.sub_apply, mem_box]

theorem boxScale_symm_mem_box [Finite ι] :
    (boxScale r).symm y ∈ box r x ↔ y ∈ disc 0 (boxScale r x) := by
  rw [← boxScale_mem_disc, LinearEquiv.apply_symm_apply]

theorem mapsTo_line_box (x : ∀ i, A i) (hv : ∀ i, Price (r i) (v i)) :
    MapsTo (fun t => x + t • v) delta (box r x) :=
  fun _ ht i => mapsTo_line_disc (x i) (hv i) ht

theorem mapsTo_scaled_box [∀ i, PriceGroup (A i)] (hy : y ∈ box r x)
    (hv : ∀ i, Price (r i + q) (v i)) :
    MapsTo (fun t => y + t • mon (-q) • v) delta (box r x) := by
  refine (mapsTo_line_box _ ?_).mono_right (box_subset hy)
  intro i
  have e := (Price.mon (-q)).smul (hv i)
  rw [add_comm (r i), neg_add_cancel_left] at e
  exact e

end

variable [∀ i, Prices (A i)] [∀ i, Arcs (A i)] [∀ i, Cart (A i)] [Finite ι]
    [Arcs B] {r : ι → ℝ} {x y v : ∀ i, A i} {f : (∀ i, A i) → B}

section
omit [ArcTheory]

theorem Hol.line_box (h : Hol f (box r x)) (hv : ∀ i, Price (r i) (v i)) :
    Arc (fun t => f (x + t • v)) :=
  h (.line x v) (mapsTo_line_box x hv)

theorem Hol.at_box (h : Hol f (box r x)) (hy : y ∈ box r x) : HolAt f y :=
  h.atZ ((WideZ.box ..).near hy)

theorem hol_box_iff : Hol f (box r x) ↔
    Hol (fun y => f ((boxScale r).symm y)) (disc 0 (boxScale r x)) := by
  constructor
  · intro h g hg d
    exact h (hg.linear (boxScale r).symm.toLinearMap) fun _ ht => boxScale_symm_mem_box.mpr (d ht)
  · intro h g hg d
    have hw : Arc (fun t => boxScale r (g t)) := hg.linear (boxScale r).toLinearMap
    simpa only [LinearEquiv.symm_apply_apply] using h hw (fun _ ht => boxScale_mem_disc.mpr (d ht))

end

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem hol_of_line_box
    (h : ∀ y ∈ box r x, ∀ v : ∀ i, A i, (∀ i, Price (r i) (v i)) →
      Arc (fun t => f (y + t • v))) :
    Hol f (box r x) := by
  apply hol_box_iff.mpr
  apply hol_of_line
  intro y hy v hv
  simp only [map_add, map_smul]
  apply h _ (boxScale_symm_mem_box.mpr hy)
  intro i
  rw [boxScale_symm_apply]
  simpa only [add_zero] using (Price.mon _).smul (hv.apply i)

theorem Hol.price_difZ_box (h : Hol f (box r x))
    (hp : ∀ y ∈ box r x, Price p (f y)) (hy : y ∈ box r x)
    (hv : ∀ i, Price (r i + q) (v i)) :
    Price (p+q) (difZ f y v) :=
  h.price_difZ_scaled hp fun _ ht => mapsTo_scaled_box hy hv ht

theorem Hol.price_sub_box (h : Hol f (box r x)) {z : ∀ i, A i}
    (hp : ∀ y ∈ box r x, Price p (f y)) (hy : y ∈ box r x) (hz : z ∈ box r x)
    (hd : ∀ i, Price (r i + q) (y i - z i)) :
    Price (p+q) (f y - f z) :=
  h.price_sub_scaled hp hy hz fun _ ht => mapsTo_scaled_box (v := y-z) hz hd ht

open Topology in
theorem Hol.exists_price_box (h : Hol f (box r x)) {s : ι → ℝ} (hs : ∀ i, r i < s i) :
    ∃ p, ∀ y : ∀ i, A i, (∀ i, Price (s i) (y i - x i)) → Price p (f y) := by
  have hs' : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ i, r i + q ≤ s i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr (hs i)))] with q hq
    exact (lt_sub_iff_add_lt'.mp hq).le
  obtain ⟨q, hq, hs'⟩ := (eventually_mem_nhdsWithin.and hs').exists
  obtain ⟨p, hp⟩ := (hol_box_iff.mp h).exists_price hq
  refine ⟨p, fun y hy => ?_⟩
  have e : Price q (boxScale r y - boxScale r x) := by
    rw [← map_sub, price_boxScale]
    exact fun i => (hy i).mono (hs' i)
  simpa only [LinearEquiv.symm_apply_apply] using hp _ e

end

/-! ## Differential arithmetic

Convenience forms of rules from `Limits` with the derivatives provided by
`HolAt`. -/

section

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {x : X}

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f g : X → A}

theorem HolAt.difZ_add (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => f x + g x) x v = difZ f x v + difZ g x v :=
  ((hf.hasDifZ v).add (hg.hasDifZ v)).difZ

theorem HolAt.difZ_neg (hf : HolAt f x) (v) :
    difZ (fun x => -f x) x v = -difZ f x v :=
  (hf.hasDifZ v).neg.difZ

theorem HolAt.difZ_sub (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => f x - g x) x v = difZ f x v - difZ g x v :=
  ((hf.hasDifZ v).sub (hg.hasDifZ v)).difZ

theorem HolAt.difZ_sum {ι : Type*} {s : Finset ι} {f : X → ι → A}
    (hf : ∀ i ∈ s, HolAt (fun x => f x i) x) (v : X) :
    difZ (fun x => ∑ i ∈ s, f x i) x v = ∑ i ∈ s, difZ (fun x => f x i) x v :=
  (HasDifZ.sum (fun i hi => (hf i hi).hasDifZ v)).difZ

theorem HolAt.difZ_const_smul (hf : HolAt f x) (c : K) (v) :
    difZ (fun x => c • f x) x v = c • difZ f x v :=
  ((hf.hasDifZ v).const_smul _).difZ

theorem HolAt.difZ_smul {f : X → K} (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => f x • g x) x v = difZ f x v • g x + f x • difZ g x v :=
  ((hf.hasDifZ v).smul (hg.hasDifZ v)).difZ

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem HolAt.difZ_linear (hf : HolAt f x) (L : A →ₗ[K] B) (v) :
    difZ (fun x => L (f x)) x v = L (difZ f x v) :=
  ((hf.hasDifZ v).linear L).difZ

theorem HolAt.difZ_bilinear {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {g : X → B} (hf : HolAt f x) (hg : HolAt g x) (L : A →ₗ[K] B →ₗ[K] C) (v) :
    difZ (fun x => L (f x) (g x)) x v =
      L (difZ f x v) (g x) + L (f x) (difZ g x v) :=
  ((hf.hasDifZ v).bilinear (hg.hasDifZ v) L).difZ

theorem HolAt.difZ_pair {g : X → B} (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => (f x, g x)) x v = (difZ f x v, difZ g x v) :=
  ((hf.hasDifZ v).pair (hg.hasDifZ v)).difZ

theorem HolAt.difZ_fst {f : X → A × B} (hf : HolAt f x) (v) :
    difZ (fun x => (f x).1) x v = (difZ f x v).1 :=
  (hf.hasDifZ v).fst.difZ

theorem HolAt.difZ_snd {f : X → A × B} (hf : HolAt f x) (v) :
    difZ (fun x => (f x).2) x v = (difZ f x v).2 :=
  (hf.hasDifZ v).snd.difZ

end

theorem HolAt.difZ_apply {ι : Type} [Finite ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, Prices (E i)] [∀ i, Arcs (E i)] [∀ i, Cart (E i)]
    {f : X → ∀ i, E i} (hf : HolAt f x) (i) (v) :
    difZ (fun x => f x i) x v = difZ f x v i :=
  ((hf.hasDifZ v).apply i).difZ

section
variable [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem HolAt.difZ_smul'
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    {f : X → A} {g : X → B} (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => f x • g x) x v = difZ f x v • g x + f x • difZ g x v :=
  hf.difZ_bilinear hg
    (LinearMap.mk₂ K (fun (a : A) (b : B) => a • b) add_smul smul_assoc smul_add
      (fun _ _ _ => (smul_comm _ _ _).symm)) v

theorem HolAt.difZ_mul [IsScalarTower K A A] [SMulCommClass K A A]
    {f g : X → A} (hf : HolAt f x) (hg : HolAt g x) (v) :
    difZ (fun x => f x * g x) x v = difZ f x v * g x + f x * difZ g x v :=
  hf.difZ_smul' hg v

end

theorem HolAt.difZ_pow [CommRing A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A] [PriceMul A]
    {f : X → A} (hf : HolAt f x) (n : ℕ) (v) :
    difZ (fun x => f x ^ n) x v = n * f x ^ (n-1) * difZ f x v :=
  ((hf.hasDifZ v).pow n).difZ

variable [Field A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [IsScalarTower K A A] [PriceMul A] [PriceInv A] {f g : X → A}

theorem HolAt.difZ_inv (hf : HolAt f x) (hne : f x ≠ 0) (v) :
    difZ (fun x => (f x)⁻¹) x v = -difZ f x v / (f x)^2 :=
  ((hf.hasDifZ v).inv hne).difZ

theorem HolAt.difZ_div [SMulCommClass K A A] (hf : HolAt f x) (hg : HolAt g x) (hne : g x ≠ 0) (v) :
    difZ (fun x => f x / g x) x v =
      (difZ f x v * g x - f x * difZ g x v) / (g x)^2 :=
  ((hf.hasDifZ v).div (hg.hasDifZ v) hne).difZ

end

/-! ## Coefficients and sampling -/

section

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f g : K → A}

theorem Arc.coeffZ_linear (hf : Arc f) (L : A →ₗ[K] B) (n : ℕ) :
    coeffZ (fun t => L (f t)) n = L (coeffZ f n) := by
  induction n generalizing f with
  | zero => rw [coeffZ_zero, coeffZ_zero]
  | succ n ih =>
    have e : shiftZ (fun t => L (f t)) = fun t => L (shiftZ f t) := by
      funext t
      unfold shiftZ
      by_cases ht : t = 0
      · rw [ht, slopeZ_zero, slopeZ_zero, (hf.atZ zero_mem_delta).difZ_linear]
      rw [slopeZ_of_ne _ _ _ ht, slopeZ_of_ne _ _ _ ht, map_smul, map_sub]
    rw [← (hf.linear L).coeffZ_shift, ← hf.coeffZ_shift, e, ih hf.shift]

theorem Arc.coeffZ_pair {g : K → B} (hf : Arc f) (hg : Arc g) (n : ℕ) :
    coeffZ (fun t => (f t, g t)) n = (coeffZ f n, coeffZ g n) :=
  Prod.ext
    ((hf.pair hg).coeffZ_linear (LinearMap.fst K A B) n).symm
    ((hf.pair hg).coeffZ_linear (LinearMap.snd K A B) n).symm

theorem Arc.coeffZ_add (hf : Arc f) (hg : Arc g) (n : ℕ) :
    coeffZ (fun t => f t + g t) n = coeffZ f n + coeffZ g n := by
  have e := (hf.pair hg).coeffZ_linear (LinearMap.fst K A A + LinearMap.snd ..) n
  rw [hf.coeffZ_pair hg] at e
  exact e

theorem Arc.coeffZ_neg (hf : Arc f) (n : ℕ) :
    coeffZ (fun t => -f t) n = -coeffZ f n :=
  hf.coeffZ_linear (-LinearMap.id) n

theorem Arc.coeffZ_sub (hf : Arc f) (hg : Arc g) (n : ℕ) :
    coeffZ (fun t => f t - g t) n = coeffZ f n - coeffZ g n := by
  simp only [sub_eq_add_neg, hf.coeffZ_add hg.neg, hg.coeffZ_neg]

theorem Arc.coeffZ_const_smul (hf : Arc f) (c : K) (n : ℕ) :
    coeffZ (fun t => c • f t) n = c • coeffZ f n :=
  hf.coeffZ_linear (c • LinearMap.id) n

theorem Arc.coeffZ_smul_const {f : K → K} (hf : Arc f) (c : A) (n : ℕ) :
    coeffZ (fun t => f t • c) n = coeffZ f n • c :=
  hf.coeffZ_linear (LinearMap.id.smulRight c) n

theorem coeffZ_sum {ι : Type*} {s : Finset ι} {f : K → ι → A}
    (hf : ∀ i ∈ s, Arc (fun t => f t i)) (n : ℕ) :
    coeffZ (fun t => ∑ i ∈ s, f t i) n = ∑ i ∈ s, coeffZ (fun t => f t i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hf' : ∀ j ∈ s, Arc (fun t => f t j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [(hf i (Finset.mem_insert_self ..)).coeffZ_add (Arc.sum hf'), ih hf']

/-- Approximate a coefficient uniformly in a family by one linear
combination of samples. -/
theorem arc_interp_coeffZ {ι : Type} {f : ι → K → A}
    (hf : ∀ i, Arc (f i)) (hb : ∀ t ∈ delta, ∃ p, ∀ i, Price p (f i t))
    (hr : 0 < r) (p : ℝ) (m : ℕ) :
    ∃ (n : ℕ) (u c : Fin n → K), (∀ j, Price r (u j)) ∧ (∀ j, Price (-(m*r)) (c j)) ∧
      ∀ i, Price p (coeffZ (f i) m - ∑ j, c j • f i (u j)) := by
  obtain ⟨n, u, P, hu, hP, e⟩ := arc_interp hf hb hr (p+m*r)
  refine ⟨n, u, fun j => coeffZ (fun t => (P j).eval t) m, hu, ?_, ?_⟩
  · exact fun j => by
      simpa only [zero_sub] using (Arc.poly _).price_coeffZ_of_bound hr (hP j) m
  · intro i
    have ha : ∀ j ∈ Finset.univ, Arc (fun t => (P j).eval t • f i (u j)) :=
      fun _ _ => .smul (.poly _) (.const _)
    have h := ((hf i).sub (Arc.sum ha)).price_coeffZ_of_bound hr (e i) m
    rw [add_sub_cancel_right, (hf i).coeffZ_sub (Arc.sum ha), coeffZ_sum ha] at h
    simpa only [(Arc.poly _).coeffZ_smul_const] using h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
