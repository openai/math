module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFogCap

/-!
# Fog of orbital discs

Proof of `FogTrapTheory`. We reduce to scalar fog by applying linear
functionals: point evaluations of derivatives with Schwartz weights,
extended to all orbitals as convenient. Two key steps:

* In the **thin** budget the Schwartz bound needs only pointwise prices
  and band zero. Thus we get basic fog from pointwise analytic dependence:
  apply this observation to the Newton interpolation errors.
* To commute differentiation and our linear functionals we can't just
  invoke finite dimensional linearity. We use band-zero continuity
  in uniform pricing, again enough for this thin-budget question.
  This yields a coefficient criterion also in the **sharper** budgets.

Finally we detail preservation of fog for the force expressions. For
example, the centered trap gains two powers of relative width in
matching parity. The fixed-width estimates follow directly from the
force estimates, with a little work when relative width is just
budget-bounded (not literally small). They propagate to Taylor
coefficients by chain rule and induction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra

open Pack
namespace Murk
section
variable [Zoom]

open ZoomCalc.Cart (size)

/-- Real linear readings of an orbital: a weighted directional derivative component.
We extend off the band space arbitrarily (so we can use the linear algebra
of interpolation without carrying side conditions). -/
structure Reading where
  m : ℕ
  n : ℕ
  y : Y
  v : Fin n → Y
  unit : ∀ i, size (v i) ≤ 1
  i : Cart.Index KC

def bandSpace : Submodule K Orbital where
  carrier := {f | Band 0 f}
  zero_mem' := PhaseBand.zero
  add_mem' := PhaseBand.add
  smul_mem' c _ h := PhaseBand.const_smul h c

variable [ArcTheory]

def diff (n) (y : Y) (v : Fin n → Y) : bandSpace →ₗ[K] KC where
  toFun a := iterZ n a.val y v
  map_add' a d := (PhaseBand.holAt a.property y).iterZ_add (PhaseBand.holAt d.property y) n v
  map_smul' c a := (PhaseBand.holAt a.property y).iterZ_const_smul c n v

def Reading.get (r : Reading) : Orbital →ₗ[K] K :=
  (LinearMap.proj r.i) ∘ₗ Cart.coord.toLinearMap ∘ₗ
    ((1 + size r.y)^r.m • (diff r.n r.y r.v).exists_extend.choose)

theorem read (r : Reading) {f} (h : Band 0 f) :
    r.get f = Cart.coord ((1 + size r.y)^r.m • iterZ r.n f r.y r.v) r.i := by
  have q := LinearMap.congr_fun (diff r.n r.y r.v).exists_extend.choose_spec ⟨f,h⟩
  exact congrArg (fun x => Cart.coord ((1 + size r.y)^r.m • x) r.i) q

variable [GenericTheory]

variable {b : Budget} {n : ℕ} {M N : K} {w u : K → Orbital}

omit [ArcTheory] in
theorem weight_pos (y : Y) (m : ℕ) : 0 < (1 + size y)^m :=
  pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (Cart.size_nonneg _)) _

theorem cap {f : Orbital} (h : SchwartzCap b M f) (r : Reading) : r.get f ≲ₖ[b] M := by
  rw [read _ h.band]
  apply fog_size_iff.mp
  rw [Cart.size_smul, abs_of_pos (weight_pos ..)]
  exact h.bound _ _ _ _ r.unit

theorem of_cap {f : Orbital} (hb : Band 0 f) (h : ∀ r : Reading, r.get f ≲ₖ[b] M) :
    SchwartzCap b M f where
  band := hb
  bound m k y v hv := by
    rw [← abs_of_pos (weight_pos y m), ← Cart.size_smul]
    refine fog_size_iff.mpr fun i => ?_
    exact read ⟨m,k,y,v,hv,i⟩ hb ▸ h _

theorem get (h : FogCap b n M w) (r : Reading) :
    Fog b n M (fun t => r.get (w t)) := by
  have a := (h.fog r.m r.n r.y r.v r.unit).const_smul ((1 + size r.y)^r.m)
  rw [mul_div_cancel₀ _ (weight_pos _ _).ne'] at a
  exact (a.coord r.i).congr fun _ ht => (read _ (h.cap ht).band).symm

theorem of_get (hb : ∀ t ∈ delta, Band 0 (w t))
    (h : ∀ r : Reading, Fog b n M (fun t => r.get (w t))) :
    FogCap b n M w where
  cap ht := of_cap (hb _ ht) fun r => (h r).val ht
  fog m k y v hv := by
    have a : Fog b n M (fun t => (1 + size y)^m • iterZ k (w t) y v) :=
      fog_coord_iff.mpr fun i =>
        (h ⟨m,k,y,v,hv,i⟩).congr fun _ ht => read _ (hb _ ht)
    rw [div_eq_inv_mul]
    exact (a.const_smul _).congr fun _ _ => inv_smul_smul₀ (weight_pos _ _).ne' _

omit [ArcTheory] [GenericTheory] in
theorem eval (h : FogCap b n M w) (y : Y) :
    Fog b n M (fun t => w t y) := by
  simpa using h.fog 0 0 y 0 (fun i => i.elim0)

omit [ArcTheory] [GenericTheory] in
theorem arc (h : FogCap b n M w) : Arc w := fun y => (eval h y).arc

omit [ArcTheory] [GenericTheory] in
theorem band (h : FogCap b n M w) (t) (ht : t ∈ delta) : Band 0 (w t) := (h.cap ht).band

theorem mono (h : FogCap b n M w) (le : M ≲ₖ[b] N) : FogCap b n N w :=
  of_get (band h) fun r => (get h r).mono le

theorem down (h : FogCap b n M w) {m} (le : m ≤ n) : FogCap b m M w :=
  of_get (band h) fun r => (get h r).down le

theorem up (h : FogCap b n M w) {c} (le : b ≤ c) : FogCap c n M w :=
  of_get (band h) fun r => (get h r).up le

theorem congr (h : FogCap b n M w) (e : Set.EqOn w u delta) : FogCap b n M u :=
  of_get (fun _ ht => e ht ▸ band h _ ht)
    fun r => (get h r).congr fun _ ht => congrArg _ (e ht)

theorem comp [Wispy b] (h : FogCap b n M w) {f : K → K} (hf : Fog b n 1 f)
    (d : Set.MapsTo f delta delta) : FogCap b n M (fun t => w (f t)) :=
  of_get (fun _ ht => band h _ (d ht)) fun r => (get h r).comp hf d

theorem const {f : Orbital} (h : SchwartzCap b M f) : FogCap b n M (fun _ => f) :=
  of_get (fun _ _ => h.band) fun r => .constK (cap h r)

theorem zero : FogCap b n M (fun _ => (0 : Orbital)) :=
  const (of_cap PhaseBand.zero (fun r => by rw [map_zero]; exact .zero))

theorem add (h : FogCap b n M w) (g : FogCap b n M u) :
    FogCap b n M (fun t => w t + u t) :=
  of_get (fun _ ht => (band h _ ht).add (band g _ ht))
    fun r => ((get h r).add (get g r)).congr fun _ _ => (map_add _ _ _).symm

theorem neg (h : FogCap b n M w) : FogCap b n M (fun t => -w t) :=
  of_get (fun _ ht => (band h _ ht).neg) fun r =>
    (get h r).neg.congr fun _ _ => (map_neg _ _).symm

theorem sub (h : FogCap b n M w) (g : FogCap b n M u) :
    FogCap b n M (fun t => w t - u t) := by
  simp only [sub_eq_add_neg]
  exact add h (neg g)

theorem sum {ι : Type} {s : Finset ι} {f : ι → K → Orbital}
    (h : ∀ i ∈ s, FogCap b n M (f i)) : FogCap b n M (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {l : List K}

omit [ArcTheory] [GenericTheory] in
theorem band_newton (hb : ∀ t ∈ delta, Band 0 (w t)) (hl : Nodes l) (t : K) :
    Band 0 (newton w l t) :=
  newton_on (fun _ hx => hb _ (hl.mem hx)) PhaseBand.zero (fun _ _ => PhaseBand.add)
    (fun c _ hx => hx.const_smul c) t

omit [ArcTheory] [GenericTheory] in
theorem band_err (hb : ∀ t ∈ delta, Band 0 (w t)) (hl : Nodes l) {t} (ht : t ∈ delta) :
    Band 0 (newtonErr w l t) :=
  ((hb t ht).sub (band_newton hb hl t)).const_smul (nodeProd l t)⁻¹

omit [ArcTheory] in
theorem ks (x : K) : size x ≐ₖ[b] x := by rw [Cart.size_k]; exact ksame_abs _

variable [Wispy b]

theorem err_iff :
    FogCap b n M w ↔
      ∀ (l : List K), Nodes l → ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n)) →
        ∀ t ∈ delta, SchwartzCap c M (newtonErr w l t) := by
  constructor
  · intro h l hl c hc t ht
    refine of_cap (band_err (band h) hl ht) fun r => ?_
    rw [← newtonErr_map]
    refine (ks _).2.trans ?_
    rcases hc with rfl | ⟨rfl,le⟩
    · exact (get h r).err_thin hl ht
    · exact (get h r).err hl le ht
  · intro h
    refine of_get (fun t ht => ?_) fun r => fog_of_err (fun l hl c hc t ht _ => ?_)
    · have e := h [] .nil thin (.inl rfl) t ht
      rw [newtonErr,newton,nodeProd, sub_zero, inv_one, one_smul] at e
      exact e.band
    rw [newtonErr_map]
    exact (ks _).1.trans (cap (h l hl c hc t ht) r)

theorem vanishing (h : FogCap b n M w) (hl : Nodes l)
    (hz : ∀ x ∈ l, w x = 0) (hn : l.length ≤ n) (t) (ht : t ∈ delta) :
    SchwartzCap b (nodeProd l t * M) (w t) := by
  refine of_cap (band h _ ht) fun r =>
    (ks _).2.trans ((get h r).vanishing hl (fun x hx => ?_) hn ht)
  rw [hz x hx, map_zero]

theorem interp (h : FogCap b n M w) (hl : Nodes l) : FogCap b n M (newton w l) :=
  of_get (fun t _ => band_newton (band h) hl t)
    fun r => ((get h r).newton hl).congr fun _ _ => newton_map ..

theorem interp_short (h : FogCap b n M w) (hl : Nodes l) (hn : l.length ≤ n+1) (m : ℕ) :
    FogCap b m M (newton w l) :=
  of_get (fun t _ => band_newton (band h) hl t)
    fun r => ((get h r).newton_short hl hn m).congr fun _ _ => newton_map ..

theorem of_short (h : FogCap thin 0 M w)
    (hs : ∀ (l : List K), Nodes l → l.length ≤ n+1 →
      ∃ g, FogCap b n M g ∧ ∀ x ∈ l, w x = g x) :
    FogCap b n M w := by
  refine of_get (band h) fun r => fog_of_short (get h r) (fun l hl hn => ?_)
  obtain ⟨_,hg,he⟩ := hs l hl hn
  exact ⟨_, get hg r, fun _ hx => congrArg _ (he _ hx)⟩

theorem linear (h : FogCap b n M w) (L : Orbital →ₗ[K] Orbital)
    (hL : ∀ c, c = thin ∨ c = b → ∀ u, SchwartzCap c M u → SchwartzCap c N (L u)) :
    FogCap b n N (fun t => L (w t)) := by
  refine err_iff.mpr fun l hl c hc t ht => ?_
  rw [newtonErr_map]
  exact hL c (hc.imp_right And.left) _ (err_iff.mp h l hl c hc t ht)

theorem of_nodes
      {ι κ : Type} {f : ι → K → Orbital} {g : κ → K → K}
      {M : ι → K} {N : κ → K}
      (band : ∀ i, ∀ t ∈ delta, Band 0 (f i t))
      (hf : ∀ i, SchwartzCap b (M i) (f i 0)) (hg : ∀ i, g i 0 ≲ₖ[b] N i)
      (step : ∀ (l : List K), Nodes l → 0 ∈ l →
        (∀ i, FogCap b n (M i) (newton (f i) l)) →
        (∀ i, Fog b n (N i) (newton (g i) l)) →
        ∀ c, (c = thin ∨ (c = b ∧ l.length ≤ n)) →
        ∀ t ∈ delta, t ∉ l →
          (∀ i, SchwartzCap c (M i) (newtonErr (f i) l t)) ∧
          (∀ i, newtonErr (g i) l t ≲ₖ[c] N i)) :
      (∀ i, FogCap b n (M i) (f i)) ∧ (∀ i, Fog b n (N i) (g i)) := by
  let F : (ι × Reading) ⊕ κ → K → K :=
    Sum.elim (fun p t => p.2.get (f p.1 t)) g
  let P : (ι × Reading) ⊕ κ → K :=
    Sum.elim (fun p => M p.1) N
  suffices ∀ i, Fog b n (P i) (F i) from
    ⟨fun i => of_get (band i) (fun r => this (.inl (i,r))), fun i => this (.inr i)⟩
  refine fog_of_nodes ?_ (fun l hl hz h c hc t ht hn => ?_)
  · rintro (⟨i,r⟩ | i) <;> refine (ks _).1.trans ?_
    · exact cap (hf i) r
    · exact hg i
  have of_f i : FogCap b n (M i) (newton (f i) l) := by
    refine of_get (fun _ _ => band_newton (band i) hl _) fun r => ?_
    exact (h (.inl (i,r))).congr fun _ _ => newton_map _ (f i) l _
  obtain ⟨a,d⟩ := step l hl hz of_f (fun i => h (.inr i)) c hc t ht hn
  rintro (⟨i,r⟩ | i) <;> refine (ks _).1.trans ?_
  · change newtonErr (fun t => r.get (f i t)) l t ≲ₖ[c] M i
    rw [newtonErr_map]
    exact cap (a i) r
  exact d i

theorem smul (h : FogCap b n M w) {f : K → K} (hf : Fog b n N f) :
    FogCap b n (N*M) (fun t => f t • w t) := by
  refine of_get (fun t ht => (band h _ ht).const_smul (f t)) fun r => ?_
  exact (hf.mul (get h r)).congr fun t _ => (map_smul r.get (f t) _).symm

theorem csmul (h : FogCap b n M w) {f : K → KC} (hf : Fog b n N f) :
    FogCap b n (N*M) (fun t => f t • w t) := by
  have hb t (ht : t ∈ delta) : Band 0 (f t • w t) := (band h _ ht).const_smul (f t)
  have hall (m k : ℕ) (y : Y) (v : Fin k → Y) (hv : ∀ i, size (v i) ≤ 1) :
      Fog b n (N*M) (fun t => (1+size y)^m • iterZ k (f t • w t) y v) := by
    have a := (hf.cmul (h.fog m k y v hv)).const_smul ((1+size y)^m)
    rw [← mul_div_assoc, mul_div_cancel₀ _ (weight_pos _ _).ne'] at a
    refine a.congr fun t ht => ?_
    exact congrArg _ ((band h _ ht).holAt y |>.iterZ_linear (LinearMap.mulLeft K (f t)) k v).symm
  exact of_get hb fun r => ((hall _ _ _ _ r.unit).coord r.i).congr
    fun _ ht => (read _ (hb _ ht)).symm

omit [Wispy b] [ArcTheory] [GenericTheory] in
theorem val {f : Orbital} (h : SchwartzCap b M f) (y) : size (f y) ≲ₖ[b] M := by
  simpa using h.bound 0 0 y 0 (fun i => i.elim0)

variable [IntegrationTheory] {f : Orbital}

theorem of_price (hb : Band 0 f) {p} (h : Price p f) :
    SchwartzCap thin (mon p) f where
  band := hb
  bound m k y v hv := by
    have vp i : Price 0 (v i) := Cart.price_size.mp (Price.one.of_le
      (Cart.size_nonneg _) (hv i))
    have hp : Price p (size (iterZ k f y v)) := Cart.price_size.mpr (by
      simpa using hb.price_iterZ h k vp y)
    by_cases hy : Price 0 y
    · have hw := (Price.one.add (Cart.price_size.mpr hy)).pow m
      exact price_iff_kbound.mp (by simpa using hw.mul hp)
    · rw [show iterZ k f y v = 0 from (hb.iterZ k v).eq_zero (by simpa using hy),
        Cart.size_zero, mul_zero]
      exact .zero

theorem of_val (hb : Band 0 f) (h : ∀ y, size (f y) ≲ₖ[thin] M) : SchwartzCap thin M f := by
  by_cases e : M = 0
  · subst M
    have : f = 0 := funext fun y => Cart.size_eq_zero.mp (kbound_zero_iff.mp (h y))
    subst f
    exact of_cap hb fun r => by rw [map_zero]
  obtain ⟨p,hp⟩ := exists_exact e
  have s := exactPrice_iff_ksame.mp hp
  have b := of_price hb (fun y => Cart.price_size.mp (price_iff_kbound.mpr ((h y).trans s.1)))
  exact of_cap hb fun r => (cap b r).trans s.2

theorem basic_of_val (h : Arc w) (hb : ∀ t ∈ delta, Band 0 (w t))
    (hp : ∀ t ∈ delta, ∀ y, size (w t y) ≲ₖ[thin] M) : FogCap thin n M w := by
  refine err_iff.mpr fun l hl c hc t ht => ?_
  obtain rfl : c = thin := hc.elim id And.left
  refine of_val (band_err hb hl ht) fun y => ?_
  change size ((LinearMap.proj y : Orbital →ₗ[K] KC) (newtonErr w l t)) ≲ₖ[thin] M
  rw [← newtonErr_map]
  exact (Fog.of_thin (n := 0) (h y) (fun t ht => hp t ht y)).err_thin hl ht

theorem basic (h : Arc w) (hp : ∀ t ∈ delta, SchwartzCap thin M (w t)) :
    FogCap thin n M w :=
  basic_of_val h (fun t ht => (hp t ht).band) fun t ht => val (hp t ht)

omit [GenericTheory] [IntegrationTheory] in
/-- Uniform directional derivative from uniform pricing and separate analyticity. -/
theorem hasDifZ_pi {ι E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {f : K → ι → E} (hf : Arc f) {p} (hp : ∀ t ∈ delta, Price p (f t)) {t} (ht : t ∈ delta) :
    HasDifZ f t 1 (fun i => difZ (fun t => f t i) t 1) := by
  intro r
  let q := max 1 (r-p)
  refine ⟨q, fun u hu hn i => ?_⟩
  have hd : u ∈ delta := hu.high (zero_lt_one.trans_le (le_max_left ..))
  have d (s) (hs : s ∈ delta) : t + s • (1:K) ∈ delta := by
    rw [smul_eq_mul,mul_one]
    exact (mem_delta.mp ht).add hs
  have a := (hf i).comp ((Arc.const t).add (Arc.id.smul (.const _))) (fun _ => d _)
  have b := a.shift.price_sub (a.price_shift (fun _ hs => hp _ (d _ hs) i))
    hd zero_mem_delta (show Price q (u-0) by rwa [sub_zero])
  rw [← slopeZ_eq_shiftZ (fun t => f t i), slopeZ_zero, slopeZ, ite_eq_right hn] at b
  exact b.mono (sub_le_iff_le_add'.mp (le_max_right ..))

variable {t : K}

omit [IntegrationTheory] in
theorem hasDifZ (h : FogCap b n M w) (ht : t ∈ delta) :
    HasDifZ w t 1 (fun y => difZ (fun t => w t y) t 1) := by
  obtain ⟨p,hp⟩ := exists_price M
  exact hasDifZ_pi (arc h) (fun _ hu y => (eval h y).price hp hu) ht

theorem band_dif (h : FogCap b n M w) (ht : t ∈ delta) :
    Band 0 (difZ w t 1) := by
  rw [(hasDifZ h ht).difZ]
  exact phaseBand_difZ_arc (arc h) (band h) ht 1

theorem get_dif (h : FogCap b n M w) (ht : t ∈ delta) (r : Reading) :
    difZ (fun t => r.get (w t)) t 1 = r.get (difZ w t 1) := by
  apply HasDifZ.difZ
  intro p
  have d : HasDifZ w t 1 (difZ w t 1) := by rw [(hasDifZ h ht).difZ]; exact hasDifZ h ht
  obtain ⟨q,hq⟩ := d p
  refine ⟨max q 1, fun u hu hn => ?_⟩
  have hδ : t + u • (1:K) ∈ delta := by
    rw [smul_eq_mul,mul_one]
    exact (mem_delta.mp ht).add (hu.high (zero_lt_one.trans_le (le_max_right ..)))
  rw [← map_sub, ← map_smul, ← map_sub]
  refine price_iff_kbound.mpr (cap (of_price ?_ (hq _ (hu.mono (le_max_left ..)) hn)) r)
  exact (((band h _ hδ).sub (band h _ ht)).const_smul u⁻¹).sub (band_dif h ht)

theorem deriv (h : FogCap b (n+1) M w) : FogCap b n M (fun t => difZ w t 1) :=
  of_get (fun _ ht => band_dif h ht) fun r =>
    (get h r).deriv.congr fun _ ht => get_dif h ht r

theorem thin_all (h : FogCap b n M w) (m) : FogCap thin m M w :=
  basic (arc h) fun _ ht => (up h Wispy.le_thin).cap ht

theorem band_coeff (h : FogCap b n M w) (i) : Band 0 (coeffZ w i) := by
  suffices s : ∀ {w : K → Orbital}, FogCap thin i M w → Band 0 (coeffZ w i)
    from s (thin_all h i)
  induction i with
  | zero =>
    intro w h
    rw [coeffZ_zero]
    exact band h _ zero_mem_delta
  | succ i ih =>
    intro w h
    rw [coeff_succ]
    exact (ih (deriv h)).const_smul ((i:K)+1)⁻¹

theorem get_coeff (h : FogCap b n M w) (r : Reading) (i) :
    coeffZ (fun t => r.get (w t)) i = r.get (coeffZ w i) := by
  suffices s : ∀ {w : K → Orbital}, FogCap thin i M w →
      coeffZ (fun t => r.get (w t)) i = r.get (coeffZ w i)
    from s (thin_all h i)
  induction i with
  | zero => simp only [coeffZ_zero, implies_true]
  | succ i ih =>
    intro w h
    rw [coeff_succ, coeff_succ, map_smul, ← ih (deriv h)]
    apply congrArg
    apply coeffZ_congr
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)]
      using fun _ ht => get_dif h ht _

theorem coeff_iff :
    FogCap b n M w ↔
      Arc w ∧ (∀ t ∈ delta, SchwartzCap b M (w t)) ∧
      (∀ j, j ≤ n → SchwartzCap b M (coeffZ w j)) := by
  constructor
  · exact fun h => ⟨arc h, fun _ => h.cap, fun j hj => of_cap (band_coeff h j) fun r =>
      get_coeff h r j ▸ (get h r).coef j hj⟩
  · rintro ⟨ha,hb,hc⟩
    have f : FogCap thin n M w := basic ha fun t ht =>
      of_cap (hb t ht).band fun r => (cap (hb t ht) r).mono Wispy.le_thin
    refine of_get (band f) fun r => fog_scalar_iff.mpr
      ⟨(get f r).arc, fun t ht => cap (hb t ht) r, fun j hj => ?_⟩
    rw [get_coeff f]
    exact cap (hc j hj) r

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem dd_def {A : Type} [AddCommGroup A] [Module K A] [Prices A] [PriceGroup A]
    (f : K → A) (a t : K) : ddZ f a t = slopeZ f a 1 (-a+t) := by
  rw [slopeZ_eq_shiftZ]
  simp only [ smul_eq_mul,mul_one,ddZ]

theorem dd (h : FogCap b (n+1) M w) {a} (ha : a ∈ delta) : FogCap b n M (ddZ w a) := by
  refine of_get (fun t ht => ?_) fun r => ((get h r).dd ha).congr fun t _ => ?_
  · rw [dd_def, slopeZ, smul_eq_mul,mul_one, add_neg_cancel_left]
    split
    · exact band_dif h ha
    · exact ((band h _ ht).sub (band h _ ha)).const_smul (-a+t)⁻¹
  · rw [dd_def, dd_def, slopeZ, slopeZ]
    split
    · exact get_dif h ha r
    · rw [map_smul,map_sub]

def avg : (K → Orbital) →ₗ[K] Orbital where
  toFun f y := ∫ᶻ x, f x y ∂circleZ
  map_add' f g := funext fun y => integralZ_add circleZ (fun x => f x y) (fun x => g x y)
  map_smul' c f := funext fun y => integralZ_smul circleZ c (fun x => f x y)

omit [Wispy b] [ArcTheory] in
theorem avg_cap [SobTheory] {f : K → Orbital}
    (h : ∀ x, SchwartzCap b M (f x)) (hl : Lifts (Function.uncurry f)) :
    SchwartzCap b M (avg f) := by
  have g t (_ : t ∈ circleZ.set) := (h t).band
  have L := hl.mono (Set.subset_univ (circleZ.set ×ˢ Set.univ))
  refine schwartzCap_iff_sob.mpr
    ⟨phaseBand_integralZ g L (.of_compact MeasureZ.Finite.compact_set ..), fun j => ?_⟩
  refine (KBound.of_le (sob_nonneg ..) (sob_integral_le L g j)).trans ?_
  rcases size_integralZ_le_or_zero (liftsOn_sob L g j) with e | ⟨x,-,le⟩
  · rw [e]; exact .zero
  · rw [circleZ_mass, abs_one, one_mul, Cart.size_k, Cart.size_k] at le
    exact (KBound.of_abs_le le).trans ((schwartzCap_iff_sob.mp (h x)).2 j)

theorem integral_circle [SobTheory] {f : K → K → Orbital}
    (h : ∀ x, FogCap b n M (fun t => f t x))
    (hl : ∀ t ∈ delta, Lifts (Function.uncurry (f t))) :
    FogCap b n M (fun t => avg (f t)) := by
  refine err_iff.mpr fun l hn c hc t ht => ?_
  rw [newtonErr_map]
  refine avg_cap (fun x => ?_) ?_
  · change SchwartzCap c M ((LinearMap.proj x : (K → Orbital) →ₗ[K] Orbital) (newtonErr f l t))
    rw [← newtonErr_map]
    exact err_iff.mp (h x) l hn c hc t ht
  have e : Lifts (Function.uncurry (newton f l t)) :=
    newton_on (p := fun a => Lifts (Function.uncurry a)) (fun _ hx => hl _ (hn.mem hx))
      (.const 0) (fun _ _ => LiftsOn.add) (fun c _ => LiftsOn.smul (.const c)) t
  exact LiftsOn.smul (.const (nodeProd l t)⁻¹) ((hl _ ht).sub e)

theorem bilinear (B : Orbital →ₗ[K] Orbital →ₗ[K] KC)
    (a : ∀ w u : K → Orbital, Arc w → Arc u →
      (∀ t ∈ delta, Band 0 (w t)) → (∀ t ∈ delta, Band 0 (u t)) →
      Arc (fun t => B (w t) (u t)))
    (bb : ∀ w u, SchwartzCap b M w → SchwartzCap b N u → size (B w u) ≲ₖ[b] M*N)
    (h : FogCap b n M w) (g : FogCap b n N u) :
    Fog b n (M*N) (fun t => B (w t) (u t)) := by
  induction n generalizing w u with
  | zero =>
    refine ⟨a _ _ (arc h) (arc g) (band h) (band g),
      fun ht => bb _ _ (h.cap ht) (g.cap ht), fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact bb _ _ (h.cap zero_mem_delta) (g.cap zero_mem_delta)
  | succ n ih =>
    have h₀ := h.cap zero_mem_delta
    have x := ih (dd h zero_mem_delta) (down g (Nat.le_succ _))
    have y := ih (const h₀) (dd g zero_mem_delta)
    refine (((x.add y).unshift).add (.const (bb _ _ h₀ (g.cap zero_mem_delta)))).congr ?_
    intro t _
    beta_reduce
    conv_lhs => lhs; lhs; rw [← sub_zero t]
    rw [smul_add, ← LinearMap.smul_apply, ← map_smul, ← map_smul, smul_ddZ,
      smul_ddZ, map_sub, LinearMap.sub_apply, map_sub, add_assoc, sub_add_cancel, sub_add_cancel]

section
omit [IntegrationTheory] [ArcTheory] [Wispy b]

omit [GenericTheory] in
theorem log_unit {x} (hx : x ≐ₖ[b] 1) : K.log x ≲ₖ[b] 1 := by
  have up y (hy : y ≠ 0) : K.log y ≤ |y| := by
    have h := K.add_one_le_exp (.log |y|)
    rw [K.exp_log (abs_pos.mpr hy),K.log_abs] at h
    exact (le_add_of_nonneg_right zero_le_one).trans h
  have e := hx.2.nz one_ne_zero
  rcases le_total 0 (K.log x) with h|h
  · exact (KBound.of_le h (up _ e)).trans hx.1.abs
  refine KBound.of_abs_le ?_ |>.trans (show x⁻¹ ≲ₖ[b] 1 from inv_one (G := K) ▸ hx.inv.1)
  rw [abs_of_nonpos h, ← K.log_inv]
  exact up _ (inv_ne_zero e)

theorem complex (x : KC) : size x ≲ₖ[b] x.abs :=
  .of_le (Cart.size_nonneg _) (Cart.size_le_iff.mpr
    ⟨x.abs_nonneg, by rintro (_|_); exact x.abs_re_le_abs; exact x.abs_im_le_abs⟩)

variable [SobTheory]
omit [GenericTheory]

theorem sob_cap (h : SchwartzCap b M f) (j) : sob j f ≲ₖ[b] M :=
  (schwartzCap_iff_sob.mp h).2 j

theorem kn_cap (h : SchwartzCap b M f) : knorm2 f ≲ₖ[b] M :=
  sob_zero h.band.softZ ▸ sob_cap h 0

end
variable [SobTheory]

theorem pair [KIPTheory] (h : FogCap b n M w) (g : FogCap b n N u) :
    Fog b n (M*N) (fun t => kip2 (w t) (u t)) :=
  bilinear kip2Linear
    (fun _ _ ha hb hc hd => arc_kip2 ha hb
      (fun _ ht => (hc _ ht).integrableZ) (fun _ ht => (hd _ ht).integrableZ))
    (fun w u hw hu => (complex (kip2 w u)).trans
      ((KBound.of_le (KC.abs_nonneg _) (hw.band.integrableZ.kip2_abs_le
        hu.band.integrableZ)).trans ((kn_cap hw).mul (kn_cap hu)))) h g

theorem perp [KIPTheory] (h : FogCap b n 1 w) (g : FogCap b n M u) :
    FogCap b n M (fun t => u t - kip2 (w t) (u t) • w t) :=
  sub g (by simpa only [one_mul,mul_one] using csmul h (pair h g))

variable [ForceTheory]

theorem test (h : FogCap b n M w) (g : FogCap b n N u) (θ) :
    Fog b n (M*N) (fun t => qTest θ (w t) (u t)) :=
  bilinear (qTestLinear θ)
    (fun _ _ ha hb hc hd => arc_qTest ha hb (.const θ) hc hd le_rfl
      (fun _ _ => by rw [sub_self]; exact .zero))
    (fun w u hw hu => (complex _).trans
      ((abs_qTest hw.band.softZ hu.band.softZ θ).up.trans
        ((sob_cap hw _).mul (kn_cap hu)))) h g

theorem atCenter [ElemTheory] [KIPTheory] (h : FogCap b n M w) (g : FogCap b n N u)
    {t : K → K} (f' : Fog b n 1 t) (ht : t 0 ≐ₖ[b] 1) (d θ) :
    Fog b n (M*N) (fun x => qAt d (t x) θ (w x) (u x)) := by
  have p := pair g h
  rw [mul_comm N] at p
  unfold qAt
  split_ifs
  · exact (test h g θ).add (by simpa using (f'.log ht.2 (log_unit ht)).smul p)
  · exact p
  · exact .zero

end

section
/-! ### Uniform estimates for the centered force -/
variable [Zoom] {b : Budget} {M N P s t : K} {w v u : Orbital}

theorem cap_mono (h : SchwartzCap b M w) (le : M ≲ₖ[b] N) : SchwartzCap b N w :=
  ⟨h.band, fun _ _ _ _ hv => (h.bound _ _ _ _ hv).trans le⟩

section
variable [ArcTheory] [GenericTheory]

theorem cap_add (h : SchwartzCap b M w) (g : SchwartzCap b M v) :
    SchwartzCap b M (w+v) :=
  (add (n := 0) (const h) (const g)).cap zero_mem_delta

theorem cap_neg (h : SchwartzCap b M w) : SchwartzCap b M (-w) :=
  (neg (n := 0) (const h)).cap zero_mem_delta

theorem cap_sub (h : SchwartzCap b M w) (g : SchwartzCap b M v) :
    SchwartzCap b M (w-v) :=
  (sub (n := 0) (const h) (const g)).cap zero_mem_delta

end

theorem price_zero [Wispy b] (h : s ≲ₖ[b] 1) : Price 0 s := by
  rw [price_iff_kbound, mon_zero]
  exact h.mono Wispy.le_thin

theorem price_ratio [Wispy b] (h : s / t ≲ₖ[b] 1) : Price (0-0) (s / t) :=
  by rw [sub_zero]; exact price_zero h

section
variable [QuadTheory]

theorem band_center [Wispy b] (hw : Band 0 w) (hv : Band 0 v) (hu : Band 0 u)
    (hs : s ≠ 0) (ht : t ≠ 0) (h : s / t ≲ₖ[b] 1) (d θ) :
    Band 0 (qCenterβ d s t θ w v u) :=
  (band_logTrapβ hw hv hu le_rfl le_rfl hs ht (price_ratio h) d θ).sub
    (hu.const_smul (qAt d t θ w v))

variable [SobTheory]

theorem cap_rot (h : SchwartzCap b M w) (θ) : SchwartzCap b M (qRot θ w) :=
  schwartzCap_iff_sob.mpr ⟨band_qRot h.band le_rfl θ,
    fun j => sob_qRot h.band.softZ j θ ▸ sob_cap h j⟩

theorem cap_dil (h : SchwartzCap b M w) : SchwartzCap b M (qDilGen w) :=
  schwartzCap_iff_sob.mpr ⟨phaseBand_qDilGen h.band,
    fun _ => (sob_qDilGen h.band.softZ _).up.trans (sob_cap h _)⟩
end

variable [ForceTheory]

theorem center_eq (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u)
    (hs : s ≠ 0) (ht : t ≠ 0) (θ) :
    qCenterβ [] s t θ w v u = qCenterβ [] (s/t) 1 θ w v u := by
  have hn := div_ne_zero hs ht
  rw [qCenterβ_nil hw hv hu hs ht, qCenterβ_nil hw hv hu hn one_ne_zero]
  congr 1
  funext y
  unfold qCPot
  simp only [qPot_eq hw hv hs ht, qPot_eq hw hv hn one_ne_zero, div_one, add_sub_add_right_eq_sub]

variable [SobTheory] [Wispy b]

theorem cap_small (hw : SchwartzCap b M w) (hv : SchwartzCap b N v)
    (hu : SchwartzCap b P u) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s / t ≲ₖ[b] 1) (he : |s/t| ≤ 1) (θ) :
    SchwartzCap b (s/t*M*N*P) (qCenterβ [] s t θ w v u) := by
  have field : QField 0 (qCPot s t θ w v) :=
    (field_qPot hw.band hv.band le_rfl ht (price_ratio h) θ).sub (.const _)
  rw [qCenterβ_nil hw.band.softZ hv.band.softZ hu.band.softZ hs ht]
  refine schwartzCap_iff_sob.mpr ⟨band_qAct field hu.band le_rfl θ, fun j => ?_⟩
  have bb := fieldBound_qPot_tail hw.band.softZ hv.band.softZ hs ht he 1 le_rfl θ j
  have e : qTaylor 1 (qPot s t θ w v) = fun _ => qPot s t θ w v 0 := by
    funext y
    simp [qTaylor]
  rw [e, pow_one] at bb
  exact (sob_qAct field hu.band.softZ bb θ).up.trans
    ((((KBound.rfl.abs).mul (sob_cap hw _)).mul (sob_cap hv _)).mul (sob_cap hu _))

variable [ArcTheory] [GenericTheory]

theorem cap_unit (hw : SchwartzCap b M w) (hv : SchwartzCap b N v)
    (hu : SchwartzCap b P u) (h : s ≐ₖ[b] 1) (θ) :
    SchwartzCap b (M*N*P) (qCenterβ [] s 1 θ w v u) := by
  have hs := h.2.nz one_ne_zero
  have p : Price (0-0) (s/1) := price_ratio (by rw [div_one]; exact h.1)
  have field := field_qPot hw.band hv.band le_rfl one_ne_zero p θ
  refine cap_sub (show SchwartzCap b (M*N*P) (qAct θ (qPot s 1 θ w v) u) from ?_) ?_
  · refine schwartzCap_iff_sob.mpr ⟨band_qAct field hu.band le_rfl θ, fun j => ?_⟩
    have bb := fieldBound_qPot hw.band.softZ hv.band.softZ hs one_ne_zero θ j
    simp only [div_one,K.log_one,abs_zero,add_zero] at bb
    have a := (KBound.rfl.add h.1.abs).pow j
    rw [one_pow] at a
    have al := a.mul_left (KBound.rfl.add (log_unit h).abs)
    exact (sob_qAct field hu.band.softZ bb θ).up.trans
      (((al.mul_left (sob_cap hw _)).mul (sob_cap hv _)).mul (sob_cap hu _))
  · have a : Cart.size (qAt [] 1 θ w v) ≲ₖ[b] M*N := by
      simp only [qAt,ite_true,K.log_one,zero_smul,add_zero]
      exact (complex _).trans ((abs_qTest hw.band.softZ hv.band.softZ θ).up.trans
        ((sob_cap hw _).mul (kn_cap hv)))
    exact (csmul (n := 0) (const hu) (.const a)).cap zero_mem_delta

variable [QuadTheory]

theorem cap_one (hw : SchwartzCap b M w) (hv : SchwartzCap b N v)
    (hu : SchwartzCap b P u) (hs : s ≠ 0) (ht : t ≠ 0) (h : s / t ≲ₖ[b] 1)
    {d : List TrapD} (hd : .angle ∉ d) (θ) :
    SchwartzCap b (s/t*M*N*P) (qCenterβ d s t θ w v u) := by
  induction d generalizing w v with
  | nil =>
    rcases le_total |s/t| 1 with he|he
    · exact cap_small hw hv hu hs ht h he θ
    have hr : s/t ≐ₖ[b] 1 := ⟨h, .of_abs_le (by rwa [abs_one])⟩
    rw [center_eq hw.band.softZ hv.band.softZ hu.band.softZ hs ht]
    refine cap_mono (cap_unit hw hv hu hr θ) ?_
    exact ((by simpa using hr.2.mul (KBound.refl M) : M ≲ₖ[b] s/t*M).mul .rfl).mul .rfl
  | cons i d ih =>
    rw [List.mem_cons, not_or] at hd
    obtain ⟨hi,hd⟩ := hd
    have a : SchwartzCap b (s/t*M*N*P) (qCenterβ (.t :: d) s t θ w v u) := by
      rw [qCenterβ_t hw.band.softZ hv.band.softZ hu.band.softZ hs ht hd]
      exact cap_add (ih (cap_rot (cap_dil (cap_rot hw _)) _) hv hd)
        (ih hw (cap_rot (cap_dil (cap_rot hv _)) _) hd)
    cases i with
    | s =>
      rw [qCenterβ_s hw.band.softZ hv.band.softZ hu.band.softZ hs ht hd]
      exact cap_neg a
    | t => exact a
    | angle => exact (hi rfl).elim

theorem cap_two (hw : SchwartzCap b M w) (hv : SchwartzCap b N v)
    (hu : SchwartzCap b P u) (hs : s ≠ 0) (ht : t ≠ 0) (h : s / t ≲ₖ[b] 1)
    (htw : QTwin w v) {d : List TrapD} (hd : .angle ∉ d) (θ) :
    SchwartzCap b ((s/t)^2*M*N*P) (qCenterβ d s t θ w v u) := by
  rcases le_total |s/t| 1 with he|he
  · exact schwartzCap_iff_sob.mpr ⟨band_center hw.band hv.band hu.band hs ht h d θ,
      fun j => (sob_qCenterβ hw.band.softZ hv.band.softZ hu.band.softZ hs ht htw he hd θ j).up.trans
        (((KBound.rfl.mul (sob_cap hw _)).mul (sob_cap hv _)).mul (sob_cap hu _))⟩
  · have le : s/t ≲ₖ[b] (s/t)^2 :=
      .of_abs_le (by rw [abs_pow]; exact le_self_pow₀ he (by decide))
    exact cap_mono (cap_one hw hv hu hs ht h hd θ) (((le.mul .rfl).mul .rfl).mul .rfl)

end

variable [Zoom] [ArcTheory] [GenericTheory] {b : Budget} [Wispy b]
variable {n : ℕ} {M N P : K} {w v u : K → Orbital} {s t : K → K}

def Parity (c : K) (w : K → Orbital) : Prop :=
  ∀ x ∈ delta, ∀ y, w x (-y) = c • w x y

theorem deriv_parity {c} (h : FogCap b n M w) (e : Parity c w) :
    Parity c (fun x => difZ w x 1) := by
  intro x hx y
  beta_reduce
  rw [(hasDifZ h hx).difZ]
  exact ((((arc h y).hasDifZ hx 1).const_smul c).congr (by
    filter_upwards [mem_nhdsZ.mpr (WideZ.delta.near hx)]
      using fun _ ht => (e _ ht y).symm)).difZ

theorem rel_high (h : Fog b n (s 0) s) (he : s 0 ≠ 0) :
    ∀ x ∈ delta, High (2*0) (s x / s 0 - 1) := by
  have f := h.div (Fog.constK .rfl) (KBound.refl (s 0))
  rw [div_self he] at f
  intro x hx
  simpa only [div_self he, mul_zero] using
    f.arc.high_sub (fun _ => f.price .one) hx zero_mem_delta

omit [ArcTheory] [GenericTheory] [Wispy b] in
theorem div_le {x y} (h : x ≲ₖ[b] y) (hy : y ≠ 0) : x/y ≲ₖ[b] 1 := by
  simpa only [div_eq_mul_inv, mul_inv_cancel₀ hy] using h.mul (KBound.refl y⁻¹)

theorem smul_logderiv (h : FogCap b n M w) (hs : Fog b (n+1) (s 0) s) (he : s 0 ≠ 0) :
    FogCap b n M (fun x => (difZ s x 1 / s x) • w x) := by
  simpa only [div_self he, one_mul] using smul h (hs.deriv.div (hs.down (Nat.le_succ _)) .rfl)

variable [IntegrationTheory]

theorem of_deriv (h : FogCap b 0 M w)
    (g : FogCap b n M (fun t => difZ w t 1)) :
    FogCap b (n+1) M w :=
  of_get (band h) fun r => Fog.of_deriv (get h r).arc (get h r).center
    ((get g r).congr fun _ ht => (get_dif h ht r).symm)

variable [QuadTheory] [SobTheory] [ForceTheory]

theorem center_order {k : ℕ} (hw : FogCap b n M w) (hv : FogCap b n N v)
    (hu : FogCap b n P u) (hs : Fog b n (s 0) s) (ht : Fog b n (t 0) t)
    (he : s 0 ≠ 0) (hle : s 0 ≲ₖ[b] t 0)
    (hk : k = 1 ∨ (k = 2 ∧ ∃ c : K, c^2 = 1 ∧ Parity c w ∧ Parity c v))
    {d : List TrapD} (hd : .angle ∉ d) (θ) :
    FogCap b 0 ((s 0/t 0)^k * M*N*P)
      (fun x => qCenterβ d (s x) (t x) θ (w x) (v x) (u x)) := by
  have f := hle.nz he
  have g := div_le hle f
  have hcap x (hx : x ∈ delta) :
      SchwartzCap b ((s 0/t 0)^k * M*N*P)
        (qCenterβ d (s x) (t x) θ (w x) (v x) (u x)) := by
    have le := (hs.div ht .rfl).val hx
    have s' := (hs.same .rfl hx).2.nz he
    have t' := (ht.same .rfl hx).2.nz f
    refine cap_mono ?_ ((((le.pow k).mul .rfl).mul .rfl).mul .rfl)
    rcases hk with rfl | ⟨rfl,c,hc,ha,hb⟩
    · rw [pow_one]
      exact cap_one (hw.cap hx) (hv.cap hx) (hu.cap hx) s' t' (le.trans g) hd θ
    · exact cap_two (hw.cap hx) (hv.cap hx) (hu.cap hx) s' t' (le.trans g)
        ⟨c,hc,ha x hx,hb x hx⟩ hd θ
  refine coeff_iff.mpr ⟨arc_qCenterβ (arc hw) (arc hv) (arc hu) hs.arc ht.arc (.const θ)
    (band hw) (band hv) (band hu) le_rfl le_rfl (price_ratio g)
    (rel_high hs he) (rel_high ht f)
    (fun _ _ => by rw [sub_self]; exact .zero) d, hcap, fun j hj => ?_⟩
  rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
  exact hcap 0 zero_mem_delta

theorem centerTrap {k : ℕ} (hw : FogCap b n M w) (hv : FogCap b n N v)
    (hu : FogCap b n P u) (hs : Fog b n (s 0) s) (ht : Fog b n (t 0) t)
    (he : s 0 ≠ 0) (hle : s 0 ≲ₖ[b] t 0)
    (hk : k = 1 ∨ (k = 2 ∧ ∃ c : K, c^2 = 1 ∧ Parity c w ∧ Parity c v))
    {d : List TrapD} (hd : .angle ∉ d) (θ) :
    FogCap b n ((s 0/t 0)^k * M*N*P)
      (fun x => qCenterβ d (s x) (t x) θ (w x) (v x) (u x)) := by
  induction n generalizing w v u d with
  | zero => exact center_order hw hv hu hs ht he hle hk hd θ
  | succ n ih =>
    have f := hle.nz he
    have w' := down hw (Nat.le_succ _)
    have v' := down hv (Nat.le_succ _)
    have u' := down hu (Nat.le_succ _)
    have s' := hs.down (Nat.le_succ _)
    have t' := ht.down (Nat.le_succ _)
    refine of_deriv (center_order hw hv hu hs ht he hle hk hd θ) ?_
    have a := ih (deriv hw) v' u' s' t'
      (hk.imp_right fun ⟨p,c,hc,y,z⟩ => ⟨p,c,hc,deriv_parity hw y,z⟩) hd
    have b' := ih w' (deriv hv) u' s' t'
      (hk.imp_right fun ⟨p,c,hc,y,z⟩ => ⟨p,c,hc,y,deriv_parity hv z⟩) hd
    have c := ih w' v' (deriv hu) s' t' hk hd
    have S := smul_logderiv (ih (d := .s::d) w' v' u' s' t' hk (by simp [hd])) hs he
    have T := smul_logderiv (ih (d := .t::d) w' v' u' s' t' hk (by simp [hd])) ht f
    refine congr (add (add (add (add a b') c) S) T) fun x hx => ?_
    have eq := (hasDifZ_qCenterβ_arc (arc hw) (arc hv) (arc hu) hs.arc ht.arc (.const θ)
      (fun _ hy => (band hw _ hy).softZ) (fun _ hy => (band hv _ hy).softZ)
      (fun _ hy => (band hu _ hy).softZ)
      hx ((hs.same .rfl hx).2.nz he) ((ht.same .rfl hx).2.nz f) hd 1).difZ.symm
    simpa only [difZ_const,zero_smul,add_zero,sub_zero] using eq

theorem rawTrap [ElemTheory] [KIPTheory] (hw : FogCap b n M w) (hv : FogCap b n N v)
    (hu : FogCap b n P u) (hs : Fog b n (s 0) s) (ht : Fog b n 1 t)
    (he : s 0 ≠ 0) (hle : s 0 ≲ₖ[b] 1) (hf : t 0 ≐ₖ[b] 1)
    {d : List TrapD} (hd : .angle ∉ d) (θ) :
    FogCap b n (M*N*P)
      (fun x => logTrapβ d (s x) (t x) θ (w x) (v x) (u x)) := by
  have r := hle.trans hf.2
  have a := centerTrap hw hv hu hs (ht.mono hf.2) he r (.inl rfl) hd θ
  rw [pow_one] at a
  have b' := mono a ((((div_le r (r.nz he)).mul_left .rfl).mul .rfl).mul .rfl)
  exact congr (add b' (csmul hu (atCenter hw hv ht hf d θ))) fun _ _ => sub_add_cancel ..

end Murk

theorem makeFogTrapTheory [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    [KIPTheory] [SobTheory] [QuadTheory] [ForceTheory] : FogTrapTheory where
  coeff_iff := Murk.coeff_iff
  err_iff := Murk.err_iff
  of_nodes := Murk.of_nodes
  vanishing h := Murk.vanishing h
  interp h := Murk.interp h
  interp_short h := Murk.interp_short h
  of_short := Murk.of_short
  basic := Murk.basic
  arc := Murk.arc
  eval := Murk.eval
  mono h := Murk.mono h
  up := Murk.up
  down := Murk.down
  congr h := Murk.congr h
  comp := Murk.comp
  deriv := Murk.deriv
  dd h := Murk.dd h
  const := Murk.const
  zero := Murk.zero
  add h := Murk.add h
  sub h := Murk.sub h
  neg := Murk.neg
  sum := Murk.sum
  smul h := Murk.smul h
  csmul h := Murk.csmul h
  linear h := Murk.linear h
  integral_circle := Murk.integral_circle
  pair h := Murk.pair h
  perp := Murk.perp
  atCenter h := Murk.atCenter h
  centerTrap hw _ _ _ _ hv hu _ _ hs ht he hle _ hk := Murk.centerTrap hw hv hu hs ht he hle hk
  rawTrap hw _ _ _ _ hv hu := Murk.rawTrap hw hv hu

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeFogTrapTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
