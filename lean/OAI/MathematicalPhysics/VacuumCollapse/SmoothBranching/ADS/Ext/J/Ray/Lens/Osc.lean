module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Tiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Oscillator normal form

Here we get an exact germ-normalization, by a cohomological
fixed point near zero transverse position and velocity. This is
for the stationary pilot (before there are any spatial-dependent
perturbations). For this step we need very little of the arithmetic:
a gap for `j + h Φ` even restricted to valuation-integral oscillator
harmonics `h`.

In detail, we solve for a phase correction `T`, and (necessarily)
a corrected action Hamiltonian; we do **not** iterate the BNF Lie
transformations. This formulation in mixed generating functions is
also useful at read-out time. The equation has the form
```
  LT + quadratic(T) + ε(T) = C(x+Tr)
```
with some arguments suppressed. Here
* `L` is the linear transport (constant clock velocity 1, oscillator
  rotation velocity Φ);
* `ε` is an input to the problem, vanishing to cubic order;
* `C` is required to be invariant under both rotation and clock shift,
  i.e., depend only on the action (and the pitch);
* on the right its argument in position is shifted by `Tr`, derivative
  with respect to the oscillator momentum.

Introducing the forcing `f=C−LT`, we get `T` and `C` from `f` by a
time-domain integral. It annihilates nonconstant harmonics by the
gap (so `C` is as required), including on axis. This reduces to a
fixed point equation for the single scalar field `f`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Osc

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

open T.Glide

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

variable {I R : Type} [Reps I R]

/-- Setup for a family of oscillator problems. Unit fee
`w` equals `g * 0.00001` on both budgets. -/
structure Setup (I : Type) where
  w : ℝ
  Φ : I → K

structure Ready (p : Setup I) : Prop where
  pos : 0 < p.w
  lifts : Lifts p.Φ
  speed (i) : Price 0 (p.Φ i)
  gap {i j h} : IntK j → IntK h → Price 0 h → (j ≠ 0 ∨ h ≠ 0) →
    Low (50*p.w) (j + h * p.Φ i)

abbrev Z := K × K × K
/-- Clock, pitch, position, momentum. -/
abbrev Loc := K × Z
abbrev Wave (I : Type) := I → Loc → K

variable (p : Setup I)

abbrev width := 120 * p.w

def tiles : Tiles (fun _ : I => K) Loc := fun _ a => disc (width p) (a,0)

def pockets : Tiles (fun _ : I => K) (Loc × K) :=
  fun _ a => disc (width p) ((a,0),0)

abbrev In (y : Loc) := High (width p) y.2

theorem open_tiles : (tiles p).Open :=
  ⟨width p, fun _ _ _ hy => disc_subset hy⟩

def clock (y : Loc) (v : K) : Loc := (y.1 + v,y.2)

def Period (f : Wave I) : Prop :=
  ∀ i y, In p y → ∀ v, Turn v → f i (clock y v) = f i y

def Cubic (c : ℝ) (f : Wave I) : Prop :=
  ∀ i y, In p y → ∀ v, width p ≤ v → Price v y.2 → Price (3*v-c) (f i y)

structure Mist (e : I → Loc × K → K) : Prop where
  good : Good (pockets p) e
  periodic (i y) : In p y → ∀ b, High (width p) b → ∀ v, Turn v →
    e i (clock y v,b) = e i (y,b)
  small (i y) : In p y → ∀ b, High (width p) b →
    ∀ v, width p ≤ v → Price v y.2 → Price v b → Price (3*v-p.w) (e i (y,b))

/-- Position shift used to read the new correction. -/
def bump (y : Loc) (v : K) : Loc := (y.1, y.2.1, y.2.2.1+v, y.2.2.2)

def spin (b : K) (x : K × K) : K × K :=
  (K.cos b*x.1 + K.sin b*x.2, K.cos b*x.2 - K.sin b*x.1)

def drift (v : K × K) (y : Loc) : Loc := (y.1+v.1,y.2.1,spin v.2 y.2.2)

def da : Loc := (1,0)
def dx : Loc := (0,0,1,0)
def dr : Loc := (0,0,0,1)

def vec (i : I) (y : Loc) : Loc := (1,0,p.Φ i * y.2.2.2, -p.Φ i * y.2.2.1)

structure Answer (e : I → Loc × K → K) (T C : Wave I) : Prop where
  T_good : Good (tiles p) T
  C_good : Good (tiles p) C
  T_cost : Cubic p (52*p.w) T
  C_cost : Cubic p p.w C
  periodic : Period p T
  radial (i y) : In p y → ∀ v, C i (drift v y) = C i y
  eqn (i y) : In p y →
    difZ (T i) y (vec p i y) +
      p.Φ i / 2 * ((difZ (T i) y dx)^2 - (difZ (T i) y dr)^2) +
      e i (y, difZ (T i) y dx) =
    C i (bump y (difZ (T i) y dr))

/-! ## Geometry -/

section

variable {p}

theorem mem_tile {y a} {i} : y ∈ tiles p i a ↔ High (width p) (y.1-a) ∧ In p y := by
  simp [tiles, mem_disc, In, high_prod_iff]

theorem own_tile {i} {y} (hy : In p y) : y ∈ tiles p i y.1 :=
  mem_tile.mpr ⟨by simp, hy⟩

theorem mem_pocket {y b a} {i} :
    (y,b) ∈ pockets p i a ↔ y ∈ tiles p i a ∧ High (width p) b := by
  simp [pockets, tiles, mem_disc, high_prod_iff]

theorem bump_in {y v} (hy : In p y) (hv : High (width p) v) : In p (bump y v) :=
  hy.fst.pair ((hy.snd.fst.add hv).pair hy.snd.snd)

theorem bump_price {q : ℝ} {y v} (hy : Price q y.2) (hv : Price q v) :
    Price q (bump y v).2 :=
  hy.fst.pair ((hy.snd.fst.add hv).pair hy.snd.snd)

theorem bump_mem {i a} {y v} (hy : y ∈ tiles p i a) (hv : High (width p) v) :
    bump y v ∈ tiles p i a := by
  rw [mem_tile] at hy ⊢
  exact ⟨hy.1, bump_in hy.2 hv⟩

theorem bump_sub {q : ℝ} (y) {v v'} (h : Price q (v-v')) :
    Price q (bump y v - bump y v') := by
  simpa [price_prod_iff,bump]

theorem bump_diff {q : ℝ} (y) {v} (h : Price q v) : Price q (bump y v - y) := by
  simpa [price_prod_iff,bump]

theorem good_bump {f : Wave I} (hf : Good (tiles p) f) :
    Good (tiles p) (fun i y => bump y (f i y)) :=
  Good.id.fst.pair (Good.id.snd.fst.pair ((Good.id.snd.snd.fst.add hf).pair Good.id.snd.snd.snd))

theorem drift_zero (y) : drift 0 y = y := by simp [drift,spin]

theorem drift_add (v u y) : drift (v+u) y = drift v (drift u y) := by
  ext <;> simp only [drift, spin, Prod.fst_add, Prod.snd_add, K.cos_add, K.sin_add] <;> ring

theorem drift_price (v) {q y} (hy : Price q y.2) : Price q (drift v y).2 := by
  rw [← zero_add q]
  exact (by simpa using hy.fst : Price (0 + q) y.2.1).pair
    ((((Price.cos _).mul hy.snd.fst).add ((Price.sin _).mul hy.snd.snd)).pair
      (((Price.cos _).mul hy.snd.snd).sub ((Price.sin _).mul hy.snd.fst)))

theorem drift_in (v) {y} (hy : In p y) : In p (drift v y) :=
  let ⟨q,h,hy⟩ := hy
  ⟨q,h,drift_price _ hy⟩

theorem hol_drift (v) {S} : Hol (drift v) S := by unfold drift spin; zmove

theorem lifts_drift : Lifts (Function.uncurry drift) := by unfold drift spin; zmove

theorem drift_clock (v y b) : drift v (clock y b) = clock (drift v y) b := by
  simp [drift, clock, add_right_comm y.1]

theorem drift_turn {v : K × K} (h : Turn v.2) (y) : drift v y = clock y v.1 := by
  have e := IntK.wave_eq_one h
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')] at e
  rw [drift, spin, ← KC.phase_re, ← KC.phase_im, e]
  simp [clock]

end

/-! ## Homological inverse -/

abbrev duration := mon (-(51 * p.w))
def step (i : I) : K × K := (duration p,duration p * p.Φ i)

def sample (f : Wave I) (i : I) (y : Loc) (t : K) :=
  f i (drift (t • step p i) y)

def phase (f : Wave I) : Wave I := fun i y => duration p * Kernel.prim (sample p f i y)

def mean (f : Wave I) : Wave I := fun i y => Kernel.avg (sample p f i y)

variable {p} {f g : Wave I}

theorem sample_lifts (hp : Ready p) (hf : Good (tiles p) f) :
    LiftsOn (fun z : (I × Loc) × K => sample p f z.1.1 z.1.2 z.2)
      ((tiles p).region ×ˢ Set.univ) := by
  unfold sample
  refine hf.lifts.comp (f := fun z : (I × Loc) × K =>
      (z.1.1, drift (z.2 • step p z.1.1) z.1.2)) ?_ ?_
  · unfold step
    zmove [lifts_drift,hp.lifts] <;> zside
  · rintro z ⟨⟨a,h⟩,_⟩
    exact ⟨_,own_tile (drift_in _ (mem_tile.mp h).2)⟩

theorem sample_row (hp : Ready p) (hf : Good (tiles p) f) (i) {y} (hy : In p y) (S) :
    LiftsOn (sample p f i y) S :=
  (sample_lifts hp hf).comp (f := fun t => ((i,y),t)) (.pair (.const _) .id)
    (fun _ _ => ⟨⟨_,own_tile hy⟩,trivial⟩)

theorem sample_hol (hf : Good (tiles p) f) (i a t) :
    Hol (fun y => sample p f i y t) (tiles p i a) := by
  let v := t • step p i
  refine (hf.hol i (a+v.1)).comp (hol_drift v) (fun y hy => mem_tile.mpr ?_)
  obtain ⟨h,hy⟩ := mem_tile.mp hy
  exact ⟨by simpa [drift,v] using h, drift_in v hy⟩

theorem phase_period (hf : Period p f) : Period p (phase p f) := by
  intro i y hy v hv
  unfold phase
  congr 1
  refine Kernel.prim_congr (fun t _ => ?_)
  rw [sample, sample, drift_clock, hf _ _ (drift_in _ hy) _ hv]

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
variable [IntegrationTheory] [GenericTheory]

theorem mean_good (hp : Ready p) (hf : Good (tiles p) f) :
    Good (tiles p) (mean p f) := by
  constructor
  · exact Kernel.lifts_avg ((sample_lifts hp hf).mono (fun _ h => ⟨h.1,trivial⟩))
  · intro i a c hc hm
    exact Kernel.arc_avg (fun u _ => sample_hol hf i a u hc hm)
      (fun t ht => sample_row hp hf i (mem_tile.mp (hm ht)).2 _)

omit [ArcTheory] in
theorem phase_good (hp : Ready p) (hf : Good (tiles p) f) :
    Good (tiles p) (phase p f) := by
  refine Good.const_mul (g := fun i y => Kernel.prim (sample p f i y)) ?_ _
  constructor
  · exact Kernel.lifts_prim ((sample_lifts hp hf).mono (fun _ h => ⟨h.1,trivial⟩))
  · intro i a c hc hm
    exact Kernel.arc_prim (fun u _ => sample_hol hf i a u hc hm)
      (fun t ht => sample_row hp hf i (mem_tile.mp (hm ht)).2 _)

theorem kernel_price (hp : Ready p) (hf : Good (tiles p) f) {i y} (hy : In p y)
    {q} (h : ∀ v, Price q (f i (drift v y))) :
    Price (q - 51 * p.w) (phase p f i y) ∧ Price q (mean p f i y) := by
  have hl := sample_row hp hf i hy unitZ.set
  have hd : Price (-(51 * p.w)) (duration p) := .mon _
  constructor
  · rw [sub_eq_add_neg, add_comm]
    exact hd.mul (Kernel.price_prim hl (fun _ _ => h _))
  · exact Kernel.price_avg hl (fun _ _ => h _)

theorem kernel_cubic (hp : Ready p) (hf : Good (tiles p) f)
    (h : Cubic p p.w f) : Cubic p (52*p.w) (phase p f) ∧ Cubic p p.w (mean p f) := by
  constructor <;> intro i y hy v hv hy'
  · rw [show 3*v - 52*p.w = 3*v - p.w - 51*p.w by ring]
    exact (kernel_price hp hf hy (fun t => h i _ (drift_in t hy) _ hv (drift_price t hy'))).1
  · exact (kernel_price hp hf hy (fun t => h i _ (drift_in t hy) _ hv (drift_price t hy'))).2

theorem kernel_over (hp : Ready p) (hf : Good (tiles p) f) (hg : Good (tiles p) g) {q}
    (h : Over (tiles p) q f g) :
    Over (tiles p) (q - 51*p.w) (phase p f) (phase p g) ∧
    Over (tiles p) q (mean p f) (mean p g) := by
  let d i y := f i y - g i y
  have k i a y (hy : y ∈ tiles p i a) :=
    kernel_price hp (hf.sub hg) (mem_tile.mp hy).2 (fun t =>
      h i _ _ (own_tile (drift_in t (mem_tile.mp hy).2)))
  have e i y : sample p f i y =
      fun t => sample p d i y t + sample p g i y t := by
    funext t
    simp [sample,d]
  constructor <;> intro i a y hy
  · rw [phase, phase, e, Kernel.prim_add, mul_add, add_sub_cancel_right]
    exact (k i a y hy).1
  · rw [mean, mean, e, Kernel.avg_add, add_sub_cancel_right]
    exact (k i a y hy).2

theorem phase_dif (hp : Ready p) (hf : Good (tiles p) f)
    (i y) (hy : In p y) :
    difZ (phase p f i) y (vec p i y) = mean p f i y - f i y := by
  let l (t : K) := drift (t • step p i) y
  have l0 : l 0 = y := by simp [l,drift_zero]
  have d (v : K) := HasDifZ.id (x := (0 : K)) (v := 1) |>.mul (.const v)
  have hl : HasDifZ l 0 1 (duration p • vec p i y) := by
    have c := d (duration p * p.Φ i)
    have a (x : K) := c.cos.mul (.const x)
    have b (x : K) := c.sin.mul (.const x)
    simpa [l,drift,step,spin,vec,mul_assoc] using
      ((HasDifZ.const y.1).add (d (duration p))).pair
        ((HasDifZ.const y.2.1).pair
          (((a y.2.2.1).add (b y.2.2.2)).pair ((a y.2.2.2).sub (b y.2.2.1))))
  have ho := ((phase_good hp hf).hol i y.1).atZ
    ((WideZ.disc _ _).near (own_tile (i:=i) hy))
  have h := hl.comp (g := phase p f i) (by rwa [l0])
  rw [l0, ho.difZ_dir_smul] at h
  have h' := (HasDifZ.const (duration p)).mul (Kernel.slope (sample_row hp hf i hy _))
  have efun (t : K) : phase p f i (l t) =
      duration p * Kernel.prim (fun u => sample p f i y (u+t)) := by
    simp only [sample, add_smul, drift_add]; rfl
  simp only [efun] at h
  have e := h.uniq h'
  rw [zero_mul, zero_add, smul_eq_mul] at e
  have sy : sample p f i y 0 = f i y := congrArg _ l0
  rw [sy] at e
  exact mul_left_cancel₀ ((ExactPrice.mon _).ne_zero) e

theorem mean_radial [FourierTheory] (hp : Ready p) (hf : Good (tiles p) f)
    (ht : Period p f) (i y) (hy : In p y) (v) :
    mean p f i (drift v y) = mean p f i y := by
  let τ := 2*K.pi
  have τ0 : τ ≠ 0 := mul_ne_zero two_ne_zero K.pi_pos.ne'
  let g (x : K × K) := f i (drift (τ • x) y)
  have hg : Spec CartInt g := by
    constructor
    · refine hf.lifts.comp (f := fun x : K × K => (i,drift (τ • x) y)) ?_ ?_
      · zmove [lifts_drift]; zside
      · exact fun _ _ => ⟨_,own_tile (drift_in _ hy)⟩
    · intro x z hz
      rw [cartInt_prod,cartInt_k,cartInt_k] at hz
      have e {a} (h : IntK a) : Turn (τ * a) := by
        change IntK (τ*a/τ)
        rwa [mul_div_cancel_left₀ _ τ0]
      unfold g
      rw [add_comm x z,smul_add,drift_add,drift_turn (e hz.2)]
      exact ht _ _ (drift_in _ hy) _ (e hz.1)
    · exact fun hk _ => hk
  let w : K × K := (0, 1)
  have τp : Price 0 τ := by unfold τ; zprice []
  have ha (x : K × K) : Arc (fun t => g (x + t • w)) := by
    refine hf.hol i (y.1 + τ*x.1)
      (g := fun t => drift (τ • (x+t • w)) y) ?_ ?_
    · unfold drift spin; zmove [@Arc.cos,@Arc.sin]
      all_goals
        intro t ht
        simpa [w,mul_add] using τp.mul (mem_delta.mp ht).price
    · intro t ht
      exact mem_tile.mpr ⟨by simp [drift,w], drift_in _ hy⟩
  let d := τ⁻¹ • step p i
  have filtered := (hg.narrow ha).filter d
  have value (v : K × K) :
      mean p f i (drift v y) = Kernel.avg (fun t => g (τ⁻¹ • v + t • d)) := by
    refine Kernel.avg_congr (fun t _ => ?_)
    rw [sample]
    unfold g
    rw [add_comm,smul_add,smul_comm τ t]
    simp [d,smul_inv_smul₀ τ0,drift_add]
  rw [value, ← drift_zero y]
  rw [value, smul_zero, ← zero_add (τ⁻¹ • v)]
  refine filtered.invariant ?_ 0
  rintro k ⟨⟨hk,hw⟩,hd⟩
  rw [cartInt_prod,cartInt_k,cartInt_k] at hk
  have kw : Price 0 k.2 := by simpa [w,pairZ_prod,pairZ_k] using hw
  suffices kz : k.1 = 0 ∧ k.2 = 0 by simp [pairZ_prod,kz.1,kz.2]
  by_contra! hn
  have kl := hp.gap (i := i) hk.1 hk.2 kw (or_iff_not_imp_left.mpr fun h => hn (not_not.mp h))
  have eq : τ * pairZ k d = duration p * (k.1 + k.2 * p.Φ i) := by
    simp [d,step,pairZ_prod,pairZ_k]
    field_simp
  have kb : Price 0 (duration p * (k.1 + k.2 * p.Φ i)) := by
    simpa [eq] using τp.mul hd
  zprice [kb,kl,hp.pos]

end

/-! ## Nonlinear solve -/

variable {e : I → Loc × K → K}

theorem Cubic.all {c} (h : Cubic p c f) {i a y} (hy : y ∈ tiles p i a) :
    Price (3*width p - c) (f i y) :=
  let k := (mem_tile.mp hy).2
  h _ _ k _ le_rfl k.price

theorem Mist.all (h : Mist p e) {i a y} (hy : y ∈ pockets p i a) :
    Price (3*width p - p.w) (e i y) :=
  let ⟨k,l⟩ := mem_pocket.mp hy
  let hk := (mem_tile.mp k).2
  h.small _ _ hk _ l _ le_rfl hk.price l.price

theorem dx_price : Price 0 dx := by simp [dx,price_prod_iff,Price.one]
theorem dr_price : Price 0 dr := by simp [dr,price_prod_iff,Price.one]

variable [ArcTheory]

theorem Cubic.dif {c} (h : Cubic p c f) (hf : Good (tiles p) f)
    (i) {y} (hy : In p y) {v} (hv : width p ≤ v) (hy' : Price v y.2)
    {u} (hu : Price 0 u) :
    Price (2*v-c) (difZ (f i) y u) := by
  have m : disc v y ⊆ tiles p i y.1 := (disc_anti hv).trans (disc_subset (own_tile (i:=i) hy))
  rw [show 2*v-c = 3*v-c+0-v by ring]
  refine ((hf.hol _ _).mono m).price_difZ_disc ?_ mem_disc_self hu
  intro z hz
  exact h i z (mem_tile.mp (m hz)).2 v hv (by simpa using (mem_disc.mp hz).price.snd.add hy')

omit [ArcTheory] in
theorem at_in (hf : Good (tiles p) f) (i) {y} (hy : In p y) : HolAt (f i) y :=
  (hf.hol i y.1).atZ ((WideZ.disc ..).near (own_tile (i:=i) hy))

theorem Period.dif (h : Period p f) (hf : Good (tiles p) f) (u : Loc) :
    Period p (fun i y => difZ (f i) y u) := by
  intro i y hy v hv
  have c : HasDifZ (fun y => clock y v) y u u := by
    unfold clock
    simpa using ((HasDifZ.id (x:=y) (v:=u)).fst.add (.const v)).pair HasDifZ.id.snd
  refine (c.comp (at_in hf i (show In p (clock y v) from hy))).uniq ?_
  refine ((at_in hf i hy).hasDifZ u).congr ⟨width p, fun z hz => ?_⟩
  exact (h i z ((mem_tile (i:=i)).mp (disc_subset (own_tile (i:=i) hy) hz)).2 v hv).symm

theorem dif_over (hf : Good (tiles p) f) (hg : Good (tiles p) g)
    {q} (h : Over (tiles p) q f g)
    (i) {y} (hy : In p y) {u} (hu : Price 0 u) :
    Price (q + 0 - width p) (difZ (f i) y u - difZ (g i) y u) := by
  rw [← (at_in hf i hy).difZ_sub (at_in hg i hy)]
  exact ((hf.sub hg).hol i y.1).price_difZ_disc (h _ _) (own_tile (i:=i) hy) hu

theorem slope_high (hp : Ready p)
    (hf : Good (tiles p) f) (h : Cubic p (52*p.w) f)
    (i) {y} (hy : In p y) {u} (hu : Price 0 u) :
    High (width p) (difZ (f i) y u) :=
  (h.dif hf i hy le_rfl hy.price hu).high (by zprice [hp.pos])

def residual (p : Setup I) (e : I → Loc × K → K) (T C : Wave I) : Wave I :=
  fun i y =>
    let a := difZ (T i) y dx
    let b := difZ (T i) y dr
    p.Φ i / 2 * (a^2 - b^2) + e i (y,a) + (C i y - C i (bump y b))

section

variable {T C : Wave I} (hp : Ready p) (he : Mist p e)
  (gt : Good (tiles p) T) (gc : Good (tiles p) C)
  (ct : Cubic p (52*p.w) T) (cc : Cubic p p.w C)

include hp he gt ct

include gc in
theorem residual_good [TransferTheory] [FilterTheory] :
    Good (tiles p) (residual p e T C) := by
  have a := gt.dif (open_tiles p) dx
  have b := gt.dif (open_tiles p) dr
  exact ((((Good.val hp.lifts).div_const 2).mul ((a.pow 2).sub (b.pow 2))).add
    (he.good.bind (Good.id.pair a) (fun _ _ _ h => mem_pocket.mpr
      ⟨h,slope_high hp gt ct _ (mem_tile.mp h).2 dx_price⟩))).add
    (gc.sub (gc.bind (good_bump b) (fun _ _ _ h =>
      bump_mem h (slope_high hp gt ct _ (mem_tile.mp h).2 dr_price))))

theorem residual_period (tt : Period p T) (tc : Period p C) :
    Period p (residual p e T C) := by
  intro i y hy v hv
  simp only [residual]
  have d w : difZ (T i) (clock y v) w = difZ (T i) y w := tt.dif gt w i _ hy v hv
  rw [d,d, tc _ _ hy _ hv,
    he.periodic _ _ hy _ (slope_high hp gt ct i hy dx_price) _ hv]
  rw [← tc _ _ (bump_in hy (slope_high hp gt ct i hy dr_price)) _ hv]
  rfl

include cc in
theorem residual_cubic : Cubic p p.w (residual p e T C) := by
  intro i y hy v hv hy'
  have ha := ct.dif gt i hy hv hy' dx_price
  have hb := ct.dif gt i hy hv hy' dr_price
  have hle : v ≤ 2*v-52*p.w := by zprice [hp.pos,hv]
  refine Price.add (.add ?_ (he.small i _ hy _ (slope_high hp gt ct i hy dx_price) _ hv hy'
    (ha.mono hle))) ((cc i _ hy v hv hy').sub (cc i _
      (bump_in hy (slope_high hp gt ct i hy dr_price)) v hv (bump_price hy' (hb.mono hle))))
  exact (((show Price 0 (p.Φ i / 2) by zprice [hp.speed i]).mul
    ((ha.pow _).sub (hb.pow _)))).mono (by zprice [hp.pos,hv])

include cc gc in
theorem residual_over {T' C'} (gt' : Good (tiles p) T') (gc' : Good (tiles p) C')
    (ct' : Cubic p (52*p.w) T')
    {q} (ot : Over (tiles p) (q - 51*p.w) T T') (oc : Over (tiles p) q C C') :
    Over (tiles p) (q + p.w) (residual p e T C) (residual p e T' C') := by
  intro i z y hym
  have hy := (mem_tile.mp hym).2
  have sa {u} (h : Price 0 u) := ct.dif gt i hy le_rfl hy.price h
  have sb {u} (h : Price 0 u) := ct'.dif gt' i hy le_rfl hy.price h
  have ha {u} (h : Price 0 u) := slope_high hp gt ct i hy h
  have hb {u} (h : Price 0 u) := slope_high hp gt' ct' i hy h
  have hd {u} (h : Price 0 u) := dif_over gt gt' ot i hy h
  have sq {u} (hu : Price 0 u) :
      Price (q+p.w) ((difZ (T i) y u)^2 - (difZ (T' i) y u)^2) := by
    rw [sq_sub_sq]
    exact (((sa hu).add (sb hu)).mul (hd hu)).mono (by zprice [hp.pos])
  simp only [residual]
  rw [add_sub_add_comm, add_sub_add_comm, ← mul_sub, sub_sub_sub_comm]
  refine Price.add (.add ?_ ?_) ?_
  · simpa using (show Price 0 (p.Φ i/2) by zprice [hp.speed i]).mul
      ((sq dx_price).sub (sq dr_price))
  · exact ((he.good.hol i z).price_sub_disc (fun _ h => he.all h)
      (mem_pocket.mpr ⟨hym,ha dx_price⟩) (mem_pocket.mpr ⟨hym,hb dx_price⟩)
      (Price.pair (by simp) (hd dx_price))).mono (by zprice [hp.pos])
  · let y₁ := bump y (difZ (T i) y dr)
    let y₂ := bump y (difZ (T' i) y dr)
    have m₁ : y₁ ∈ tiles p i z := bump_mem hym (ha dr_price)
    have m₂ : y₂ ∈ tiles p i z := bump_mem hym (hb dr_price)
    -- Split by adding and subtracting C on the second shifted point
    rw [show C i y - C i y₁ - (C' i y - C' i y₂) =
      (C i y - C' i y) - (C i y₂ - C' i y₂) - (C i y₁ - C i y₂) from by abel]
    refine Price.sub ?_ (((gc.hol i z).price_sub_disc (fun _ h => cc.all h) m₁ m₂
      (bump_sub _ (hd dr_price))).mono (by zprice [hp.pos]))
    exact (((gc.sub gc').hol i z).price_sub_disc (oc i z) hym m₂
      (bump_diff y (sb dr_price)).sub_symm).mono (by zprice [hp.pos])

end

variable [TransferTheory] [FilterTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem solve (hp : Ready p) (he : Mist p e) : ∃ T C, Answer p e T C := by
  let P f := Period p f ∧ Cubic p p.w f
  let F f := residual p e (phase p f) (mean p f)
  have step {f} (hf : Good (tiles p) f) (hc : P f) :
      Good (tiles p) (F f) ∧ P (F f) := by
    have gt := phase_good hp hf
    have gc := mean_good hp hf
    have tt := phase_period hc.1
    have tc : Period p (mean p f) := by
      intro i y hy v _
      simpa [drift,clock,spin] using mean_radial hp hf hc.1 i y hy (v,0)
    obtain ⟨ct,cc⟩ := kernel_cubic hp hf hc.2
    exact ⟨residual_good hp he gt gc ct,
      residual_period hp he gt ct tt tc,
      residual_cubic hp he gt ct cc⟩
  have z : P 0 := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => Price.zero⟩
  have d : Over (tiles p) (3*width p - p.w) (F 0) 0 := by
    intro i a y hy
    simpa using (step (f:=0) (Good.const 0) z).2.2.all hy
  suffices ∃ f, Good (tiles p) f ∧ P f ∧ ∀ i a, ∀ x ∈ tiles p i a, f i x = F f i x by
    obtain ⟨f,hf,⟨ht,hc⟩,eq⟩ := this
    have k := kernel_cubic hp hf hc
    refine ⟨_, _, phase_good hp hf, mean_good hp hf, k.1, k.2, phase_period ht,
      mean_radial hp hf ht, ?_⟩
    intro i y hy
    rw [phase_dif hp hf i y hy, eq i _ y (own_tile hy)]
    simp only [F,residual]
    abel
  refine fixed hp.pos z d ?_ step ?_
  · intro f g h k
    have c i y (hy : In p y) := k i _ y (own_tile hy)
    constructor
    · intro i y hy v hv
      apply (c i (clock y v) hy).uniq
      simpa only [(h _).1 i y hy v hv] using c i y hy
    · intro i y hy v hv hy'
      exact (c i y hy).price (Filter.Eventually.of_forall fun n => (h n).2 i y hy v hv hy')
  · intro f g hf pf hg pg q _ h
    obtain ⟨ct,cc⟩ := kernel_cubic hp hf pf.2
    obtain ⟨ot,oc⟩ := kernel_over hp hf hg h
    exact residual_over hp he (phase_good hp hf) (mean_good hp hf) ct cc
      (phase_good hp hg) (mean_good hp hg) (kernel_cubic hp hg pg.2).1 ot oc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens.Osc
