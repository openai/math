module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sailor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorTStdLift

/-!
# Applying the pp solution operator and obtaining stability

For ADS, `tglide`. Calculus and bounds for passing a single metric
sheet (instead of a family) to the operator of `Sailor`. For stability,
use the family version with an amplified difference times an auxiliary
parameter, then Schwarz.

* `Sound c h`: hypotheses on the operator c and Newton problem h;
  `target`: the metric at Newton level.
* `Header`: metric sheet, symbolic and raw, of width w. (`realize`
  finds a representative.) `Checked`: also close to target through
  low orders. Obtain this e.g. from a strong price on the difference,
  `Header.check`.
* `Checked.payload`: the raw and symbolic rolls with good properties.
  Symbolic one is `roll` (shadow of output of c). We work on the
  domain `deck`. `Payload.rate`, `.loops`, `.rev`.
* `Checked.stable`: for a small change in input, bound the change
  in roll values, with losses in proportion to w. In particular,
  depends only on symbolic sheet on base.
* `joint`: joint dependence for sheets based on a family.
* `ideal`: model roll, with parameter. `Checked.price` for comparisons.

`Cut`, `Bank` and Through tools at start.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra ZoomCalc.Cart Sailor Set
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

/-! ### Utilities on discs -/

variable [Zoom]

section
omit [Zoom]
variable {A B : Type} [Prices A] [Sub A] [Prices B] [Sub B]

/-- Stable under discs of the given width. -/
def Bank (w : ℝ) (U : Set A) : Prop := ∀ x ∈ U, disc w x ⊆ U

variable {U : Set A} {V : Set B} {r s : ℝ}

theorem Bank.mono (h : Bank r U) (hrs : r ≤ s) : Bank s U :=
  fun x hx => (disc_anti hrs).trans (h x hx)

theorem Bank.wide (h : Bank r U) : WideZ U := ⟨_, h⟩

theorem Bank.prod (h : Bank r U) (k : Bank r V) : Bank r (U ×ˢ V) := by
  intro x hx
  rw [disc_prod]
  exact Set.prod_mono (h _ hx.1) (k _ hx.2)

end

section

variable {A B R S : Type} [Reps A R] [Reps B S]

omit [Zoom] in
theorem shadow_eq [Zero B] {U : Set A} {f : A → B} {g : Hy (R → S)}
    (h : ModelsOn f g U) : EqOn (shadowExt g) f U :=
  fun _ hx => readExt_eq (h hx (.rep _))

variable [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
variable [AddCommGroup A] [Prices A] [Arcs A] [Arcs B]

/-- A symbolic function on a domain, drawn by a raw function, holomorphic
at width w. -/
structure Cut (w : ℝ) (U : Set A) (f : A → B) (g : Hy (R → S)) : Prop where
  draw : ∀ x ∈ U, DrawsAt f g x
  hol : ∀ x ∈ U, Hol f (disc w x)

variable {w s : ℝ} {U : Set A} {f : A → B} {g : Hy (R → S)}

theorem Cut.mono (h : Cut w U f g) (hw : w ≤ s) : Cut s U f g :=
  ⟨h.draw, fun x hx => (h.hol x hx).mono (disc_anti hw)⟩

variable [Module K A] [Cart A]

theorem Cut.models (h : Cut w U f g) : ModelsOn f g U :=
  modelsOn_of_drawsAt h.draw

theorem Cut.tame (h : Cut w U f g) : TameZ g U :=
  tameZ_of_drawsAt h.draw

theorem Cut.adapted (h : Cut w U f g) : Adapted w U f :=
  ⟨⟨_, h.models⟩, h.hol⟩

omit [Module K A] [Cart A] in
theorem Cut.congr {f' : A → B} (h : Cut w U f g) (b : Bank w U)
    (e : EqOn f f' U) : Cut w U f' g :=
  ⟨fun x hx => (h.draw x hx).congr (Filter.eventually_of_mem
      (mem_nhdsZ.mpr (b.wide.near hx)) fun _ hy => (e hy).symm),
    fun x hx => (h.hol x hx).congr (e.mono (b _ hx))⟩

section
omit [Cart A] [Module K A]
variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem Cut.add [RepsGroup B S] {f' : A → B} {g' : Hy (R → S)}
    (h : Cut w U f g) (k : Cut w U f' g') :
    Cut w U (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨fun x hx => (h.draw x hx).add (k.draw x hx),
    fun x hx => (h.hol x hx).add (k.hol x hx)⟩

theorem Cut.sub [RepsGroup B S] {f' : A → B} {g' : Hy (R → S)}
    (h : Cut w U f g) (k : Cut w U f' g') :
    Cut w U (fun x => f x - f' x) (fun x => g x - g' x) :=
  ⟨fun x hx => (h.draw x hx).sub (k.draw x hx),
    fun x hx => (h.hol x hx).sub (k.hol x hx)⟩

theorem Cut.smul [RepsSMul K ℝ B S] {f' : A → K} {g' : Hy (R → ℝ)}
    (h : Cut w U f' g') (k : Cut w U f g) :
    Cut w U (fun x => f' x • f x) (fun x => g' x • g x) :=
  ⟨fun x hx => (h.draw x hx).smul (k.draw x hx),
    fun x hx => (h.hol x hx).smul (k.hol x hx)⟩

end

variable [RepsCart A R]

section
variable {C T : Type} [Reps C T] [AddCommGroup C] [Prices C] [Arcs C] [Module K C] [Cart C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [RepsCart C T]

theorem Cut.after_snd (h : Cut w U f g) (V : Set C) :
    Cut w (V ×ˢ U) (fun x => f x.2) (fun x => g x.2) where
  draw x hx := (h.draw _ hx.2).comp (f := Prod.snd) (.snd .id)
  hol x hx := (h.hol _ hx.2).comp (f := Prod.snd) (.snd .id) (by
    rw [disc_prod]; exact fun _ hy => hy.2)

theorem Cut.slice {F : C × A → B} {G : Hy (T × R → S)} {V : Set C} {c : C} {t : Hy T}
    (h : Cut w (V ×ˢ U) F G) (hc : c ∈ V) (ht : Reads c t) :
    Cut w U (fun x => F (c,x)) (fun x => G (t,x)) where
  draw x hx := (h.draw (c,x) ⟨hc,hx⟩).comp (f := Prod.mk c) (.pair (.const ht) .id)
  hol x hx := (h.hol (c,x) ⟨hc,hx⟩).comp (f := Prod.mk c) (.pair (.const c) .id) (by
    rw [disc_prod]; exact fun _ hy => ⟨mem_disc_self, hy⟩)
end

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B] [RepsCart B S]
variable [TransferTheory]

theorem models_shadow (h : TameZ g U) :
    ModelsOn (shadowExt g : A → B) g U :=
  h.models_shadowZ.congr (shadow_eq h.models_shadowZ).symm

variable {p : ℝ}

theorem cut_shadow (h : RateZ g U p w) (b : Bank w U) :
    Cut w U (shadowExt g : A → B) g where
  draw _ hx := (models_shadow h.tame).drawsAt h.tame (b.wide.near hx)
  hol x hx := ((models_shadow h.tame).mono (b x hx)).hol_of_rate (h.mono (b x hx))

theorem price_shadow (h : RateZ g U p w) {x} (hx : x ∈ U) :
    Price p (shadowExt g x : B) :=
  (models_shadow h.tame hx (.rep x)).price_norm_iff.mpr (h.value hx (.rep x))

theorem Cut.rate (h : Cut w U f g) (b : Bank w U) (hp : ∀ x ∈ U, Price p (f x)) :
    RateZ g U p w :=
  fun x hx =>
    ((h.models.mono (b x hx)).rate_of_hol (h.tame.mono (b x hx))
      (h.hol _ hx) (fun _ hy => hp _ (b x hx hy))) mem_disc_self

end

section
variable {A B C : Type} {w : ℝ}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable {U V : Set A} {f g : A → B} {m : ℕ} {a b : K}

theorem through_value (h : Through m a U f) {x} (hx : x ∈ U) :
    size (f x) ≤ a :=
  h x hx 0 (Nat.zero_le _) Fin.elim0 (fun i => i.elim0)

theorem through_weaken (h : Through m a V f) (hU : U ⊆ V) (hab : a ≤ b) :
    Through m b U f :=
  fun x hx j hj v hv => (h x (hU hx) j hj v hv).trans hab

theorem through_congr (h : Through m a U f) (wide : WideZ U) (e : EqOn f g U) :
    Through m a U g := by
  intro x hx j hj v hv
  have e' : Filter.EventuallyEq (nhdsZ x) f g :=
    Filter.eventually_of_mem (mem_nhdsZ.mpr (wide.near hx)) fun _ hy => e hy
  rw [← iterZ_congr e']
  exact h x hx j hj v hv

variable [GenericTheory]

theorem size_prod (x : A × B) : size x = max (size x.1) (size x.2) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [size_le_iff, max_le_iff, size_le_iff, size_le_iff]
  constructor
  · exact fun ⟨h,e⟩ => ⟨⟨h,fun i => e (.inl i)⟩, ⟨h,fun i => e (.inr i)⟩⟩
  rintro ⟨⟨h,e⟩, -, d⟩
  refine ⟨h,?_⟩
  rintro (i|i)
  exact e i
  exact d i

theorem through_after_snd (h : Through m a U f) (W : Set C) :
    Through m a (W ×ˢ U) (fun x => f x.2) := by
  intro x hx n hn v hv
  rw [iterZ_change (w := fun i => (v i).2) (P := Prod.snd) (v := v) (fun _ _ _ => rfl) f]
  exact h x.2 hx.2 n hn _ (fun i => (le_max_right _ _).trans
    (by rw [← size_prod (v i)]; exact hv i))

theorem through_slice {F : C × A → B} {W : Set C} {c : C}
    (h : Through m a (W ×ˢ U) F) (hc : c ∈ W) :
    Through m a U (fun x => F (c,x)) := by
  intro x hx n hn v hv
  rw [iterZ_change (w := fun i => (0,v i)) (P := Prod.mk c) _ F]
  · refine h _ ⟨hc,hx⟩ n hn _ ?_
    simpa only [size_prod, max_le_iff, size_zero, zero_le_one, true_and]
  · exact fun _ _ _ => Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]) rfl

variable [ArcTheory]

theorem through_add (h : Through m a U f) (k : Through m b U g)
    (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x) :
    Through m (a+b) U (fun x => f x + g x) := by
  intro x hx n hn v hv
  rw [(hf x hx).iterZ_add (hg x hx)]
  exact (size_add_le ..).trans (add_le_add (h x hx n hn v hv) (k x hx n hn v hv))

omit [GenericTheory] in
theorem price_iter {r : ℝ} (h : ∀ x ∈ U, Hol f (disc w x))
    (bank : Bank w U) (hp : ∀ x ∈ U, Price r (f x)) {x} (hx : x ∈ U)
    (n : ℕ) (v) (hv : Price 0 v) :
    Price (r - n*w) (iterZ n f x v) := by
  simpa only [zero_sub, mul_neg, ← sub_eq_add_neg] using
    (h x hx).price_iterZ_disc' (fun _ hy => hp _ (bank x hx hy)) mem_disc_self n hv

theorem through_of_price {r b : ℝ} (h : ∀ x ∈ U, Hol f (disc w x))
    (bank : Bank w U) (hp : ∀ x ∈ U, Price r (f x))
    (hw : 0 ≤ w) (hr : m*w < r) (hb : 0 < b) :
    Through m (K.real b) U f := by
  intro x hx n hn v hv
  have pv : Price 0 v :=
    fun i => price_size.mp (Price.one.of_le (size_nonneg _) (hv i))
  have q : (n:ℝ)*w < r := (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hw).trans_lt hr
  have z := (price_iter h bank hp hx n v pv).high (sub_pos.mpr q)
  exact ((high_size.mpr z).shadows.lt (.real b) hb).le

end

/-! ### Model -/

variable {h : Harbor} {c : Cruiser}

section
omit [Zoom]
variable {R : Type} [Ring R]

def profile (v : R) : Matrix (Fin 4) (Fin 4) R :=
  diag2 (Matrix.of (vec2 (vec2 (-2*v) 1) (vec2 1 0))) 1

theorem profile_entry (v : R) (i j) : profile v i j =
    if i = 0 ∧ j = 0 then -2*v else if Equiv.swap 0 1 i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem profile_symm (v : R) : (profile v).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, profile_entry, profile_entry]
  have e : Equiv.swap 0 1 j = i ↔ Equiv.swap 0 1 i = j := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, eq_comm]
  simp only [and_comm,e]

private theorem revMat_eq :
    revMat = Matrix.diagonal (fun i => if i = 2 then 1 else -1) :=
  congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem sheet_even (safe : h.Safe) (θ) : EvenSheet (h.sheet θ) where
  symm _ := profile_symm _
  rev z := by
    change profile _ = revMat * profile _ * revMat
    ext i j
    rw [safe.reflect, revMat_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, profile_entry]
    split
    · next e => rw [e.1,e.2, ite_eq_right (by decide), neg_one_mul, mul_neg_one, neg_neg]
    split
    · next e =>
      have iff : j = 2 ↔ i = 2 := by rw [← e, ← Equiv.eq_symm_apply]; rfl
      simp only [iff]
      split
      · rw [one_mul, one_mul]
      · rw [mul_one, mul_neg_one, neg_neg]
    rw [mul_zero, zero_mul]

variable {g k : Sheet ℝ}

theorem even_add (p : EvenSheet g) (q : EvenSheet k) : EvenSheet (g+k) where
  symm z := (p.symm z).add (q.symm z)
  rev z := by rw [Pi.add_apply, Pi.add_apply, p.rev, q.rev, mul_add, add_mul]

theorem even_sub (p : EvenSheet g) (q : EvenSheet k) : EvenSheet (g-k) where
  symm z := (p.symm z).sub (q.symm z)
  rev z := by rw [Pi.sub_apply, Pi.sub_apply, p.rev, q.rev, mul_sub, sub_mul]

theorem even_smul (p : EvenSheet g) (r : ℝ) : EvenSheet (r • g) where
  symm z := (p.symm z).smul r
  rev z := by rw [Pi.smul_apply, Pi.smul_apply, p.rev, mul_smul_comm, smul_mul_assoc]

def modelZone (h : Harbor) : Set (Aux × Test.XY) :=
  {x | ‖x‖ ≤ h.b} ×ˢ h.box

theorem model_smooth (safe : h.Safe) : ∀ x ∈ modelZone h,
    ContDiffAt ℝ ∞ (Function.uncurry h.model) x := by
  intro x hx
  let v : Aux × Test.XY → ℝ := fun y => h.V y.1.1 y.2
  have hv : ContDiffAt ℝ ∞ v x :=
    (safe.smooth _ _ ((norm_fst_le _).trans hx.1) hx.2).comp x
      (f := fun y => (y.1.1,y.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  change ContDiffAt ℝ ∞ (fun y i j => profile (v y) i j) x
  refine contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (fun j => ?_))
  simp only [profile_entry]
  split
  · exact contDiffAt_const.mul hv
  · exact contDiffAt_const

end

theorem base_bank : Bank 0 h.base :=
  fun _ => shadowsIn_disc (s := h.box)

theorem aux_bank : Bank 0 h.aux :=
  fun _ => shadowsIn_disc (s := {x | ‖x‖ ≤ h.b})

theorem zone_bank : Bank 0 h.zone :=
  aux_bank.prod base_bank

theorem aux_zero (safe : h.Safe) : 0 ∈ h.aux :=
  ⟨0, norm_zero.trans_le safe.pos.le, .zero⟩

theorem target_rate (safe : h.Safe) : RateZ (Function.uncurry h.model) h.zone 0 0 := by
  refine (rateZ_standard (model_smooth safe)).mono ?_
  rintro _ ⟨⟨_,hx,m⟩,⟨_,hy,n⟩⟩
  exact ⟨(_, _), ⟨hx,hy⟩, m.pair n⟩

/-! ### Single sheets and extensions -/

structure Header (h : Harbor) (w : ℝ) (g : Sheet K) (μ : Hy (Sheet ℝ)) : Prop where
  width : 0 ≤ w
  even : Ev (EvenSheet μ)
  cut : Cut w h.base g μ

def target (h : Harbor) (a : AuxK) : Sheet K := fun z => h.target (a,z)

def NearModel (c : Cruiser) (h : Harbor) (g : Sheet K) : Prop :=
  Through 110 (K.real (c.δ / 2)) h.base (g - target h 0)

structure Checked (c : Cruiser) (h : Harbor) (w : ℝ) (g : Sheet K) (μ : Hy (Sheet ℝ)) : Prop
    extends Header h w g μ where
  near : NearModel c h g

def roll (c : Cruiser) (μ : Hy (Sheet ℝ)) : Roll K := .shadow (c.run μ)

abbrev Family := Aux → Sheet ℝ
abbrev Symbol := AuxK × KV 2 → KMat 4 4

variable {w : ℝ} {g g' : Sheet K} {μ ν : Hy (Sheet ℝ)}

theorem Header.mono {s : ℝ} (p : Header h w g μ) (hw : w ≤ s) : Header h s g μ :=
  ⟨p.width.trans hw, p.even, p.cut.mono hw⟩

theorem Checked.mono {s : ℝ} (p : Checked c h w g μ) (hw : w ≤ s) : Checked c h s g μ :=
  ⟨p.toHeader.mono hw, p.near⟩

/-- A deviation, to be added to the model family. -/
structure Deviation (h : Harbor) (w d : ℝ) (z : Symbol) (F : Hy Family) : Prop where
  even : Ev (∀ a, EvenSheet (F a))
  cut : Cut w h.zone z (Function.uncurry F)
  low : Through 110 (K.real d) h.zone z

variable {z : Symbol} {F : Hy Family}

theorem Deviation.add [GenericTheory] [ArcTheory] {d d' : ℝ} {z' : Symbol} {F' : Hy Family}
    (p : Deviation h w d z F) (q : Deviation h w d' z' F') :
    Deviation h w (d+d') (z+z') (fun a => F a + F' a) where
  even := (p.even.and q.even).mono fun ⟨s,t⟩ a => even_add (s a) (t a)
  cut := p.cut.add q.cut
  low := by
    rw [map_add]
    exact through_add p.low q.low (fun _ hx => p.cut.adapted.atZ hx)
      (fun _ hx => q.cut.adapted.atZ hx)

structure Sound (c : Cruiser) (h : Harbor) : Prop where
  safe : h.Safe
  service : Serviceable c h 10

section
variable [TransferTheory]

theorem target_cut (safe : h.Safe) : Cut 0 h.zone h.target (Function.uncurry h.model) :=
  cut_shadow (target_rate safe) zone_bank

theorem target_header (safe : h.Safe) {a : AuxK} {ar : Hy Aux}
    (ha : a ∈ h.aux) (m : Reads a ar) :
    Header h 0 (target h a) (h.model ar) where
  width := le_rfl
  even := .of_forall (sheet_even safe _)
  cut := (target_cut safe).slice ha m

theorem target_zero (safe : h.Safe) :
    Header h 0 (target h 0) (h.model 0) :=
  target_header safe (aux_zero safe) .zero

variable [GenericTheory]

theorem family_floats (s : Sound c h) (hw : 0 ≤ w)
    (even : Ev (∀ a, EvenSheet (F a)))
    (cut : Cut w h.zone z (Function.uncurry F))
    (low : Through 110 (K.real c.δ) h.zone (z - h.target)) :
    Floats c h 10 w F := by
  refine s.service.floats ⟨hw, even, cut.rate (zone_bank.mono hw) ?_, ?_⟩
  · intro x hx
    have t : Price 0 (h.target x) := price_shadow (target_rate s.safe) hx
    have p : Price 0 (z x - h.target x) :=
      price_size.mp ((Shadows.real _).price.of_le (size_nonneg _) (through_value low hx))
    simpa only [sub_add_cancel] using p.add t
  · refine through_congr low zone_bank.wide ?_
    intro x hx
    rw [Pi.sub_apply, Pi.sub_apply, shadow_eq cut.models hx]

theorem Deviation.floats {d : ℝ} (p : Deviation h w d z F) (s : Sound c h)
    (hw : 0 ≤ w) (hd : d ≤ c.δ) :
    Floats c h 10 w (fun a => F a + h.model a) := by
  refine family_floats (z := z + h.target) s hw ?_ (p.cut.add ((target_cut s.safe).mono hw)) ?_
  · exact p.even.mono fun f a => even_add (f a) (sheet_even s.safe _)
  · rw [add_sub_cancel_right]
    exact through_weaken p.low Subset.rfl (K.real_strictMono.monotone hd)

theorem Checked.deviation (p : Checked c h w g μ) (safe : h.Safe) :
    Deviation h w (c.δ/2) (fun x => g x.2 - target h 0 x.2) (fun _ => μ - h.model 0) where
  even := p.even.mono fun e _ => even_sub e (sheet_even safe _)
  cut := (p.cut.sub ((target_zero safe).cut.mono p.width)).after_snd h.aux
  low := through_after_snd p.near _

theorem Checked.extend (p : Checked c h w g μ) (s : Sound c h) :
    ∃ F : Hy Family, Floats c h 10 w F ∧ (∀ [UIdx], F 0 = μ) :=
  ⟨_, (p.deviation s.safe).floats s p.width (half_le_self s.service.δ_pos.le),
    sub_add_cancel ..⟩

theorem Header.check [ArcTheory] (p : Header h w g μ) (s : Sound c h)
    {r : ℝ} (hp : ∀ x ∈ h.base, Price r (g x - target h 0 x))
    (hr : 110*w < r) :
    Checked c h w g μ := by
  have q := p.cut.sub ((target_zero s.safe).cut.mono p.width)
  exact ⟨p, through_of_price q.hol (base_bank.mono p.width) hp p.width (by norm_num; exact hr)
    (half_pos s.service.δ_pos)⟩

end

/-! ### Domains for reading logs -/

def Tight (c : Cruiser) (x : K) : Prop := ∃ r < c.r, |x| ≤ K.real r

theorem Tight.lt {x} (hx : Tight c x) : |x| < K.real c.r :=
  let ⟨_,h,e⟩ := hx
  e.trans_lt (K.real_strictMono h)

theorem Tight.on_disc {x y} (hx : Tight c x) (hy : High 0 (y-x)) : Tight c y := by
  obtain ⟨r,hr,e⟩ := hx
  obtain ⟨s,hrs,hs⟩ := exists_between hr
  refine ⟨s,hs,?_⟩
  have d := hy.shadows.abs.lt (.real (s-r)) (by rw [abs_zero]; exact sub_pos.mpr hrs)
  simpa only [sub_add_cancel,map_sub] using
    (abs_add_le (y-x) x).trans (add_le_add d.le e)

def OnDeck (c : Cruiser) (h : Harbor) (p n : K) : Prop :=
  Tight c (p - K.real h.p) ∧ Tight c n

def deck (c : Cruiser) (h : Harbor) : Set (KV 3) :=
  {x | OnDeck c h (x 0) (x 1)}

def cabin : Set AuxK := disc 0 0

theorem OnDeck.window {p n} (d : OnDeck c h p n) : c.Window h p n := ⟨d.1.lt, d.2.lt⟩

theorem deck_sub : deck c h ⊆ c.strip h := fun _ => OnDeck.window

theorem deck_bank : Bank 0 (deck c h) := by
  intro x hx y hy
  have k := mem_disc.mp hy
  exact ⟨hx.1.on_disc (by rw [sub_sub_sub_cancel_right]; exact k.apply 0),
    hx.2.on_disc (k.apply 1)⟩

theorem cabin_bank : Bank 0 cabin :=
  fun _ hx => disc_subset hx

theorem cabin_small [GenericTheory] (s : Sound c h) {a} (ha : a ∈ cabin) : c.Small a := by
  have d := mem_disc.mp ha
  rw [sub_zero] at d
  exact (high_size.mpr d).shadows.lt (.real _) s.service.r_pos

theorem cabin_aux (safe : h.Safe) : cabin ⊆ h.aux :=
  aux_bank _ (aux_zero safe)

def log (c : Cruiser) (F : Hy Family) (f : Roll.Flag) : AuxK × KV 3 → K :=
  shadowExt (c.log F f)

section
variable [TransferTheory]
variable {a : AuxK} {ar : Hy Aux}

/-- A single roll agrees with its slice of the joint log. -/
theorem slice_eq (p : Floats c h 10 w F) (ha : c.Small a)
    (m : Reads a ar) (f : Roll.Flag) :
    EqOn ((roll c (F ar)).val f) (fun x => log c F f (a,x)) (c.strip h) :=
  fun x hx => readExt_eq
    (models_shadow (p.rate f).tame (A := AuxK × KV 3) (B := K)
      (show (a,x) ∈ _ from ⟨ha,hx⟩) (m.pair (.rep x)))

end

def yacht (c : Cruiser) (h : Harbor) := cabin ×ˢ deck c h

theorem yacht_bank : Bank 0 (yacht c h) := cabin_bank.prod deck_bank

theorem yacht_sub [GenericTheory] (s : Sound c h) : yacht c h ⊆ c.out h :=
  prod_mono (fun _ => cabin_small s) deck_sub

theorem log_cut [GenericTheory] [TransferTheory] (p : Floats c h 10 w F)
    (s : Sound c h) (hw : 0 ≤ w) (f) :
    Cut (10^10*w) (yacht c h) (log c F f) (c.log F f) :=
  cut_shadow ((p.rate f).mono (yacht_sub s)) (yacht_bank.mono (by positivity))

/-- Payload on each accepted sheet. -/
structure Payload (c : Cruiser) (h : Harbor) (w : ℝ) (g : Sheet K)
    (r : Roll K) (R : Hy (Roll ℝ)) : Prop where
  width : 0 ≤ w
  cut (f) : Cut (10^10*w) (deck c h) (r.val f) (R.val f)
  low (f) : Through 10 (K.real c.C) (deck c h) (r.val f)
  works {p n} : OnDeck c h p n →
    (∀ s, r.z p n s ∈ h.inner) ∧
    r.Orbit (K.real h.ε) g p ∧
    r.Normal g p n ∧
    r.Profile (K.real h.ε) g p
  symmetry : Ev (∀ p n, |p - h.p| < c.r → |n| < c.r →
    R.Loops p n (2*Real.pi) ∧ R.Reversible p n)

section
variable [GenericTheory] [TransferTheory]

theorem family_payload (p : Floats c h 10 w F) (s : Sound c h)
    {a : AuxK} {ar : Hy Aux} (hz : a ∈ cabin) (m : Reads a ar)
    (q : Header h w g (F ar)) {r : Roll K}
    (eqv : ∀ f, EqOn (r.val f) (fun x => log c F f (a,x)) (c.strip h)) :
    Payload c h w g r (c.run (F ar)) := by
  have hs := cabin_small s hz
  have e := fun f => (eqv f).symm.mono deck_sub
  refine ⟨q.width, fun f => ?_, fun f => ?_, ?_,
    (p.periodic.and (m.size.ev_lt (.real _) hs)).mono fun ⟨h,i⟩ => h ar i⟩
  · exact ((log_cut p s q.width f).slice hz m).congr
      (deck_bank.mono (mul_nonneg (by positivity) q.width)) (e f)
  · exact through_congr (through_slice (through_weaken (p.low f) (yacht_sub s) le_rfl) hz)
      deck_bank.wide (e f)
  · have i : h.inner ⊆ h.base :=
      fun _ ⟨x,hx,b⟩ => ⟨x, interior_subset hx, b⟩
    intro _ _ d
    refine p.works hs m r g ?_ (q.cut.models.mono i) _ _ d.window
    intro f x hx y hy
    rw [eqv f hx]
    exact models_shadow (p.rate f).tame (show (a,x) ∈ _ from ⟨hs,hx⟩) (m.pair hy)

theorem Checked.payload (p : Checked c h w g μ) (s : Sound c h) :
    Payload c h w g (roll c μ) (c.run μ) := by
  obtain ⟨F,q,e⟩ := p.extend s
  have eq : (fun [UIdx] => F 0) = @μ := by funext _; exact e
  subst μ
  have hz : (0 : AuxK) ∈ cabin := mem_disc_self
  exact family_payload q s hz .zero p.toHeader (slice_eq q (cabin_small s hz) .zero)

end

variable {r : Roll K} {R : Hy (Roll ℝ)}

theorem Payload.rate [GenericTheory] (p : Payload c h w g r R) (f) :
    Rate (10^10*w) (deck c h) (r.val f) := by
  have hw := mul_nonneg (show (0:ℝ) ≤ 10^10 by positivity) p.width
  refine ⟨(p.cut f).adapted, fun x hx y hy => ?_⟩
  exact (price_size.mp ((Shadows.real _).price.of_le (size_nonneg _)
    (through_value (p.low f) (deck_bank.mono hw x hx hy)))).mono (neg_nonpos.mpr hw)

theorem reads_vec3 {a b c : K} {x y z : Hy ℝ}
    (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) :
    Reads (vec3 a b c) (vec3 x y z) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc

theorem reads_reflect {a : KV 4} {x : Hy (V 4)}
    (ha : Reads a x) : Reads (Roll.reflect a) (Roll.reflect x) := by
  intro i
  fin_cases i
  exact (ha 0).neg
  exact (ha 1).neg
  exact ha 2
  exact (ha 3).neg

theorem OnDeck.zero {p n} (d : OnDeck c h p n) : OnDeck c h p 0 :=
  let ⟨_,hr,e⟩ := d.2
  ⟨d.1, _, hr, abs_zero.trans_le ((abs_nonneg n).trans e)⟩

namespace Payload

variable (q : Payload c h w g r R) {p n s : K} {x y z : Hy ℝ}
include q

theorem read (d : OnDeck c h p n) (f) (hp : Reads p x) (hn : Reads n y) (hs : Reads s z) :
    Reads (r.val f (vec3 p n s)) (R.val f (vec3 x y z)) :=
  (q.cut f).models (show vec3 p n s ∈ _ from d) (reads_vec3 hp hn hs)

private theorem sym (d : OnDeck c h p n) :
    Ev (R.Loops (rep p) (rep n) (2*Real.pi) ∧ R.Reversible (rep p) (rep n)) :=
  (q.symmetry.and ((((Reads.rep p).sub (.real _)).abs.ev_lt (.real _) d.1.lt).and
    ((Reads.rep n).abs.ev_lt (.real _) d.2.lt))).mono fun ⟨h,a,b⟩ => h _ _ a b

theorem loops (d : OnDeck c h p n) (t) (ht : Turn t) : r.Loops p n t := by
  obtain ⟨j,m⟩ := ht
  have mt := m.mul ((Reads.ofNat 2).mul .pi_const)
  rw [div_mul_cancel₀ _ (mul_pos (by norm_num) K.pi_pos).ne'] at mt
  intro f s
  refine (q.read d f (.rep _) (.rep _) ((Reads.rep s).add mt)).eq
    (q.read d f (.rep _) (.rep _) (.rep s)) ((q.sym d).mono fun ⟨e,_⟩ => ?_)
  have hf : Function.Periodic (fun u => R.val f (vec3 (rep p) (rep n) u)) (2*Real.pi) := e f
  exact hf.int_mul j _

theorem rev (d : OnDeck c h p n) : r.Reversible p n := by
  have P {s} {z : Hy ℝ} (m : Reads s z) :
      Reads (r.pos p n s) (R.pos (rep p) (rep n) z) :=
    fun i => q.read d (.pos i) (.rep _) (.rep _) m
  have V {s} {z : Hy ℝ} (m : Reads s z) :
      Reads (r.vel p s) (R.vel (rep p) z) :=
    fun i => q.read d.zero (.vel i) (.rep _) .zero m
  have E (f) (h : Ev (Function.Even (fun t => R.val f (vec3 (rep p) 0 t)))) :
      Function.Even (fun t => r.val f (vec3 p 0 t)) :=
    fun s => (q.read d.zero f (.rep _) .zero (Reads.rep s).neg).eq
      (q.read d.zero f (.rep _) .zero (.rep _)) (h.mono fun h => h _)
  have e := (q.sym d).mono And.right
  exact {
    pos s := (P (Reads.rep s).neg).eq (reads_reflect (P (.rep s))) (e.mono fun h => h.pos _)
    vel s := (V (Reads.rep s).neg).eq (reads_reflect (V (.rep s))).neg (e.mono fun h => h.vel _)
    A := E .A (e.mono fun h => h.A)
    B := E .B (e.mono fun h => h.B)
    C := E .C (e.mono fun h => h.C)
    ξ := E .ξ (e.mono fun h => h.ξ)
    ρ := E .ρ (e.mono fun h => h.ρ)
  }

end Payload

/-! ### Stability via interpolation -/

section
variable [GenericTheory] [ArcTheory]

/-- Amplify a small difference to make our deviation family,
paying for derivatives through order 110. -/
theorem interpolate (p : Header h w g μ) (q : Header h w g' ν)
    {r : ℝ} (hp : ∀ x ∈ h.base, Price r (g' x - g x))
    (t d : ℝ) (ht : t + 110*w < r) (hd : 0 < d) :
    Deviation h w d (fun x => (mon (-t) * x.1.2) • (g' x.2 - g x.2))
      (fun a => (stepR (-t) * a.2) • (ν-μ)) := by
  have k : Cut w h.zone (fun x => mon (-t) * x.1.2) (fun x => stepR (-t) * x.1.2) :=
    ⟨fun _ _ => (DrawsAt.const (.mon _)).mul (.snd (.fst .id)),
      fun _ _ => .mul (.const _) (.snd (.fst .id))⟩
  have cut := k.smul ((q.cut.sub p.cut).after_snd h.aux)
  refine ⟨?_, cut, through_of_price cut.hol (zone_bank.mono p.width)
    (r := -t + 0 + r) ?_ p.width ?_ hd⟩
  · exact (q.even.and p.even).mono fun ⟨s,u⟩ _ => even_smul (even_sub s u) _
  · intro x hx
    obtain ⟨_,_,e⟩ := hx.1
    exact ((Price.mon _).mul e.price.snd).smul (hp _ hx.2)
  · push_cast
    linarith only [ht]

variable [TransferTheory]

theorem bridge (p : Checked c h w g μ) (s : Sound c h) (q : Header h w g' ν)
    {r : ℝ} (hp : ∀ x ∈ h.base, Price r (g' x - g x))
    (t : ℝ) (ht : t + 110*w < r) :
    ∃ F : Hy Family, Floats c h 10 w F ∧
      (fun [UIdx] => F 0) = @μ ∧ (fun [UIdx] => F (0,stepR t)) = @ν := by
  have d := interpolate p.toHeader q hp t (c.δ/2) ht (half_pos s.service.δ_pos)
  -- interpolation first, then univariate deviation
  refine ⟨_, (d.add (p.deviation s.safe)).floats s p.width (add_halves _).le, ?_, ?_⟩
  · funext _
    rw [Prod.snd_zero, mul_zero, zero_smul, zero_add, sub_add_cancel]
  · funext _
    rw [← stepR_add, neg_add_cancel, stepR_zero, one_smul, add_assoc]
    change _ + (μ - h.model 0 + h.model 0) = _
    rw [sub_add_cancel, sub_add_cancel]

theorem Checked.stable (p : Checked c h w g μ) (s : Sound c h) (q : Header h w g' ν)
    {r : ℝ} (hp : ∀ x ∈ h.base, Price r (g' x - g x))
    (u : ℝ) (hu : 0 < u) (hr : u + 10^11*w < r)
    (f x) (hx : x ∈ deck c h) :
    Price u ((roll c ν).val f x - (roll c μ).val f x) := by
  let t := u + 10^10*w
  obtain ⟨F,k,e1,e2⟩ := bridge p s q hp t (by dsimp [t]; linarith only [hr,p.width])
  subst μ ν
  let a : AuxK := (0,mon t)
  have hw := mul_nonneg (show (0:ℝ) ≤ 10^10 by positivity) p.width
  have ht : 10^10*w < t := lt_add_of_pos_left _ hu
  have pt : Price t a := Price.zero.pair (.mon _)
  have ha : a ∈ cabin := mem_disc.mpr (by rw [sub_zero]; exact pt.high (hw.trans_lt ht))
  have hb : ((0 : AuxK),x) ∈ yacht c h := ⟨mem_disc_self, hx⟩
  rw [slice_eq k (cabin_small s ha) (Reads.zero.pair (.mon t)) f (deck_sub hx),
      slice_eq k (cabin_small s hb.1) .zero f (deck_sub hx)]
  have dp : Price t ((a,x) - (0,x)) := by
    rw [Prod.mk_sub_mk, sub_zero, sub_self]
    exact pt.pair .zero
  have hol := (log_cut k s p.width f).hol _ hb
  have z := hol.price_sub_disc (p := 0)
    (fun _ hy => price_shadow (k.rate f) (yacht_sub s (yacht_bank.mono hw _ hb hy)))
    (mem_disc.mpr (dp.high ht)) mem_disc_self dp
  simpa only [zero_add,t, add_sub_cancel_right] using z

end

/-! ### Dressing

Symmetrization when extending raw representatives. The raw sheet
passed to the operator must be exactly even everywhere, including
outside the region where we control the metric.
-/

open scoped Matrix

section
omit [Zoom]

variable {A : Type} [Field A]

def mask : Matrix (Fin 4) (Fin 4) A :=
  Matrix.diagonal (vec4 (-1) (-1) 1 (-1))

theorem mask_transpose : (mask (A := A))ᵀ = mask := Matrix.diagonal_transpose _

theorem mask_mul : mask (A := A) * mask = 1 := by
  rw [mask, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  have e : (-1 : A) * -1 = 1 := by rw [neg_one_mul, neg_neg]
  fin_cases i
  exact e
  exact e
  exact one_mul (1 : A)
  exact e

theorem mask_conj (X : Matrix (Fin 4) (Fin 4) A) :
    mask * (mask * X * mask) * mask = X := by
  rw [mul_assoc, mul_assoc, mask_mul, mul_one, ← mul_assoc, mask_mul, one_mul]

def gloss (X : Matrix (Fin 4) (Fin 4) A) := (2 : A)⁻¹ • (X + Xᵀ)

def mix (X Y : Matrix (Fin 4) (Fin 4) A) :=
  gloss ((2 : A)⁻¹ • (X + mask * Y * mask))

theorem mix_swap (X Y : Matrix (Fin 4) (Fin 4) A) :
    mix Y X = mask * mix X Y * mask := by
  let Z := (2 : A)⁻¹ • (X + mask * Y * mask)
  have e : mask * Z * mask = (2 : A)⁻¹ • (Y + mask * X * mask) := by
    dsimp [Z]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mask_conj, add_comm]
  rw [mix, ← e]
  change gloss (mask * Z * mask) = mask * gloss Z * mask
  clear_value Z
  rw [gloss, gloss, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, mask_transpose, ← mul_assoc]

theorem mix_self [CharZero A] {X Y : Matrix (Fin 4) (Fin 4) A}
    (h : X.IsSymm) (e : Y = mask * X * mask) : mix X Y = X := by
  have a : (2 : A)⁻¹ • (X + X) = X := by rw [← two_smul A, inv_smul_smul₀ (by norm_num)]
  rw [mix, e, mask_conj, a, gloss, h.eq, a]

def dress (μ : Sheet ℝ) : Sheet ℝ :=
  fun z => mix (μ z) (μ (Test.reflect z))

theorem dress_even (μ : Sheet ℝ) : EvenSheet (dress μ) where
  symm z := by
    unfold dress mix gloss
    apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  rev z := by
    have e : Test.reflect (Test.reflect z) = z := by
      funext i
      fin_cases i
      · rfl
      · exact neg_neg _
    rw [dress, e]
    exact mix_swap _ _

end

theorem read_mask : Reads (mask (A := K)) mask := by
  intro i j
  by_cases e : i = j
  · subst j
    simp only [mask, Matrix.diagonal_apply_eq]
    fin_cases i
    exact (Reads.one (A := K)).neg
    exact (Reads.one (A := K)).neg
    exact Reads.one (A := K)
    exact (Reads.one (A := K)).neg
  simp only [mask, Matrix.diagonal_apply_ne _ e]
  exact .zero

section
variable {A X : Type} [Reps A X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup A] [Prices A]

open Filter in
theorem draw_mix {a : A} {j k : A → KMat 4 4} {m n : Hy (X → Mat 4 4)}
    (p : DrawsAt j m a) (q : DrawsAt k n a)
    (e : ∀ᶠ x in nhdsZ a, (j x).IsSymm ∧ k x = mask * j x * mask) :
    DrawsAt j (fun x => mix (m x) (n x)) a := by
  have two := DrawsAt.const (a := a) ((Reads.ofNat (A := K) 2).inv (by norm_num))
  have i := DrawsAt.const (a := a) read_mask
  have z := two.smul (p.add ((i.matrix_mul q).matrix_mul i))
  have y : DrawsAt (fun x => mix (j x) (k x)) (fun x => mix (m x) (n x)) a :=
    two.smul (z.add z.transpose)
  exact y.congr (e.mono fun _ h => (mix_self h.1 h.2).symm)

end

def reflect (x : KV 2) := vec2 (x 0) (-x 1)

theorem draw_reflect (a) : DrawsAt reflect Test.reflect a := by
  refine .pi ?_
  intro i
  fin_cases i
  · exact (DrawsAt.id (a := a)).apply 0
  · exact ((DrawsAt.id (a := a)).apply 1).neg

theorem mirror_base (safe : h.Safe) : MapsTo reflect h.base h.base := by
  rintro x ⟨y,hy,s⟩
  refine ⟨Test.reflect y,safe.mirror _ hy,.pi fun i => ?_⟩
  fin_cases i
  · exact s.apply 0
  · exact (s.apply 1).neg

def Paired (h : Harbor) (g : Sheet K) : Prop :=
  ∀ x ∈ h.base, (g x).IsSymm ∧ g (reflect x) = mask * g x * mask

theorem dressed (safe : h.Safe) (hw : 0 ≤ w)
    (p : Cut w h.base g μ) (q : Paired h g) :
    Header h w g (dress μ) := by
  refine ⟨hw, .of_forall (dress_even _), ⟨fun x hx => ?_, p.hol⟩⟩
  exact draw_mix (p.draw x hx)
    ((p.draw _ (mirror_base safe hx)).comp (draw_reflect x))
    (Filter.eventually_of_mem (mem_nhdsZ.mpr (base_bank.wide.near hx)) fun _ => q _)

theorem Header.paired (p : Header h w g μ) (safe : h.Safe) : Paired h g := by
  intro x hx
  have m := p.cut.models hx (.rep x)
  constructor
  · have t : Reads (g x)ᵀ (μ (rep x))ᵀ := fun i j => m j i
    exact t.eq m (p.even.mono fun e => (e.symm _).eq)
  · exact (p.cut.models (mirror_base safe hx) ((draw_reflect x).reads (.rep _))).eq
      ((read_mask.mul m).mul read_mask) (p.even.mono fun e => e.rev _)

theorem Paired.sub (p : Paired h g) (q : Paired h g') : Paired h (g-g') := by
  intro x hx
  refine ⟨(p x hx).1.sub (q x hx).1, ?_⟩
  rw [Pi.sub_apply, (p x hx).2, (q x hx).2, Pi.sub_apply, mul_sub, sub_mul]

section
variable [FilterTheory]

theorem realize (safe : h.Safe) (hw : 0 ≤ w)
    (p : Adapted w h.base g) (q : Paired h g) :
    ∃ μ, Header h w g μ := by
  obtain ⟨_,m,t,_⟩ := p.lifts.exists_smooth fun x hx => ⟨base_bank.mono hw x hx, p.hol x hx⟩
  exact ⟨_, dressed safe hw ⟨fun _ hx => m.drawsAt t (base_bank.wide.near hx), p.hol⟩ q⟩

omit [FilterTheory] in
private theorem draw_family_mix (safe : h.Safe)
    (q : ∀ a ∈ h.aux, Paired h (fun x => z (a,x)))
    {M : Hy (Aux × Test.XY → Mat 4 4)}
    (draw : ∀ {x}, x ∈ h.zone → DrawsAt z M x) {x} (hx : x ∈ h.zone) :
    DrawsAt z (fun x => mix (M x) (M (x.1,Test.reflect x.2))) x := by
  have u : DrawsAt (fun y => (y.1,reflect y.2)) (fun y => (y.1,Test.reflect y.2)) x :=
    .pair (.fst .id) ((draw_reflect _).comp (f := Prod.snd) (.snd .id))
  have v : DrawsAt z M (x.1,reflect x.2) := draw ⟨hx.1, mirror_base safe hx.2⟩
  have t := DrawsAt.comp (a := x) (f := fun y => (y.1,reflect y.2)) v u
  exact draw_mix (draw hx) t
    (Filter.eventually_of_mem (mem_nhdsZ.mpr (zone_bank.wide.near hx))
      fun _ hy => q _ hy.1 _ hy.2)

theorem realize_deviation (safe : h.Safe) (hw : 0 ≤ w)
    (p : Adapted w h.zone z)
    (q : ∀ a ∈ h.aux, Paired h (fun x => z (a,x)))
    {d : ℝ} (low : Through 110 (K.real d) h.zone z) :
    ∃ F, Deviation h w d z F := by
  obtain ⟨M,m,t,_⟩ := p.lifts.exists_smooth fun x hx => ⟨zone_bank.mono hw x hx, p.hol x hx⟩
  have draw {x} (hx : x ∈ h.zone) : DrawsAt z M x := m.drawsAt t (zone_bank.wide.near hx)
  refine ⟨fun a => dress (fun x => M (a,x)), .of_forall (fun _ => dress_even _),
    ⟨fun x hx => ?_, p.hol⟩, low⟩
  exact draw_family_mix safe q (@draw) hx

end

/-! ### Joint dependence in a knob disc

We can use the family semantics of the operator when given an analytic
family of metrics. The knobs here are the same knobs used in the Newton
model; we allow the family's parameter range to be quite small. To
extend the family to the whole box for the operator, we clip knobs (on
the **difference** from the Newton model). Width and price hypotheses
allow fixed room around the disc where we'll use the conclusion.
-/

namespace Capper
open ZoomCalc.K.smoothTransition

def cut (x : K) : K :=
  x * K.smoothTransition (1+x) * K.smoothTransition (1-x)

theorem cut_price (x : K) : Price 0 (cut x) := by
  rcases le_total x (-1) with hx|hx
  · rw [cut, zero_of_nonpos (show 1+x ≤ 0 from by linarith only [hx]), mul_zero, zero_mul]
    exact .zero
  rcases le_total 1 x with j|j
  · rw [cut, zero_of_nonpos (sub_nonpos.mpr j), mul_zero]
    exact .zero
  have p := Price.one.of_abs_le ((abs_le.mpr ⟨hx,j⟩).trans (le_abs_self _))
  exact ((p.mul (.smoothTransition _)).mul (.smoothTransition _)).mono (by norm_num)

theorem cut_eq {x} (hx : High 0 x) : cut x = x := by
  rw [cut, one_of_small, one_of_small, mul_one, mul_one]
  · rwa [sub_sub_cancel]
  · rw [← sub_sub, sub_self, zero_sub]
    exact hx.neg

theorem cut_hol [ElemTheory] (x) : Hol cut (disc 0 x) := by
  refine (Hol.id.mul ((hol_smoothTransition (1+x)).comp ((Hol.const _).add .id) ?_)).mul
    ((hol_smoothTransition (1-x)).comp ((Hol.const _).sub .id) ?_)
  · intro y hy
    rwa [mem_disc, add_sub_add_left_eq_sub]
  · intro y hy
    rw [mem_disc, sub_sub_sub_cancel_left]
    exact (mem_disc.mp hy).sub_symm

def clip (w : ℝ) (a : KV 2) : KV 2 :=
  fun i => mon w * cut (mon (-w) * a i)

theorem clip_price (w a) : Price w (clip w a) :=
  fun _ => ((Price.mon _).mul (cut_price _)).mono (add_zero _).ge

theorem clip_eq {a} (ha : a ∈ disc w 0) : clip w a = a := by
  rw [mem_disc, sub_zero] at ha
  funext i
  rw [clip, cut_eq, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul]
  exact ((Price.mon _).mul_high (ha.apply i)).mono (neg_add_cancel _).ge

variable [ElemTheory]

theorem clip_adapted : Adapted w univ (clip w) := by
  refine .pi (fun i => ⟨?_, fun x _ => ?_⟩)
  · have e : LiftsOn (fun x : KV 2 => mon (-w) * x i) univ :=
      .mul (.const _) (.apply .id i)
    exact .mul (.const _) ((e.mul ((LiftsOn.const _).add e).smoothTransition).mul
      ((LiftsOn.const _).sub e).smoothTransition)
  refine .mul (.const _) ((cut_hol (mon (-w) * x i)).comp
    ((Hol.const _).mul (Hol.id.apply i)) ?_)
  intro y hy
  rw [mem_disc, ← mul_sub]
  exact ((Price.mon _).mul_high ((mem_disc.mp hy).apply i)).mono (neg_add_cancel _).ge

theorem clip_maps [ArcTheory] (x) :
    MapsTo (clip w) (disc w x) (disc w (clip w x)) :=
  fun _ hy => mem_disc.mpr (((clip_adapted.hol x (mem_univ _)).high_sub_disc
    (fun y _ => clip_price w y) hy mem_disc_self (mem_disc.mp hy)).mono (by simp))

end Capper

theorem cabin_entry {θ : KV 2} {v} (hv : 0 ≤ v) (ht : θ ∈ disc v 0) : (θ,0) ∈ cabin := by
  change (θ,(0 : K)) ∈ disc 0 (0,0)
  rw [disc_prod]
  exact ⟨disc_anti hv ht, mem_disc_self⟩

section
variable [GenericTheory] [ArcTheory] [TransferTheory]

theorem Checked.agree (p : Checked c h w g μ) (s : Sound c h) (q : Header h w g' ν)
    (e : EqOn g' g h.base) (f) :
    EqOn ((roll c ν).val f) ((roll c μ).val f) (deck c h) := by
  intro x hx
  apply eq_of_price
  intro v
  let u := max 1 v
  refine (p.stable s q ?_ u (zero_lt_one.trans_le (le_max_left ..)) (lt_add_one _) f x hx).mono
    (le_max_right ..)
  intro y hy
  rw [e hy, sub_self]
  exact .zero

theorem Deviation.agree {d : ℝ} (p : Deviation h w d z F) (s : Sound c h) (hd : d ≤ c.δ)
    {a} (ha : a ∈ cabin) (q : Checked c h w g μ)
    (e : EqOn (fun x => z (a,x) + h.target (a,x)) g h.base)
    (f) :
    EqOn (fun x => log c (fun y => F y + h.model y) f (a,x))
      ((roll c μ).val f) (deck c h) := by
  have m := Reads.rep a
  have i := cabin_aux s.safe ha
  refine ((slice_eq (p.floats s q.width hd) (cabin_small s ha) m f).symm.mono deck_sub).trans
    (q.agree s ?_ e f)
  exact ⟨q.width, p.even.mono (fun u => even_add (u _) (sheet_even s.safe _)),
    ((p.cut.add ((target_cut s.safe).mono q.width)).slice i m)⟩

end

section

variable {S : KV 2 × KV 2 → KMat 4 4} {d W : ℝ}

def launch (h : Harbor) (S : KV 2 × KV 2 → KMat 4 4) (w : ℝ) : Symbol :=
  fun x =>
    let θ := Capper.clip w x.1.1
    S (θ,x.2) - h.target ((θ,0),x.2)

theorem clip_disc (hdw : d < w) (x) : Capper.clip w x ∈ disc d 0 := by
  rw [mem_disc, sub_zero]
  exact (Capper.clip_price _ _).high hdw

theorem on_knobs {A B R T : Type} [Reps A R] [Reps B T] [Sub A] [Arcs A] [Arcs B] [Prices A]
    {k : AuxK × A → B} {U : Set A}
    (p : Adapted w (cabin ×ˢ U) k) (hd : 0 ≤ d) :
    Adapted w (disc d 0 ×ˢ U) (fun x => k ((x.1,0),x.2)) := by
  refine p.comp_of_disc (U := disc d (0 : KV 2) ×ˢ U) (f := fun x => ((x.1,0),x.2))
    (.pair (.pair (.fst .id) (.const _)) (.snd .id))
    (fun _ hx => ⟨cabin_entry hd hx.1,hx.2⟩) ?_
  intro x _
  rw [disc_prod, disc_prod, disc_prod]
  exact fun _ hy => ⟨⟨hy.1, mem_disc_self⟩,hy.2⟩

variable [ArcTheory] [TransferTheory] [ElemTheory]

theorem launch_adapted (safe : h.Safe)
    (p : Adapted w (disc d 0 ×ˢ h.base) S)
    (hd : 0 ≤ d) (hdw : d < w) : Adapted w h.zone (launch h S w) := by
  have e := (target_cut safe).adapted.restrict
    (prod_mono (cabin_aux safe) (Subset.refl h.base))
  refine (p.sub ((on_knobs e hd).mono (hd.trans hdw.le))).comp_of_disc
    (U := h.zone) (f := fun x => (Capper.clip w x.1.1,x.2)) (.pair ?_ (.snd .id))
    (fun _ hx => ⟨clip_disc hdw _,hx.2⟩) ?_
  · exact Capper.clip_adapted.comp_of_disc (U := h.zone) (f := fun x => x.1.1)
      (.fst (.fst .id)) (mapsTo_univ ..) (fun _ _ _ hy => (mem_disc.mp hy).fst.fst)
  · intro x _
    rw [disc_prod, disc_prod, disc_prod]
    exact fun _ hy => ⟨Capper.clip_maps _ hy.1.1, hy.2⟩

variable [GenericTheory] [FilterTheory]

theorem launch_deviation (s : Sound c h) (hd : 0 ≤ d) (hdw : d < w)
    (p : Adapted w (disc d 0 ×ˢ h.base) S)
    (pair : ∀ θ ∈ disc d 0, Paired h (fun x => S (θ,x)))
    {k : ℝ} (hp : ∀ θ ∈ disc d 0, ∀ x ∈ h.base, Price k (S (θ,x) - h.target ((θ,0),x)))
    (hk : 110*w < k) :
    ∃ F, Deviation h w c.δ (launch h S w) F := by
  have hw := hd.trans hdw.le
  have ad := launch_adapted s.safe p hd hdw
  refine realize_deviation s.safe hw ad (fun a _ => ?_)
    (through_of_price ad.hol (zone_bank.mono hw)
      (fun _ hx => hp _ (clip_disc hdw _) _ hx.2) hw (by exact_mod_cast hk) s.service.δ_pos)
  have i := clip_disc hdw a.1
  exact (pair _ i).sub ((target_header s.safe (cabin_aux s.safe (cabin_entry hd i))
    (.rep _)).paired s.safe)

/-- Joint dependence for any sheets that check out against the family.
Only need them on the smaller knob disc. -/
theorem joint (s : Sound c h) (hd : 0 ≤ d) (hdw : d < w)
    (p : Adapted w (disc d 0 ×ˢ h.base) S)
    (pair : ∀ θ ∈ disc d 0, Paired h (fun x => S (θ,x)))
    {k : ℝ} (hp : ∀ θ ∈ disc d 0, ∀ x ∈ h.base, Price k (S (θ,x) - h.target ((θ,0),x)))
    (hk : 110*w < k) (hW : 10^10*w ≤ W)
    (G : KV 2 → Hy (Sheet ℝ))
    (q : ∀ θ ∈ disc W 0, Checked c h w (fun x => S (θ,x)) (G θ))
    (f) :
    Adapted W (disc W 0 ×ˢ deck c h) (fun x => (roll c (G x.1)).val f x.2) := by
  obtain ⟨F,v⟩ := launch_deviation s hd hdw p pair hp hk
  have hw := hd.trans hdw.le
  have wW : w ≤ W := by linarith only [hW,hw]
  have nz := hw.trans wW
  have b : Bank W (disc W (0 : KV 2) ×ˢ deck c h) :=
    Bank.prod (fun _ hx => disc_subset hx) (deck_bank.mono nz)
  refine ((on_knobs (log_cut (v.floats s hw le_rfl) s hw f).adapted nz).mono hW).congr ?_
  intro x hx y hy
  obtain ⟨i,j⟩ := b _ hx hy
  refine v.agree s le_rfl (cabin_entry nz i) (q _ i) ?_ f j
  intro a _
  simp only [launch, Capper.clip_eq (disc_anti wW i), sub_add_cancel]

end

/-! ### Baseline -/

def ideal (c : Cruiser) (h : Harbor) (a : AuxK) : Roll K :=
  ⟨fun f x => log c h.model f (a,x)⟩

variable [GenericTheory] [TransferTheory]

theorem baseline (s : Sound c h) : Floats c h 10 0 h.model := by
  refine family_floats s le_rfl (.of_forall fun _ => sheet_even s.safe _) (target_cut s.safe) ?_
  rw [sub_self]
  intro x _ j _ v _
  rw [Pi.zero_def, iterZ_const_zero, size_zero]
  exact ((Shadows.real _).pos s.service.δ_pos).le

theorem baseline_cut (s : Sound c h) (f) :
    Cut 0 (yacht c h) (log c h.model f) (c.log h.model f) := by
  simpa only [mul_zero] using log_cut (baseline s) s le_rfl f

theorem ideal_payload (s : Sound c h)
    {a} (ha : a ∈ cabin) {ar} (m : Reads a ar) :
    Payload c h 0 (target h a) (ideal c h a) (c.run (h.model ar)) :=
  family_payload (baseline s) s ha m (target_header s.safe (cabin_aux s.safe ha) m)
    (fun _ _ _ => rfl)

theorem Checked.price [ArcTheory] (p : Checked c h w g μ) (s : Sound c h)
    {a} (ha : a ∈ cabin)
    {r : ℝ} (hp : ∀ x ∈ h.base, Price r (g x - h.target (a,x)))
    (u : ℝ) (hu : 0 < u) (hr : u + 10^11*w < r)
    (f x) (hx : x ∈ deck c h) :
    Price u ((roll c μ).val f x - (ideal c h a).val f x) := by
  have q := target_header s.safe (cabin_aux s.safe ha) (.rep a)
  have e : _ = (ideal c h a).val f x :=
    slice_eq (baseline s) (cabin_small s ha) (.rep a) f (deck_sub hx)
  rw [← e]
  exact (p.stable s (q.mono p.width) (fun _ hy => (hp _ hy).sub_symm) u hu hr f x hx).sub_symm

omit [GenericTheory] in
theorem price_target [ArcTheory] (safe : h.Safe) {r : ℝ} {a} (ha : Price r a)
    (hr : 0 < r) (x) (hx : x ∈ h.base) :
    Price r (h.target (a,x) - h.target (0,x)) := by
  have z : (0,x) ∈ h.zone := ⟨aux_zero safe,hx⟩
  have hp : Price r ((a,x) - (0,x)) := by
    rw [Prod.mk_sub_mk, sub_zero, sub_self]
    exact ha.pair .zero
  simpa only [zero_add, sub_zero] using
    ((target_cut safe).hol _ z).price_sub_disc
      (fun _ hy => price_shadow (target_rate safe) (zone_bank _ z hy))
      (mem_disc.mpr (hp.high hr)) mem_disc_self hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff
