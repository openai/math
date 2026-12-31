module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker.Sig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Copying the phase of a ghost

Construction of the schedule of `Promises`: approximating each loan by
Penrose momentum and chirp (and small clock tick), besides a possibly
large constant.

We work over all stages and even for a full job rather than
transaction-by-transaction. Given a slate, look at its copy claims on
the job and the corresponding G packet phase (or zero). For an
active job, we see an affine phase along the fibers; keep those slopes
exactly. On the transverse screen we need only approximate. Take a
Taylor polynomial, using the **broad** extension to control cost.
There's no requirement of lifting the broad extension: all the
coefficients can be read off on the narrower window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide G.Head

variable [Request] [Design] [Forecast] [Zoom]

open Atlas MvPolynomial

/-! ## Screen Taylor polynomials -/

section
omit [Request] [Design] [Forecast]

def dir (i : Fin 2) : KV 2 := Pi.single i 1

def taylor (n : ℕ) (f : KV 2 → K) : Glass.XS K :=
  ∑ k ∈ Finset.range n, ∑ v : Fin k → Fin 2,
    ((k.factorial : K)⁻¹ * iterZ k f 0 (dir ∘ v)) • (∏ j, X (v j))

lemma taylor_degree (n f) : (taylor n f).totalDegree ≤ n := by
  refine totalDegree_finsetSum_le (fun k hk => totalDegree_finsetSum_le (fun v _ => ?_))
  refine (totalDegree_smul_le ..).trans ((totalDegree_finsetProd ..).trans ?_)
  simpa using (Finset.mem_range.mp hk).le

variable {f g : KV 2 → K}

lemma taylor_congr (e : f =ᶠ[nhdsZ 0] g) (n) : taylor n f = taylor n g := by
  simp only [taylor, iterZ_congr e]

lemma taylor_zero (n) : taylor n (fun _ => 0) = 0 := by simp [taylor]

lemma lift_taylor [TransferTheory] [FilterTheory] {A R : Type} [Reps A R]
    {U : Set A} {f : A → KV 2 → K} {r : ℝ}
    (h : LiftsOn (fun z : A × KV 2 => f z.1 z.2) (U ×ˢ disc r 0))
    (hf : ∀ x ∈ U, Hol (f x) (disc r 0)) (n v) :
    LiftsOn (fun x => (taylor n (f x)).coeff v) U := by
  simp only [taylor, coeff_sum, coeff_smul, smul_eq_mul]
  refine .sum (fun k _ => .sum (fun w _ => .mul (.mul (.const _) ?_) (.const _)))
  exact LiftsOn.iterZ_family (U := U) (a := fun _ => 0) (r := r)
    (n := k) (f := f) (v := fun _ => dir ∘ w) h hf (.const _) (.const _)

variable [ArcTheory]

lemma taylor_add (hf : HolAt f 0) (hg : HolAt g 0) (n) :
    taylor n (fun x => f x + g x) = taylor n f + taylor n g := by
  simp only [taylor, hf.iterZ_add hg, mul_add, add_smul, Finset.sum_add_distrib]

lemma taylor_smul (hf : HolAt f 0) (s : K) (n) :
    taylor n (fun x => s • f x) = s • taylor n f := by
  simp only [taylor, hf.iterZ_const_smul]
  simp only [smul_eq_mul, mul_left_comm _ s, mul_smul s,
    Finset.smul_sum]

lemma multilinear_screen (hf : HolAt f 0) (n : ℕ) (x : KV 2) :
    iterZ n f 0 (fun _ => x) =
      ∑ v : Fin n → Fin 2, (∏ j, x (v j)) • iterZ n f 0 (dir ∘ v) := by
  simp only [← hf.iterZMultilinear_apply]
  have e : ∑ i, x i • dir i = x := by funext i; simp [dir, Pi.single_apply]
  nth_rw 1 [← e]
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl (fun v _ => MultilinearMap.map_smul_univ ..)

lemma eval_taylor (hf : HolAt f 0) (n) (x) :
    eval x (taylor n f) =
      ∑ k ∈ Finset.range n, (k.factorial : K)⁻¹ • iterZ k f 0 (fun _ => x) := by
  simp only [taylor, map_sum, eval_smul, map_prod, eval_X, multilinear_screen hf,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun v _ => by ring))

lemma taylor_price {r p} (hr : r < 0) (hf : Hol f (disc r 0))
    (hp : ∀ x ∈ disc r 0, Price p (f x)) (n w) :
    Price p ((taylor n f).coeff w) := by
  simp only [taylor, coeff_sum, coeff_smul, smul_eq_mul]
  refine Price.sum (fun k _ => Price.sum (fun v _ => ?_))
  have dirP : Price 0 (dir ∘ v) := by
    refine price_pi_iff.mpr (fun j => price_pi_iff.mpr (fun i => ?_))
    simp [dir, Pi.single_apply]
    split <;> zprice []
  have cf : Price 0 ((∏ j, X (v j) : Glass.XS K).coeff w) := by
    simpa only [← coeff_map (Int.castRingHom K), map_prod, map_X] using
      (show Price 0 ((Int.castRingHom K) ((∏ j, (X (v j) : MvPolynomial _ ℤ)).coeff w)) from Price.intCast _)
  have inv : Price 0 (k.factorial : K)⁻¹ := by zprice []
  refine ((inv.mul (hf.price_iterZ_disc' hp mem_disc_self k dirP)).mul cf).mono ?_
  rw [zero_add, add_zero, le_add_iff_nonneg_right]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.le)

lemma taylor_error {r p} (hr : r < 0) (hf : Hol f (disc r 0))
    (hp : ∀ x ∈ disc r 0, Price p (f x)) (n : ℕ) {x} (hx : Price 0 x) :
    Price (p + n * (-r)) (eval x (taylor n f) - f x) := by
  have m : x ∈ disc r 0 := by
    change High r (x - 0)
    rw [sub_zero]
    exact hx.high hr
  rw [eval_taylor (hf.at_disc mem_disc_self), ← neg_sub]
  simpa only [zero_sub, sub_zero] using
    (hf.price_taylor_disc (q := 0) hp m (by simpa using hx) n).neg

end

/-! ## Linearity and digit bounds -/

section

omit [Request] [Design] [Forecast] in
def full (i : Fin 24) : Label K →ₗ[K] K where
  toFun l := l.full i
  map_add' := by
    induction i using Fin.lastCases <;>
      simp only [Label.full, Fin.snoc_last, Fin.snoc_castSucc] <;> simp
  map_smul' := by
    induction i using Fin.lastCases <;>
      simp only [Label.full, Fin.snoc_last, Fin.snoc_castSucc] <;> simp

variable {m : Menu}

-- Pulling out functionals

abbrev Covector (m : Menu) := G.Head.Row m K →ₗ[K] K

def knots (p : G.Pool m) (i : Fin 24) : Covector m :=
  full i ∘ₗ LinearMap.proj p ∘ₗ LinearMap.fst .. ∘ₗ LinearMap.fst ..

def ticks (p : G.Pool m) (i : Fin 24) : Covector m :=
  full i ∘ₗ LinearMap.proj p ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.fst ..

section
omit [Request] [Design] [Forecast]

variable {A : Type} [AddCommMonoid A] [Module K A]

abbrev Lin (f : A → K) := IsLinearMap K f

namespace Lin

variable {f g : A → K}

lemma zero : Lin (fun _ : A => (0 : K)) := (0 : A →ₗ[K] K).isLinear

lemma add (hf : Lin f) (hg : Lin g) : Lin (fun x => f x + g x) :=
  (hf.mk' + hg.mk').isLinear

lemma sub (hf : Lin f) (hg : Lin g) : Lin (fun x => f x - g x) :=
  (hf.mk' - hg.mk').isLinear

lemma mul (hf : Lin f) {s} : Lin (fun x => f x * s) :=
  (hf.mk'.smulRight s).isLinear

lemma left (hf : Lin f) {s : K} : Lin (fun x => s * f x) :=
  (s • hf.mk').isLinear

lemma sum {ι : Type} {s : Finset ι} {f : ι → A → K} (hf : ∀ i, Lin (f i)) :
    Lin (fun x => ∑ i ∈ s, f i x) := by
  have e : (fun x => ∑ i ∈ s, f i x) = ⇑(∑ i ∈ s, (hf i).mk') := by
    funext x; rw [LinearMap.sum_apply]; rfl
  rw [e]; exact LinearMap.isLinear _

end Lin
end

variable {b : Book} {r : Roll b.page K}

lemma speaks_lin (s : Sprite b r) (h a p) : Lin (fun d => s.speaks h a d p) := by
  have mask : Lin (fun d : G.Head.Row b.page K => d.mask) := (LinearMap.snd ..).isLinear
  apply Lin.add _ mask.left.mul
  unfold Roll.music
  apply Lin.sum; intro u
  apply Lin.sum; intro i
  have k : Lin (fun d : G.Head.Row b.page K => (d.hard.knot u).full i) := (knots u i).isLinear
  have t : Lin (fun d : G.Head.Row b.page K => (d.hard.tick u).full i) := (ticks u i).isLinear
  unfold Roll.vertex Roll.pen Roll.weight
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((Lin.add k.mul (.add k.mul t.mul)).left.mul).add
    (.add (Lin.add k.mul t.mul).mul (Lin.add k.mul t.mul).mul)

lemma loan_lin (s : Sprite b r) (j p) : Lin (fun y => loan s j y p) := by
  cases j with
  | cut t => exact ((speaks_lin s t.hue t.pool p).mk' ∘ₗ t.copy ∘ₗ Slate.cut t).isLinear
  | _ => exact Lin.zero

lemma loan_zero (s : Sprite b r) (j : Job b.page) (y) (hy : j.copy y = 0) (p) :
    loan s j y p = 0 := by
  cases j with
  | cut t =>
    have e : t.copy (Slate.cut t y) = 0 := by simpa [Job.copy] using congrFun hy t.hue
    rw [loan, e]
    exact (speaks_lin s _ _ p).mk'.map_zero
  | _ => rfl

lemma embed_mem (t : Target m) (G : AddSubgroup K) {x} (hx : x ∈ G) (p i) :
    t.embed x p i ∈ G := by
  by_cases e : p = t.pool
  · subst p
    simp only [Target.embed, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      Label.single, Label.ofCounts]
    exact G.sub_mem (by split; exact hx; exact G.zero_mem) (by split; exact hx; exact G.zero_mem)
  · simp [Target.embed, e]

lemma copy_mem (t : Target m) (G : AddSubgroup K) (x) (hx : ∀ i, x i ∈ G) (v) :
    (t.copy x).write v ∈ G := by
  cases v with
  | knot p i => exact embed_mem t G (hx _) p i
  | tick p i => exact embed_mem t G (hx _) p i
  | mask => change ∑ u, x (0, .foil u) ∈ G; exact G.sum_mem (fun _ _ => hx _)

end

/-! ## Ghost voice on a stage -/

variable {b : Book}

open Classical in
/-- Voice to approximate: loan for active jobs; otherwise silence. -/
def voice (i : Program b) (a : Atlas b) (c : a.Cell) (j : Job b.page) (y : Slate b.page K) :
    KV 4 → K :=
  if a.works c j then loan i.s j y else 0

abbrev origin (a : Atlas b) (c : a.Cell) := Glass.center (a.y c)
abbrev broad (a : Atlas b) (c : a.Cell) := disc (0.1*b.d) (origin a c)

lemma voice_lin (i : Program b) (a : Atlas b) (c j p) :
    Lin (fun y => voice i a c j y p) := by
  unfold voice
  split
  · exact loan_lin ..
  · exact Lin.zero

/-- Properties on the window; also, existence of a broader extension. -/
structure Sound (a : Atlas b) (c : a.Cell) (y : Slate b.page K) (f : KV 4 → K) : Prop where
  hol : Hol f (a.window c)
  affine : ∃ u v, ∀ p ∈ a.window c, ∀ t z,
    f (slide t z p) = f p + u * t + v * z
  deck : (∀ r i, IntK (y r i)) →
    ∀ p ∈ a.window c, ∀ t z, Turn (t*b.ann.pocketUnit*b.ann.red) →
      Turn (z*b.ann.pocketUnit/3*b.mz) →
        Turn (f (slide t z p) - f p)
  extend : Price 0 y → ∃ g, Set.EqOn f g (a.window c) ∧ Hol g (broad a c) ∧
    ∀ p ∈ broad a c, Price (-Sprite.cost b) (g p - g (origin a c))

variable {i : Program b} {a : Atlas b} {c : a.Cell}

lemma silent (y) : Sound a c y 0 where
  hol := .const _
  affine := ⟨0, 0, by simp⟩
  deck := by intros; simpa using turn_zero
  extend _ := ⟨0, fun _ _ => rfl, .const _, fun _ _ => by simp⟩

namespace Stage
variable [FrameTheory] (h : Stage i a)
include h

lemma sound_cut [Wire] (t) (w : a.works c (.cut t)) (y) :
    Sound a c y (loan i.s (.cut t) y) := by
  have s := h.tone t w
  refine ⟨s.hol .., s.affine .., ?_, ?_⟩
  · intro hy
    exact s.deck _ _ (copy_mem t (Fund.integral b.page (0, .head)) _ (int_cut hy t))
  · intro hy
    obtain ⟨f, e, hol, price⟩ := s.broad t.pool (t.copy (Slate.cut t y))
    exact ⟨f, e, hol, price (copy_mem t (prices b.page 0 (0, .head)) _
      (fun k => (price_cut hy t).apply k))⟩

lemma sound [Wire] (c j y) : Sound a c y (voice i a c j y) := by
  unfold voice
  split
  · cases j
    · exact h.sound_cut _ ‹_› _
    all_goals exact silent _
  · exact silent _

lemma lift_voice {A R : Type} [Reps A R] {U : Set A} {c : A → a.Cell} {p : A → KV 4}
    (hc : LiftsOn c U) (hp : LiftsOn p U) (m : ∀ x ∈ U, p x ∈ a.window (c x)) (j y) :
    LiftsOn (fun x => voice i a (c x) j y (p x)) U := by
  have l : LiftsOn (loan i.s j y) b.ann.pocketBand := by
    cases j
    · exact h.sprite.speaks ..
    all_goals exact .const _
  apply ((hc.post h.read.works).apply j).split
  · exact ((l.comp hp (fun x hx => packet h.ready (m x hx))).mono
      (fun _ hx => hx.1)).congr (fun x hx => by simp [voice, hx.2])
  · exact (LiftsOn.const 0).congr (fun x hx => by simp [voice, hx.2])

end Stage

/-! ## Screen and fiber formulas -/

section
omit [Request] [Design] [Forecast]

/-- Screen inclusion. -/
def section4 (x : KV 2) : KV 4 := ![0, 0, x 0, x 1]

lemma section4_hol : Hol section4 Set.univ := by
  apply hol_pi_iff.mpr
  intro k; fin_cases k
  · exact .const 0
  · exact .const 0
  · exact Hol.id.apply 0
  · exact Hol.id.apply 1

lemma section4_lift : Lifts section4 :=
  lift4 (.const _) (.const _) (LiftsOn.id.apply 0) (LiftsOn.id.apply 1)

lemma section4_patch {x} (hx : Price 0 x) : section4 x ∈ Glass.patch :=
  ⟨hx.apply 0, hx.apply 1⟩

lemma section4_disc {r x} (hx : x ∈ disc r 0) : section4 x ∈ disc r 0 := by
  change High r (x - 0) at hx
  change High r (section4 x - 0)
  rw [sub_zero] at *
  refine high_pi_iff.mpr (fun k => ?_)
  fin_cases k
  · exact High.zero
  · exact High.zero
  · exact hx.apply 0
  · exact hx.apply 1

lemma section4_xs (q) : slide (q 0) (q 1) (section4 (Glass.xs q)) = q := by
  funext k; fin_cases k <;> simp [slide, section4, Glass.xs]

lemma disc_price {x : KV 2} (hx : x ∈ disc 0 0) : Price 0 x := by
  change High 0 (x - 0) at hx; simpa using hx.price

end

section
variable (a : Atlas b) (c : a.Cell) (f : KV 4 → K)

/-- Screen voice minus the constant at origin. -/
def solo (x : KV 2) := f ((a.lensAt c).port (section4 x)) - f (origin a c)

/-- Probe fiber. -/
def step (t z) := f (slide t z (origin a c)) - f (origin a c)

abbrev u := step a c f 1 0
abbrev v := step a c f 0 1

def tu := u a c f * (a.lensAt c).A + v a c f * (a.lensAt c).B
def zv := v a c f * (a.lensAt c).C

/-- Convert fiber slopes into Penrose momentum. -/
def monody := ![tu a c f * a.lamp.τ^15, zv a c f * a.lamp.τ^10 - tu a c f * a.lamp.τ^12,
    0, 0]

/-- Signature assigned. -/
def song : Sig := (monody a c f, taylor Rung.freq (solo a c f), 0)

lemma axial_song (ne : a.lamp.τ ≠ 0) :
    axial a.lamp.τ (song a c f) = zv a c f := by
  simp [axial, song, monody]
  rw [div_eq_iff (pow_ne_zero _ ne)]
  ring

lemma monody_dot (q) :
    monody a c f ⬝ᵥ q =
      u a c f * (a.lensAt c).stepT a.lamp (q 0) (q 1) +
      v a c f * (a.lensAt c).stepZ a.lamp (q 0) (q 1) := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [monody, tu, zv, Glass.stepT, Glass.stepZ]
  ring

end

omit [Request] [Design] [Forecast] in
lemma xs_price {q} (hq : q ∈ Glass.patch) : Price 0 (Glass.xs q) := by
  refine price_pi_iff.mpr (fun i => ?_)
  fin_cases i
  · exact hq.1
  · exact hq.2

lemma Stage.window_port [FrameTheory] (h : Stage i a) {q} (hq : q ∈ Glass.patch) :
    (a.lensAt c).port q ∈ a.window c := by
  rw [h.window]; exact (h.lit c).into hq

namespace Sound

variable {y : Slate b.page K} {f : KV 4 → K} (s : Sound a c y f)
include s

lemma eq_fiber {p} (hp : p ∈ a.window c) (t z) :
    f (slide t z p) = f p + u a c f * t + v a c f * z := by
  obtain ⟨_, _, ha⟩ := s.affine
  unfold u v step
  rw [ha p hp, ha _ (center ..), ha _ (center ..)]
  ring

lemma step_eq (t z) : step a c f t z = u a c f * t + v a c f * z := by
  rw [step, s.eq_fiber (center ..)]
  ring

variable [FrameTheory]

lemma hol_solo (h : Stage i a) : Hol (solo a c f) (disc 0 0) :=
  (s.hol.comp ((h.lit c).hol.comp (section4_hol.mono (Set.subset_univ _))
    (fun _ hx => section4_patch (disc_price hx)))
    (fun _ hx => h.window_port (section4_patch (disc_price hx)))).sub (.const _)

lemma port (h : Stage i a) {q} (hq : q ∈ Glass.patch) :
    f ((a.lensAt c).port q) =
      solo a c f (Glass.xs q) + f (origin a c) + monody a c f ⬝ᵥ q := by
  conv_lhs => rw [← section4_xs q]
  rw [(h.lit c).slide_eq, s.eq_fiber (h.window_port (section4_patch (xs_price hq))),
    monody_dot, solo]
  ring

lemma send (h : Stage i a) {q} (hq : q ∈ Glass.patch) (t) :
    f (origin a c) + t * u a c f +
      fee a.lamp.τ q (song a c f) - f (a.send c t q) =
    eval (Glass.xs q) (taylor Rung.freq (solo a c f)) - solo a c f (Glass.xs q) := by
  rw [Atlas.send, s.eq_fiber (h.window_port hq), s.port h hq]
  simp [fee, song]
  ring

omit [FrameTheory] in
lemma int_step (hy : ∀ r k, IntK (y r k)) (t z : K) :
    IntK (t*b.ann.pocketUnit*b.ann.red / (2*K.pi)) →
    IntK (z*b.ann.pocketUnit/3*b.mz / (2*K.pi)) →
    IntK ((u a c f*t + v a c f*z) / (2*K.pi)) := by
  rw [← s.step_eq]
  exact s.deck hy _ (center ..) t z

lemma timer (h : Stage i a) (hy : ∀ r k, IntK (y r k)) :
    IntK (u a c f / b.timeUnit) := by
  have e := s.int_step hy (2*K.pi / b.timeUnit) 0
  simp only [zero_mul, zero_div, mul_zero, add_zero] at e
  have np := (mul_ne_zero_iff.mp circle_price.low.ne_zero).2
  have n := (pocket_pos h.ready).ne'
  have r := (red_pos h.ready).ne'
  rw [show 2*K.pi / b.timeUnit * b.ann.pocketUnit * b.ann.red / (2*K.pi)
     = b.yr.time.inherited⁻¹ by unfold Book.timeUnit; field_simp] at e
  convert e h.ready.time_int (by simp) using 1
  field_simp

lemma lattice (h : Stage i a) (hy : ∀ r k, IntK (y r k)) :
    IntK (axial a.lamp.τ (song a c f) / a.currency c) := by
  let z := 2*K.pi / (b.mz * unit b)
  have e := s.int_step hy 0 z
  simp only [zero_mul, zero_div, mul_zero, zero_add] at e
  have np := (mul_ne_zero_iff.mp circle_price.low.ne_zero).2
  have n := (pocket_pos h.ready).ne'
  have mz := h.tariff.mz.ne_zero
  have nc := (h.tariff.C c).low.ne_zero
  rw [show z*b.ann.pocketUnit/3*b.mz / (2*K.pi) = 1 by unfold z unit; field_simp] at e
  rw [axial_song _ _ _ h.clear.pos.ne']
  change IntK (zv a c f / (b.mz * unit b * (a.lensAt c).C))
  convert e (by simp) (by simp) using 1
  unfold z zv
  field_simp

end Sound

/-! ## Price via broad extension -/

/-- The price we get after allowing large digits. -/
abbrev loud (b : Book) := -Sprite.cost b - b.i 4

/-- Broad extension of manageable oscillation. -/
structure Controlled (a : Atlas b) (c : a.Cell) (f : KV 4 → K) : Prop where
  extend : ∃ g, Set.EqOn f g (a.window c) ∧ Hol g (broad a c) ∧
    ∀ p ∈ broad a c, Price (loud b) (g p - g (origin a c))

lemma Stage.control [FrameTheory] [Wire] (h : Stage i a) {y : Slate b.page K}
    (hy : Price (-b.i 4) y) (c j) : Controlled a c (voice i a c j y) := by
  let m := mon (b.i 4)
  have hm : ExactPrice (b.i 4) m := ExactPrice.mon _
  have py : Price 0 (m • y) := by simpa using hm.price.smul hy
  obtain ⟨g, e, hol, price⟩ := (h.sound c j _).extend py
  refine ⟨fun p => m⁻¹ * g p, ?_, (Hol.const _).mul hol, ?_⟩
  · intro p hp
    dsimp only
    rw [← e hp, (voice_lin ..).map_smul, smul_eq_mul,
      inv_mul_cancel_left₀ hm.low.ne_zero]
  · intro p hp
    dsimp only
    rw [← mul_sub]
    exact ((hm.inv.price).mul (price p hp)).mono (by unfold loud; rw [sub_eq_add_neg, add_comm])

lemma gain : budget b + b.d ≤ loud b := by
  unfold budget loud Sprite.cost
  eprice [b.yr.pos]

lemma gain_screen :
    0.1*b.d ≤ loud b + Rung.freq * (-(-0.8*b.d)) := by
  unfold loud Sprite.cost
  eprice [b.yr.pos]

namespace Controlled
variable {y : Slate b.page K} {f : KV 4 → K} (D : Controlled a c f)
include D

lemma step_price {t z} (ht : Price b.d t) (hz : Price b.d z) :
    Price (loud b) (step a c f t z) := by
  obtain ⟨g, e, _, price⟩ := D.extend
  have co : origin a c ∈ a.window c := center ..
  rw [step, e (slide_window co _ _), e co]
  apply price
  have pp : Price b.d (slide t z (origin a c) - origin a c) := by
    refine price_pi_iff.mpr (fun k => ?_)
    fin_cases k <;> simp [slide0, slide1, slide2, slide3, ht, hz]
  exact pp.high (by linarith [d_pos (b := b)])

lemma fibers (s : Sound a c y f) :
    Price (budget b) (u a c f) ∧ Price (budget b) (v a c f) := by
  have p : Price b.d b.δ := delta.price
  have h₁ := D.step_price p Price.zero
  have h₂ := D.step_price Price.zero p
  rw [s.step_eq, mul_zero, add_zero] at h₁
  rw [s.step_eq, mul_zero, zero_add] at h₂
  have pi {x} (hx : Price (loud b) (x*b.δ)) : Price (budget b) x := by
    zprice [hx.mono gain, delta (b := b)]
  exact ⟨pi h₁, pi h₂⟩

variable [FrameTheory]

lemma momentum (s : Sound a c y f) (h : Stage i a) : Price (budget b) (monody a c f) := by
  obtain ⟨hu, hv⟩ := D.fibers s
  have t : Price (budget b) (tu a c f) := by
    simpa [tu] using (hu.mul (h.tariff.A c).price).add (hv.mul (h.tariff.B c))
  have z : Price (budget b) (zv a c f) := by simpa [zv] using hv.mul (h.tariff.C c).price
  have pow (k : ℕ) : Price 0 (a.lamp.τ ^ k) := by
    have p := h.clear.price.price.mono (show 0 ≤ b.d/5 by linarith [h.tariff.d])
    simpa using p.pow k
  refine price_pi_iff.mpr (fun k => ?_)
  fin_cases k
  · simpa [monody] using t.mul (pow 15)
  · simpa [monody] using (z.mul (pow 10)).sub (t.mul (pow 12))
  · exact Price.zero
  · exact Price.zero

omit D in
lemma wide_port (h : Stage i a) {x} (hx : x ∈ disc (-0.8*b.d) 0) :
    (a.lensAt c).port (section4 x) ∈ broad a c := by
  have p := (h.lit c).wide_val (section4_disc hx)
  rw [h.y_eq] at p
  exact p.high (by linarith [h.tariff.d])

lemma screen [ArcTheory] (h : Stage i a) :
    let p := taylor Rung.freq (solo a c f)
    (∀ w, Price (budget b) (p.coeff w)) ∧
    ∀ x, Price 0 x → Price (0.1*b.d) (eval x p - solo a c f x) := by
  obtain ⟨g, e, hol, price⟩ := D.extend
  have same {x} (hx : Price 0 x) : solo a c f x = solo a c g x := by
    unfold solo
    rw [e (h.window_port (section4_patch hx)), e (center ..)]
  have germ : solo a c f =ᶠ[nhdsZ 0] solo a c g := by
    filter_upwards [disc_mem_nhdsZ 0] with x hx
    exact same (disc_price hx)
  have hs : Hol (solo a c g) (disc (-0.8*b.d) 0) :=
    (hol.comp ((h.lit c).wide.comp (section4_hol.mono (Set.subset_univ _))
      (fun _ hx => section4_disc hx)) (fun _ hx => wide_port h hx)).sub (.const _)
  have ps : ∀ x ∈ disc (-0.8*b.d) 0, Price (loud b) (solo a c g x) :=
    fun _ hx => price _ (wide_port h hx)
  have r : -0.8*b.d < 0 := by linarith [h.tariff.d]
  rw [taylor_congr germ]
  dsimp only
  constructor
  · exact fun w => (taylor_price r hs ps _ w).mono
      ((le_add_of_nonneg_right h.tariff.d.le).trans gain)
  · intro x hx
    rw [same hx]
    exact (taylor_error r hs ps _ hx).mono gain_screen

end Controlled

/-! ## Bounty and reward -/

namespace Sound
variable {y : Slate b.page K} {f : KV 4 → K} [FrameTheory] [ArcTheory]

lemma bounty (s : Sound a c y f) (h : Stage i a)
    (D : Price (-b.i 4) y → Controlled a c f) :
    Bounty a c (song a c f) (f (origin a c)) (u a c f) f
      (Price (-b.i 4) y) (∀ r k, IntK (y r k)) where
  shear := rfl
  degree := (taylor_degree ..).trans (by unfold Song.cap; omega)
  mom hy := (D hy).momentum s h
  poly hy := ((D hy).screen h).1
  time hy := ((D hy).fibers s).1
  lattice := s.lattice h
  timer := s.timer h
  hol := s.hol
  tracks :=
    ⟨fun x => eval x (taylor Rung.freq (solo a c f)) - solo a c f x,
      fun _ hq => ⟨s.send h hq, fun hy => ((D hy).screen h).2 _ (xs_price hq)⟩⟩

end Sound

section
variable (i : Program b) (a : Atlas b) (c : a.Cell) (j : Job b.page)

lemma step_lin (t z) : Lin (fun y => step a c (voice i a c j y) t z) :=
  (voice_lin ..).sub (voice_lin ..)

lemma solo_lin (x) : Lin (fun y => solo a c (voice i a c j y) x) :=
  (voice_lin ..).sub (voice_lin ..)

lemma mono_lin (k) : Lin (fun y => monody a c (voice i a c j y) k) := by
  have t : Lin (fun y => tu a c (voice i a c j y)) :=
    ((step_lin ..).mul).add (step_lin ..).mul
  have z : Lin (fun y => zv a c (voice i a c j y)) := (step_lin ..).mul
  fin_cases k
  · exact t.mul
  · exact z.mul.sub t.mul
  · exact Lin.zero
  · exact Lin.zero

end

namespace Stage
variable [FrameTheory] [Wire] [ArcTheory] (h : Stage i a)
include h

lemma poly_lin (c j) :
    IsLinearMap K (fun y => taylor Rung.freq (solo a c (voice i a c j y))) := by
  let g y := solo a c (voice i a c j y)
  have hol y : HolAt (g y) 0 := ((h.sound c j y).hol_solo h).at_disc mem_disc_self
  change IsLinearMap K (fun y => taylor Rung.freq (g y))
  constructor
  · intro x y
    have e : g (x+y) = _ := funext (fun k => (solo_lin i a c j k).map_add x y)
    rw [e]
    exact taylor_add (hol x) (hol y) _
  · intro s y
    have e : g (s • y) = _ := funext (fun k => (solo_lin i a c j k).map_smul s y)
    rw [e]
    exact taylor_smul (hol y) s _

lemma song_lin (c j) :
    IsLinearMap K (fun y => song a c (voice i a c j y)) :=
  ((LinearMap.pi (fun k => (mono_lin i a c j k).mk')).prod
    ((h.poly_lin c j).mk'.prod (0 : Slate b.page K →ₗ[K] KV 4))).isLinear

def grant (h : Stage i a) : Rewards a := fun c j => {
  sig := (h.song_lin c j).mk'
  extra := (voice_lin i a c j (origin a c)).mk'
  tick := (step_lin i a c j 1 0).mk'
}

lemma promised {j} (w : a.works c j) : Promised i a c j (h.grant c j) := by
  constructor
  · intro y
    rw [show loan i.s j y = voice i a c j y by simp [voice, w]]
    exact (h.sound c j y).bounty h (fun hy => h.control hy c j)
  · intro y hy
    have e : voice i a c j y = voice i a c j 0 := by
      simp only [voice, w, ite_true]
      funext p
      rw [loan_zero _ _ y hy, loan_zero i.s j 0 j.copy.map_zero]
    change song a c (voice i a c j y) = _ ∧ voice i a c j y _ = _ ∧
      step a c (voice i a c j y) _ _ = _
    rw [e]
    exact ⟨(h.grant c j).sig.map_zero, (h.grant c j).extra.map_zero, (h.grant c j).tick.map_zero⟩

/-! ## Readability -/

section
omit [Wire] [ArcTheory]

lemma lift_origin : Lifts (origin a) := h.read.y.post lift_center

lemma lift_extra (j y) : Lifts (fun c => voice i a c j y (origin a c)) :=
  h.lift_voice .id h.lift_origin (fun _ _ => center ..) j y

lemma lift_step (j y t z) : Lifts (fun c => step a c (voice i a c j y) t z) :=
  (h.lift_voice .id (lift_slide (.const _) (.const _) h.lift_origin)
    (fun _ _ => slide_window (center ..) _ _) j y).sub (h.lift_extra j y)

lemma lift_mono (j y) : Lifts (fun c => monody a c (voice i a c j y)) := by
  have t : Lifts (fun c => tu a c (voice i a c j y)) :=
    ((h.lift_step ..).mul ((h.frame.apply 0).apply 0)).add
      ((h.lift_step ..).mul ((h.frame.apply 1).apply 0))
  have z : Lifts (fun c => zv a c (voice i a c j y)) :=
    (h.lift_step ..).mul ((h.frame.apply 1).apply 1)
  exact lift4 (t.mul (.const _)) ((z.mul (.const _)).sub (t.mul (.const _))) (.const _) (.const _)

lemma lift_solo (j y) :
    LiftsOn (fun z : a.Cell × KV 2 => solo a z.1 (voice i a z.1 j y) z.2)
      (Set.univ ×ˢ disc 0 0) :=
  (h.lift_voice LiftsOn.id.fst
    (h.port LiftsOn.id.fst (LiftsOn.id.snd.post section4_lift)
      (fun _ hx => section4_patch (disc_price hx.2)))
    (fun _ hx => h.window_port (section4_patch (disc_price hx.2))) j y).sub
      (LiftsOn.id.fst.post (h.lift_extra j y))

end

/-- Simultaneous promises. -/
lemma promises [TransferTheory] [FilterTheory] : Promises i a h.grant where
  promised := h.promised
  mom := h.lift_mono
  poly j y v := lift_taylor (h.lift_solo j y)
    (fun c _ => (h.sound c j y).hol_solo h) _ v
  extra := h.lift_extra
  tick j y := h.lift_step j y 1 0

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
