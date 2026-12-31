module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Chime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSVector

/-!
# Neumann iteration and completeness for stationary inversion

For the pilot problems the baseline is the Schwarzschild solver.
Their difference gains a strictly positive price on the same spaces,
so we use Neumann iteration. We work with estimates rather than
norms: to any desired precision a finite number of iterations suffice.
This immediately handles families of data with the liftability property.

See also ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

/-! ## Neumann iteration -/

/-- Estimates (`fee`, includes regularity) and liftable families in a space. -/
structure Studio (X : Type) where
  fee : ℝ → X → Prop
  lift : ∀ {I R : Type} [Reps I R], Set I → (I → X) → Prop

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable (P : Studio X) (Q : Studio Y)

structure Rules : Prop where
  mono {q p x} : P.fee q x → p ≤ q → P.fee p x
  sub {p x y} : P.fee p x → P.fee p y → P.fee p (x-y)
  zero {p} : P.fee p 0
  lift_sub {I R : Type} [Reps I R] {s : Set I} {x y} :
    P.lift s x → P.lift s y → P.lift s (x-y)

structure Complete : Prop where
  complete {x : ℝ → X} {q} :
    (∀ p, P.fee q (x p)) →
    (∀ p t, p ≤ t → P.fee p (x p - x t)) →
    ∃ u, ∀ p, P.fee p (x p - u)
  limit {I R : Type} [Reps I R] {s : Set I} {x : I → X} :
    (∀ p, ∃ y, P.lift s y ∧ ∀ i ∈ s, P.fee p (y i - x i)) → P.lift s x

/-- Linear equations `r f x`: forcing `f` for unknown `x`. We do not
identify fields that agree in the exterior but are defined differently
outside of it, so the graph of the operator is a relation. -/
structure Acts (r : Y → X → Prop) (send : X → Y) : Prop where
  domain {f x} : r f x → ∃ q, P.fee q x
  total {p x} : P.fee p x → r (send x) x
  push {f x p} : r f x → P.fee p x → Q.fee p f
  sub {f g x y} : r f x → r g y → r (f-g) (x-y)
  close {f g x} : r g x → (∀ p, Q.fee p (g-f)) → r f x
  lifts {I R : Type} [Reps I R] {s : Set I} {x : I → X} {q} :
    (∀ i ∈ s, P.fee q (x i)) → P.lift s x → Q.lift s (send ∘ x)

structure Works (r : Y → X → Prop) : Prop where
  estimate {f x p} : r f x → Q.fee p f → P.fee p x
  solve {p f} : Q.fee p f → ∃ x, r f x
  lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Y} {x : I → X} {q} :
    (∀ i ∈ s, Q.fee q (f i)) → Q.lift s f →
    (∀ i ∈ s, r (f i) (x i)) → P.lift s x

omit [Zoom] in
theorem boost {q η : ℝ} {H : ℝ → Prop} (ηpos : 0 < η)
    {p : ℝ} (seed : H p)
    (mono : ∀ {a b}, H a → b ≤ a → H b)
    (step : ∀ {a}, H a → p ≤ a → a ≤ q → H (min q (a+η))) : H q := by
  rcases le_total q p with h | h
  · exact mono seed h
  have it (n : ℕ) : H (min q (p+n*η)) := by
    induction n with
    | zero => simpa [min_eq_right h]
    | succ n ih =>
      exact mono (step ih (le_min h (by simp; positivity)) (min_le_left ..)) (by
        push_cast; grind)
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/η)
  exact mono (it n) (le_min le_rfl (by linarith [(div_lt_iff₀ ηpos).mp hn]))

omit [Zoom] in
private theorem repeat_boost {η : ℝ} {H : ℝ → Prop} (ηpos : 0 < η)
    {p : ℝ} (seed : H p)
    (mono : ∀ {a b}, H a → b ≤ a → H b)
    (step : ∀ {a}, H a → p ≤ a → H (a+η)) : ∀ q, H q :=
  fun _ => boost ηpos seed mono (fun h l _ => mono (step h l) (min_le_right ..))

variable {P Q} {r r₀ : Y → X → Prop} {send send₀ : X → Y} {η : ℝ}

/-- Pass the solver through a perturbation improving price by `η`. -/
theorem step_up (hp : Rules P) (hq : Rules Q) (c : Complete P)
    (a : Acts P Q r send) (a₀ : Acts P Q r₀ send₀)
    (ηpos : 0 < η)
    (gain : ∀ {p x f g}, r f x → r₀ g x → P.fee p x → Q.fee (p+η) (f-g))
    (base : Works P Q r₀) :
    Works P Q r := by

  have estimate {f x q} (e : r f x) (y : Q.fee q f) : P.fee q x := by
    obtain ⟨p, h⟩ := a.domain e
    refine boost (H := (P.fee · x)) ηpos h hp.mono (fun h' _ _ => ?_)
    have z := a₀.total h'
    refine base.estimate z ?_
    simpa only [sub_sub_cancel] using hq.sub (hq.mono y (min_le_left q _))
      (hq.mono (gain e z h') (min_le_right ..))

  -- To any precision, by finitely many correction steps.
  have approx {I R : Type} [Reps I R] {s : Set I} {f : I → Y} {q}
      (data : ∀ i ∈ s, Q.fee q (f i)) : ∀ p,
      ∃ x, (∀ i ∈ s, P.fee q (x i)) ∧
        (Q.lift s f → P.lift s x) ∧
        ∀ i ∈ s, Q.fee p (send (x i) - f i) := by
    refine repeat_boost ηpos (p := q) ?_ ?_ ?_
    · choose! x hx using fun i hi => base.solve (data i hi)
      have b i hi := base.estimate (hx i hi) (data i hi)
      exact ⟨x, b, fun l => base.lifts data l hx, fun i hi =>
        hq.sub (a.push (a.total (b i hi)) (b i hi)) (data i hi)⟩
    · rintro t u ⟨x, b, l, h⟩ le
      exact ⟨x, b, l, fun i hi => hq.mono (h i hi) le⟩
    · rintro t ⟨x, b, l, h⟩ le
      choose! v hv using fun i hi => base.solve (h i hi)

      have vb i hi := base.estimate (hv i hi) (h i hi)
      have b' i hi := hp.sub (b i hi) (hp.mono (vb i hi) le)
      refine ⟨x-v, b', fun L => hp.lift_sub (l L)
        (base.lifts h (hq.lift_sub (a.lifts b (l L)) L) hv), fun i hi => ?_⟩
      have e := a.sub (a.total (b i hi)) (a.total (b' i hi))
      rw [sub_sub_cancel] at e
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_left, zero_sub, neg_sub] using
        hq.sub hq.zero (gain e (hv i hi) (vb i hi))

  refine ⟨estimate, ?_, ?_⟩
  · intro q f data
    have sng p : ∃ x, P.fee q x ∧ Q.fee p (send x - f) := by
      obtain ⟨x, b, _, h⟩ := approx (fun (_ : K) (_ : True) => data) p
      exact ⟨x 0, b 0 trivial, h 0 trivial⟩
    choose x b h using sng
    obtain ⟨u, near⟩ := c.complete b (fun p t l =>
      estimate (a.sub (a.total (b p)) (a.total (b t))) (by
        simpa only [sub_sub_sub_cancel_right] using hq.sub (h p) (hq.mono (h t) l)))
    have eu := a.total (show P.fee q u by
      simpa only [sub_sub_cancel] using hp.sub (b q) (near q))
    refine ⟨u, a.close eu (fun p => ?_)⟩
    simpa only [sub_sub_sub_cancel_left] using
      hq.sub (h p) (a.push (a.sub (a.total (b p)) eu) (near p))
  · intro I R _ s f x q data L e
    refine c.limit fun p => ?_
    obtain ⟨y, b, l, h⟩ := approx data p
    exact ⟨y, l L, fun i hi =>
      estimate (a.sub (a.total (b i hi)) (e i hi)) (h i hi)⟩

end

/-! ## Bulk spaces -/

variable {w : ℝ}

section
variable [AxK.Theory] {x : KV 4}

theorem rot_mem (h : x ∈ extAF w) (z) : rot z x ∈ extAF w := by
  simpa only [extAF, Set.mem_ofPred_eq, srad_rot] using h

variable {k : Rank} {f g : Bundle k}

private theorem good_mk (r : RegAF w f)
    (h : ∀ {x y} (L : Z k →ₗ[K] Z k), x ∈ extAF w → y ∈ extAF w →
      (∀ g, Good w k g → g y = L (g x)) → f y = L (f x)) : Good w k f := by
  have s x hx t := h LinearMap.id hx (shift_mem (x := x) hx t) (fun g i => by
    cases k
    · exact VecOK.sta i x hx t
    · exact TenOK.sta i x hx t)
  cases k with
  | v =>
    let L : KV 4 →ₗ[K] KV 4 := {
      toFun := parity
      map_add' _ _ := by simp only [← parityM_mulVec, Matrix.mulVec_add]
      map_smul' _ _ := by simp only [← parityM_mulVec, Matrix.mulVec_smul, RingHom.id_apply] }
    exact ⟨r, s, fun x hx => h L hx (parity_mem hx) (fun _ i => VecOK.even i _ hx)⟩
  | m =>
    let L : KMat 4 4 →ₗ[K] KMat 4 4 := {
      toFun m := parityM * m * parityM
      map_add' _ _ := by rw [mul_add, add_mul]
      map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    refine ⟨r, s, fun x hx => ?_, fun x hx =>
      h L hx (parity_mem hx) (fun _ i => TenOK.even i _ hx)⟩
    exact (h (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap hx hx
      (fun _ i => (TenOK.symm i _ hx).eq.symm)).symm

variable [AFTheory]

theorem Good.congr (h : Good w k f) (hw : 0 ≤ w) (e : Set.EqOn f g (extAF w)) :
    Good w k g :=
  good_mk (h.reg.congr hw e) (fun _ hx hy t => by rw [← e hy, ← e hx, t f h])

theorem Good.zero : Good w k 0 :=
  good_mk .zero (fun _ _ _ _ => (map_zero _).symm)

theorem Good.sub (h : Good w k f) (h' : Good w k g) : Good w k (f-g) :=
  good_mk (h.reg.sub h'.reg) (fun _ _ _ t => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, t f h, t g h'])

theorem Good.add (h : Good w k f) (h' : Good w k g) : Good w k (f+g) :=
  good_mk (h.reg.add h'.reg) (fun _ _ _ t => by
    rw [Pi.add_apply, Pi.add_apply, map_add, t f h, t g h'])

theorem Good.smul (h : Good w k f) (a : K) : Good w k (a • f) :=
  good_mk (h.reg.const_smul _) (fun _ _ _ t => by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, t f h])

end

def space (w : ℝ) (m : ℕ) (d : ℝ) (k : Rank) : Studio (Bundle k) where
  fee q f := Good w k f ∧ BoundAF w m d q f
  lift s f := LiftsOn (Function.uncurry f) (s ×ˢ extAF w)

section
variable [AxK.Theory] [AFTheory] {m : ℕ} {d : ℝ} {k : Rank}

theorem space_rules : Rules (space w m d k) where
  mono h l := ⟨h.1, h.2.mono l⟩
  zero := ⟨.zero, .zero⟩
  sub h j := ⟨h.1.sub j.1, h.2.sub j.2 h.1.reg j.1.reg⟩
  lift_sub := LiftsOn.sub

omit [AxK.Theory] in
theorem point_price {f : Bundle k} (hw : 0 ≤ w) (hd : 0 ≤ d) {q} (h : BoundAF w m d q f)
    {x} (hx : x ∈ extAF w) : Price q (f x) :=
  let ⟨_, l, r⟩ := exists_cost hw hx
  (h.val hx r).mono (le_add_of_nonneg_right (mul_nonneg hd l))

end

open Filter

omit [Zoom] in
theorem priced_limit {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] [PriceComplete X]
    {u : ℝ → X} (h : ∀ p q, p ≤ q → Price p (u p - u q)) :
    ∃ v, LimZ atTop u v := by
  have e : PriceCauchy (fun i : ℕ => u i) := by
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt p
    exact ⟨n, fun _ i _ j =>
      (h p _ (hn.le.trans (by exact_mod_cast i))).sub_symm.sub_trans
        (h p _ (hn.le.trans (by exact_mod_cast j)))⟩
  obtain ⟨v, hv⟩ := e.complete
  refine ⟨v, fun p => (eventually_ge_atTop p).mono (fun q l => Price.sub_symm ?_)⟩
  apply hv.sub_price
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q)).mono
    (fun _ i => (h q _ i).sub_symm.mono l)

theorem space_complete [AxK.Theory] [AFTheory] [ArcTheory] {m : ℕ} {d : ℝ} {k : Rank}
    (hw : 0 ≤ w) (hd : 0 ≤ d) : Complete (space w m d k) where
  complete {f _} g c := by
    choose! v lv using fun x (hx : x ∈ extAF w) =>
      priced_limit (u := (f · x)) (fun p t l => point_price hw hd (c p t l).2 hx)
    have near p : BoundAF w 0 d p (f p - v) := by
      apply BoundAF.of_val
      exact fun x hx _ r => ((lv x hx).sub_price
        ((eventually_ge_atTop p).mono fun t l => ((c p t l).2.val hx r).sub_symm)).sub_symm
    have i : Good w k v := by
      apply good_mk
      · exact {
          lifts := .limit (fun p => ⟨_, (g p).1.reg.lifts, fun _ => point_price hw hd (near p)⟩)
          hol := fun x hx _ h s => arc_of_limZ
            (.of_forall fun p => (g p).1.reg.hol x hx h s)
            (fun _ t => lv _ (discAF_subset hw hx (s t))) }
      · intro x y L hx hy j
        exact ((lv y hy).congr (.of_forall fun p => j _ (g p).1)).uniq ((lv x hx).linear L)
    refine ⟨v, fun p => ⟨(g p).1.sub i, ?_⟩⟩
    let t := p + m*w
    have j := (near t).more ((g t).1.sub i).reg hw m
    rw [zero_add, add_sub_cancel_right] at j
    have cp := c p t (by unfold t; simp; positivity)
    simpa using cp.2.add j cp.1.reg (((g t).1.sub i).reg)
  limit h := LiftsOn.limit fun p =>
    let ⟨_, l, n⟩ := h p
    ⟨_, l, fun _ a => point_price hw hd (n _ a.1).2 a.2⟩

/-! ## Trace bounds -/

theorem weaken {E : Type} [Sub E] [SMul K E] [Prices E]
    {f : KS2 → E} {k : ℕ} {p q : ℝ} (h : BoundS k q f) (l : p ≤ q) : BoundS k p f :=
  fun _ _ n _ v => (h _ _ n _ v).mono l

omit [Zoom] in
theorem eventually_price {E : Type} [Prices E] [PriceFinite E] (x : E) :
    ∀ᶠ q in atBot, Price q x :=
  let ⟨_, b⟩ := exists_price x
  (eventually_le_atBot _).mono fun _ l => b.mono l

theorem sphere_zero [KinToolsTheory] {E R : Type}
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R] {k : ℕ} {q : ℝ} :
    BoundS k q (0 : KS2 → E) := by
  have h : BoundS 0 q (0 : KS2 → E) := BoundS.of_val (fun _ => .zero)
  simpa using BoundS.more h (.const _) (le_refl 0) k

section
variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    [Reps E R] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

theorem eventually_boundS [KinToolsTheory] [GenericTheory] {f : KS2 → E}
    (r : RegularZ w f Set.univ) (hw : 0 ≤ w) (k : ℕ) : ∀ᶠ q in atBot, BoundS k q f := by
  obtain ⟨p, h⟩ := ((compactZ_ksph _).image (r.lifts.mono subset_kThick)).exists_price
  have h0 : BoundS 0 p f := BoundS.of_val fun x => h _ ⟨x, trivial, rfl⟩
  have b := BoundS.more h0 r hw k
  rw [zero_add] at b
  exact (eventually_le_atBot _).mono fun _ => weaken b

theorem eventually_boundAF [AFTheory] {f : KV 4 → E} {d : ℝ} (r : RegAF w f)
    (h : ∃ q, BoundAF w 0 d q f) (hw : 0 ≤ w) (k : ℕ) :
    ∀ᶠ q in atBot, BoundAF w k d q f := by
  obtain ⟨p, h⟩ := h
  have b := h.more r hw k
  rw [zero_add] at b
  exact (eventually_le_atBot _).mono fun _ => b.mono

include R

theorem equal_AF [AFTheory] {f g : KV 4 → E} {d} {k}
    (hw : 0 ≤ w) (h : ∀ p, BoundAF w k d p (f-g)) : Set.EqOn f g (extAF w) := by
  intro x hx
  obtain ⟨s, _, r⟩ := exists_cost hw hx
  exact eq_of_price fun p => sub_add_cancel p (d*s) ▸ (h (p-d*s)).val hx r

theorem equal_S [KinToolsTheory] {f g : KS2 → E} {k}
    (h : ∀ p, BoundS k p (f-g)) : f = g :=
  funext fun n => eq_of_price (fun p => (h p).val n)

theorem congr0 [AFTheory] {d q} {f g : KV 4 → E}
    (h : BoundAF w 0 d q f) (e : Set.EqOn f g (extAF w)) : BoundAF w 0 d q g :=
  .of_val (fun _ hx _ r => e hx ▸ h.val hx r)

end

theorem edge [ToolsTheory] [AFTheory] {P : Pilot} (hp : Okay P w) :
    ∃ η > 0, BoundAF w 2 0 η (P.g - schwarzPilot.g) := by
  obtain ⟨η, l, h⟩ := hp.good.close
  exact ⟨_, l, (h.width hp.width).decay hp.facts.width (by norm_num)⟩

/-! ## Dirichlet problem on the pilot -/

omit [Zoom] in
theorem same_sub {A B : Type} [Sub B] {u v f g : A → B} {s : Set A}
    (h : Set.EqOn u f s) (k : Set.EqOn v g s) : Set.EqOn (u-v) (f-g) s :=
  fun _ hx => congrArg₂ (· - ·) (h hx) (k hx)

theorem vector_sub [LinearTheory] [AxK.Theory] [AFTheory]
    {P : Pilot} (hp : Okay P w) {f g : Vec} {a b} {u v : Vec}
    (h : Dirichlet P w f a u) (k : Dirichlet P w g b v) :
    Dirichlet P w (f-g) (a-b) (u-v) where
  toVecOK := Good.sub (k := .v) h.toVecOK k.toVecOK
  decay :=
    let ⟨p, u'⟩ := h.decay; let ⟨q, v'⟩ := k.decay
    ⟨_, (u'.mono (min_le_left p q)).sub (v'.mono (min_le_right ..)) h.toRegAF k.toRegAF⟩
  eq_bulk := (hp.linear.rough.sub h.toRegAF k.toRegAF).trans (same_sub h.eq_bulk k.eq_bulk)
  eq_trace n := congrArg₂ (· - ·) (h.eq_trace n) (k.eq_trace n)

namespace Vector

abbrev Data := Vec × (KS2 → KV 4)

abbrev input (w : ℝ) : Studio Vec := space w 2 0.8 .v

def target (w : ℝ) : Studio Data where
  fee q f := (space w 0 2.8 .v).fee q f.1 ∧ TraceOK w f.2 ∧ BoundS 2 q f.2
  lift s f := (space w 0 2.8 .v).lift s (fun i => (f i).1) ∧
    LiftsOn (fun a => (f a.1).2 a.2) (s ×ˢ Set.univ)

abbrev solves (P : Pilot) (w : ℝ) (f : Data) := Dirichlet P w f.1 f.2

def send (P : Pilot) (u : Vec) : Data :=
  (rough P u, fun n => u (ring 3 n))

variable [AxK.Theory] [AFTheory] [KinToolsTheory]

theorem rules : Rules (target w) where
  mono h l := ⟨space_rules.mono h.1 l, h.2.1, weaken h.2.2 l⟩
  zero := ⟨space_rules.zero, ⟨.const _, fun n => by simp [← parityM_mulVec]⟩, sphere_zero⟩
  sub {q f g} h k :=
    ⟨space_rules.sub h.1 k.1, ⟨h.2.1.reg.sub k.2.1.reg, fun n => by
      change f.2 (-n) - g.2 (-n) = parity (f.2 n - g.2 n)
      rw [h.2.1.even, k.2.1.even]
      simp only [← parityM_mulVec, Matrix.mulVec_sub]⟩,
      h.2.2.sub k.2.2 h.2.1.reg k.2.1.reg⟩
  lift_sub h k := ⟨LiftsOn.sub h.1 k.1, h.2.sub k.2⟩

variable [LinearTheory] [ToolsTheory] [KGeom] {P : Pilot}

theorem acts (hp : Okay P w) :
    Acts (input w) (target w) (solves P w) (send P) where
  domain h :=
    let ⟨_, b⟩ := h.decay
    ⟨_, h.toVecOK, b.more h.toRegAF hp.facts.width 2⟩
  total h := ⟨h.1, ⟨_, h.2.order (by decide)⟩, fun _ _ => rfl, fun _ => rfl⟩
  sub := vector_sub hp
  close h e := ⟨h.toVecOK, h.decay,
    h.eq_bulk.trans (equal_AF hp.facts.width (fun p => (e p).1.2)),
    fun n => (h.eq_trace n).trans (congrFun (equal_S (fun p => (e p).2.2)) n)⟩
  lifts b l :=
    ⟨hp.linear.rough.lifts (fun i h => (b i h).1.reg) l, face_in_family l⟩
  push {f u q} h b := by
    refine ⟨⟨Good.congr (k := .v) (hp.facts.rough_ok h.toVecOK) hp.facts.width h.eq_bulk,
      congr0 ?_ h.eq_bulk⟩, ?_⟩
    · rw [show (2.8:ℝ) = 0.8 + 2 by norm_num]; exact hp.facts.rough_bound h.toRegAF b.2
    · rw [← funext h.eq_trace]
      exact ⟨⟨face_reg h.toRegAF hp.facts.width 0, fun n => by
        rw [ring_parity]; exact h.even _ (ring_mem n)⟩,
        face_bound h.toRegAF b.2 0⟩

theorem diff (hp : Okay P w) {P' : Pilot} (hq : Okay P' w)
    {η} (edge : BoundAF w 2 0 η (P.g - P'.g)) {q u f g}
    (h : solves P w f u) (k : solves P' w g u) (b : (input w).fee q u) :
    (target w).fee (q+η) (f-g) := by
  have d := rules.sub ((acts hp).push h b) ((acts hq).push k b)
  refine ⟨⟨d.1.1, congr0 ?_ (same_sub h.eq_bulk k.eq_bulk)⟩, d.2.1, ?_⟩
  · rw [show (2.8:ℝ) = 0.8+2+0 by norm_num]
    exact (hp.compare hq edge).rough_diff h.toRegAF b.2
  · rw [Prod.snd_sub, ← funext h.eq_trace, ← funext k.eq_trace, sub_self]
    exact sphere_zero

end Vector

namespace Vector

def port (f : Data) : Port .v := (f.2, 0, 0, 0)

variable {u : Vec} {f : Data} {q : ℝ}

theorem as_gate (h : solves schwarzPilot w f u) : Gate w f.1 (port f) u 0 where
  good := h.toVecOK
  decay := h.decay
  eq := h.eq_bulk
  output := Prod.ext (funext h.eq_trace) rfl

theorem of_gate {a} (h : Gate w f.1 (port f) u a) : solves schwarzPilot w f u ∧ 0 = a :=
  ⟨⟨h.good, h.decay, h.eq, congrFun (congrArg Prod.fst h.output)⟩,
    congrArg (fun p => p.2.2.2) h.output.symm⟩

variable [KinToolsTheory]

theorem valid (b : (target w).fee q f) : Valid w q f.1 (port f) where
  good := b.1.1
  fair := ⟨b.2.1.even, rfl, rfl⟩
  low := b.2.1.reg
  high := .const _
  gauge := .const _
  bound := b.1.2
  bound_low := b.2.2
  bound_high := sphere_zero
  bound_gauge := sphere_zero
  price := .zero

variable [LinearTheory] [AxK.Theory] [AFTheory]

theorem unique {P : Pilot} [ToolsTheory] (hp : Okay P w)
    (est : ∀ {f x p}, solves P w f x → (target w).fee p f → (input w).fee p x)
    {v} (h : solves P w f u) (k : solves P w f v) : Set.EqOn u v (extAF w) :=
  equal_AF hp.facts.width fun p =>
    (est (vector_sub hp h k)
      (show (target w).fee p (f-f) by rw [sub_self]; exact rules.zero)).2

variable [ToolsTheory] [AxisTheory]

theorem base (hw : 0 ≤ w) : Works (input w) (target w) (solves schwarzPilot w) := by
  have est {y x p} (h : solves schwarzPilot w y x) (b : (target w).fee p y) :
      (input w).fee p x :=
    ⟨h.toVecOK, (AxisTheory.estimate hw (valid b) (as_gate h)).1⟩
  refine ⟨est, fun b => ?_, ?_⟩
  · obtain ⟨_, _, g⟩ := AxisTheory.solve hw (valid b)
    exact ⟨_, (of_gate g).1⟩
  intro I R _ s y x q b l h
  exact (AxisTheory.lifts (u := x) (a := fun _ => 0) hw (fun i hi => valid (b i hi))
    (fun i hi _ _ g => ⟨unique (schwarz_okay hw) est (h i hi) (of_gate g).1, (of_gate g).2⟩)
    l.1 l.2 (.const _) (.const _) (.const _)).1

theorem dirichlet [ArcTheory] [GenericTheory] [KGeom] {P : Pilot}
    (hp : Okay P w) : DirichletWorks P w := by
  have hw := hp.facts.width
  have hq := schwarz_okay hw
  obtain ⟨_, pos, d⟩ := edge hp
  have works := step_up space_rules rules (space_complete hw (by norm_num))
    (acts hp) (acts hq) pos (diff hp hq d) (base hw)
  have solve {f a} (h : Forcing w f a) : Dirichlet P w f a (solveVector P w f a) := by
    obtain ⟨q, b, c⟩ := ((eventually_boundAF h.forcing.toRegAF h.decay hw 0).and
      (eventually_boundS h.trace.reg hw 2)).exists
    exact Classical.epsilon_spec
      (works.solve (f := (f, a)) ⟨⟨h.forcing, b⟩, h.trace, c⟩)
  exact {
    dirichlet := solve
    unique := fun {f a} => unique hp works.estimate (f := (f, a))
    estimate := fun {f a _} h {_} b c =>
      have e : solves P w (f, a) _ := h
      let ⟨_, p⟩ := (acts hp).domain e
      have m := (acts hp).push e p
      (works.estimate e ⟨⟨m.1.1, b⟩, m.2.1, c⟩).2
    lifts := fun { _ _ _ _ f a _ } b l m =>
      works.lifts (f := fun i => (f i, a i)) (fun i hi =>
        let ⟨s, y, z⟩ := b i hi
        ⟨⟨s.forcing, y⟩, s.trace, z⟩)
        ⟨l, m⟩ (fun i hi => solve (b i hi).1)
    local_wide := fun {_ _ _} h {_ _} hx hb g =>
      let ⟨_, b⟩ := h.decay
      AxisTheory.local_wide (k := .v) hp h.toVecOK b hx hb h.eq_bulk g }

end Vector

omit [Zoom] in
theorem dirichletTheory [KinToolsTheory] [LinearTheory] [AxK.Theory] [AFTheory] [ToolsTheory]
    [AxisTheory] [ArcTheory] [GenericTheory] [KGeom] : DirichletTheory where
  works := Vector.dirichlet

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.SS.Booth.dirichletTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
