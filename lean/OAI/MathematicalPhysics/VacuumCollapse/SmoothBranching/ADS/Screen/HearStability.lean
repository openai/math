module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.HearRect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearSentinel

/-!
# Further stability properties

Part of the matching calculus for ADS qscreen.

Functional calculus near units; differentiating an arc of
profiles; and the algebra, refinement and stability lemmas
for the knob profiles.

Then, spacetime derivatives. For a spatial coordinate we need
the weight ρ (essential on the outer face). In the center we
prove stability under small shifts in time, and small shifts
in space in units of ρ, before differentiating. For full
derivatives including the detuning, we use also pasting and a
bulk argument.

This completes the proof of `HearTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

namespace HearWork

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

variable [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
  [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory] [KmanTheory]

theorem field_price (hf : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m)
    {a} (ha : a ∈ S.F.dom) (θ) {x} (hx : x ∈ S.thru m) :
    Price v (f a θ x) := by
  have hu := eval hf hs a ha
  exact extrap_price (hs.range a ha) hm hu θ (hu.price θ) hx

/-! ## Arc calculus -/

theorem field_sub (hf : S.FieldOK m j v f) {g} (hg : S.FieldOK m j v g)
    (hs : S.Valid j) :
    S.FieldOK m j v (fun a θ x => f a θ x - g a θ x) := by
  simpa only [sub_eq_add_neg] using field_add hf (field_neg hg hs) hs

theorem field_pow (hs : S.Valid j) (hm : Mass m) {g : X → TField K}
    (hg : S.FieldOK m j 0 g) (n : ℕ) :
    S.FieldOK m j 0 (fun a θ x => (g a θ x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using field_const hs hm Price.one
  | succ n ih => simpa only [zero_add, pow_succ] using! field_smul ih hg hs hm

theorem field_comp {g : X → TField K} (hg : S.FieldOK m j 0 g)
    (hs : S.Valid j) (hm : Mass m) (hv : 0 < v)
    (hp : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (g a θ x))
    {w : K → A} (hw : Arc w) {q} (hq : ∀ z ∈ delta, Price q (w z)) :
    S.FieldOK m j q (fun a θ x => w (g a θ x)) := by
  apply field_limit hs hm
  intro p
  obtain ⟨n, hn⟩ := exists_nat_gt ((p - q) / v)
  have hb : p ≤ q + n * v := by linarith only [(div_lt_iff₀ hv).mp hn]
  refine ⟨fun a θ x => ∑ i ∈ Finset.range n, (g a θ x)^i • coeffZ w i, ?_, ?_⟩
  · clear hn hb
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact field_const hs hm .zero
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      refine field_add ih ?_ hs
      simpa only [zero_add] using field_smul (field_pow hs hm hg n)
        (field_const hs hm (hw.price_coeffZ hq n)) hs hm
  · intro a ha θ x hx
    have h := field_price (reprice_scope hg hs hm hp) hs hm ha θ hx
    exact (hw.price_sub_sum_range hq hv h n).sub_symm.mono hb

theorem unit_comp {g : X → TField K} (hg : S.FieldOK m j 0 g)
    (hs : S.Valid j) (hm : Mass m) (hv : 0 < v)
    (hp : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Price v (g a θ x - 1))
    (w : K → K) (hw : Arc (fun z => w (z + 1))) (hq : ∀ z ∈ delta, Price 0 (w (z + 1))) :
    S.FieldOK m j 0 (fun a θ x => w (g a θ x)) := by
  simpa only [sub_add_cancel] using
    field_comp (field_sub hg (field_const hs hm Price.one) hs) hs hm hv hp hw hq

theorem unit_exact (z) (hz : z ∈ delta) : ExactPrice 0 (z + 1) := by
  zprice [mem_delta.mp hz]

/-- A small increment for taking a derivative by closure. -/
structure Increment (v p : ℝ) (d : K) : Prop where
  nz : d ≠ 0
  mem : d ∈ delta
  price : Price (p - v) d

theorem increment (v p) : ∃ d, Increment v p d :=
  ⟨_, (mon_pos (max 1 (p-v))).ne', (Price.mon _).high (lt_of_lt_of_le zero_lt_one (le_max_left ..)),
    (Price.mon _).mono (le_max_right ..)⟩

theorem Increment.slope {p d} (hd : Increment v p d)
    {g : K → A} (hg : Arc g) (hp : ∀ z ∈ delta, Price v (g z)) :
    Price v (d⁻¹ • (g d - g 0)) ∧
    Price p (d⁻¹ • (g d - g 0) - difZ g 0 1) := by
  rw [show d⁻¹ • (g d - g 0) = shiftZ g d by
    simp only [shiftZ, slopeZ, ite_eq_right hd.nz, smul_eq_mul, mul_one, zero_add]]
  refine ⟨hg.price_shift hp _ hd.mem, ?_⟩
  have h := hg.shift.price_sub (hg.price_shift hp) hd.mem zero_mem_delta
    (by rw [sub_zero]; exact hd.price)
  simpa only [shiftZ, slopeZ_zero, add_sub_cancel] using h

theorem field_dif (hs : S.Valid j) (hm : Mass m) {f : K → X → TField A}
    (hf : ∀ z ∈ delta, S.FieldOK m j v (f z))
    (ha : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ fieldSet m → Arc (fun z => f z a θ x)) :
    S.FieldOK m j v (fun a θ x => difZ (fun z => f z a θ x) 0 1) := by
  have hb (a) (h : a ∈ S.F.dom) :=
    arc_thru (hs.range _ h) hm (fun _ hz => eval (hf _ hz) hs a h) (ha a h)
  apply field_limit hs hm
  intro p
  obtain ⟨d, hd⟩ := increment v p
  have he {a} (h : a ∈ S.F.dom) (θ) {x} (hx : x ∈ S.thru m) :=
    hd.slope (hb _ h θ x hx) (fun _ hz => field_price (hf _ hz) hs hm h θ hx)
  obtain ⟨q, hq⟩ := exists_price d⁻¹
  exact ⟨_, reprice_scope
    (field_smul (field_const hs hm hq) (field_sub (hf _ hd.mem) (hf _ zero_mem_delta) hs) hs hm)
    hs hm (fun a h θ _ hx => (he h θ (field_thru (S.range a) m hx)).1),
    fun _ h θ _ hx => (he h θ hx).2⟩

theorem makeVary : HearAPI.Vary where
  inv_near_one hg hs hm hv hp :=
    unit_comp hg hs hm hv hp Inv.inv
      ((Arc.id.add (.const _)).inv (fun _ hz => (unit_exact _ hz).price)
        (unit_exact _ zero_mem_delta).low)
      (fun _ hz => by zprice [unit_exact _ hz])
  sqrt_near_one hg hs hm hv hp :=
    unit_comp hg hs hm hv hp K.sqrt
      ((Arc.id.add (.const _)).sqrt (unit_exact _ zero_mem_delta).low
        (fun _ hz => (unit_exact _ hz).price.sub (unit_exact _ zero_mem_delta).price))
      (fun _ hz => by zprice [unit_exact _ hz])
  arc_thru hr hm := arc_thru hr hm
  difZ hs hm := field_dif hs hm

/-! ## Knob tests -/

def spin (n : KS2) (φ : K) : KS2 :=
  KSph.toSph (ksp (AxK.rot φ (ktx 0 n.1)))

/-- Four knob tests, taking lab time. -/
inductive Route (S : Scope X) : (K → X) → (K → K) → (K → KS2) → Prop
| time {a t τ} (ha : a ∈ S.F.dom) (n) (ht : Arc τ)
    (hp : Set.MapsTo τ delta (timeDisc (S.F.plan a) t)) :
    Route S (fun _ => a) τ (fun _ => n)
| sphere {a n y} (ha : a ∈ S.F.dom) (t) (hy : Arc y)
    (hp : Set.MapsTo y delta (kBall S.w n)) :
    Route S (fun _ => a) (fun _ => t) y
| yaw {a φ} (ha : a ∈ S.F.dom) (t n) (hy : Arc φ)
    (hp : Set.MapsTo φ delta (disc (S.F.plan a).p 0)) :
    Route S (fun _ => a) (fun _ => t) (fun z => spin n (φ z))
| trip {i g} (hp : S.F.paths i g) (t n) :
    Route S i (fun z => g z t) (fun _ => n)

theorem Route.mem (hs : S.Valid j) {i t n} (h : Route S i t n) :
    Set.MapsTo i delta S.F.dom := by
  cases h with
  | time ha => exact fun _ _ => ha
  | sphere ha => exact fun _ _ => ha
  | yaw ha => exact fun _ _ => ha
  | trip hp => exact hs.family.mapsTo hp

/-- These tests on the knob readout recover all conditions. -/
structure ScreenTest (S : Scope X) (v : ℝ) (u : X → K → KS2 → A) : Prop where
  lifts : LiftsOn (fun p : X × K × KS2 => u p.1 p.2.1 p.2.2) {p | p.1 ∈ S.F.dom}
  price (a) : a ∈ S.F.dom → ∀ t n, Price v (u a t n)
  period (a) : a ∈ S.F.dom → ∀ t n z, IntK z → u a (t + K.pi * z) n = u a t n
  arc {i t n} : Route S i t n → Arc (fun z => u (i z) (t z) (n z))
  agree {a b r} : S.sync a b r → ∀ t n, u a t n = u b t n

variable {k : X → K → Knob}

def observe (k : X → K → Knob) (a : X) (t : K) (n : KS2) : K × K × K :=
  Knob.point n (k a (t / ftn))

theorem ftn_pos : 0 < ftn := mon_pos _

theorem test (hk : S.Knows v k) : ScreenTest S v (observe k) where
  lifts := hk.joint.comp
    (.pair LiftsOn.id.fst (.pair
      (LiftsOn.id.snd.fst.div (.const _) (fun _ _ => ftn_pos.ne')) LiftsOn.id.snd.snd))
    (fun _ h => h)
  price a ha t n := ((hk.knows a ha).bell n).price t
  period a ha t n := ((hk.knows a ha).bell n).period t
  arc h := by
    cases h with
    | time ha n ht hp => exact ((hk.knows _ ha).bell n).hol _ ht hp
    | sphere ha t hy hp => exact (((hk.knows _ ha).hol _ _) hy hp).pair (.const _)
    | yaw ha t n hy hp => exact ((hk.knows _ ha).yaw _ n hy hp).pair (.const _)
    | trip hp => exact hk.arc hp _ _
  agree hr _ _ := by rw [observe, observe, hk.agree hr]

variable {u₁ u₂ : X → K → KS2 → A}

theorem ScreenTest.bell (hu : ScreenTest S v u₁) (n) :
    S.Bell v (fun a t => u₁ a t n) where
  agree hr := funext fun _ => hu.agree hr _ _
  rings := {
    lifts := hu.lifts.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd (.const _)))
      (fun _ h => h.1)
    arc := fun hp t => hu.arc (.trip hp t n)
    bell := fun a ha => {
      price := fun t => hu.price a ha t n
      lifts := hu.lifts.comp (.pair (.const _) (.pair .id (.const _))) (fun _ _ => ha)
      hol := fun _ _ ht hp => hu.arc (.time ha n ht hp)
      period := fun t => hu.period a ha t n } }

theorem observe_at (k : X → K → Knob) (a T n) :
    observe k a (ftn * T) n = Knob.point n (k a T) := by
  rw [observe, mul_div_cancel_left₀ _ ftn_pos.ne']

theorem knob_ext {k g : Knob} (h : ∀ n, Knob.point n k = Knob.point n g) :
    k = g :=
  Prod.ext (funext fun n => congrArg Prod.fst (h n)) (by exact congrArg (Prod.snd (α := K)) (h (KSph.toSph 0)))

theorem of_test (hk : ScreenTest S v (observe k)) : S.Knows v k := by
  have hl : LiftsOn (fun p : X × K × KS2 => Knob.point p.2.2 (k p.1 p.2.1)) {p | p.1 ∈ S.F.dom} :=
    (hk.lifts.comp (.pair LiftsOn.id.fst (.pair ((LiftsOn.const _).mul LiftsOn.id.snd.fst)
      LiftsOn.id.snd.snd)) (fun _ h => h)).congr fun _ _ => observe_at ..
  exact {
    joint := hl
    arc := fun hp t n => hk.arc (.trip hp t n)
    agree := fun hr => funext fun T => knob_ext fun n => by
      rw [← observe_at, ← observe_at]
      exact hk.agree hr _ n
    knows := fun a ha => {
      bell := fun n => (hk.bell n).rings.bell _ ha
      lifts := hl.comp (.pair (.const _) .id) fun _ _ => ha
      hol := fun T _ _ hy hp => (hk.arc (.sphere ha (ftn * T) hy hp)).fst.congr
        (fun _ _ => congrArg Prod.fst (observe_at ..))
      yaw := fun T n _ hy hp => (hk.arc (.yaw ha (ftn * T) n hy hp)).fst.congr
        (fun _ _ => congrArg Prod.fst (observe_at ..)) } }

namespace ScreenTest

theorem of_bell {f : X → K → A} (hf : S.Bell v f) :
    ScreenTest S v (fun a t _ => f a t) where
  lifts := hf.rings.lifts.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.fst)
    (fun _ h => ⟨h, trivial⟩)
  price a ha t _ := hf.rings.price a ha t
  period a ha t _ := (hf.rings.bell a ha).period t
  arc h := by
    cases h with
    | time ha _ ht hp => exact (hf.rings.bell _ ha).hol _ ht hp
    | sphere => exact .const _
    | yaw => exact .const _
    | trip hp => exact hf.rings.arc hp _
  agree h t _ := congrFun (hf.agree h) t

theorem const (S : Scope X) {c : A} (hc : Price v c) :
    ScreenTest S v (fun _ _ _ => c) :=
  of_bell ⟨.const hc, fun _ => rfl⟩

theorem add (hf : ScreenTest S v u₁) (hg : ScreenTest S v u₂) :
    ScreenTest S v (fun a t n => u₁ a t n + u₂ a t n) where
  lifts := hf.lifts.add hg.lifts
  price a ha t n := (hf.price a ha t n).add (hg.price a ha t n)
  period a ha t n z hz := congrArg₂ _ (hf.period a ha t n z hz) (hg.period a ha t n z hz)
  arc h := (hf.arc h).add (hg.arc h)
  agree h t n := congrArg₂ _ (hf.agree h t n) (hg.agree h t n)

theorem smul {q} {f : X → K → KS2 → K}
    (hf : ScreenTest S q f) (hg : ScreenTest S v u₁) :
    ScreenTest S (q + v) (fun a t n => f a t n • u₁ a t n) where
  lifts := hf.lifts.smul hg.lifts
  price a ha t n := (hf.price a ha t n).smul (hg.price a ha t n)
  period a ha t n z hz := congrArg₂ _ (hf.period a ha t n z hz) (hg.period a ha t n z hz)
  arc h := (hf.arc h).smul (hg.arc h)
  agree h t n := congrArg₂ _ (hf.agree h t n) (hg.agree h t n)

theorem linear {C D : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C D] [AddCommGroup D] [Module ℝ D] [RepsCart C D]
    (hf : ScreenTest S v u₁) (L : A →ₗ[K] C) (hL : Cheap L) :
    ScreenTest S v (fun a t n => L (u₁ a t n)) where
  lifts := hf.lifts.linear L
  price a ha t n := hL.applies (hf.price a ha t n)
  period a ha t n z hz := congrArg L (hf.period a ha t n z hz)
  arc h := (hf.arc h).linear L
  agree h t n := congrArg L (hf.agree h t n)

theorem neg (hf : ScreenTest S v u₁) : ScreenTest S v (fun a t n => -u₁ a t n) :=
  linear hf (-LinearMap.id) fun _ hp => hp.neg

theorem reprice (hf : ScreenTest S v u₁) {q}
    (h : ∀ a ∈ S.F.dom, ∀ t n, Price q (u₁ a t n)) :
    ScreenTest S q u₁ :=
  { hf with price := h }

theorem limit (hs : S.Valid j)
    (h : ∀ p, ∃ g, ScreenTest S v g ∧
      ∀ a ∈ S.F.dom, ∀ t n, Price p (g a t n - u₁ a t n)) :
    ScreenTest S v u₁ := by
  choose g hg hp using h
  have eq {a b t t' n} (ha : a ∈ S.F.dom) (hb : b ∈ S.F.dom)
      (e : ∀ p, g p a t n = g p b t' n) : u₁ a t n = u₁ b t' n := by
    refine sub_eq_zero.mp (zero_of_price fun p => (hp p _ ha t n).sub_symm.sub_trans ?_)
    rw [e]
    exact hp p _ hb _ _
  exact {
    lifts := .limit fun p => ⟨_, (hg p).lifts, fun _ ha => hp p _ ha _ _⟩
    price := fun a ha t n => by
      simpa only [sub_add_cancel] using
        (hp v _ ha t n).sub_symm.add ((hg v).price a ha t n)
    period := fun a ha t n z hz => eq ha ha (fun p => (hg p).period _ ha _ _ _ hz)
    arc := fun h => arc_of_approx fun _ hr p =>
      ⟨_, (hg p).arc h, fun _ hz => (hp p _ (h.mem hs (hz.high hr)) _ _).sub_symm⟩
    agree := fun h _ _ => eq (hs.sync h).left (hs.sync h).right (fun p => (hg p).agree h _ _) }

theorem dif (hs : S.Valid j) {u : K → X → K → KS2 → A}
    (hu : ∀ z ∈ delta, ScreenTest S v (u z))
    (ha : ∀ a ∈ S.F.dom, ∀ t n, Arc (fun z => u z a t n))
    (he : ∀ a ∈ S.F.dom, ∀ t n, difZ (fun z => u z a t n) 0 1 = u₁ a t n) :
    ScreenTest S v u₁ := by
  apply limit hs
  intro p
  obtain ⟨d, hd⟩ := increment v p
  obtain ⟨q, hq⟩ := exists_price d⁻¹
  have hf : ScreenTest S v (fun a t n => u d a t n - u 0 a t n) := by
    simpa only [sub_eq_add_neg] using (hu _ hd.mem).add (hu _ zero_mem_delta).neg
  have hb {a} (h : a ∈ S.F.dom) (t n) :=
    hd.slope (ha a h t n) (fun _ hz => (hu _ hz).price a h t n)
  exact ⟨_, ((const S hq).smul hf).reprice (fun _ h t n => (hb h t n).1),
    fun _ h t n => he _ h t n ▸ (hb h t n).2⟩

end ScreenTest

theorem point_dTime {g : K → Knob} (n) (ha : Arc (fun z => Knob.point n (g z))) :
    difZ (fun z => Knob.point n (g z)) 0 1 = Knob.point n (Kin.dTime g 0) :=
  let h := ha.atZ zero_mem_delta
  Prod.ext (h.difZ_fst 1).symm
    ((h.difZ_snd 1).symm.trans
      (Prod.ext ((ha.snd.atZ zero_mem_delta).difZ_fst 1).symm
        ((ha.snd.atZ zero_mem_delta).difZ_snd 1).symm))

theorem knob_price {a : Knob} : Price v a ↔ ∀ n, Price v (Knob.point n a) :=
  ⟨fun h n => ⟨h.1 n, h.2⟩, fun h => ⟨(fun n => (h n).1), (h (KSph.toSph 0)).2⟩⟩

theorem knows_price {k} (hk : R.Knows v k) : Price v k :=
  fun T => knob_price.mpr fun n => by
    have h := (hk.bell n).price (ftn * T)
    simpa only [mul_div_cancel_left₀ _ ftn_pos.ne'] using h

theorem knows_of_bell {u : X → K → K × K} (hu : S.Bell v u) :
    S.Knows v (fun a T => (0, u a (ftn * T))) := by
  apply of_test
  unfold observe
  simp only [mul_div_cancel₀ _ ftn_pos.ne']
  exact (ScreenTest.of_bell hu).linear (LinearMap.inr K K (K × K))
    fun _ h => ⟨.zero, h⟩

theorem makeKnobs : HearAPI.Knobs where
  price hk _ := knows_price hk
  mono hk hv := of_test ((test hk).reprice fun _ h t n => ((test hk).price _ h t n).mono hv)
  reprice hk hp := of_test ((test hk).reprice fun _ h _ => knob_price.mp (hp _ h _))
  bell hk := (test hk).bell
  of_bell _ := knows_of_bell
  zero _ := of_test (.const _ .zero)
  add hk hg _ := of_test ((test hk).add (test hg))
  neg hk _ := of_test (test hk).neg
  sub hk hg _ := by rw [sub_eq_add_neg]; exact of_test ((test hk).add (test hg).neg)
  bell_smul hk hf _ := by
    apply of_test
    unfold observe
    simp only [mul_div_cancel₀ _ ftn_pos.ne']
    exact (ScreenTest.of_bell hf).smul (test hk)
  approx hs h := of_test (ScreenTest.limit hs fun p => by
    obtain ⟨_, hg, hp⟩ := h p
    exact ⟨_, test hg, fun a ha t n => knob_price.mp (hp a ha (t / ftn)) n⟩)
  dif hs hk ha := of_test (ScreenTest.dif hs (fun _ hz => test (hk _ hz))
    (fun _ h _ _ => ha _ h _ _) (fun _ h _ _ => point_dTime _ (ha _ h _ _)))

/-! ## Final refinement lemmas -/

variable {Y RY : Type} [Reps Y RY] {S' : Scope Y} {q : Y → X} {j' : ℝ}

theorem refocus (hs : S.Valid j) (hs' : S'.Valid j') (hm : Mass m)
    (h : S.Adapt S' q) (hj : j ≤ j') : Refocus S S' m m j j' q :=
  ⟨h, hs, hs', hj, hm, .inl rfl⟩

theorem refocus_sync (hs : S.Valid j) (hs' : S'.Valid j') (h : S.Adapt S' q) :
    Refocus S S' 0 0 j j q :=
  refocus hs (valid_heat hs' hs.heat) (.inr rfl) h le_rfl

theorem Refocus.route (h : Refocus S S' 0 0 j j q)
    {i t n} (hp : Route S' i t n) :
    Route S (fun z => q (i z)) t n := by
  cases hp with
  | time ha _ ht hp =>
    exact .time (h.mapsTo ha) _ ht (fun _ hz => (h.point ha).time _ (hp hz))
  | sphere ha _ hy hp =>
    exact .sphere (h.mapsTo ha) _ hy (fun _ hz =>
      let ⟨_, he, e⟩ := hp hz
      ⟨_, h.width.trans_lt he, e⟩)
  | yaw ha _ _ hy hp =>
    rw [(h.plan ha).tier] at hp
    exact .yaw (h.mapsTo ha) _ _ hy hp
  | trip hp => exact .trip (h.paths hp) _ _

theorem ScreenTest.adapt (hu : ScreenTest S v u₁)
    (h : Refocus S S' 0 0 j j q) :
    ScreenTest S' v (fun a => u₁ (q a)) where
  lifts := hu.lifts.comp (.pair (h.lifts.comp LiftsOn.id.fst (fun _ e => e)) LiftsOn.id.snd)
    (fun _ e => h.mapsTo e)
  price _ ha := hu.price _ (h.mapsTo ha)
  period _ ha := hu.period _ (h.mapsTo ha)
  arc hp := hu.arc (h.route hp)
  agree e := hu.agree (h.sync e)

theorem makeRefresh : HearAPI.Refresh where
  reflect := reflect _
  core_full hf hs := (refocus_mass hs).mantle hf
  full hf hs := (refocus_mass hs).field hf
  core_adapt hf hs hs' hm h hj := (refocus hs hs' hm h hj).mantle hf
  adapt hf hs hs' hm h hj := (refocus hs hs' hm h hj).field hf
  item_adapt hu h :=
    ⟨⟨(fun _ ha => hu.item.price _ (h.mapsTo ha)), hu.item.lifts.comp h.lifts h.mapsTo,
      fun hp => hu.item.arc (h.paths hp)⟩, fun e => hu.agree (h.sync e)⟩
  bell_adapt hu hs hs' h := ((ScreenTest.of_bell hu).adapt
    (refocus_sync hs hs' h)).bell (KSph.toSph 0)
  bulk_adapt hf hs hs' h hj := (refocus hs hs' (.inr rfl) h hj).bulk hf
  face_adapt := face_adapt
  knows_adapt hk hs hs' h := of_test ((test hk).adapt (refocus_sync hs hs' h))

/-! ## Small neighborhoods for comoving tests -/

def toll (k w : ℝ) (m : K) : ℝ := by
  classical
  exact if m = 0 then 2*k else max (2*k) w

theorem toll_le {k w p : ℝ} (hk : 2*k ≤ p) (hw : m ≠ 0 → w ≤ p) :
    toll k w m ≤ p := by
  unfold toll
  split
  · exact hk
  · exact max_le hk (hw ‹_›)

theorem toll_base (k w : ℝ) (m) : 2*k ≤ toll k w m := by
  unfold toll
  split
  · exact le_rfl
  · exact le_max_left ..

def micro (R : Range) (m : K) (x : KV 4) : Set (KV 4) :=
  {y | High (2*R.k) (y 0 - x 0) ∧ space y ∈ earDisc (toll R.k R.w m) x}

variable {x y : KV 4} {r : ℝ}

theorem focus_le (hr : R.Valid j) (hf : Focus R m x r) :
    ∃ r' ≤ r, r' ≤ toll R.k R.w m ∧ Focus R m x r' := by
  have he : R.P.p ≤ toll R.k R.w m :=
    le_trans (by zprice [hr.plan.lower, hr.plan.tier.2]) (toll_base ..)
  rcases hf with rfl | ⟨rfl, hy⟩
  swap
  · exact ⟨_, le_rfl, he, .inr ⟨rfl, hy⟩⟩
  by_cases hm : m = 0
  · exact ⟨_, pw hr, he, .inr ⟨rfl, by rw [yRat, hm, zero_mul, zero_div]; exact .zero⟩⟩
  · exact ⟨_, le_rfl, by rw [toll, ite_eq_right hm]; exact le_max_right .., .inl rfl⟩

theorem fine_time (hr : R.Valid j) {t T} (h : High (2*R.k) (T-t)) :
    T ∈ timeDisc R.P t := by
  change High _ _
  zprice [h, hr.plan.strip.floor t, hr.plan.tier.2, hr.plan.lower]

theorem micro_patch (hr : R.Valid j) (ht : r ≤ toll R.k R.w m) :
    micro R m x ⊆ patch R.P x r :=
  fun _ hy => ⟨fine_time hr hy.1, High.mono hy.2 ht⟩

theorem micro_spot (hr : R.Valid j) (hx : x ∈ R.spot m j) (hy : y ∈ micro R m x) :
    y ∈ R.spot m j :=
  let ⟨_, _, he, hf⟩ := focus_le (m := m) (x := x) hr (.inl rfl)
  (patch_spot hr hx hf (micro_patch hr he hy)).1

theorem micro_hol (hu : R.Mantle m j v u) (hr : R.Valid j)
    (hx : x ∈ R.spot m j) (θ) : Hol (u θ) (micro R m x) :=
  let ⟨_, _, he, hf⟩ := focus_le (m := m) (x := x) hr (.inl rfl)
  fun _ ha h => patch_arc hu hr hx hf ha (fun _ hz => micro_patch hr he (h hz)) (fun _ => θ)

theorem patch_trans (hr : R.Valid j) (hk : 0 ≤ r) (hp : 0 < rhoDisk x)
    (hy : y ∈ patch R.P x r) : patch R.P y r ⊆ patch R.P x r := by
  have hb := L_same hr hy.1
  have he := radius_near hk hp (radius_close hy.2)
  obtain ⟨ht, hs⟩ := hy
  rintro w ⟨ht', hs'⟩
  constructor
  · change High _ _ at ht ht' ⊢
    rw [← sub_add_sub_cancel (w 0) (y 0) (x 0)]
    zprice [ht, ht', hb]
  · change High _ _ at hs hs' ⊢
    rw [← sub_add_sub_cancel (space w) (space y) (space x)]
    zprice [hs, hs', he]

def action (g : K → K) (P : KMat 3 3) (x : KV 4) : KV 4 :=
  ktx (g (x 0)) (P *ᵥ space x)

open Function (invFun)

variable {P : KMat 3 3} {g : K → K}

theorem action_radius (g) (hp : Pᵀ * P = 1) (x) :
    rhoDisk (action g P x) = rhoDisk x := by
  rw [action, rhoDisk, spatial, krad_rot hp]
  rfl

theorem action_inv (hg : Box.Step g) (hp : Pᵀ * P = 1) (x) :
    action g P (action (invFun g) Pᵀ x) = x := by
  rw [action, action, temporal, spatial, hg.apply_inv, invAction hp, parts]

theorem action_micro (hg : Box.Step g) (hp : Pᵀ * P = 1) (h₀ : Price 0 P)
    (hy : y ∈ micro R m x) : action g P y ∈ micro R m (action g P x) := by
  obtain ⟨⟨_, h, hh⟩, he⟩ := hy
  refine ⟨⟨_, h, hg.price_sub hh⟩, ?_⟩
  change High _ _ at he ⊢
  rw [action_radius g hp, action, action, spatial, spatial, ← Matrix.mulVec_sub]
  zprice [he, h₀]

theorem inv_micro (hg : Box.Step g) (hp : Pᵀ * P = 1) (h₀ : Price 0 P)
    (hy : y ∈ micro R m (action g P x)) :
    action (invFun g) Pᵀ y ∈ micro R m x := by
  have h := action_micro hg.inv (orth_t hp) (fun i k => h₀ k i) hy
  have he : action (invFun g) Pᵀ (action g P x) = x := by
    rw [action, action, temporal, spatial, hg.inv_apply, Matrix.mulVec_mulVec, hp,
      Matrix.one_mulVec, parts]
  rwa [he] at h

/-- A spatial rotation together with a rephasing, giving mantle arc
tests at fixed initial points. This bundles both the comoving and
the yaw case. -/
structure Trail (S : Scope X) (m : K) (j v : ℝ)
    (i : K → X) (g : K → K → K) (P : K → KMat 3 3) (f : X → TField A) : Prop where
  valid : S.Valid j
  mantle : S.Mantle m j v f
  mem : Set.MapsTo i delta S.F.dom
  step : Box.StepArc g
  matrix : Arc P
  orth {z} : z ∈ delta → (P z)ᵀ * P z = 1
  price {z} : z ∈ delta → Price 0 (P z)
  spot {z} : z ∈ delta → Set.MapsTo (action (g z) (P z))
    ((S.range (i 0)).spot m j) ((S.range (i z)).spot m j)
  arc {x : KV 4} : x ∈ (S.range (i 0)).spot m j →
    Arc (fun z => f (i z) 0 (action (g z) (P z) x))

variable {i : K → X}

theorem Trail.closed {g : K → K → K} {P : K → KMat 3 3}
    (h : Trail S m j v i g P f) (hx : x ∈ (S.range (i 0)).spot m j)
    {y : K → KV 4} (hy : Arc y)
    (hd : ∀ z ∈ delta, y z ∈ micro (S.range (i z)) m (action (g z) (P z) x)) :
    Arc (fun z => f (i z) 0 (y z)) := by
  let u (z) := action (invFun (g z)) (P z)ᵀ (y z)
  have hk : 3 * Jj ≤ 2 * S.F.k := by zprice [h.valid.family.lower]
  have ha : Arc u := arc_point (h.step.walk.pop (x := x 0)
    (fun _ hz => High.mono (hd _ hz).1 hk) (hy.apply 0)) (arc_rot (arc_tr h.matrix) (arc_space hy))
  have hm {z} (hz : z ∈ delta) : u z ∈ micro (S.range (i 0)) m x :=
    inv_micro (h.step.ok hz) (h.orth hz) (h.price hz) (hd _ hz)
  have he : Arc (fun z => f (i z) 0 (action (g z) (P z) (u z))) := by
    refine arc_diag (fun z w => f (i z) 0 (action (g z) (P z) (u w))) ?_ ?_
    · intro z hz
      have hr := h.valid.range _ (h.mem hz)
      have hs := h.step.ok hz
      refine micro_hol (h.mantle.mantle _ (h.mem hz)) hr (h.spot hz hx) _
        (arc_point ?_ (arc_rot (.const _) (arc_space ha))) ?_
      · exact hs.regularZ.hol (x 0) trivial (ha.apply 0) fun _ hw => High.mono (hm hw).1 hk
      · exact fun _ hw => action_micro hs (h.orth hz) (h.price hz) (hm hw)
    · exact fun _ hw => h.arc (micro_spot (h.valid.range _ (h.mem zero_mem_delta)) hx (hm hw))
  exact he.congr fun _ hz => congrArg _ (action_inv (h.step.ok hz) (h.orth hz) _)

theorem Trip.trail {g : K → K → K} (p : Trip S j i g)
    (hf : S.Mantle m j v f) :
    Trail S m j v i g (fun z => S.Q (i z)) f where
  valid := p.valid
  mantle := hf
  mem := fun _ hz => p.mem hz
  step := p.slide.step
  matrix := p.valid.axes.arc p.path
  orth := p.orth
  price := p.Q_price
  spot hz x hx := spot_rot (p.orth hz) (p.spot hz (by rw [parts]; exact hx))
  arc hx := hf.arc p.path _ _ (by rw [parts]; exact hx)

theorem yaw_trail (hs : S.Valid j) (hf : S.Mantle m j v f)
    {a} (ha : a ∈ S.F.dom) {φ} (hφ : Arc φ)
    (hd : Set.MapsTo φ delta (disc (S.range a).P.p 0)) :
    Trail S m j v (fun _ => a) (fun _ => id) (fun z => yawM (S.Q a) (φ z)) f where
  valid := hs
  mantle := hf
  mem := fun _ _ => ha
  step := .identity
  matrix := arc_yawM hφ (fun _ hz =>
    ((mem_disc.mp (hd hz)).price.sub_trans (mem_disc.mp (hd zero_mem_delta)).price.sub_symm).mono
      (p_nonneg (hs.range _ ha))) _
  orth _ := yaw_orth (hs.range _ ha).axes.1 _
  price hz := by
    change Price 0 (yawM (S.range a).Q _)
    zprice [yaw_high (hs.range _ ha) (hd hz), p_nonneg (hs.range _ ha)]
  spot _ _ hx := yaw_spot (hs.range _ ha) hx _
  arc hx := (hf.mantle _ ha).yaw _ hx hφ hd

/-! ## Small displacements of the argument -/

def push (d : K) (b : KV 3) (x : KV 4) : KV 4 :=
  ktx (x 0 + d) (space x + rhoDisk x • b)

variable {d : K} {B₀ : KV 3}

structure Small (k w : ℝ) (m d : K) (b : KV 3) : Prop where
  time : High (2*k) d
  space : High (toll k w m) b

theorem push_micro (h : Small R.k R.w m d B₀) (x) :
    push d B₀ x ∈ micro R m x := by
  constructor
  · simpa only [push, temporal, add_sub_cancel_left] using h.time
  · change High _ _
    rw [push, spatial, add_sub_cancel_left]
    zprice [h.space]

theorem push_spot (hr : R.Valid j) (h : Small R.k R.w m d B₀)
    (hx : x ∈ R.spot m j) : push d B₀ x ∈ R.spot m j :=
  micro_spot hr hx (push_micro h x)

theorem push_center (hs : S.Valid j) (hf : S.Mantle m j v f)
    (h : Small S.F.k S.w m d B₀) :
    Center S m j (fun a θ x => f a θ (push d B₀ x)) where
  neutral ha hx := (hf.mantle _ ha).neutral _ (push_spot (hs.range _ ha) h hx)
  period {a t y n} ha hx hn := by
    have hw := push_spot (hs.range _ ha) h hx
    simp only [push, temporal, spatial, rhoDisk] at hw ⊢
    rw [add_right_comm t]
    exact (hf.mantle _ ha).period _ _ hw _ hn
  joint := hf.joint.comp (.pair LiftsOn.id.fst (lifts_point
    ((LiftsOn.id.snd.apply 0).add (.const _))
    ((lifts_space LiftsOn.id.snd).add ((lifts_radius LiftsOn.id.snd).smul (.const _)))))
    fun _ ha => ⟨ha.1, push_spot (hs.range _ ha.1) h ha.2⟩
  agree e _ hx := hf.agree e (push_spot (hs.range _ (hs.sync e).left) h hx)
  arc {i y} hy := by
    have ha := hy.point_arc hs
    have hw : Arc (fun z => push d B₀ (y z)) :=
      arc_point ((ha.apply 0).add (.const _))
        ((arc_space ha).add ((hy.radius_scale hs).arc.smul (.const _)))
    cases hy with
    | box e hx hfoc _ hp =>
      have hr := hs.range _ e
      obtain ⟨r, hr₁, hr₂, hr₃⟩ := focus_le hr hfoc
      exact patch_hol (hf.mantle _ e) hr hx hr₃ hw fun _ hz =>
        patch_trans hr (focus_nonneg hr hr₃) hx.1.1
          ⟨(hp hz).1, High.mono (hp hz).2 hr₁⟩
          (micro_patch hr hr₂ (push_micro h _))
    | yaw e hx hφ hd =>
      exact (yaw_trail hs hf e hφ hd).closed hx hw fun _ _ => push_micro h _
    | @trip _ _ t x hp hx =>
      exact ((Trip.mk hs hp).trail hf).closed hx hw fun _ _ => by
        rw [action, temporal, spatial]
        exact push_micro h _

theorem ray_scale_self (hr : R.Valid j) (x : KV 4) (ξ) :
    rayPt R.P.s j (x 0) (rayDir x) (xRat R.P.s j x * ξ) =
      ktx (x 0) (ξ • space x) := by
  have he := congrArg space (ray_self hr x)
  rw [rayPt, spatial] at he
  rw [rayPt, show b R.P.s j (x 0) * (xRat R.P.s j x * ξ) / 2 =
    ξ * (b R.P.s j (x 0) * xRat R.P.s j x / 2) by ring, mul_smul, he]

theorem push_ray (hr : R.Valid j) (t n d B₀) {ξ} (hξ : 0 < ξ) :
    push d B₀ (rayPt R.P.s j t n ξ) =
      ktx (t+d) (ξ • space (push d B₀ (rayPt R.P.s j t n 1))) := by
  rw [push, push, spatial, ray_radius hr _ _ hξ, ray_radius hr _ _ one_pos]
  simp only [rayPt, spatial, temporal, smul_add, smul_smul, mul_one]
  rw [show b R.P.s j t * ξ / 2 = ξ * (b R.P.s j t / 2) by ring, mul_comm ξ (b R.P.s j t)]

theorem push_neck (hr : R.Valid j) (hm : Mass m) (hu : R.Mantle m j v u)
    (h : Small R.k R.w m d B₀) (t n) :
    Neck.Both (gapScale R.P.s m R.T j t)
      (ray R.P.s j (fun θ x => u θ (push d B₀ x)) 0 t n) := by
  let x := rayPt R.P.s j t n 1
  let y := push d B₀ x
  let ξ := xRat R.P.s j y
  have ex : rhoDisk x = b R.P.s j t :=
    (ray_radius hr t n one_pos).trans (mul_one _)
  have hb := b_pos hr t
  have hx := ex.symm ▸ hb
  have my : y ∈ micro R m x := push_micro h x
  have hq : 0 ≤ toll R.k R.w m := le_trans (by zprice [k_nonneg hr]) (toll_base ..)
  have ee := radius_near hq hx (radius_close my.2)
  have hy := pos_move hx ee
  rw [ex] at ee
  have hb' := b_pos hr (y 0)
  have eb : valZ (b R.P.s j (y 0)) = valZ (b R.P.s j t) :=
    b_same hr (fine_time hr my.1)
  let c := b R.P.s j t / rhoDisk y
  have e : gapScale R.P.s m R.T j (y 0) = ξ * c * gapScale R.P.s m R.T j t := by
    unfold ξ c xRat gapScale
    field_simp
  have hp : Price 0 ξ := by unfold ξ xRat; zprice [ee, eb]
  have hc : Price 0 c := by unfold c; zprice [ee]
  refine ((hu.neck (y 0) (rayDir y)).scale (gap hr hm t) e (div_pos hy hb') hp hc).congr
    fun z hz => congrArg (u 0) ?_
  exact (ray_scale_self hr y z).trans (push_ray hr t n d B₀ hz.1).symm

theorem push_mantle (hs : S.Valid j) (hm : Mass m) (hf : S.Mantle m j v f)
    (h : Small S.F.k S.w m d B₀) : S.Mantle m j v (fun a θ x => f a θ (push d B₀ x)) :=
  (push_center hs hf h).mantle
    (fun _ ha _ hx => (hf.mantle _ ha).price _ (push_spot (hs.range _ ha) h hx))
    (fun _ ha => push_neck (hs.range _ ha) hm (hf.mantle _ ha) h)

/-! ## Derivatives -/

theorem reprice_mantle (hf : S.Mantle m j v f) {p}
    (hp : ∀ a ∈ S.F.dom, ∀ x, x ∈ (S.range a).spot m j → Price p (f a 0 x)) :
    S.Mantle m j p f :=
  { hf with mantle := fun a ha => { hf.mantle a ha with price := hp a ha } }

theorem mantle_dif (hs : S.Valid j) (hm : Mass m) {f : K → X → TField A}
    (hf : ∀ z ∈ delta, S.Mantle m j v (f z))
    (ha : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ (S.range a).spot m j → Arc (fun z => f z a θ x)) :
    S.Mantle m j v (fun a θ x => difZ (fun z => f z a θ x) 0 1) := by
  apply mantle_limit hs
  intro p
  obtain ⟨d, hd⟩ := increment v p
  have he {a} (h : a ∈ S.F.dom) (θ) {x} (hx : x ∈ (S.range a).spot m j) :=
    hd.slope (ha a h θ x hx) (fun _ hz => mantle_price ((hf _ hz).mantle a h) θ hx)
  obtain ⟨q, hq⟩ := exists_price d⁻¹
  have hu : S.Mantle m j v (fun a θ x => f d a θ x - f 0 a θ x) := by
    simpa only [sub_eq_add_neg] using
      mantle_add (hf _ hd.mem) (mantle_neg (hf _ zero_mem_delta) hs) hs
  exact ⟨_, reprice_mantle (mantle_smul (mantle_const hs hm hq) hu hs)
    (fun _ h _ hx => (he h 0 hx).1), fun _ h θ _ hx => (he h θ hx).2⟩

/-- A scaled coordinate direction giving shifts of the form
`push`. The scalar is nonzero on the application domain. -/
theorem directional (hs : S.Valid j) (hm : Mass m)
    (hf : S.Mantle m j v f) (i) (w : KV 4 → K) (q : ℝ)
    (hw : ∀ x, 0 < rhoDisk x → w x ≠ 0)
    (hl : ∀ z ∈ delta, ∃ d b, Small S.F.k S.w m d b ∧
      ∀ x, x + z • (mon q * w x) • Pi.single i 1 = push d b x) :
    S.Mantle m j (v-q) (fun a θ x => w x • kDderiv i (f a θ) x) := by
  let g (z : K) a θ x := f a θ (x + z • (mon q * w x) • Pi.single i 1)
  have hg z (hz : z ∈ delta) : S.Mantle m j v (g z) := by
    obtain ⟨_, _, he, e⟩ := hl z hz
    unfold g
    simp_rw [e]
    exact push_mantle hs hm hf he
  have ha a (h : a ∈ S.F.dom) θ x (hx : x ∈ (S.range a).spot m j) :
      Arc (fun z => g z a θ x) := by
    refine micro_hol (hf.mantle _ h) (hs.range _ h) hx _ (.line ..) ?_
    intro z hz
    obtain ⟨_, _, he, e⟩ := hl z hz
    dsimp only
    rw [e]
    exact push_micro he _
  have hp : Price (-q) (mon q)⁻¹ := by zprice []
  rw [sub_eq_add_neg, add_comm]
  refine mantle_congr (mantle_smul (mantle_const hs hm hp) (mantle_dif hs hm hg ha) hs) hs ?_
  intro a h θ x hx
  unfold g kDderiv
  have hw' := hw _ hx.1.1
  have e := ((hasDifZ_of_arc (ha a h θ x hx)).dir_smul (mon q * w x)⁻¹).difZ
  rw [inv_smul_smul₀ (mul_ne_zero (mon_pos _).ne' hw')] at e
  rw [difZ_line, e, mul_inv_rev, ← mul_smul, ← mul_assoc, mul_inv_cancel₀ hw', one_mul]

theorem core_time (hf : S.Mantle m j v f) (hs : S.Valid j) (hm : Mass m) :
    S.Mantle m j (v - 2*S.F.k) (fun a θ => kDderiv 0 (f a θ)) := by
  refine mantle_congr (directional hs hm hf 0 (fun _ => 1) _ (fun _ _ => one_ne_zero) ?_) hs
    (fun _ _ _ _ _ => one_smul ..)
  intro z hz
  refine ⟨z * mon (2*S.F.k), 0, ⟨by zprice [mem_delta.mp hz], .zero⟩, ?_⟩
  intro x
  rw [mul_one, push, smul_zero, add_zero, smul_smul]
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [ktx, space]

theorem core_rhoD (hf : S.Mantle m j v f) (hs : S.Valid j) (hm : Mass m) {q}
    (hk : 2*S.F.k ≤ q) (hw : m ≠ 0 → S.w ≤ q) (i) :
    S.Mantle m j (v-q) (fun a θ x => rhoDisk x • kDderiv i (f a θ) x) := by
  cases i using Fin.cases with
  | zero =>
    exact mantle_mono (mantle_smul (mantle_radius hs hm) (core_time hf hs hm) hs) (by zprice [hk])
  | succ n =>
    apply directional hs hm hf _ _ _ (fun _ h => h.ne')
    intro z hz
    have he : Price 0 (Pi.single n 1 : KV 3) := by
      intro i
      rw [Pi.single_apply]
      split
      · exact .one
      · exact .zero
    refine ⟨0, (z*mon q) • Pi.single n 1, ⟨.zero, ?_⟩, ?_⟩
    · zprice [mem_delta.mp hz, he, toll_le hk hw]
    · intro x
      rw [push, smul_smul, smul_smul, add_zero, ← mul_assoc, mul_comm (z * mon q)]
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [ktx, space, Pi.single_apply]

/-! ## Detuned derivatives in the bulk -/

def axis (i : Fin 4) : KV 4 := Pi.single i 1

def feed (i : Fin 4) (ν : Phase) : Phase :=
  axis i 0 • ν

theorem axis_price (i) : Price 0 (axis i) := by
  intro k
  rw [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem feed_price (i) {ν} (h : Price 0 ν) : Price 0 (feed i ν) := by
  simpa only [feed, zero_add] using ((axis_price i) 0).smul h

theorem axis_near {s : K} (hs : High r s) (x i) :
    x + s • axis i ∈ disc r x := by
  rw [mem_disc, add_sub_cancel_left]
  zprice [hs, axis_price i]

theorem D_line (u : TField A) (ν i θ x) :
    Lab.D ν i u θ x =
      difZ (fun (s : K) => u (θ + s • feed i ν) (x + s • axis i)) 0 1 := by
  rw [Lab.D, stamped_apply, kDderiv, ← difZ_line]
  congr 1
  funext s
  rw [stamp_apply]
  change u (θ - x 0 • ν + (x 0 + s * axis i 0) • ν) _ = _
  rw [add_smul, ← add_assoc, sub_add_cancel, mul_smul]
  rfl

def Round (r : ℝ) (u : TField A) : Prop :=
  RegularZ r (Function.uncurry u) (Set.univ ×ˢ kTube)

theorem Round.hol (hu : Round r u) (θ) (hx : x ∈ kThick r kTube) :
    Hol (Function.uncurry u) (disc r θ ×ˢ disc r x) := by
  have hh : (θ, x) ∈ kThick r (Set.univ ×ˢ kTube) := by
    rcases hx with ⟨y, hy, h⟩
    refine ⟨(θ, y), ⟨trivial, hy⟩, ?_⟩
    rw [kBall_prod]
    exact ⟨mem_kBall, h⟩
  have h := (RegularZ.thick hu).hol _ hh
  rw [kBall_prod] at h
  exact h

theorem Round.D_split (hu : Round r u) {ν} (hn : Price 0 ν)
    (i θ) (hx : x ∈ kThick r kTube) :
    Lab.D ν i u θ x = dPhase (feed i ν) u θ x + kDderiv i (u θ) x := by
  let F (p : K × K) := u (θ + p.1 • feed i ν) (x + p.2 • axis i)
  have hh : HolAt F 0 := by
    refine ⟨r, ?_⟩
    intro p ha hp
    have hθ : Arc (fun z => θ + (p z).1 • feed i ν) :=
      fun k => (Arc.const (θ k)).add (ha.fst.smul (.const (feed i ν k)))
    refine hu.hol θ hx (hθ.pair
      ((Arc.const _).add (ha.snd.smul (.const _)))) (fun z hz => ?_)
    have he := mem_disc.mp (hp hz)
    rw [sub_zero] at he
    refine ⟨?_, axis_near he.snd x i⟩
    change High _ ((θ + _)-θ)
    rw [add_sub_cancel_left]
    zprice [he.fst, feed_price i hn]
  have he := hh.difZ_dir_add (1,0) (0,1)
  rw [← difZ_line, ← difZ_line (x := 0) (v := (1,0)), ← difZ_line (x := 0) (v := (0,1))] at he
  rw [D_line, dPhase, kDderiv, ← difZ_line (x := θ), ← difZ_line (x := x)]
  simpa [F, axis] using he

/-- Transport a comparison across a constant translation in spacetime. -/
theorem Round.compare (hr : 0 ≤ r) (hu : Round r u)
    {w} (hw : Round r w) {ν μ : Phase} {θ φ}
    (b : KV 4) (hx : x ∈ kTube) (hy : x + b ∈ kTube)
    (he : ∀ (s : K) y, y ∈ kTube →
      u (θ + s • ν) y = w (φ + s • μ) (y+b)) (i) :
    Lab.D ν i u θ x = Lab.D μ i w φ (x+b) := by
  have h (s : K) : Set.EqOn (u (θ + s • ν)) (fun y => w (φ + s • μ) (y+b)) (disc r x) := by
    refine ((throughSet_tube hr).through x hx).unique ?_ ?_ (fun _ e => he s _ e.2)
    · exact fun _ ha hm => hu.hol _ (subset_kThick hx) ((Arc.const _).pair ha)
        fun _ hz => ⟨by rw [mem_disc, sub_self]; exact .zero, hm hz⟩
    · intro g ha hm
      refine hw.hol (φ + s • μ) (subset_kThick hy) ((Arc.const _).pair (ha.add (.const _))) ?_
      exact fun _ hz => ⟨by rw [mem_disc, sub_self]; exact .zero, by
        rw [mem_disc, add_sub_add_right_eq_sub]
        exact hm hz⟩
  rw [D_line, D_line]
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ r] with s hs
  rw [mem_disc, sub_zero] at hs
  rw [feed, feed, smul_smul, smul_smul, add_right_comm x b]
  exact h _ (axis_near hs x i)

theorem add_pi (t) (x : KV 3) : ktx t x + ktx K.pi 0 = ktx (t + K.pi) x := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [ktx]

theorem Round.deckD (hr : 0 ≤ r) (hu : Round r u) (hd : DeckT u kTube)
    (ν i) : DeckT (Lab.D ν i u) kTube := by
  intro θ t z hx
  rw [← add_pi]
  refine (hu.compare hr hu _ hx ?_ ?_ i).symm
  · rw [add_pi]
    rw [tube_iff, spatial] at hx ⊢
    exact hx
  · intro s y hy
    rw [← parts y] at hy ⊢
    rw [add_pi, add_right_comm θ, hd _ _ _ hy]

theorem feed_item (hs : S.Valid j) (i) :
    (S.hot j).Item 0 (fun a => feed i (S.σ a).ν) where
  price a ha := feed_price i (hs.speed.price a ha).2.2
  lifts := by
    have h : LiftsOn (fun a => (S.σ a).triple) S.F.dom := hs.speed.lifts
    exact (LiftsOn.const _).smul h.snd.snd
  arc h := fun k => (Arc.const _).smul ((hs.speed.arc h).2.2 k)

include B in
theorem bulk_D (hs : S.Valid j) (hf : S.Bulk j v f) (i) :
    S.Bulk j (v - 2*S.F.k) (fun a => Lab.D (S.σ a).ν i (f a)) := by
  have hk : 0 ≤ 2*S.F.k := by zprice [hs.family.lower]
  have hr {a} (ha : a ∈ S.F.dom) : Round (2*S.F.k) (f a) :=
    (hf.bulk.bulk _ ha).regularZ
  have hv := hot_scope hs
  refine ⟨?_, fun _ ha => (hr ha).deckD hk (hf.deck _ ha) _ _, ?_⟩
  · refine (((hf.bulk.dPhase (feed_item hs i) hv).mono
      (show v - 2*S.F.k ≤ v + 0 by linarith only [hk])).add (hf.bulk.kDderiv hv i)).congr hv ?_
    exact fun _ ha θ _ hx => ((hr ha).D_split (hs.speed.price _ ha).2.2 i θ hx).symm
  · intro a b r h θ φ e x hx
    have he := hs.sync h
    refine (((hr he.left).compare hk (hr he.right)
      (ν := (S.σ a).ν) (μ := (S.σ b).ν) (θ := θ) (φ := φ) 0 hx
      (by rwa [add_zero]) ?_ i)).trans (by rw [add_zero])
    intro s y hy
    rw [add_zero]
    exact hf.agree h (he.rel.flow e s) hy

/-! ## Pasting the derivative -/

theorem D_spot (hu : R.Mantle m j v u) (hr : R.Valid j)
    (hx : x ∈ R.spot m j) (ν i θ) :
    kDderiv i (u θ) x = Lab.D ν i u θ x := by
  obtain ⟨d, hd, hi⟩ := exists_size R x
  rw [D_line, kDderiv, ← difZ_line]
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ d] with s hs
  rw [mem_disc, sub_zero] at hs
  have hy := (patch_spot hr hx (.inl rfl) (via_thick hr hx.1 hd hi (axis_near hs x i)).2).1
  exact (hu.neutral _ hy _).trans (hu.neutral _ hy _).symm

theorem beyond_local (hr : R.Valid j) (hx : 2 ≤ xRat R.P.s j x)
    (hy : High (2*R.k) (y-x)) :
    mask R.P.s j y = 1 := by
  have ht : High (2*R.k) (y 0 - x 0) := hy.imp (fun _ ⟨hd, he⟩ => ⟨hd, he 0⟩)
  have hb : High (2*R.k) (b R.P.s j (y 0) - b R.P.s j (x 0)) := by
    rw [b, b, ← mul_sub]
    zprice [ht, L_lip hr.plan.strip (y 0) (x 0), hr.heat.1]
  have h : High (2*R.k)
      ((b R.P.s j (y 0) - b R.P.s j (x 0)) - (rhoDisk y - rhoDisk x)) := by
    zprice [hb, space_high hy, radius_diff y x]
  have hl : Low (2*R.k) (b R.P.s j (x 0)) := by
    zprice [b_pos hr (x 0), inv_b hr (x 0), j_lt hr]
  have he := (le_abs_self _).trans (h.abs_lt hl).le
  rw [abs_of_pos (b_pos hr _)] at he
  rw [xRat, le_div_iff₀ (b_pos hr _)] at hx
  apply mask_one
  rw [xRat, le_div_iff₀ (b_pos hr _)]
  linarith only [hx, he]

theorem D_crop (hr : R.Valid j) (u : TField A) (hx : 2 ≤ xRat R.P.s j x) (ν i θ) :
    Lab.D ν i u θ x = Lab.D ν i (crop R.P.s j u) θ x := by
  rw [D_line, D_line]
  apply difZ_congr
  filter_upwards [disc_mem_nhdsZ (2*R.k)] with s hs
  rw [mem_disc, sub_zero] at hs
  exact (crop_eq _ (beyond_local hr hx (axis_near hs x i)) _).symm

theorem field_time (hf : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m) :
    S.FieldOK m j (v - 2 * S.F.k) (fun a => Lab.D (S.σ a).ν 0 (f a)) :=
  paste hs hm (mantle_congr (core_time hf.mantle hs hm) hs
    (fun _ ha _ _ hx => D_spot (hf.mantle.mantle _ ha) (hs.range _ ha) hx _ _ _))
    (bulk_D hs hf.crop 0) (fun _ ha _ _ _ hl => D_crop (hs.range _ ha) _ hl _ _ _)

theorem field_rhoD (hf : S.FieldOK m j v f) (hs : S.Valid j) (hm : Mass m) {q}
    (hk : 2*S.F.k ≤ q) (hw : m ≠ 0 → S.w ≤ q) (i) :
    S.FieldOK m j (v-q) (fun a θ x => rhoDisk x • Lab.D (S.σ a).ν i (f a) θ x) := by
  refine paste hs hm (mantle_congr (core_rhoD hf.mantle hs hm hk hw i) hs
    (fun _ ha _ _ hx => congrArg _ (D_spot (hf.mantle.mantle _ ha) (hs.range _ ha) hx _ _ _)))
    (bulk_mono (bulk_smul hs (radial_id.field hs hm).crop (bulk_D hs hf.crop i))
      (by linarith only [hk])) ?_
  intro a ha θ x hx hl
  exact congrArg₂ _ (crop_eq (fun _ => rhoDisk) (beyond hl) θ).symm (D_crop (hs.range _ ha) _ hl _ _ _)

theorem makeDifferential : HearAPI.Differential where
  core_time := core_time
  core_rhoD hf hs hm := core_rhoD hf hs hm
  time := field_time
  rhoD hf hs hm := field_rhoD hf hs hm

end HearWork

open HearWork in
theorem makeHearTheory
    [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory] [KmanTheory]
    [GenericTheory] : HearTheory :=
  ⟨makeAreas, makeOutlook, makeSettings, makeUnity (fun x _ => Box.turnT_id x),
    makeCoreAlgebra, makeAlgebra, makePlant, makeVary, makeDifferential, makeKnobs,
    makeRefresh⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeHearTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
