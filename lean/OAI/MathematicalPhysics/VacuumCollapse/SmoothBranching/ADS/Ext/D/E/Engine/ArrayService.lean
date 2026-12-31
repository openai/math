module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Scanning stable algebras

`ScanTheory`. For products use convolution in frequency space
at each position of the scan, reindexed by the lattice turn at that
position. This keys **both factors** to the slots participating in
the output scan; reindexing can be wild in the scan parameter and
doesn't need any joint regularity.

We also prove stability in the sense of `Hull`, as required for making
grammars out of such tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open ZoomCalc Raw
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

/-! ## Lattice reindexing

For a linear equivalence preserving the lattice, not necessarily a
coordinate permutation. We prove this directly over K by integrating a
Kronecker delta above the graph of the map.
-/

namespace Service
open scoped Classical

lemma mul_integral {I : Type} (μ : MeasureZ I) (a : KC) (f : I → KC) :
    a * integralZ μ f = ∫ᶻ i, a * f i ∂μ :=
  map_integralZ μ f (LinearMap.mul K KC a)

section
variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [FourierTheory]

include R in
lemma single {x : A} (hx : CartInt x) {f : A → KC}
    (hf : ∀ y, CartInt y → f y ≠ 0 → y = x) : integralZ gridZ f = f x := by
  have l : Lifts (waveZ x) := (LiftsOn.pairZ (.const x) .id).wave
  have s : GridSupportZ (fourierCoeffZ (waveZ x)) := by
    obtain ⟨p, hp⟩ := exists_price x
    refine ⟨p, fun y hy h => ?_⟩
    by_cases e : y = x
    · exact e.symm ▸ hp
    · exact (h (by rw [fourierCoeffZ_waveZ hx hy, ite_eq_right e])).elim
  have one := congrFun (synthZ_fourierCoeffZ l (periodicZ_waveZ hx) s) 0
  simp only [synthZ_apply, waveZ_zero_right, one_smul] at one
  rw [← mul_one (f x), ← one, mul_integral]
  refine integralZ_congr' (fun y hy => ?_)
  rw [fourierCoeffZ_waveZ hx hy]
  split
  · subst y; rw [mul_one]
  · rw [mul_zero]
    exact not_ne_iff.mp (mt (hf y hy) ‹_›)

lemma reindex [IntegrationTheory] [GenericTheory] (L : A ≃ₗ[K] A)
    (h : ∀ x, CartInt (L x) ↔ CartInt x)
    {f : A → KC} (hf : IntegrableZ f gridZ) :
    IntegrableZ (fun x => f (L x)) gridZ ∧
      integralZ gridZ f = ∫ᶻ x, f (L x) ∂gridZ := by
  obtain ⟨s, hs, sub, support⟩ := hf.support
  have hs' := hs.image (LiftsOn.id.linear L.symm.toLinearMap)
  have lat {y} (hy : CartInt y) : CartInt (L.symm y) :=
    (h _).mp (by rwa [LinearEquiv.apply_symm_apply])
  constructor
  · refine ⟨hf.lifts.comp (.linear .id L.toLinearMap) (fun _ hx => (h _).mpr hx),
      _, hs', ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact lat (sub hy)
    · exact fun x hx hn => ⟨_, support _ ((h _).mpr hx) hn, L.symm_apply_apply x⟩

  let g (y x : A) := f y * fourierCoeffZ (waveZ (L x)) y
  have lift : LiftsOn (Function.uncurry g) (gridZ.set ×ˢ gridZ.set) :=
    (hf.lifts.comp (.fst .id) (fun _ h => h.1)).mul
      (liftsOn_fourierCoeffZ (f := fun p => waveZ (L p.2))
        ((LiftsOn.id.fst.snd.linear L.toLinearMap).pairZ (.snd .id)).wave (.fst .id))

  have graph {x y} (hx : CartInt x) (hy : CartInt y) (hn : g y x ≠ 0) :
      y = L x := by
    by_contra e
    exact hn (by dsimp only [g]; rw [fourierCoeffZ_waveZ ((h _).mpr hx) hy, ite_eq_right e, mul_zero])
  have eval {x} (hx : CartInt x) : g (L x) x = f (L x) := by
    dsimp only [g]; rw [fourierCoeffZ_waveZ ((h _).mpr hx) ((h _).mpr hx), ite_eq_left rfl, mul_one]
  have sup : SupportZ (Function.uncurry g) (gridZ.set ×ˢ gridZ.set) := by
    refine ⟨_, hs.image (LiftsOn.id.pair (LiftsOn.id.linear L.symm.toLinearMap)), ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨sub hy, lat (sub hy)⟩
    · rintro ⟨y, x⟩ ⟨hy, hx⟩ (hn : g y x ≠ 0)
      change CartInt x at hx
      change CartInt y at hy
      obtain rfl := graph hx hy hn
      rw [eval hx] at hn
      exact ⟨L x, support _ hy hn, Prod.ext rfl (L.symm_apply_apply x)⟩

  refine Eq.trans (integralZ_congr' ?_) ((integralZ_swap lift sup).trans (integralZ_congr' ?_))
  · intro y hy
    obtain ⟨z, rfl⟩ := L.surjective y
    rw [single ((h z).mp hy), eval ((h z).mp hy)]
    exact fun x hx hn => L.injective (graph hx hy hn).symm
  · intro x hx
    rw [single ((h _).mpr hx), eval hx]
    exact fun y hy hn => graph hx hy hn

end

lemma witness {I : Type} {μ : MeasureZ I} {f : I → KC}
    (h : integralZ μ f ≠ 0) : ∃ i ∈ μ.set, f i ≠ 0 := by
  by_contra! u
  exact h ((integralZ_congr' u).trans (integralZ_zero _))

lemma color {a b c x y : KC} (e : x ≠ 0 → y ≠ 0 → c = a * b) :
    c * (x * y) = (a * x) * (b * y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [e hx hy, mul_mul_mul_comm]

variable [Request] [Design] [Forecast] [Size] [Place.Socket] {m : Menu}
variable [FourierTheory] {w v : ℝ} {f g : Film m}

lemma seat_mul (hf : Film.Regular w f) (hg : Film.Regular v g)
    (d) {j} (hj : CartInt j) :
    seat (f * g) d j = ∫ᶻ l, seat f d l * seat g d (j - l) ∂gridZ :=
  fourierCoeffZ_mul (hf.slice_width d).lifts (hf.slice_loop d)
    (hg.slice_width d).lifts (hg.slice_loop d)
    (hf.seats.support d) hj

lemma seat_one (d) {j : Label m} (hj : CartInt j) :
    seat (1 : Film m) d j = if j = 0 then 1 else 0 := by
  change fourierCoeffZ (fun _ => (1 : KC)) j = _
  rw [fourierCoeffZ_const _ hj]
  split <;> rfl

lemma split_seat (hf : Film.Regular w f) (hg : Film.Regular v g)
    {d j} (hj : CartInt j) (hn : seat (f * g) d j ≠ 0) :
    ∃ a b, CartInt a ∧ CartInt b ∧ seat f d a ≠ 0 ∧ seat g d b ≠ 0 ∧ a + b = j := by
  rw [seat_mul hf hg d hj] at hn
  obtain ⟨a, ha, h⟩ := witness hn
  exact ⟨a, j - a, ha, hj.sub ha, left_ne_zero_of_mul h, right_ne_zero_of_mul h, add_sub_cancel ..⟩

/-! ## The turned convolution -/

section
variable [IntegrationTheory] [GenericTheory]

lemma tuned_integral {s : Scan m} (hs : s.Valid) (hf : Film.Regular w f)
    (hg : Film.Regular v g) {t} (ht : t ∈ s.wash.set)
    (e : ∀ j k, CartInt j → CartInt k →
      seat f (s.path t) (s.turn t j) ≠ 0 →
      seat g (s.path t) (s.turn t k) ≠ 0 →
        s.dye t (j + k) = s.dye t j * s.dye t k)
    {j} (hj : CartInt j) :
    let dye (p : Film m) (k) := s.dye t k * seat p (s.path t) (s.turn t k)
    let coeff := fun l => dye f l * dye g (j - l)
    dye (f * g) j = integralZ gridZ coeff ∧ IntegrableZ coeff gridZ := by
  intro dye coeff
  let d := s.path t
  let v' l := seat f d l * seat g d (s.turn t j - l)
  have hz := (hs.lat ht _).mpr hj

  have hi : IntegrableZ v' gridZ :=
    integrableZ_gridZ.mpr ⟨(hf.seats.lifts_grid d).mul ((hg.seats.lifts_grid d).comp
      (.sub (.const _) .id) (fun _ hl => hz.sub hl)), -w,
      fun l hl hn => hf.seats.price hl (left_ne_zero_of_mul hn)⟩
  have c (l) (hl : CartInt l) : s.dye t j * v' (s.turn t l) = coeff l := by
    unfold coeff v' dye
    rw [← hs.turn_sub ht]
    refine color (fun ha hb => ?_)
    simpa only [add_sub_cancel] using e l (j - l) hl (hj.sub hl) ha hb

  obtain ⟨L, hL⟩ := hs.rev ht
  have r : IntegrableZ (fun l => v' (s.turn t l)) gridZ ∧
      integralZ gridZ v' = ∫ᶻ l, v' (s.turn t l) ∂gridZ := by
    rw [hL]
    exact reindex L (hL ▸ hs.lat ht) hi
  refine ⟨?_, (r.1.const_smul (s.dye t j)).congr (fun l hl => c l hl)⟩
  unfold dye
  rw [seat_mul hf hg _ hz]
  change s.dye t j * integralZ gridZ v' = _
  rw [r.2, mul_integral]
  exact integralZ_congr' c

theorem tunesProduct [RailTheory] [ArcTheory] {s : Scan m} {y z : K → Film m}
    (hs : s.Valid)
    (hy : s.Tunes (fun t => seat (y t))) (hz : s.Tunes (fun t => seat (z t)))
    (ry : ∀ t ∈ s.wash.set, ∃ w, Film.Regular w (y t))
    (rz : ∀ t ∈ s.wash.set, ∃ w, Film.Regular w (z t))
    (e : ∀ t ∈ s.wash.set, ∀ j k, CartInt j → CartInt k →
      seat (y t) (s.path t) (s.turn t j) ≠ 0 →
      seat (z t) (s.path t) (s.turn t k) ≠ 0 →
        s.dye t (j + k) = s.dye t j * s.dye t k) :
    s.Tunes (fun t => seat (y t * z t)) := by
  intro j hj
  have ti (t) (ht : t ∈ s.wash.set) :=
    tuned_integral hs (ry t ht).choose_spec (rz t ht).choose_spec ht (e t ht) hj
  exact (Wash.ok.integral (μ := gridZ) (fun k hk => (hy k hk).mul (hz _ (hj.sub hk)))
    (fun t ht => (ti t ht).2)).congr (fun t ht => (ti t ht).1.symm)

end

end Service

/-! ## Combining stability tests -/

namespace Service
open Hull Filter
open scoped Classical

section
variable {X R : Type} [Prices X] [Reps X R] {P Q : Space X}

def Test (Q : Space X) : Prop :=
  ∀ P : Space X, Space.Stable P → Space.Stable (fun f => P f ∧ Q f)

theorem Test.and (h : Test P) (k : Test Q) : Test (fun f => P f ∧ Q f) :=
  fun _ s => Stable.congr (k _ (h _ s)) fun _ => and_assoc

theorem Test.forall_ {ι : Sort*} {P : ι → Space X}
    (h : ∀ i, Test (P i)) : Test (fun f => ∀ i, P i f) :=
  fun _ s => Stable.forall_of_and s (fun i => h i _ s)

variable {A B : (X → KC) → KC}

def Probe (A : (X → KC) → KC) : Prop :=
  IsNormal (fun f (_ : Unit) (_ : KC) => A (f ()))

variable [HullTheory]

theorem Probe.compare (a : Probe A) (b : Probe B) :
    Test (fun f => A f = B f) :=
  fun _ s =>
    (Stable.comap_eq s (IsNormal.on a s) (IsNormal.on b s)).congr
      fun _ => and_congr_right' ⟨fun e => congrFun (congrFun e ()) 0, fun e =>
        funext fun _ => funext fun _ => e⟩

theorem Probe.mul (a : Probe A) (c : KC) : Probe (fun f => c * A f) :=
    (normal_mul (g := fun _ _ => c) (fun _ => LiftsOn.const _)).seq a

theorem Probe.zero (a : Probe A) : Test (fun f => A f = 0) := by
  simpa only [zero_mul] using a.compare (a.mul 0)

theorem observe [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
    [AddCommGroup R] [Module ℝ R] [RepsCart X R] (x : X) :
    Probe (fun f => f x) :=
  normal_pull (fun _ => ()) (u := fun _ _ => x) (fun _ => .const _)

omit [HullTheory] [Reps X R] in
/-- Stability limits are for nets. Since we only have a unit parameter,
we can pass to a sequence with the same kind of limit. -/
lemma extract {I : Type} {l : Filter I} [l.NeBot] {F} {f : Unit → X → KC}
    (h : LocLimAt l F f) : ∃ b : ℕ → I, LocLim (F ∘ b) f := by
  choose b hb using (fun n : ℕ => (h () n (-n)).exists)
  refine ⟨b, fun _ p q => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max p (-q))
  refine eventually_atTop.mpr ⟨k, fun n hn x hx => ?_⟩
  obtain ⟨hp, hq⟩ := max_le_iff.mp (hk.le.trans (Nat.cast_le.mpr hn))
  exact (hb n _ (hx.mono (neg_le.mp hq))).mono hp

omit [HullTheory] in
theorem washTest [RailTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    (w : Wash) {A : K → (X → KC) → KC}
    (a : ∀ t, Probe (A t)) : Test (fun f => w.ok (fun t => A t f)) := by
  intro P s
  change Hull.Stable P.unit at s
  have b (t) := IsNormal.on (a t) s
  refine { good := fun h => s.good h.1, zero := ?_, add := ?_, smul := ?_,
           limNet := ?_, integral := ?_ }
  · exact ⟨s.zero, (Wash.ok.const 0).congr (fun t _ =>
      (congrFun (congrFun ((b t).map_zero s.zero) ()) 0).symm)⟩
  · intro _ _ h k
    have z := s.add h.1 k.1
    exact ⟨z, (h.2.add k.2).congr (fun t _ =>
      (congrFun (congrFun ((b t).map_add h.1 k.1 z) ()) 0).symm)⟩
  · intro _ c h
    have z := s.smul c h.1
    exact ⟨z, ((Wash.ok.const c).mul h.2).congr (fun t _ =>
      (congrFun (congrFun ((b t).map_smul c h.1 z) ()) 0).symm)⟩
  · intro I l _ F f h k
    have z := s.limNet h (fun i => (k i).1)
    obtain ⟨j, hj⟩ := extract h
    refine ⟨z, Wash.ok.lim (fun n => (k (j n)).2) ?_⟩
    intro t _ p
    exact ((b t).map_lim hj (fun n => (k (j n)).1) z () p 0).mono
      (fun _ e => e 0 Price.zero)

  · intro I J _ μ _ F h k
    have z := s.integral h (fun i hi => (k i hi).1)
    have joint (t) := (b t).map_bary h (fun i hi => (k i hi).1) z
    have ok : w.ok (fun t => ∫ᶻ i, A t (F i ()) ∂μ) :=
      Wash.ok.integral_finite (fun i hi => (k i hi).2) (fun t _ =>
        ((joint t).1 ()).comp (.pair .id (.const 0)) (fun _ hi => ⟨hi, trivial⟩))
    exact ⟨z, ok.congr (fun t _ => (congrFun (congrFun (joint t).2 ()) 0).symm)⟩

end

variable [Request] [Design] [Forecast] [Size] [Place.Socket] {m : Menu}

section
variable [HullTheory] [IntegrationTheory]

theorem observeSeat (d) (j : Label m) : Probe (fun f : Film m => seat f d j) := by
  simp only [Probe, seat, fourierCoeffZ_apply, smul_eq_mul]
  exact normal_kernel unitZ (fun _ => ()) (k := fun _ _ => waveZ (-j))
    (u := fun _ _ => atSlot d)
    (fun _ => (LiftsOn.pairZ (.const _) (.snd .id)).wave)
    (fun _ => liftsOn_atSlot (.const _) (.snd .id))

theorem supportTest (r : PixelSite → Label m → Prop) :
    Test (fun f : Film m => ∀ d j, CartInt j → ¬ r d j → seat f d j = 0) := by
  apply Test.forall_; intro d
  apply Test.forall_; intro j
  apply Test.forall_; intro
  apply Test.forall_; intro
  exact (observeSeat d j).zero

omit [Place.Socket] [IntegrationTheory] in
theorem regularStable (w : ℝ) :
    Space.Stable (fun f : Film m => Film.Regular w f) := by
  have loop : Test (fun f : Film m => ∀ a x, PeriodicZ (fun k => f (a, k, x))) := by
    unfold PeriodicZ
    apply Test.forall_; intro a
    apply Test.forall_; intro x
    apply Test.forall_; intro k
    apply Test.forall_; intro k'
    apply Test.forall_; intro
    exact (observe _).compare (observe _)
  have unif : Space.Stable (fun f : Film m => UniformZ w f) :=
    (stable_uniform w).congr fun _ => ⟨fun h => h (), fun h _ => h⟩
  exact Stable.congr (loop _ unif) fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.width, h.loop⟩⟩

theorem canvasStable [RailTheory] [ArcTheory] [GenericTheory] (c : Canvas m) :
    Space.Stable c.Holds := by
  have tunes : Test (fun f : Film m => ∀ s ∈ c.scans, s.Tunes (fun _ => seat f)) := by
    unfold Scan.Tunes
    iterate 4 apply Test.forall_; intro
    exact washTest _ (fun _ => (observeSeat _ _).mul _)
  have dry : Test (fun f : Film m => ∀ x ∈ c.dry, ∀ a θ θ' l, CartInt l →
      seat f (a, θ, x) l = seat f (a, θ', x) l) := by
    iterate 7 apply Test.forall_; intro
    exact (observeSeat _ _).compare (observeSeat _ _)
  refine Stable.congr (((supportTest c.allow).and (tunes.and dry)) _ (regularStable c.w))
    (fun _ => ⟨?_, ?_⟩)
  · exact fun ⟨r, s, t, d⟩ => ⟨r, fun hj hn => by_contra fun e => hn (s _ _ hj e), t _, d _⟩
  · exact fun h => ⟨h.regular, fun _ _ hj e => not_ne_iff.mp (mt (h.carries hj) e),
      fun _ => h.tunes, fun _ => h.dry⟩

theorem gateTest (g : Gate m) : Test g.Holds := by
  have axis : Test (fun f : Film m => ∀ d l, CartInt l → g.axis d → ∀ c,
      seat f (d.shift c) l = g.weight c d l * seat f d l) := by
    iterate 5 apply Test.forall_; intro
    exact (observeSeat _ _).compare ((observeSeat _ _).mul _)
  have quiet : Test (fun f : Film m => ∀ x ∈ g.quiet, ∀ a k, f (a, k, x) = f (a, 0, x)) := by
    iterate 4 apply Test.forall_; intro
    exact (observe _).compare (observe _)
  intro P s
  refine Stable.congr (((supportTest g.ok).and (axis.and quiet)) _ s)
    (fun _ => and_congr_right' ⟨?_, ?_⟩)
  · exact fun ⟨u, a, q⟩ => ⟨fun hj hn => by_contra fun e => hn (u _ _ hj e), a _ _, q _⟩
  · exact fun h => ⟨fun _ _ hj e => not_ne_iff.mp (mt (h.ok hj) e), fun _ _ => h.axis,
      fun _ => h.quiet⟩

end

/-! ## Algebra -/

variable [FourierTheory]

theorem canvasOne {c : Canvas m} (h : c.Valid) : c.Holds 1 := by
  refine ⟨⟨⟨.const 1, fun _ => .const 1⟩, fun _ _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · intro d j hj hn
    rw [seat_one d hj] at hn
    by_cases e : j = 0
    · subst j; exact h.zero d
    · exact (hn (ite_eq_right e)).elim

  · intro s hs j hj
    refine (Wash.ok.const (if j = 0 then 1 else 0)).congr ?_
    intro t ht; dsimp only
    rw [seat_one _ (((h.scans hs).lat ht _).mpr hj)]
    obtain ⟨L, hL⟩ := (h.scans hs).rev ht
    simp only [hL, LinearEquiv.map_eq_zero_iff]
    split
    · subst j; rw [h.dye_zero hs _ ht, mul_one]
    · rw [mul_zero]
  · intro x hx a θ θ' l hl
    rw [seat_one _ hl, seat_one _ hl]

theorem canvasFull [IntegrationTheory] [HullTheory] [GenericTheory] [RailTheory] [ArcTheory]
    {c : Canvas m} (h : c.Valid) : Space.Full c.Holds c.w := by
  refine ⟨canvasStable c, canvasOne h, ?_, fun hf => hf.regular.width⟩
  intro f g hf hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hf.regular.width.lifts.mul hg.regular.width.lifts,
      fun x => (hf.regular.width.hol x).mul (hg.regular.width.hol x)⟩,
      fun a x k j hj => congrArg₂ (· * · : KC → KC → KC) (hf.regular.loop a x k j hj)
        (hg.regular.loop a x k j hj)⟩
  · intro d j hj hn
    obtain ⟨_, _, ha, hb, u, v, rfl⟩ := split_seat hf.regular hg.regular hj hn
    exact h.add ha hb (hf.carries ha u) (hg.carries hb v)

  · intro s hs
    refine tunesProduct (h.scans hs) (hf.tunes hs) (hg.tunes hs)
      (fun _ _ => ⟨_, hf.regular⟩) (fun _ _ => ⟨_, hg.regular⟩) ?_
    intro t ht j k hj hk u v
    exact h.dye hs t ht hj hk (hf.carries (((h.scans hs).lat ht _).mpr hj) u)
      (hg.carries (((h.scans hs).lat ht _).mpr hk) v)
  · intro x hx a θ θ' j hj
    rw [seat_mul hf.regular hg.regular _ hj, seat_mul hf.regular hg.regular _ hj]
    exact integralZ_congr' (fun l hl => congrArg₂ _ (hf.dry hx a θ θ' l hl)
      (hg.dry hx a θ θ' _ (hj.sub hl)))

theorem gateFull [IntegrationTheory] [HullTheory]
    {c : Canvas m} {i : Gate m} (h : i.Valid c) {P w} (s : Space.Full P w)
    (u : ∀ f, P f → c.Holds f) :
    Space.Full (fun f => P f ∧ i.Holds f) w := by
  refine ⟨gateTest i _ s.stable, ⟨s.one, ?_⟩, ?_, fun hf => s.width hf.1⟩
  · refine ⟨?_, ?_, fun _ _ _ => rfl⟩
    · intro d j hj hn
      rw [seat_one d hj] at hn
      by_cases e : j = 0
      · subst j; exact h.zero d
      · exact (hn (ite_eq_right e)).elim
    · intro d j hj hd a
      rw [seat_one _ hj, seat_one _ hj]
      split
      · subst j; rw [h.weight_zero hd a, mul_one]
      · rw [mul_zero]
  intro f g hf hg
  have cf := u _ hf.1
  have cg := u _ hg.1
  refine ⟨s.mul hf.1 hg.1, ?_, ?_, ?_⟩
  · intro d j hj hn
    obtain ⟨_, _, ha, hb, m, n, rfl⟩ := split_seat cf.regular cg.regular hj hn
    exact h.add ha hb (cf.carries ha m) (cg.carries hb n) (hf.2.ok ha m) (hg.2.ok hb n)

  · intro d j hj hd a
    rw [seat_mul cf.regular cg.regular _ hj, seat_mul cf.regular cg.regular _ hj, mul_integral]
    apply integralZ_congr'; intro l hl; have hk := hj.sub hl
    rw [hf.2.axis hl hd a, hg.2.axis hk hd a]
    symm; apply color; intro m n
    simpa only [add_sub_cancel] using h.weight_add hl hk (cf.carries hl m) (cg.carries hk n)
      (hf.2.ok hl m) (hg.2.ok hk n) hd a
  · intro x hx a k
    rw [Pi.mul_apply, Pi.mul_apply, hf.2.quiet hx a k, hg.2.quiet hx a k]

/-! ## Brush stability -/

variable {i : Brush m} {c : Canvas m} {e : Place.Code m K} {f g : Film m}

theorem rowPrice (h : i.Valid c) (he : CartInt e) (ξ) (hf : c.Holds f)
    {p q : ℝ} (cost : ∀ x, Price (min 0 q) x → Price p (f x)) {x} (hx : Price q x) :
    Price p (i.row f e ξ x) := by
  obtain ⟨a, k, x⟩ := x
  let θ := i.theta a ξ x
  change Price _ (i.fee (a, θ, x) e * slotE f (a, θ, x) e (gh k))
  by_cases hn : slotE f (a, θ, x) e (gh k) = 0
  · rw [hn, mul_zero]; exact .zero
  obtain ⟨g, hg, b⟩ := hf.allow_slotE he hn
  have t : Price 0 (i.fee (a, θ, x) e) := h.price (l := (e, g)) (cartInt_prod.mpr ⟨he, hg⟩) b
  suffices u : Price p (slotE f (a, θ, x) e (gh k)) by simpa only [zero_add] using t.mul u
  have θe := periodic_slotE_angle hf.regular.loop a x e (gh k) θ (-θ.floor)
    (cartInt_k.mpr (IntK.floor θ).neg)
  dsimp only at θe
  rw [← θe]
  have v : Price 0 (θ + -θ.floor) := Price.one.of_abs_le (by
    rw [abs_one]; exact abs_le.mpr ⟨by linarith only [θ.floor_le],
      by linarith only [θ.lt_floor_add_one]⟩)
  apply price_slotE hf.regular.width.lifts
  intro z hz; apply cost

  have zp : Price 0 z := by
    apply Cart.price_coord.mp; apply price_pi_iff.mpr; intro j
    have ⟨l, r⟩ := mem_unitZ_set.mp hz j
    exact Price.one.of_abs_le (by rw [abs_of_nonneg l, abs_one]; exact r)
  obtain ⟨a', b'⟩ := price_prod_iff.mp (hx.mono (min_le_right 0 q))
  obtain ⟨k', x'⟩ := price_prod_iff.mp b'
  exact price_prod_iff.mpr ⟨a', price_prod_iff.mpr ⟨price_enc.mpr ⟨zp.mono (min_le_left ..),
    (price_decode.mp k').2.1, v.mono (min_le_left ..)⟩, x'⟩⟩

variable [GenericTheory] [IntegrationTheory]

theorem rowNormal [RailTheory] [HullTheory] [ArcTheory] (h : i.Valid c)
    (he : CartInt e) (ξ) : NormalOn (Space.unit c.Holds)
        (fun f (_ : Unit) => i.row (f ()) e ξ) where
  good hf _ := h.lifts_row hf he ξ
  map_zero _ := funext fun _ => i.row_zero e ξ
  map_add _ _ _ := funext fun _ => i.row_add _ _ e ξ
  map_smul z _ _ := funext fun _ => i.row_smul _ e ξ z
  map_lim {I l _ F f} hl hF hf _ p q :=
    (hl () p (min 0 q)).mono fun a price => by
      have hd : c.Holds (F a () - f ()) := Stable.sub (canvasStable c) (hF a) hf
      intro x hx
      have t := rowPrice h he ξ hd price hx
      rw [i.row_sub] at t
      exact t
  map_bary {I J _ μ _ F} hl hF _ :=
    ⟨fun _ => h.liftsOn_row hF (hl ()) (.const e) (fun _ _ => he) (.const ξ),
     funext fun _ => funext fun x => i.row_integral (hl ()) e ξ x⟩

omit [Request] [Design] [Forecast] [Size] [Place.Socket] [GenericTheory] [FourierTheory] in
theorem stable_grid {X S A R : Type} [Reps X S] [Prices X]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {P : Space X} (s : Space.Stable P) {F : A → X → KC}
    (l : LiftsOn (Function.uncurry F) (gridZ.set ×ˢ Set.univ))
    {p} (k : ∀ a, CartInt a → ∀ x, F a x ≠ 0 → Price p a)
    (h : ∀ a, CartInt a → P (F a)) :
    P (fun x => ∫ᶻ a, F a x ∂gridZ) := by
  obtain ⟨r, hr⟩ := exists_lt p
  let ν : MeasureZ A := gridBoxZ (Cart.const (-mon r)) (Cart.const (mon r))
  have sub : ν.set ⊆ gridZ.set := fun _ ha => (mem_gridBoxZ_set.mp ha).1
  have e (x) : (∫ᶻ a, F a x ∂gridZ) = ∫ᶻ a, F a x ∂ν := by
    apply gridZ_eq_gridBoxZ (l.comp (.pair .id (.const x)) (fun _ ha => ⟨ha, trivial⟩))
    intro a ha hn
    have u := price_pi_iff.mp (Cart.price_coord.mpr (k a ha x hn))
    exact mem_gridBoxZ_set.mpr ⟨ha,
      fun j => (Cart.coord_const _ j).trans_le (abs_le.mp (((u j).high hr).abs_lt_mon.le)).1,
      fun j => (abs_le.mp (((u j).high hr).abs_lt_mon.le)).2.trans_eq (Cart.coord_const _ j).symm⟩

  rw [funext e]
  exact Stable.integral s (F := fun a _ => F a) (μ := ν)
    (fun _ => l.mono (Set.prod_mono sub (Set.Subset.refl _)))
    (fun a ha => h a (sub ha))

/-! ## Products of brush rows -/

section
omit [GenericTheory] [IntegrationTheory]

lemma slot_small {d z} (hf : c.Holds f) (he : CartInt e)
    (hn : slotE f d e z ≠ 0) : Price (-c.w) e := by
  obtain ⟨g, hg, h⟩ := exists_seat_of_slotE hf.regular.width.lifts hf.regular.loop hn
  exact (price_prod_iff.mp (hf.regular.seats.price (l := (e, g)) (d := d) (cartInt_prod.mpr ⟨he, hg⟩) h)).1

lemma slot_product (hf : c.Holds f) (hg : c.Holds g) (he : CartInt e) (d z) :
    slotE (f * g) d e z =
      ∫ᶻ a, slotE f d a z * slotE g d (e - a) z ∂gridZ := by
  have l {y} (hy : c.Holds y) : Lifts (fun v => slice y d (v, z)) :=
    (LiftsOn.id.pair (.const z)).post (hy.regular.slice_width d).lifts
  have r {y} (hy : c.Holds y) : PeriodicZ (fun v => slice y d (v, z)) := by
    intro v w hw
    simpa using hy.regular.slice_loop d (v, z) (w, 0) (cartInt_prod.mpr ⟨hw, .zero⟩)
  exact fourierCoeffZ_mul (l hf) (r hf) (l hg) (r hg)
    ⟨_, fun a => slot_small (e := a) (d := d) (z := z) hf⟩ he

lemma row_product (h : i.Valid c) (hf : c.Holds f) (hg : c.Holds g)
    (he : CartInt e) (ξ) :
    i.row (f * g) e ξ = fun x => ∫ᶻ a, i.row f a ξ x * i.row g (e - a) ξ x ∂gridZ := by
  funext x
  simp only [Brush.row]
  rw [slot_product hf hg he, mul_integral]
  refine integralZ_congr' (fun a ha => color ?_)
  intro n k
  obtain ⟨u, hu, b⟩ := hf.allow_slotE ha n
  obtain ⟨v, hv, b'⟩ := hg.allow_slotE (he.sub ha) k
  have z := h.fee_add (l := (a, u)) (l' := (e - a, v))
    (cartInt_prod.mpr ⟨ha, hu⟩) (cartInt_prod.mpr ⟨he.sub ha, hv⟩) b b'
  simpa only [add_sub_cancel] using z

lemma row_small (hf : c.Holds f) (he : CartInt e) (ξ x)
    (hn : i.row f e ξ x ≠ 0) : Price (-c.w) e := by
  simp only [Brush.row] at hn
  exact slot_small hf he (right_ne_zero_of_mul hn)

lemma brushOne (h : i.Valid c) : i.Holds 1 := by
  intro e he ξ
  have u : i.row 1 e ξ = if e = 0 then 1 else 0 := by
    funext x
    change _ * fourierCoeffZ (fun _ => (1 : KC)) e = _
    rw [fourierCoeffZ_const _ he]
    split
    · subst e
      rw [h.fee_zero, mul_one]
      rfl
    · rw [mul_zero]
      rfl
  rw [u]; split
  · exact h.one
  · exact Stable.zero h.stable

end

omit [GenericTheory] in
lemma brushMul (h : i.Valid c) (hf : c.Holds f) (hg : c.Holds g)
    (bf : i.Holds f) (bg : i.Holds g) : i.Holds (f * g) := by
  intro e he ξ
  rw [row_product h hf hg he]
  refine stable_grid (F := fun a => i.row f a ξ * i.row g (e - a) ξ) (p := -c.w)
    h.stable ?_ ?_ ?_
  · exact (h.liftsOn_row (fun _ _ => hf) (LiftsOn.id.snd.post hf.regular.width.lifts)
      .id (fun _ ha => ha) (.const ξ)).mul
      (h.liftsOn_row (fun _ _ => hg) (LiftsOn.id.snd.post hg.regular.width.lifts)
        ((LiftsOn.const e).sub .id) (fun _ ha => he.sub ha) (.const ξ))
  · intro a ha x hn
    rw [Pi.mul_apply] at hn
    exact row_small hf ha ξ x (left_ne_zero_of_mul hn)
  · intro a ha; exact h.mul (bf a ha ξ) (bg _ (he.sub ha) ξ)

theorem brushFull [RailTheory] [HullTheory] [ArcTheory] (h : i.Valid c)
    {P w} (s : Space.Full P w) (u : ∀ f, P f → c.Holds f) :
    Space.Full (fun f => P f ∧ i.Holds f) w where
  one := ⟨s.one, brushOne h⟩
  mul hf hg := ⟨s.mul hf.1 hg.1, brushMul h (u _ hf.1) (u _ hg.1) hf.2 hg.2⟩
  width hf := s.width hf.1
  stable :=
    Stable.forall_of_and s.stable fun _ =>
    Stable.forall_of_and s.stable fun he =>
    Stable.forall_of_and s.stable fun ξ =>
    Stable.comap s.stable h.stable ((rowNormal h he ξ).mono (fun _ => u _))

end Service

end

section
open ZoomCalc

/-- Scan stability and algebra. -/
public theorem scans [ArcTheory] [GenericTheory] [IntegrationTheory]
    [FourierTheory] [HullTheory] [RailTheory] : ScanTheory where
  canvas_full := Service.canvasFull
  canvas_stable := Service.canvasStable
  gate_full h := Service.gateFull h
  brush_full h := Service.brushFull h
  row_normal := Service.rowNormal
  tunes_mul := Service.tunesProduct

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.scans

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
