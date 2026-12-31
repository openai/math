module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping.ProbeStrike
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Error estimates on the probe

Reflecting proof, fixed-frequency probes (ADS `iprice`).
Uses the first jet calculation in `Strike`.

* `Gage`: optional Lipschitz control (e.g. longitudinal C¹).
* Taylor argument for the dilated kernel.
* Also Taylor in ruling frequency, for the beat measurement.
* Exact reciprocity and the beat proof.
* Provider for `Symbols`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Pack Screen Matrix Normal Mem
open scoped ComplexConjugate
open Filter

variable [Zoom]

/-- Value control and optional fine-scale slope control. -/
structure Gage {A : Type} [Prices A] [Sub A] (P : Prop) (q : ℝ) (f : K → A) : Prop where
  price : Price q f
  lip (hp : P) {k : ℝ} (hk : 4 ≤ k) {x y} :
    Price k (x-y) → Price (k+q) (f x - f y)

namespace Gage

variable {P : Prop} {p q r : ℝ}

section
variable {A : Type} [Sub A] [Prices A] {f g : K → A}

theorem mono (h : Gage P p f) (le : q ≤ p) : Gage P q f :=
  ⟨h.price.mono le, fun hp _ hk _ _ hxy => (h.lip hp hk hxy).mono (by gcongr)⟩

theorem congr (h : Gage P p f) (e : ∀ x, f x = g x) : Gage P p g :=
  funext e ▸ h

theorem shift (h : Gage P p f) (c : K) : Gage P p (fun x => f (x+c)) :=
  ⟨fun _ => h.price _, fun hp _ hk _ _ hxy => h.lip hp hk (by simpa)⟩
end

section
variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {f g : K → A}

theorem const {a : A} (h : Price p a) : Gage P p (fun _ => a) :=
  ⟨fun _ => h, fun _ _ _ _ _ _ => by simp⟩

theorem add (h : Gage P p f) (i : Gage P p g) : Gage P p (fun x => f x + g x) := by
  refine ⟨h.price.add i.price, ?_⟩
  intro hp k hk x y hxy
  rw [add_sub_add_comm]
  exact (h.lip hp hk hxy).add (i.lip hp hk hxy)

theorem sub (h : Gage P p f) (i : Gage P p g) : Gage P p (fun x => f x - g x) := by
  refine ⟨h.price.sub i.price, ?_⟩
  intro hp k hk x y hxy
  rw [sub_sub_sub_comm]
  exact (h.lip hp hk hxy).sub (i.lip hp hk hxy)

omit [PriceGroup A] in
theorem csmul [Module K A] [PriceSMul K A] (h : Gage P p f) {c : K} (hc : Price q c) :
    Gage P (q+p) (fun x => c • f x) := by
  refine ⟨fun x => hc.smul (h.price x), ?_⟩
  intro hp k hk x y hxy
  rw [← smul_sub, add_left_comm]
  exact hc.smul (h.lip hp hk hxy)

theorem price_difZ [Module K A] [PriceSMul K A] (h : Gage P p f) (hp : P) (x : K) :
    Price p (difZ f x 1) := by
  unfold difZ
  split
  next hd =>
    obtain ⟨r, hr⟩ := hd.choose_spec p
    let k := max 4 r
    have et := ExactPrice.mon k
    have u := hr (mon k) (et.price.mono (le_max_right ..)) et.ne_zero
    have d : Price k (x + mon k • (1 : K) - x) := by simpa using et.price
    have z := et.inv.price.smul (h.lip hp (le_max_left ..) d)
    rw [neg_add_cancel_left] at z
    simpa only [sub_sub_cancel] using z.sub u
  · exact h.price x
end

theorem mul {A : Type} [Ring A] [Prices A] [PriceGroup A] [PriceMul A] {f g : K → A}
    (h : Gage P p f) (i : Gage P q g) :
    Gage P (p+q) (fun x => f x * g x) := by
  refine ⟨fun x => (h.price x).mul (i.price x), ?_⟩
  intro hp k hk x y hxy
  rw [← sub_add_sub_cancel (f x * g x) (f x * g y) _, ← mul_sub, ← sub_mul]
  apply Price.add
  · rw [add_left_comm]
    exact (h.price _).mul (i.lip hp hk hxy)
  · rw [← add_assoc]
    exact (h.lip hp hk hxy).mul (i.price _)

theorem real {f : K → KC} (h : Gage P p f) : Gage P p (fun x => (f x).re) := by
  refine ⟨fun x => (h.price x).re, ?_⟩
  intro hp k hk x y hxy
  simpa using (h.lip hp hk hxy).re

theorem conjC {f : K → KC} (h : Gage P p f) : Gage P p (fun x => conj (f x)) := by
  refine ⟨fun x => (h.price x).conj, ?_⟩
  intro hp k hk x y hxy
  simpa using (h.lip hp hk hxy).conj

theorem phase {f : K → K} (h : Gage P p f) (le : p ≤ 0) :
    Gage P p (fun x => KC.phase (f x)) :=
  ⟨fun _ => (Price.phase _).mono le, fun hp _ hk _ _ hxy => (h.lip hp hk hxy).phase_sub⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [ArcTheory]

theorem from_difZ {f : K → A} (hf : Price p f) (hd : P → ∀ x, Price p (difZ f x 1))
    (hol : ∀ x, Hol f (disc r x)) (hr : r < 4) : Gage P p f := by
  refine ⟨hf, ?_⟩
  intro hp k hk x y hxy
  rw [add_comm]
  refine (hol y).price_sub_of_difZ ?_
    (mem_disc.mpr (hxy.high (hr.trans_le hk))) mem_disc_self hxy
  intro z hz v hv
  rw [((hol y).at_disc hz).difZ_eq_smul]
  simpa using hv.smul (hd hp z)

theorem from_smooth {f : K → A} (hf : Price p f) (hol : ∀ x, Hol f (disc 0 x)) :
    Gage P p f := by
  refine ⟨hf, ?_⟩
  intro hp k hk x y hxy
  rw [add_comm]
  simpa using (hol y).price_sub_disc (fun z _ => hf z)
    (mem_disc.mpr (hxy.high (by linarith))) mem_disc_self hxy

variable {F : K → K → A} {d : K → A}
  (hol : ∀ x, Hol (F x) (disc r 0))
  (h : ∀ s ∈ disc r 0, Gage P p (fun x => F x s))

include hol h

theorem to_difZ (hd : ∀ x, HasDifZ (F x) 0 1 (d x)) :
    Gage P (p-r) d := by
  constructor
  · intro x
    have z := (hol x).price_difZ_disc (fun s hs => (h s hs).price x) mem_disc_self Price.one
    rwa [(hd x).difZ, add_zero] at z
  · intro hp k hk x y hxy
    have z := ((hol x).sub (hol y)).price_difZ_disc
      (fun s hs => (h s hs).lip hp hk hxy) mem_disc_self Price.one
    rwa [((hd x).sub (hd y)).difZ, add_zero, add_sub_assoc] at z

theorem taylor (hd : ∀ x, Tip (F x) 0 (d x)) {s : K} (hs : Price q s) (hq : r < q) :
    Gage P (p + 2*(q-r)) (fun x => F x s - s • d x) := by
  have hs' : s ∈ disc r (0:K) := mem_disc.mpr (by simpa using hs.high hq)
  have gen {b : ℝ} {g : K → A} (hg : Hol g (disc r 0))
      (ph : ∀ s ∈ disc r 0, Price b (g s)) {a} (ha : Tip g 0 a) :
      Price (b + 2*(q-r)) (g s - s • a) := by
    have z := hg.price_sub_difZ_disc ph hs' (by simpa using hs : Price q (s-0))
    rwa [ha.value, sub_zero, sub_zero, (hg.at_disc mem_disc_self).difZ_eq_smul,
      ha.deriv.difZ] at z
  constructor
  · intro x
    exact gen (hol x) (fun t ht => (h t ht).price x) (hd x)
  · intro hp k hk x y hxy
    rw [sub_sub_sub_comm, ← smul_sub, ← add_assoc]
    apply gen ((hol x).sub (hol y)) (fun t ht => (h t ht).lip hp hk hxy)
    simpa using (hd x).sub (hd y)
end

section
variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
variable {α R : Type} [Reps α R]

theorem integral [GenericAPI.BoundTheory] {μ : MeasureZ α} [μ.Finite] (hm : Price 0 μ.mass)
    {f : K → α → A} (lift : ∀ x, Lifts (f x))
    (h : ∀ u ∈ μ.set, Gage P p (fun x => f x u)) :
    Gage P p (fun x => integralZ μ (f x)) := by
  constructor
  · intro x
    simpa using price_integralZ_finite hm ((lift x).mono (Set.subset_univ _))
      (fun u hu => (h u hu).price x)
  · intro hp k hk x y hxy
    rw [← integralZ_sub]
    simpa using price_integralZ_finite hm (((lift x).sub (lift y)).mono (Set.subset_univ _))
      (fun u hu => (h u hu).lip hp hk hxy)

theorem vol [IntegrationTheory] {f : K → Y → A} (lift : ∀ x, Lifts (f x))
    (support : ∀ x y, ¬Price q y → f x y = 0)
    (h : ∀ y, Gage P p (fun x => f x y)) :
    Gage P (p+2*q) (fun x => integralZ volumeZ (f x)) := by
  have two : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((i : Fin 2) × Unit) = 2
    simp [Nat.card_eq_fintype_card]
  constructor
  · intro x
    have z := price_volumeZ (p := q) (lift x) (fun y => (h y).price x)
      (by intro y; contrapose!; exact support x y)
    simpa only [two, Nat.cast_ofNat] using z
  · intro hp k hk x y hxy
    rw [← integralZ_sub, ← add_assoc]
    have z := price_volumeZ (p := q) ((lift x).sub (lift y))
      (fun u => (h u).lip hp hk hxy) (by
        intro u; contrapose!
        intro hu; simp only [support _ u hu, sub_self])
    simpa only [two, Nat.cast_ofNat] using z
end

end Gage

omit [Zoom] in
theorem feed {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T] {U : Set A}
    {p : B → C} {f : A → B} (hp : Lifts p) (hf : LiftsOn f U) :
    LiftsOn (fun x => p (f x)) U :=
  hp.comp hf (fun _ _ => trivial)

theorem hol_conj {A : Type} [Arcs A] {U : Set A} {f : A → KC} (h : Hol f U) :
    Hol (fun x => conj (f x)) U := by
  let L : KC →ₗ[K] KC :=
    { toFun := conj
      map_add' := map_add _
      map_smul' := by intros; simp [Algebra.smul_def] }
  exact h.linear L

theorem unit_mass {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] :
    Price 0 (unitZ : MeasureZ A).mass := by rw [unitZ_mass]; exact Price.one

theorem disc_price {p : ℝ} {x : K} (h : x ∈ disc p 0) : Price p x := by
  simpa using (mem_disc.mp h).price

namespace Scene
variable [Tide] [Chime] (d : Scene)

theorem eta_pos : 0 < d.η := d.pos.trans d.one_lt
theorem eta_lt : d.η < d.r := by
  unfold η; linarith only [d.tiny, abs_le.mp d.r_ok]
theorem loss_lt : loss d.a ≤ d.η := by
  unfold loss η; linarith only [d.pos]

def Clear : Prop := Focal.clear d.q d.U

/-- A longitudinal tester. -/
structure Reed (q : ℝ) (B : K → KC) : Prop where
  lift : Lifts B
  hol (ψ) : Hol B (disc d.p ψ)
  gage : Gage d.Clear q B

theorem reed_one : d.Reed 0 (fun _ => 1) where
  lift := .const _
  hol _ := .const _
  gage := .const Price.one

section
variable [ArcTheory]

omit [ArcTheory] in
theorem p_lt_four : d.p < 4 := by linarith only [d.tiny, abs_le.mp d.width]

theorem reed_U (i : Fin 2) (y : Y) : d.Reed d.q (fun ψ => d.U i ψ y) := by
  have h (ψ) : Hol (fun x => d.U i x y) (disc d.p ψ) :=
    ((d.web i).hol ψ y).comp (Hol.id.pair (.const _)) (fun _ h => ⟨h,mem_disc_self⟩)
  exact ⟨feed (d.web i).lifts (LiftsOn.id.pair (.const _)), h,
    Gage.from_difZ (fun x => d.price i x y) (fun hp x => hp.2 i x y) h d.p_lt_four⟩

theorem reed_conj (i : Fin 2) (y : Y) : d.Reed d.q (fun ψ => conj (d.U i ψ y)) :=
  let h := d.reed_U i y
  ⟨h.lift.conj, fun ψ => hol_conj (h.hol ψ), h.gage.conjC⟩

theorem gage_g (i : Fin 2) : Gage d.Clear (-10*d.a) (d.g i) := by
  refine Gage.from_difZ (fun x => (d.good i x).1) ?_ (d.tuned i).ribbon.hol d.p_lt_four
  intro _ x
  have h := ((d.tuned i).lip x).mul (d.scale.price.pow 2)
  rw [div_mul_cancel₀ _ (d.scale.pow 2).ne_zero] at h
  apply h.mono
  push_cast; linarith only [abs_le.mp d.r_ok, abs_le.mp d.e_ok]

end

/-! ### Regularity in the deformation s -/

theorem hop_mem (y : Y) {s : K} (hs : s ∈ disc d.η 0) (u : Param) :
    y + s • d.hop u ∈ disc (d.p-d.r) y := by
  rw [mem_disc, add_sub_cancel_left]
  apply ((disc_price hs).smul (d.price_hop u)).high
  unfold η loss
  linarith only [abs_le.mp d.width, abs_le.mp d.r_ok, d.pos]

theorem elbow_mem (ψ : K) {y} (hy : d.Small y) {s t} (hs : s ∈ disc d.η 0)
    (ht : Price 0 t) (u : Param) :
    (d.elbow ψ y s t u).2 ∈ disc 0 (ψ,0) := by
  let p := d.η/2
  have hp : p ≤ d.η + -10*d.a := by unfold p η; linarith only [d.pos]
  apply mem_disc.mpr
  refine ⟨p, half_pos d.eta_pos, ?_, ?_⟩
  · simp only [elbow, Prod.fst_sub]
    rw [sub_right_comm, add_sub_cancel_left]
    refine Price.sub (((disc_price hs).mul (d.price_aim hy)).mono hp)
      ((((disc_price hs).mul (disc_price hs)).mul (ht.mul (d.price_gap u))).mono ?_)
    linarith only [hp,d.pos,d.loss_lt]
  · simp only [elbow, Prod.snd_sub, sub_zero]
    exact ((disc_price hs).mul (hy 1)).mono hp

theorem hol_muscle (i : Fin 2) (ψ : K) {y} (hy : d.Small y) {t} (ht : Price 0 t)
    (u : Param) :
    Hol (fun s => d.muscle i s u (d.elbow ψ y s t u)) (disc d.η 0) := by
  have z {m} (h : Smooth m) : Hol (fun s => m u (d.elbow ψ y s t u)) (disc d.η 0) :=
    (h.angular u (d.time y) (ψ,0)).comp
      (Hol.pair
        (((Hol.const ψ).add (Hol.id.mul (.const (d.aim y)))).sub
          ((Hol.id.mul Hol.id).mul (.const (t*d.gap u))))
        (Hol.id.mul (.const (y 1))))
      (fun s hs => d.elbow_mem ψ hy hs ht u)
  have v : Hol (fun s : K => (s:KC)) (disc d.η 0) := Hol.id.linear (Algebra.linearMap K KC)
  exact (z d.law.smooth_stiff).add (v.mul
    ((z d.law.smooth_weak).add (v.mul (z (d.rest_smooth i)))))

theorem lift_muscle (i : Fin 2) (ψ : K) (y : Y) (t s : K) :
    Lifts (fun u => d.muscle i s u (d.elbow ψ y s t u)) := by
  have el : Lifts (d.elbow ψ y s t) :=
    (LiftsOn.const _).pair (((LiftsOn.const _).sub
      ((LiftsOn.const _).mul ((LiftsOn.const t).mul d.lift_gap))).pair (.const _))
  have z {m} (h : Smooth m) : Lifts (fun u => m u (d.elbow ψ y s t u)) :=
    feed h.lift (LiftsOn.id.pair el)
  exact (z d.law.smooth_stiff).add ((LiftsOn.const _).mul
    ((z d.law.smooth_weak).add ((LiftsOn.const _).mul (z (d.rest_smooth i)))))

theorem price_rest (i : Fin 2) : Price (-d.η) (d.rest i) := by
  apply ((d.scale.pow 2).inv.price.smul (d.law.error i)).mono
  push_cast
  unfold η loss
  linarith only [abs_le.mp d.r_ok, d.pos]

omit [Chime] [Tide] in
theorem gage_shell [ArcTheory] {m : Shell} (h : Smooth m) {q} (p : Price q m)
    (P : Prop) (u : Param) (time a b z : K) :
    Gage P q (fun ψ => m u (time, ψ+a-b, z)) := by
  refine Gage.from_smooth (fun ψ => p u _) (fun x => ?_)
  refine (h.angular u time (x+a-b,z)).comp
    (((Hol.id.add (.const _)).sub (.const _)).pair (.const _)) ?_
  intro ψ hp
  obtain ⟨r,hr,hψ⟩ := mem_disc.mp hp
  exact mem_disc.mpr ⟨r,hr, by simpa, by simp⟩

theorem gage_muscle [ArcTheory] (i : Fin 2) (y : Y) (t : K) {s : K}
    (hs : s ∈ disc d.η 0) (u : Param) :
    Gage d.Clear (-d.η) (fun ψ => d.muscle i s u (d.elbow ψ y s t u)) := by
  have z {m} (h : Smooth m) (p : Price (-d.η) m) :
      Gage d.Clear (-d.η) (fun ψ => m u (d.elbow ψ y s t u)) :=
    gage_shell h p ..
  have v {f : K → KC} (hf : Gage d.Clear (-d.η) f) :
      Gage d.Clear (-d.η) (fun ψ => s * f ψ) :=

    ((Gage.const (disc_price hs).ofK).mul hf).mono (by linarith only [d.eta_pos])
  have le := neg_le_neg d.loss_lt
  exact (z d.law.smooth_stiff (d.law.price_stiff.mono le)).add
    (v ((z d.law.smooth_weak (d.law.price_weak.mono le)).add
      (v (z (d.rest_smooth i) (d.price_rest i)))))

theorem lift_along {A R : Type} [Reps A R] {ψ t s r : A → K} {u : A → Param}
    (hp : Lifts ψ) (ht : Lifts t) (hs : Lifts s) (hu : Lifts u) (hr : Lifts r) :
    Lifts (fun x => d.along (ψ x) (t x) (s x) (u x) (r x)) :=
  hp.add (hs.mul (((hr.sub ht).mul (.const d.ℓ)).mul (feed d.lift_gap hu)))

variable [IntegrationTheory]

theorem lift_hum [GenericAPI.FubiniTheory] (i : Fin 2) (ψ t s b : K) :
    Lifts (d.hum i ψ t s b) := by
  have h : Lifts (fun x : Param × K => d.g i (d.along ψ t s x.1 x.2)) :=
    feed (d.tuned i).ribbon.lifts
      (d.lift_along (.const ψ) (.const t) (.const s) LiftsOn.id.fst LiftsOn.id.snd)
  exact ((LiftsOn.integralZ_finite (h.mono (Set.subset_univ _))).add (.const _)).mul d.lift_gap

theorem lift_arm [GenericAPI.FubiniTheory] (i : Fin 2) {B : K → KC} (hB : Lifts B)
    (ψ : K) (y : Y) (t s b : K) : Lifts (d.arm i B ψ y t s b) := by
  have a (r) : Lifts (fun u => d.along ψ t s u r) :=
    d.lift_along (.const _) (.const _) (.const _) LiftsOn.id (.const _)
  exact (d.lift_muscle ..).mul ((d.lift_hum ..).phase.mul
    ((feed hB (a 0)).mul (feed (d.web i).lifts
      ((a 1).pair ((LiftsOn.const _).add ((LiftsOn.const _).smul d.lift_hop))))))

theorem hol_hum (i : Fin 2) (ψ : K) {t} (ht : Price 0 t) (b : K) (u : Param) :
    Hol (fun s => d.hum i ψ t s b u) (disc d.η 0) :=
  ((hol_integralZ (fun _ hr => d.hol_g i ψ ht (price_unit hr) u)
    (fun _ _ => (d.lift_g ..).integrableZ unitZ)).add (.const _)).mul (.const _)

variable [ArcTheory]

omit [IntegrationTheory] in
theorem varying_g (i : Fin 2) (ψ : K) {t s s' r} (ht : Price 0 t) (hr : Price 0 r)
    (hs : s ∈ disc d.η 0) (hs' : s' ∈ disc d.η 0) (u : Param) :
    Price (loss d.a) (d.g i (d.along ψ t s u r) - d.g i (d.along ψ t s' u r)) := by
  have pv := ((hr.sub ht).mul d.scale.price).mul (d.price_gap u)
  have e : Price (d.η + (0+d.r + -loss d.a))
      (d.along ψ t s u r - d.along ψ t s' u r) := by
    rw [along, along, add_sub_add_left_eq_sub, ← sub_mul]
    exact ((disc_price hs).sub (disc_price hs')).mul pv
  apply (((d.tuned i).ribbon.hol ψ).price_sub_disc
    (fun x _ => (d.good i x).1) (d.along_mem ψ ht hr hs u)
    (d.along_mem ψ ht hr hs' u) e).mono
  unfold η loss
  linarith only [abs_le.mp d.r_ok, abs_le.mp d.width, d.pos]

variable [GenericAPI.BoundTheory]

theorem hol_phase [ElemTheory] (i : Fin 2) (ψ : K) {t} (ht : Price 0 t) (b : K)
    (u : Param) : Hol (fun s => KC.phase (d.hum i ψ t s b u)) (disc d.η 0) := by
  intro x hx hm
  refine ((d.hol_hum i ψ ht b u) hx hm).phase fun z hz => ?_
  dsimp only
  rw [hum, hum, ← sub_mul, add_sub_add_right_eq_sub, ← integralZ_sub]
  have int := price_integralZ_finite unit_mass (((d.lift_g ..).sub
    (d.lift_g ..)).mono (Set.subset_univ _))
    (fun _ hr => d.varying_g i ψ ht (price_unit hr) (hm hz) (hm zero_mem_delta) u)
  simpa using int.mul (d.price_gap u)

theorem hol_arm [ElemTheory] (i : Fin 2) {q : ℝ} {B} (hB : d.Reed q B)
    (ψ : K) {y} (hy : d.Small y) {t} (ht : Price 0 t) (b : K) (u : Param) :
    Hol (fun s => d.arm i B ψ y t s b u) (disc d.η 0) := by
  have a (r) : Hol (fun s => d.along ψ t s u r) (disc d.η 0) :=
    (Hol.const _).add (.mul .id (.const _))
  have l := (hB.hol ψ).comp (a 0) (fun _ hs => d.along_mem ψ ht Price.zero hs u)
  have r := ((d.web i).hol ψ y).comp
    ((a 1).pair ((Hol.const y).add (Hol.id.smul (.const (d.hop u)))))
    (fun _ hs => ⟨d.along_mem ψ ht Price.one hs u, d.hop_mem y hs u⟩)
  exact (d.hol_muscle i ψ hy ht u).mul ((d.hol_phase i ψ ht b u).mul (l.mul r))

/-- Gage of a single integrand. -/
theorem gage_arm (i : Fin 2) {q : ℝ} {B} (hB : d.Reed q B)
    (y : Y) (t : K) {s b : K} (hs : s ∈ disc d.η 0) (hb : Price 0 b)
    (u : Param) :
    Gage d.Clear (d.q + q - 2*d.η) (fun ψ => d.arm i B ψ y t s b u) := by
  have m := d.gage_muscle i y t hs u
  have h : Gage d.Clear (-d.η) (fun ψ => d.hum i ψ t s b u) := by
    have int := Gage.integral unit_mass (fun ψ => d.lift_g i ψ t s u)
      (fun _ _ => (d.gage_g i).shift _)
    apply ((int.add (.const (hb.mono (by linarith only [d.pos])))).mul
      (.const (d.price_gap u))).mono
    unfold η loss; linarith only [d.pos]
  apply (m.mul ((h.phase (neg_nonpos.mpr d.eta_pos.le)).mul
    ((hB.gage.shift _).mul ((d.reed_U i _).gage.shift _)))).mono
  exact le_of_eq (by ring)

end Scene

/-! ### Estimates -/

namespace Scene
variable [Tide] [Chime] (d : Scene)

def wrist (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (t : K) (u : Param) : KC :=
  d.ℓ⁻¹ • d.arm i B ψ y t d.ℓ 0 u

def rock (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (t b : K) : KC :=
  ∫ᶻ u, KC.phase (b*d.gap u) * d.wrist i B ψ y t u ∂unitZ

theorem rock_eq (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (t b : K) :
    d.rock i B ψ y t b = d.ℓ⁻¹ • integralZ unitZ (d.arm i B ψ y t d.ℓ b) := by
  rw [← integralZ_smul]
  apply integralZ_congr
  intro u _
  simp only [wrist, arm, hum, add_zero, add_mul, KC.phase_add, Algebra.smul_def]
  ring

/-- Leading order. -/
def target (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (b : K) : KC :=
  B ψ * d.strikeOut i ψ y (d.g i ψ + b)

/-- Its slope in ruling frequency. -/
def force (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) : KC :=
  B ψ * (d.pitch ψ y / d.L.β : K) * d.U i ψ y

theorem target_eq (i B ψ y b) :
    d.target i B ψ y b = d.target i B ψ y 0 + b • d.force i B ψ y := by
  simp only [target, strikeOut, touch, force, add_zero, KC.ofK_div, KC.ofK_mul, KC.ofK_add,
    KC.smul_def]
  ring

variable [IntegrationTheory] [ElemTheory] [GenericAPI.FubiniTheory]

def kick (i : Fin 2) (B : K → KC) (ψ : K) (y : Y) (t : K) : KC :=
  ∫ᶻ u, KC.I * d.gap u * d.wrist i B ψ y t u ∂unitZ

theorem rock_deriv (i : Fin 2) {B} (hB : Lifts B) (ψ : K) (y : Y) (t : K) :
    Hol (d.rock i B ψ y t) (disc d.η 0) ∧
    HasDifZ (d.rock i B ψ y t) 0 1 (d.kick i B ψ y t) := by
  have h : Lifts (d.wrist i B ψ y t) := (LiftsOn.const _).smul (d.lift_arm i hB ..)
  let F (b : K) (u : Param) := KC.phase (b*d.gap u) * d.wrist i B ψ y t u
  have l (b) : Lifts (F b) := ((LiftsOn.const b).mul d.lift_gap).phase.mul h
  have a (u) : Hol (fun b => F b u) (disc d.η 0) := by
    intro x hx hm
    refine ((hx.mul (.const _)).phase ?_).mul (.const _)
    have k {z} (hz : z ∈ delta) : Price 0 (x z * d.gap u) :=
      ((disc_price (hm hz)).mul (d.price_gap u)).mono (by linarith only [d.loss_lt])
    exact fun _ hz => (k hz).sub (k zero_mem_delta)

  constructor
  · exact hol_integralZ (fun u _ => a u) (fun b _ => (l b).integrableZ unitZ)
  · refine Tip.deriv (Tip.integral (g := d.wrist i B ψ y t)
      (fun u _ => a u) (fun b _ => l b) ?_)
    intro u _
    apply ((Tip.vel _).phase.mulc _).equal <;> simp

variable [ArcTheory] [GenericAPI.BoundTheory] [Normal]

theorem rock_taylor (i : Fin 2) {q} {B} (hB : d.Reed q B) {y} (hy : d.Small y)
    {t} (ht : Price 0 t) {b} (hb : b ∈ disc d.η 0) :
    Gage d.Clear (d.q + q - 3*d.η) (fun ψ => d.target i B ψ y b) ∧
    Gage d.Clear (d.q + q + d.r - 4*d.η) (fun ψ =>
      d.rock i B ψ y t b - d.target i B ψ y b) := by
  let f (ψ s : K) := integralZ unitZ (d.arm i B ψ y t s b)
  have hol (ψ) : Hol (f ψ) (disc d.η 0) :=
    hol_integralZ (fun u _ => d.hol_arm i hB ψ hy ht b u)
      (fun _ _ => (d.lift_arm i hB.lift ..).integrableZ _)
  have gage (s) (hs : s ∈ disc d.η 0) :
      Gage d.Clear (d.q + q - 2*d.η) (fun ψ => f ψ s) :=
    Gage.integral unit_mass (fun _ => d.lift_arm i hB.lift ..)
      (fun u _ => d.gage_arm i hB y t hs ((disc_price hb).mono d.eta_pos.le) u)

  have tip (ψ) : Tip (f ψ) 0 (d.target i B ψ y b) :=
    d.tip_arm hy ((hB.hol ψ).at_disc mem_disc_self) ht
      (d.good_add (d.good i ψ) ((disc_price hb).high (by unfold η; linarith only [d.pos])))
      (d.hol_arm i hB ψ hy ht b)
      (fun _ => d.lift_arm i hB.lift ..)
  constructor
  · exact (Gage.to_difZ hol gage (fun ψ => (tip ψ).deriv)).mono (le_of_eq (by ring))
  · have e := (Gage.taylor hol gage tip d.scale.price d.eta_lt).csmul d.scale.inv.price
    refine (e.mono ?_).congr ?_
    · exact le_of_eq (by ring)
    · intro ψ
      rw [rock_eq, smul_sub, inv_smul_smul₀ d.scale.ne_zero]

/-- Frequency derivative of the rock error. Here one additional tiny
loss in the derivative is harmless. -/
theorem gage_kick (i : Fin 2) {q} {B} (hB : d.Reed q B) {y} (hy : d.Small y)
    {t} (ht : Price 0 t) :
    Gage d.Clear (d.q + q + d.r - 5*d.η) (fun ψ =>
      d.kick i B ψ y t - d.force i B ψ y) := by
  refine (Gage.to_difZ (F := fun ψ b => d.rock i B ψ y t b - d.target i B ψ y b)
    ?_ (fun _ hb => (d.rock_taylor i hB hy ht hb).2) ?_).mono (le_of_eq (by ring))
  · intro ψ
    refine (d.rock_deriv i hB.lift ψ y t).1.sub ?_
    rw [show d.target i B ψ y = _ from funext (d.target_eq i B ψ y)]
    exact (Hol.const _).add (Hol.id.smul (.const _))
  · intro ψ
    refine (d.rock_deriv i hB.lift ψ y t).2.sub ?_
    rw [show d.target i B ψ y = _ from funext (d.target_eq i B ψ y)]
    simpa using (HasDifZ.const (d.target i B ψ y 0)).add
      (Tip.id.deriv.smul (.const (d.force i B ψ y)))

end Scene
/-! ## Return to the exact operation -/

namespace Scene
variable [Tide] [Chime] (d : Scene)

def scroll (i : Fin 2) : K → KC := stamp d.ℓ (d.g i)
def spot (ψ : K) (y : Y) : Polar := d.L.screen d.ℓ ψ y
def step (u : Param) : K := d.ℓ^2 * d.gap u
def drop (u : Param) : Y := d.ℓ • d.hop u

theorem spot_shift (ψ y u) :
    d.spot (ψ + d.step u) (y + d.drop u) = d.spot ψ y + d.ℓ^2 • d.k.jump u := by
  have hb := d.radius.ne_zero
  have ha := abs_ne_zero.mpr hb
  simp only [spot, step, drop, Line.screen, (d.tuned 0).valid.σ_eq, gap, hop, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, arr2_0, arr2_1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring

theorem elbow_end (ψ y t u) :
    d.elbow ψ y d.ℓ t u = d.spot (ψ - t*d.step u) y := by
  simp only [elbow, aim, spot, Line.screen, step]
  congr 2
  ring

theorem along_end (ψ t u r) :
    d.along ψ t d.ℓ u r = ψ - t*d.step u + r*d.step u := by
  unfold along step veer; ring

omit [Tide] [Chime] in
theorem primitive_step [IntegrationTheory] [RibbonTheory] {p} {f : K → K}
    (h : Ribbon p f) (x a : K) :
    primitive f (x+a) - primitive f x = a * ∫ᶻ r, f (x + r*a) ∂unitZ := by
  rw [h.primitive_sub, boxZ_eq_unitZ (h.lifts.mono (Set.subset_univ _)), Cart.content_k,
    add_sub_cancel_left, smul_eq_mul]
  refine congrArg _ (integralZ_congr ?_)
  intro r _
  have e : Cart.boxMap x (x+a) r = x + (x+a-x)*r := Cart.coord_boxMap x (x+a) r ()
  rw [add_sub_cancel_left, mul_comm] at e
  exact congrArg f e

theorem hum_step [IntegrationTheory] [RibbonTheory] (i ψ t u) :
    KC.phase (d.hum i ψ t d.ℓ 0 u) =
      conj (d.scroll i (ψ - t*d.step u)) * d.scroll i (ψ - t*d.step u + d.step u) := by
  simp only [hum, add_zero, along_end, scroll, stamp]
  rw [mul_comm (conj _), KC.conj_phase, ← KC.phase_add, ← sub_eq_add_neg, ← sub_div,
    primitive_step (d.tuned i).ribbon, mul_comm (d.step u), mul_div_assoc,
    show d.step u / d.ℓ^2 = d.gap u from mul_div_cancel_left₀ _ (d.scale.pow 2).ne_zero]

/-- Exact kernel after rendering and recovery, including ℓ². -/
def knot (i j : Fin 2) (ψ : K) (y : Y) (u : Param) : KC :=
  d.ℓ⁻¹ • (d.k.mat i j u (d.spot ψ y) *
    (conj (d.scroll i ψ) * d.scroll j (ψ + d.step u)))

def stitch (i j : Fin 2) (ψ : K) (y : Y) (u : Param) : KC :=
  d.knot i j ψ y u * d.U j (ψ + d.step u) (y + d.drop u)

/-- Individual helicity component of the row. -/
def pair (i j : Fin 2) (ψ : K) (y : Y) : KC :=
  integralZ unitZ (d.stitch i j ψ y)

theorem wrist_eq [IntegrationTheory] [RibbonTheory] (i B ψ y t u) :
    d.wrist i B ψ y t u =
      B (ψ-t*d.step u) * d.stitch i i (ψ-t*d.step u) y u := by
  simp only [wrist, arm, muscle_end, elbow_end, hum_step, along_end, zero_mul, one_mul,
    add_zero, stitch, knot, drop, KC.smul_def]
  ring

theorem diagonal [IntegrationTheory] [RibbonTheory] (i ψ y) :
    d.pair i i ψ y = d.rock i (fun _ => 1) ψ y 0 0 := by
  simp [pair, rock, wrist_eq]

def record : Sheets :=
  fun i ψ y => ∑ j, d.pair i j ψ y

/-! ### Support and regularity -/

theorem small_of_support (i ψ y) (h : d.U i ψ y ≠ 0) : d.Small y :=
  ((d.web i).support ψ y h).mono (by
    linarith only [abs_le.mp d.r_ok, abs_le.mp d.width, abs_le.mp d.e_ok])

theorem U_zero (i ψ) {y} (h : ¬d.Small y) : d.U i ψ y = 0 :=
  not_ne_iff.mp fun hn => h (d.small_of_support _ _ _ hn)

theorem strikeOut_zero [RibbonTheory] (i ψ γ) {y} (h : ¬d.Small y) :
    d.strikeOut i ψ y γ = 0 := by
  have z v : difZ (d.U i ψ) y v = 0 :=
    ((d.web i).deriv_y v).eq_zero ψ (fun hh => h (hh.mono (by
      linarith only [abs_le.mp d.r_ok, abs_le.mp d.width, abs_le.mp d.e_ok])))
  simp [strikeOut, touch, d.U_zero i ψ h, z]

theorem stitch_zero (i j ψ u) {y} (h : ¬d.Small y) : d.stitch i j ψ y u = 0 := by
  have sh : Price (-10*d.a) (d.drop u) :=
    (d.scale.price.smul (d.price_hop u)).mono (by linarith only [d.loss_lt,d.eta_lt,d.pos])
  have hn : ¬d.Small (y + d.drop u) := fun hy => h (by
    unfold Small at *
    simpa using hy.sub sh)
  rw [stitch, d.U_zero _ _ hn, mul_zero]

theorem pair_zero (i j ψ) {y} (h : ¬d.Small y) : d.pair i j ψ y = 0 := by
  unfold pair
  rw [show d.stitch i j ψ y = fun _ => 0 from funext (fun u => d.stitch_zero i j ψ u h),
    integralZ_zero]

/-- Bandwidth for crude regularity, including even the helicity-flip term. -/
def high : ℝ := 2*d.r + d.η

theorem high_ge : d.p ≤ d.high := by
  unfold high
  linarith only [d.eta_pos, d.tiny, abs_le.mp d.r_ok, abs_le.mp d.width]

theorem high_pos : 0 ≤ d.high := by
  unfold high; linarith only [d.eta_pos,d.eta_lt]

theorem high_lt : d.high < 4 := by
  unfold high; linarith only [d.tiny,d.eta_lt,abs_le.mp d.r_ok]

theorem ribbon_U (i y) : Ribbon d.high (fun ψ => d.U i ψ y) :=
  ((d.web i).ribbon y).mono d.high_ge

theorem ribbon_scroll [RibbonTheory] (i) : Ribbon d.high (d.scroll i) :=
  ((d.tuned i).ribbon.mono d.high_ge).stamp_ribbon (d.tuned i).wind
    (fun ψ => ((d.good i ψ).1.div (d.scale.pow 2).low).mono (by
      push_cast; unfold high η; linarith only [d.pos]))

section
variable {A R : Type} [Reps A R] {ψ : A → K} {y : A → Y} {u : A → Param}

theorem lift_spot (hp : Lifts ψ) (hy : Lifts y) : Lifts (fun x => d.spot (ψ x) (y x)) :=
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul (hy.apply 0))).pair
    ((hp.sub ((LiftsOn.const _).mul (hy.apply 0))).pair
      ((LiftsOn.const _).mul (hy.apply 1)))

theorem lift_mat (i j) (hp : Lifts ψ) (hy : Lifts y) (hu : Lifts u) :
    Lifts (fun x => d.k.mat i j (u x) (d.spot (ψ x) (y x))) :=
  feed (d.law.smooth_mat i j).lift (hu.pair (d.lift_spot hp hy))

theorem lift_U (i) (hp : Lifts ψ) (hy : Lifts y) :
    Lifts (fun x => d.U i (ψ x) (y x)) :=
  feed (d.web i).lifts (hp.pair hy)

theorem lift_step : Lifts d.step := (LiftsOn.const _).mul d.lift_gap

theorem lift_stitch [RibbonTheory] (i j) (hp : Lifts ψ) (hy : Lifts y) (hu : Lifts u) :
    Lifts (fun x => d.stitch i j (ψ x) (y x) (u x)) := by
  have v := hp.add (feed d.lift_step hu)
  have hy' := hy.add ((LiftsOn.const d.ℓ).smul (feed d.lift_hop hu))
  have f := (d.lift_mat i j hp hy hu).mul ((feed (d.ribbon_scroll i).lifts hp).conj.mul
    (feed (d.ribbon_scroll j).lifts v))
  exact ((LiftsOn.const _).smul f).mul (d.lift_U j v hy')
end

theorem ribbon_mat (i j y u) :
    Ribbon d.high (fun ψ => d.k.mat i j u (d.spot ψ y)) := by
  apply Ribbon.mono _ d.high_pos
  constructor
  · intro ψ n hn
    simp only [spot,Line.screen]
    rw [add_sub_right_comm, d.law.periodic _ _ _ _ _ _ hn]
  · exact d.lift_mat _ _ LiftsOn.id (.const _) (.const _)
  · intro ψ
    refine ((d.law.smooth_mat i j).angular u (d.time y) (d.spot ψ y).2).comp
      ((Hol.id.sub (.const (d.L.σ*d.ℓ*y 0))).pair (.const (d.ℓ*y 1))) ?_
    intro x hx
    obtain ⟨p, hp, h⟩ := mem_disc.mp hx
    exact mem_disc.mpr ⟨p,hp, by simpa [spot, Line.screen], by simp [spot,Line.screen]⟩

theorem ribbon_stitch [RibbonTheory] (i j y u) :
    Ribbon d.high (fun ψ => d.stitch i j ψ y u) :=
  ((Ribbon.const _).smul ((d.ribbon_mat ..).mul
    ((d.ribbon_scroll i).conj.mul ((d.ribbon_scroll j).translate _)))).mul
      ((d.ribbon_U ..).translate _)

/-- Sharp even for beat purposes. -/
theorem price_stitch_flip {i j} (ne : i ≠ j) (ψ y u) :
    Price (d.q + 3*d.r - d.η) (d.stitch i j ψ y u) := by
  have m := d.law.flip ne u (d.spot ψ y)
  have p i ψ : Price 0 (d.scroll i ψ) := Price.phase _
  apply ((d.scale.inv.price.smul (m.mul ((p _ _).conj.mul (p _ _)))).mul (d.price _ _ _)).mono
  unfold loss η
  linarith only [abs_le.mp d.r_ok]

section
variable [RibbonTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem gage_pair_flip [ArcTheory] {i j} (ne : i ≠ j) (y) :
    Gage d.Clear (d.q + d.r - 2*d.η) (fun ψ => d.pair i j ψ y) := by
  refine Gage.integral unit_mass (fun _ => d.lift_stitch _ _ (.const _) (.const _) .id) ?_
  intro u _
  have h := d.ribbon_stitch i j y u
  have p := fun ψ => d.price_stitch_flip ne ψ y u
  constructor
  · intro ψ
    exact (p ψ).mono (by linarith only [d.eta_pos,d.eta_lt])
  · intro _ k hk x z hx
    exact ((h.hol z).price_sub_disc (fun ψ _ => p ψ)
      (mem_disc.mpr (hx.high (d.high_lt.trans_le hk))) mem_disc_self hx).mono
        (le_of_eq (by unfold high; ring))

end

theorem record_split (i ψ y) :
    d.record i ψ y = d.pair i i ψ y + d.pair i i.rev ψ y := by
  rw [record, Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm ..

omit [Zoom] [Tide] [Chime] in
theorem splitNe (i : Fin 2) : i ≠ i.rev := by fin_cases i <;> decide

def soundOut : Sheets :=
  fun i ψ y => d.strikeOut i ψ y (d.g i ψ)

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
  [GenericAPI.FubiniTheory] [Normal] [RibbonTheory]

theorem record_est (i : Fin 2) (y) :
    Gage d.Clear (d.q - 3*d.η) (fun ψ => d.soundOut i ψ y) ∧
    Gage d.Clear (d.q + d.r - 4*d.η) (fun ψ =>
      d.record i ψ y - d.soundOut i ψ y) := by
  by_cases hy : d.Small y
  · obtain ⟨h,e⟩ := d.rock_taylor i d.reed_one hy Price.zero mem_disc_self
    simp only [add_zero, target, one_mul, ← d.diagonal] at h e
    have f := d.gage_pair_flip (splitNe i) y
    exact ⟨h, (e.add (f.mono (by linarith only [d.eta_pos]))).congr (by
      intro ψ; rw [record_split, soundOut, add_sub_right_comm])⟩
  · simp only [record_split, d.pair_zero _ _ _ hy, soundOut, d.strikeOut_zero _ _ _ hy,
      add_zero, sub_zero]
    exact ⟨Gage.const Price.zero, Gage.const Price.zero⟩

theorem record_price : Price (d.q - 3*d.η) d.record := by
  intro i ψ y
  obtain ⟨h,e⟩ := d.record_est i y
  have m := ((e.price ψ).mono (show d.q - 3*d.η ≤ _ by linarith only [d.eta_lt])).add
    (h.price ψ)
  rwa [sub_add_cancel] at m
end

/-! ### Identification -/

def packet : Rad := d.L.render d.ℓ d.g d.U

def signal : Rad := Tide.op d.χ d.packet + Tide.spin d.v d.packet

theorem recover_eq (r : Rad) (i ψ y) :
    d.L.recover d.ℓ d.g r i ψ y =
      d.L.factor⁻¹ • (conj (d.scroll i ψ) * radiation d.row.r r (d.spot ψ y) i) := by
  rw [← (d.tuned i).frame]
  rfl

theorem scroll_cancel (i ψ) : d.scroll i ψ * conj (d.scroll i ψ) = 1 :=
  (mul_comm ..).trans (conj_stamp_mul_self ..)

variable [Kinematics]

theorem packet_tube : Tube d.p d.row d.packet :=
  d.tuned.render_tube d.web

theorem encoded (i ψ y) :
    d.scroll i ψ * d.U i ψ y =
      d.L.factor⁻¹ • radiation d.row.r d.packet (d.spot ψ y) i := by
  have m : d.L.recover d.ℓ d.g d.packet = d.U :=
    d.tuned.recover_render d.web
  rw [← m, recover_eq, mul_smul_comm, ← mul_assoc, scroll_cancel, one_mul]

/-- Identification with the tidally forced row; includes spin for
use on the marker problem as well. -/
theorem record_eq :
    d.record = d.ℓ^2 • d.L.recover d.ℓ d.g d.signal := by
  funext i ψ y
  simp only [Pi.smul_apply, recover_eq]
  let norm : KC := d.ℓ⁻¹ • d.L.factor⁻¹ • conj (d.scroll i ψ)
  have e (a : KC) : d.ℓ^2 • d.L.factor⁻¹ • (conj (d.scroll i ψ) * a) =
      norm * (d.ℓ^3 • a) := by
    rw [show d.ℓ^2 = d.ℓ⁻¹ * d.ℓ^3 by
      rw [pow_succ' d.ℓ 2, inv_mul_cancel_left₀ d.scale.ne_zero]]
    simp only [norm, KC.smul_def, KC.ofK_mul]; ring
  rw [e, signal, d.law.representation d.packet_tube, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← integralZ_const_mul_c]
  refine integralZ_congr (fun u _ => ?_)
  simp only [stitch, knot, smul_mul_assoc, mul_assoc]
  rw [encoded, spot_shift]
  simp only [norm, KC.smul_def]
  ring

end Scene

end

/-!
# Beat calculation and Symbols

Reflecting proof, curvature probes in ruling waves (ADS `iprice`).

We need more than the sharp value estimate: what happens under variation
of the fast phase? The `beat` formula (`Symbols`) uses an odd part of
the row, magnified after taking a mean-free primitive in longitude.

The proof below exploits **exact reciprocity** of the kernel. The
odd part on each link counts as minus the same quantity on a reversed
link. The primitive thus has the cancellation of a difference of
neighbors; we write it using a *flux*, averaged along the longitude
step. That's what lets us magnify by ℓ⁻². The flux uses the
longitude-increment moment, exactly the frequency derivative probed
above.

We finish by specializing the estimates to the probe combinations of
`Symbols`. Provider of `Symbols`.
-/

section
open ZoomCalc Pack Screen Matrix Normal Mem
open scoped ComplexConjugate

variable [Zoom]

open ZoomCalc.GenericAPI (CompactTheory FubiniTheory BoundTheory)

section
variable [IntegrationTheory] [CompactTheory]

theorem enclose (q : ℝ) : ∃ S : Set Y, CompactZ S ∧ ∀ {y}, Price q y → y ∈ S := by
  let r := mon (q-1)
  have hr : 0 < r := mon_pos _
  refine ⟨{y | ∀ i, y i ∈ (boxZ (-r) r).set}, CompactZ.pi (fun _ => MeasureZ.compact_set _),
    fun {y} hy i => ?_⟩
  rw [boxZ_set_k, Set.uIcc_of_le (by linarith)]
  apply abs_le.mp
  rw [← abs_of_pos hr]
  exact (((hy i).high (by linarith)).abs_lt (ExactPrice.mon (q-1)).low).le

theorem localized {q : ℝ} {f : Y → K} (h : Lifts f)
    (supp : ∀ y, ¬Price q y → f y = 0) : IntegrableZ f volumeZ := by
  obtain ⟨S,hS,e⟩ := enclose q
  refine ⟨h.mono (Set.subset_univ _), ?_⟩
  rw [volumeZ_set]
  exact ⟨S,hS,Set.subset_univ _,fun y _ hn => e (by_contra fun hy => hn (supp y hy))⟩

theorem localized_family {A : Type} {q : ℝ} {f : A → Y → K} {s : Set A}
    (supp : ∀ a y, ¬Price q y → f a y = 0) :
    SupportFamilyZ f s volumeZ.set := by
  rw [volumeZ_set]
  obtain ⟨S,hS,e⟩ := enclose q
  exact ⟨S,hS,Set.subset_univ _,fun a _ y _ hn => e (by_contra fun hy => hn (supp a y hy))⟩

variable [FubiniTheory] {A R : Type} [Reps A R]

theorem swap_y {μ : MeasureZ A} [μ.Finite] {q : ℝ} {f : A → Y → K}
    (h : Lifts (Function.uncurry f)) (supp : ∀ a y, ¬Price q y → f a y = 0) :
    (∫ᶻ a, integralZ volumeZ (f a) ∂μ) = ∫ᶻ y, ∫ᶻ a, f a y ∂μ :=
  integralZ_swap (h.mono (Set.subset_univ _))
    ((localized_family supp).uncurry_of_compact μ.compact_set)

theorem feed_y {q : ℝ} {f : A → Y → K}
    (h : Lifts (Function.uncurry f)) (supp : ∀ a y, ¬Price q y → f a y = 0) :
    Lifts (fun a => integralZ volumeZ (f a)) :=
  LiftsOn.integralZ (h.mono (Set.subset_univ _)) (localized_family supp)

omit [IntegrationTheory] [CompactTheory] in
theorem feed_fin {B S : Type} [Reps B S] {μ : MeasureZ B} [μ.Finite] {f : A → B → K}
    (h : Lifts (Function.uncurry f)) : Lifts (fun a => integralZ μ (f a)) :=
  LiftsOn.integralZ_finite (h.mono (Set.subset_univ _))

end

/-! ### Reversal in the unit box -/

section
variable [IntegrationTheory]

private theorem reverse_K (f : K → K) (h : Lifts f) :
    (∫ᶻ x, f (1-x) ∂unitZ) = integralZ unitZ f := by
  have e (x : K) : Cart.boxMap 1 0 x = 1-x := by
    have : Cart.boxMap 1 0 x = 1 + (0-1)*x := Cart.coord_boxMap 1 0 x ()
    rw [this]; ring
  have z := boxZ_symm_k (a := 0) (b := 1) (h.mono (Set.subset_univ _))
  rw [boxZ_eq_unitZ (h.mono (Set.subset_univ _)), Cart.content_k] at z
  simp only [zero_sub, neg_smul, one_smul, e, neg_inj] at z
  exact z

variable [FubiniTheory]

private theorem reverse_cons {A R : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (revA : ∀ f : A → K, Lifts f → (∫ᶻ x, f (Cart.one-x) ∂unitZ) = integralZ unitZ f)
    (f : K × A → K) (h : Lifts f) :
    (∫ᶻ x, f (Cart.one-x) ∂unitZ) = integralZ unitZ f := by
  have l : Lifts (fun x => f (Cart.one-x)) := feed h ((LiftsOn.const Cart.one).sub .id)
  rw [unitZ_prod (l.mono (Set.subset_univ _)), unitZ_prod (h.mono (Set.subset_univ _))]
  let m (x : K) := ∫ᶻ y, f (x,y) ∂unitZ
  have lm : Lifts m := feed_fin h
  refine Eq.trans (integralZ_congr ?_) (reverse_K m lm)
  intro x _
  change (∫ᶻ y, f (1-x, Cart.one-y) ∂unitZ) = m (1-x)
  exact revA _ (feed h ((LiftsOn.const _).pair .id))

theorem integral_rev {f : Param → K} (h : Lifts f) :
    (∫ᶻ u, f (rev u) ∂unitZ) = integralZ unitZ f := by
  have l : Lifts (fun u => f (rev u)) :=
    feed h (((LiftsOn.const Cart.one).sub LiftsOn.id.fst).pair LiftsOn.id.snd)
  rw [unitZ_prod (l.mono (Set.subset_univ _)), unitZ_prod (h.mono (Set.subset_univ _))]
  exact reverse_cons (reverse_cons reverse_K) (fun x => ∫ᶻ y, f (x,y) ∂unitZ) (feed_fin h)
end

/-! ### Conservation identity -/

/-- Mean-free part. -/
def waves (f : K → K) (ψ : K) : K := f ψ - integralZ circleZ f

section
variable [IntegrationTheory] [RibbonTheory]

theorem saw_link {p : ℝ} {F G : K → K} (h : Ribbon p F)
    (c : K) (rev : ∀ ψ, G ψ = -F (ψ-c)) (ψ : K) :
    saw F ψ + saw G ψ =
      (∫ᶻ t, c * F (ψ-t*c) ∂unitZ) - c*integralZ circleZ F := by
  have g : saw G ψ = -saw F (ψ-c) := by
    unfold saw
    rw [← integralZ_neg]
    apply integralZ_congr
    intro t _
    dsimp only
    rw [rev, smul_neg, add_sub_right_comm]
  rw [g, integralZ_const_mul]
  have e := Scene.primitive_step h ψ (-c)
  simp only [primitive, mul_neg, ← sub_eq_add_neg, smul_eq_mul] at e
  linear_combination -e

variable [GenericTheory]

omit [RibbonTheory] in
theorem saw_box {J : Param → K → K} (h : Lifts (Function.uncurry J)) (ψ : K) :
    saw (fun x => ∫ᶻ u, J u x ∂unitZ) ψ = ∫ᶻ u, saw (J u) ψ ∂unitZ := by
  simp only [saw, ← integralZ_smul]
  apply integralZ_swap_finite
  exact (LiftsOn.id.fst.sub (.const _)).smul
    (feed h (LiftsOn.id.snd.pair ((LiftsOn.const ψ).add LiftsOn.id.fst)))

/-- Integrated link law. Integrate first, then remove constants. -/
theorem conservation {J : Param → K → K} (lift : Lifts (Function.uncurry J))
    {p} (ribbon : ∀ u, Ribbon p (J u)) (a : K) (gap : Param → K)
    (reverse : ∀ u ψ, J (rev u) ψ = -J u (ψ-a*gap u)) (ψ : K) :
    2 * saw (fun x => ∫ᶻ u, J u x ∂unitZ) ψ =
      a * waves (fun x => ∫ᶻ u, ∫ᶻ t, gap u * J u (x-t*(a*gap u)) ∂unitZ ∂unitZ) ψ := by
  let S x := ∫ᶻ u, J u x ∂unitZ
  let F x := ∫ᶻ u, ∫ᶻ t, gap u * J u (x-t*(a*gap u)) ∂unitZ ∂unitZ
  let C := ∫ᶻ u, (a*gap u)*integralZ circleZ (J u) ∂unitZ
  have hs : Ribbon p S := ribbon_integral (lift.mono (Set.subset_univ _)) (fun _ _ => ribbon _)
  have link (x) : 2 * saw S x = a * F x - C := by
    have l : Lifts (fun u => saw (J u) x) := by
      have feedX : Lifts (fun u : Param => (u,x)) := LiftsOn.id.pair (.const x)
      have := (liftsOn_saw (lift.mono (Set.subset_univ _)) (D := Set.univ)).comp
        feedX (fun _ _ => ⟨trivial,trivial⟩)
      exact this
    rw [two_mul]
    unfold S F C
    rw [saw_box lift]
    nth_rw 2 [← integral_rev l]
    rw [← integralZ_add, ← integralZ_const_mul, ← integralZ_sub]
    refine integralZ_congr (fun u _ => ?_)
    rw [saw_link (ribbon u) _ (reverse u), integralZ_const_mul, integralZ_const_mul, mul_assoc]
  have mean := congrArg (integralZ circleZ) (funext link)
  rw [integralZ_sub, integralZ_const_mul, integralZ_const_mul, circleZ_const,
    hs.mean_saw, mul_zero] at mean
  change 2 * saw S ψ = a * waves F ψ
  rw [link, waves, mul_sub, sub_eq_zero.mp mean.symm]

end

namespace Scene
variable [Tide] [Chime] (d : Scene)

/-- Outgoing-link current. -/
def wire (i j : Fin 2) (ψ : K) (y : Y) (u : Param) : K :=
  (KC.I * (conj (d.U i ψ y) * d.stitch i j ψ y u)).re

def stream (i j : Fin 2) (u : Param) (ψ : K) : K :=
  ∫ᶻ y, d.wire i j ψ y u

def current (i j : Fin 2) (ψ : K) : K :=
  ∫ᶻ u, d.stream i j u ψ ∂unitZ

theorem wire_zero (i j ψ u) {y} (h : ¬d.Small y) : d.wire i j ψ y u = 0 := by
  simp [wire, d.U_zero i ψ h]

section
variable [RibbonTheory] {A R : Type} [Reps A R] {ψ : A → K} {y : A → Y} {u : A → Param}

theorem lift_wire (i j) (hp : Lifts ψ) (hy : Lifts y) (hu : Lifts u) :
    Lifts (fun x => d.wire i j (ψ x) (y x) (u x)) :=
  ((LiftsOn.const KC.I).mul
    ((d.lift_U i hp hy).conj.mul (d.lift_stitch i j hp hy hu))).re

theorem ribbon_wire (i j y u) :
    Ribbon d.high (fun ψ => d.wire i j ψ y u) :=
  ((Ribbon.const KC.I).mul ((d.ribbon_U i y).conj.mul (d.ribbon_stitch i j y u))).re

variable [IntegrationTheory] [GenericTheory]

theorem int_wire (i j ψ u) : IntegrableZ (fun y => d.wire i j ψ y u) volumeZ :=
  localized (d.lift_wire i j (.const _) .id (.const _)) (fun _ => d.wire_zero _ _ _ _)

theorem lift_stream (i j) : Lifts (Function.uncurry (d.stream i j)) :=
  feed_y (d.lift_wire i j LiftsOn.id.fst.snd LiftsOn.id.snd LiftsOn.id.fst.fst)
    (fun _ _ => d.wire_zero _ _ _ _)

theorem ribbon_stream (i j u) : Ribbon d.high (d.stream i j u) where
  periodic ψ _ hk := integralZ_congr (fun y _ => (d.ribbon_wire i j y u).periodic ψ hk)
  lifts := feed (f := fun x => (u,x)) (d.lift_stream i j) ((LiftsOn.const _).pair .id)
  hol ψ := hol_integralZ (fun y _ => (d.ribbon_wire i j y u).hol ψ)
    (fun _ _ => d.int_wire ..)

theorem ribbon_current (i j) : Ribbon d.high (d.current i j) :=
  ribbon_integral ((d.lift_stream i j).mono (Set.subset_univ _))
    (fun _ _ => d.ribbon_stream ..)

theorem current_pair (i j ψ) :
    d.current i j ψ = -(kip2 (d.U i ψ) (d.pair i j ψ)).im := by
  unfold current stream kip2
  rw [swap_y (f := fun u y => d.wire i j ψ y u) (d.lift_wire _ _ (.const _) LiftsOn.id.snd LiftsOn.id.fst)
    (fun _ _ => d.wire_zero _ _ _ _)]
  rw [im_integralZ, ← integralZ_neg]
  apply integralZ_congr; intro y _
  simp only [wire, pair, kip_kc]
  rw [← re_integralZ, integralZ_const_mul_c, integralZ_const_mul_c]
  simp

theorem beat_current (i ψ) :
    Focal.beat d.ℓ d.U d.record i ψ =
      (2 / d.ℓ^2) * (saw (d.current i i) ψ + saw (d.current i i.rev) ψ) := by
  have e : (fun x => (kip2 (d.U i x) (d.record i x)).im) =
      -(d.current i i + d.current i i.rev) := by
    funext x
    simp only [Pi.neg_apply, Pi.add_apply, d.current_pair, neg_add_rev, neg_neg]
    simp only [kip2, kip_kc, d.record_split, mul_add, integralZ_add, KC.add_im]
    ring
  rw [Focal.beat, e]
  change _ * sawLinear (-(_ + _)) ψ = _
  rw [map_neg, map_add]
  simp only [sawLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.add_apply]
  ring

end

/-! ### Flip error -/

theorem price_wire {i j} (ne : i ≠ j) (ψ y u) :
    Price (d.q + d.q + 3*d.r - d.η) (d.wire i j ψ y u) := by
  have h := ((d.price i ψ y).conj.mul (d.price_stitch_flip ne ψ y u)).im.neg
  have e : d.wire i j ψ y u = -(conj (d.U i ψ y) * d.stitch i j ψ y u).im := by
    unfold wire; simp
  rw [e]
  exact h.mono (le_of_eq (by ring))

section
variable [IntegrationTheory] [GenericTheory] [RibbonTheory]

theorem price_current {i j} (ne : i ≠ j) :
    Price (d.q + d.q + 3*d.r - 2*d.η) (d.current i j) := by
  have g : Gage False (d.q + d.q + 3*d.r - d.η + 2*(-10*d.a)) (d.current i j) := by
    refine Gage.integral unit_mass ?_ (fun u _ => ?_)
    · intro ψ
      exact feed (f := fun u => (u,ψ)) (d.lift_stream i j) (LiftsOn.id.pair (.const ψ))
    · exact Gage.vol (fun ψ => d.lift_wire i j (.const ψ) .id (.const u))
        (fun _ _ => d.wire_zero _ _ _ _)
        (fun y => ⟨fun ψ => d.price_wire ne ψ y u, fun h => h.elim⟩)
  exact g.price.mono (by unfold η; linarith only [d.pos])

theorem gage_flip [ArcTheory] (i : Fin 2) :
    Gage d.Clear (d.q + d.q + d.r - 2*d.η)
      (fun ψ => (2 / d.ℓ^2) * saw (d.current i i.rev) ψ) := by
  have r := d.ribbon_current i i.rev
  have p := d.price_current (splitNe i)
  have g : Gage d.Clear (d.q + d.q + 3*d.r - 2*d.η) (saw (d.current i i.rev)) := by
    refine Gage.from_difZ (r.price_saw p) ?_ r.saw_ribbon.hol d.high_lt
    intro _ x
    rw [(r.hasDifZ_saw x).difZ]
    exact (p x).sub (price_circleZ (r.lifts.mono (Set.subset_univ _)) (fun _ _ => p _))
  have e : Price 0 (2:K) := by rw [← one_add_one_eq_two]; exact Price.one.add Price.one
  exact ((Gage.const (e.div (d.scale.pow 2).low)).mul g).mono
    (le_of_eq (by push_cast; ring))
end

/-! ### Diagonal: exact identity -/

theorem step_rev (u) : d.step (rev u) = -d.step u := by
  simp [step, gap, d.law.reverse]; ring

theorem drop_rev (u) : d.drop (rev u) = -d.drop u := by
  funext j
  fin_cases j <;> simp [drop, hop, d.law.reverse, neg_div]

theorem knot_rev (i ψ y u) :
    d.knot i i (ψ+d.step u) (y+d.drop u) (rev u) = conj (d.knot i i ψ y u) := by
  rw [knot, knot, spot_shift, d.law.reciprocity, step_rev, add_neg_cancel_right]
  simp only [KC.smul_def, map_mul, KC.conj_ofK, starRingEnd_self_apply]
  ring

theorem wire_rev (i ψ y u) :
    d.wire i i (ψ+d.step u) (y+d.drop u) (rev u) = -d.wire i i ψ y u := by
  let z := conj (d.U i ψ y) * d.stitch i i ψ y u
  rw [wire, stitch, knot_rev, step_rev, drop_rev, add_neg_cancel_right, add_neg_cancel_right]
  have e : conj (d.U i (ψ+d.step u) (y+d.drop u)) * (conj (d.knot i i ψ y u) * d.U i ψ y) =
      conj z := by
    simp only [z, stitch, map_mul, starRingEnd_self_apply]
    ring
  rw [e]
  change _ = -(KC.I * z).re
  simp

def flux (i : Fin 2) (ψ : K) : K :=
  ∫ᶻ u, ∫ᶻ t, d.gap u * d.stream i i u (ψ-t*d.step u) ∂unitZ ∂unitZ

variable [IntegrationTheory] [GenericTheory] [RibbonTheory]

theorem stream_rev (i u ψ) :
    d.stream i i (rev u) ψ = -d.stream i i u (ψ-d.step u) := by
  unfold stream
  rw [← volumeZ_translate (d.drop u) (d.int_wire i i ψ (rev u)), ← integralZ_neg]
  exact integralZ_congr (fun y _ => by
    simpa using d.wire_rev i (ψ-d.step u) y u)

theorem beat_flux (i ψ) :
    Focal.beat d.ℓ d.U d.record i ψ =
      waves (d.flux i) ψ + (2 / d.ℓ^2) * saw (d.current i i.rev) ψ := by
  have m : 2 * saw (d.current i i) ψ = d.ℓ^2 * waves (d.flux i) ψ :=
    conservation (d.lift_stream i i) (d.ribbon_stream i i) (d.ℓ^2) d.gap
      (d.stream_rev i) ψ
  rw [beat_current, mul_add, div_mul_eq_mul_div, m,
    mul_div_cancel_left₀ _ (d.scale.pow 2).ne_zero]

/-! ### Flux estimate

The contribution of the flux is exactly the ruling-frequency
derivative evaluated on the local tester conjugate to the wave.
-/

def channel (i : Fin 2) (ψ t : K) (y : Y) : K :=
  ∫ᶻ u, d.gap u * d.wire i i (ψ-t*d.step u) y u ∂unitZ

omit [IntegrationTheory] [GenericTheory] [RibbonTheory] in
theorem channel_zero (i ψ t) {y} (h : ¬ d.Small y) : d.channel i ψ t y = 0 := by
  simp [channel, d.wire_zero _ _ _ _ h]

theorem lift_channel (i) {A R : Type} [Reps A R] {ψ t : A → K} {y : A → Y}
    (hp : Lifts ψ) (ht : Lifts t) (hy : Lifts y) :
    Lifts (fun x => d.channel i (ψ x) (t x) (y x)) :=
  feed_fin ((feed d.lift_gap LiftsOn.id.snd).mul
    (d.lift_wire i i ((feed hp LiftsOn.id.fst).sub ((feed ht LiftsOn.id.fst).mul
      (feed d.lift_step LiftsOn.id.snd))) (feed hy LiftsOn.id.fst) LiftsOn.id.snd))

omit [GenericTheory] in
theorem channel_eq (i ψ t y) :
    d.channel i ψ t y =
      (d.kick i (fun x => conj (d.U i x y)) ψ y t).re := by
  rw [kick, re_integralZ]
  apply integralZ_congr; intro u _
  simp only [wrist_eq, wire]
  rw [mul_comm KC.I (d.gap u : KC), mul_assoc]
  simp

theorem flux_channel (i ψ) :
    d.flux i ψ = ∫ᶻ t, ∫ᶻ y, d.channel i ψ t y ∂volumeZ ∂unitZ := by
  have h : Lifts (fun x : Param × K =>
      d.gap x.1 * d.stream i i x.1 (ψ-x.2*d.step x.1)) := by
    have shift : Lifts (fun x : Param × K => (x.1, ψ-x.2*d.step x.1)) :=
      LiftsOn.id.fst.pair ((LiftsOn.const ψ).sub
        (LiftsOn.id.snd.mul (feed d.lift_step LiftsOn.id.fst)))
    have := feed (d.lift_stream i i) shift
    exact (feed d.lift_gap LiftsOn.id.fst).mul this
  unfold flux
  rw [integralZ_swap_finite (h.mono (Set.subset_univ _))]
  apply integralZ_congr; intro t _
  simp only [stream, channel, ← integralZ_const_mul]
  apply swap_y ((feed d.lift_gap LiftsOn.id.fst).mul
    (d.lift_wire i i ((LiftsOn.const ψ).sub
      ((LiftsOn.const t).mul (feed d.lift_step LiftsOn.id.fst)))
      LiftsOn.id.snd LiftsOn.id.fst)) (q := -10*d.a)
  intro u y hy
  rw [d.wire_zero _ _ _ _ hy, mul_zero]

end Scene

namespace Scene
variable [Tide] [Chime] (d : Scene)

def wanted (i : Fin 2) (ψ : K) (y : Y) : K :=
  (conj (d.U i ψ y) * (d.call.drive ψ y • d.U i ψ y)).re * d.L.β⁻¹

theorem wanted_zero (i ψ) {y} (h : ¬ d.Small y) : d.wanted i ψ y = 0 := by
  simp [wanted, d.U_zero _ _ h]

theorem wanted_eq {ψ y} (e : d.pitch ψ y = d.call.drive ψ y) (i) :
    d.wanted i ψ y = (d.force i (fun x => conj (d.U i x y)) ψ y).re := by
  simp only [force, e, wanted]
  simp [-KC.ofK_div, KC.smul_def]; ring

theorem lift_wanted (gentle : d.call.Gentle) (i) {A R : Type} [Reps A R] {ψ : A → K} {y : A → Y}
    (hp : Lifts ψ) (hy : Lifts y) : Lifts (fun x => d.wanted i (ψ x) (y x)) := by
  have drive : Lifts (fun x => d.call.drive (ψ x) (y x)) :=
    (feed gentle.tap.liftsOn (hy.apply 0)).sub
      ((hy.apply 1).mul (((LiftsOn.const _).mul hp.cos).add ((LiftsOn.const _).mul hp.sin)))
  have u := d.lift_U i hp hy
  exact (u.conj.mul (drive.smul u)).re.mul (.const _)

def net (i : Fin 2) (ψ : K) : K :=
  ∫ᶻ t, ∫ᶻ y, (d.channel i ψ t y - d.wanted i ψ y) ∂volumeZ ∂unitZ

variable [IntegrationTheory] [RibbonTheory] [GenericTheory]

theorem net_flux (i ψ) : d.net i ψ = d.flux i ψ - integralZ volumeZ (d.wanted i ψ) := by
  simp only [net, integralZ_sub, integralZ_const, unitZ_mass, one_smul, d.flux_channel]

omit [IntegrationTheory] [RibbonTheory] [GenericTheory] in
theorem phase_eq (i ψ) :
    Focal.phase d.L d.call d.U i ψ = waves (fun x => integralZ volumeZ (d.wanted i x)) ψ := by
  unfold wanted
  simp only [Focal.phase, waves, kip2, kip_kc, re_integralZ, integralZ_mul_const,
    div_eq_mul_inv]

theorem beat_error (i ψ) :
    Focal.beat d.ℓ d.U d.record i ψ - Focal.phase d.L d.call d.U i ψ =
      waves (d.net i) ψ + (2 / d.ℓ^2) * saw (d.current i i.rev) ψ := by
  rw [beat_flux, phase_eq, funext (d.net_flux i)]
  unfold waves; rw [integralZ_sub]; ring

theorem lift_spread (gentle : d.call.Gentle) (i)
    {A R : Type} [Reps A R] {ψ t : A → K}
    (hp : Lifts ψ) (ht : Lifts t) :
    Lifts (fun x => ∫ᶻ y, d.channel i (ψ x) (t x) y - d.wanted i (ψ x) y) :=
  feed_y ((d.lift_channel i (feed hp LiftsOn.id.fst)
    (feed ht LiftsOn.id.fst) LiftsOn.id.snd).sub
    (d.lift_wanted gentle i (feed hp LiftsOn.id.fst) LiftsOn.id.snd))
    (q := -10*d.a)
    (fun _ _ h => by rw [d.channel_zero _ _ _ h, d.wanted_zero _ _ h, sub_self])

theorem lift_net (gentle : d.call.Gentle) (i) : Lifts (d.net i) :=
  feed_fin (d.lift_spread gentle i LiftsOn.id.fst LiftsOn.id.snd)

variable [ElemTheory] [ArcTheory] [Normal]

theorem gage_net (gentle : d.call.Gentle)
    (pitch : ∀ ψ y, d.Small y → d.pitch ψ y = d.call.drive ψ y) (i) :
    Gage d.Clear (d.q + d.q + d.r - 6*d.η) (d.net i) := by
  have v (t) (ht : t ∈ unitZ.set) (y : Y) :
      Gage d.Clear (d.q + d.q + d.r - 5*d.η) (fun ψ =>
        d.channel i ψ t y - d.wanted i ψ y) := by
    by_cases hy : d.Small y
    · apply (d.gage_kick i (d.reed_conj i y) hy (price_unit ht)).real.congr
      intro ψ; rw [channel_eq, d.wanted_eq (pitch ψ y hy), KC.sub_re]
    · simp only [d.channel_zero _ _ _ hy, d.wanted_zero _ _ hy, sub_self]
      exact .const Price.zero
  refine Gage.integral unit_mass (fun ψ => d.lift_spread gentle i (.const ψ) .id)
    (fun t ht => ?_)
  refine (Gage.vol
    (fun ψ => (d.lift_channel i (.const ψ) (.const t) .id).sub
      (d.lift_wanted gentle i (.const ψ) .id))
    (q := -10*d.a)
    (fun _ _ h => by rw [d.channel_zero _ _ _ h, d.wanted_zero _ _ h, sub_self])
    (v t ht)).mono ?_
  unfold η; linarith only [d.pos]

theorem gage_beat (gentle : d.call.Gentle)
    (pitch : ∀ ψ y, d.Small y → d.pitch ψ y = d.call.drive ψ y) (i) :
    Gage d.Clear (d.q + d.q + d.r - 6*d.η) (fun ψ =>
      Focal.beat d.ℓ d.U d.record i ψ - Focal.phase d.L d.call d.U i ψ) := by
  simp only [beat_error, waves]
  have n := d.gage_net gentle pitch i
  have m := price_circleZ ((d.lift_net gentle i).mono (Set.subset_univ _))
    (fun ψ _ => n.price ψ)
  exact (n.sub (.const m)).add ((d.gage_flip i).mono (by linarith only [d.eta_pos]))

end Scene

/-! ## Specialization to the calls -/

theorem price_rotate (q : KS3) : Price 0 q.rotate := by
  intro i j
  have h := KS3.rotate_dot q (Pi.single j 1) (Pi.single j 1)
  rw [mulVec_single, MulOpposite.op_one, one_smul] at h
  have col : Price 0 (q.rotate.col j) :=
    KSph.price_zero (n := 2) ⟨q.rotate.col j, by simpa using h⟩
  exact col i

theorem price_rot {x y z : K} (q : KS3) (h : Price 0 x) (k : Price 0 y) (p : Price 0 z) :
    Price 0 (q.rotate *ᵥ arr3 x y z) := by
  have : Price 0 (arr3 x y z) := by
    intro i; fin_cases i <;> simpa
  simpa using (price_rotate q).mulVec this

theorem price_zenith (q) : Price 0 (zenith q) :=
  price_rot q Price.zero Price.zero Price.one

theorem price_Z (L : Line) (h : ExactPrice 0 L.β) : Price 0 (L.β • zenith L.frm) := by
  simpa using h.price.smul (price_zenith L.frm)

section
variable [Tide] [Chime] [Normal]

theorem price_plate {x y} (h : Price 0 x) (k : Price 0 y) : Price 0 (plate x y) := by
  refine ⟨fun i j => ?_, Price.zero⟩
  simpa [plate] using Normal.quad.inv.price.mul ((h i).mul (k j))

theorem price_comb {x} (h : Price 0 x) : Price 0 (comb x) := by
  refine ⟨Price.zero, fun i j k l => ?_⟩
  simpa [comb] using Normal.fourth.inv.price.mul ((((h i).mul (h j)).mul (h k)).mul (h l))

theorem price_heddle {c : Call} (hc : c.Gentle) (L : Line) (h : ExactPrice 0 L.β) :
    Price 0 (heddle c L) := by
  have z := price_Z L h
  have m : Price 0 (L.β • horizontal c L.frm) := by
    simpa [horizontal] using h.price.smul (price_rot L.frm (hc.mix 0) (hc.mix 1) Price.zero)
  have two : ExactPrice 0 (2:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
  have w : Price 0 (c.slope * |L.β|/2) := by
    simpa using (hc.slope.mul h.abs.price).div two.low
  apply Price.add
  · apply (price_plate z m).add
    simpa using w.smul (price_plate z z)
  · simpa using w.neg.smul (price_comb z)

end

section
variable {a p r e : ℝ} {s : RayRow} {ℓ : K} {L : Line} {g : Chirps}

theorem impact (tiny : a ≤ 1/10^100) (width : |p-1| ≤ a)
    (he : |e-1| ≤ a) (tuned : TunedPair s p r e ℓ L g) :
    Tide.Impact p s := by
  have t := tuned 0
  refine ⟨t.row, fun ψ => ?_⟩
  have m := (t.valid.radius.mul (t.row.sizeF ψ))
  rw [← mul_div_assoc, add_zero] at m
  have err := ((t.closeF ψ).sub (t.closeG ψ)).div t.freq.low
  rw [sub_sub_sub_cancel_left, sub_div] at err
  have z := m.low.add (err.high (by linarith only [tiny, abs_le.mp width, abs_le.mp he]))
  rwa [add_sub_cancel] at z

theorem setup_of_tuned {D : Spectrum} {χ : Signal} {v : Vec}
    (pos : 0 < a) (tiny : a ≤ 1/10^100) (width : |p-1| ≤ a)
    (hr : |r-1| ≤ a) (he : |e-1| ≤ a) (tuned : TunedPair s p r e ℓ L g)
    (stiff : Price 0 D) (test : Tide.Test p χ) (pole : Price 0 v)
    (weak : ∀ t, Price (1 - 10^4*a) (L.τ - t) →
      Price (-10^5*a) (weakTest ℓ D χ t) ∧ (weakTest ℓ D χ t).2 = 0) :
    Setup a p s ℓ D χ v where
  pos := pos
  tiny := tiny
  width := width
  impact := impact tiny width he tuned
  energy := (tuned 0).freq.low.mono (by linarith only [abs_le.mp he])
  large := (tuned 0).scale.low.mono (by linarith only [abs_le.mp hr])
  small := (tuned 0).scale.price.mono (by linarith only [abs_le.mp hr])
  stiff := stiff
  test := test
  weak h := weak _ (by rw [(tuned 0).time]; simpa using h.neg)
  pole := pole

variable [Chime] {χ : Signal} {c : Call} {U : Sheets}

def panel (L : Line) := plate (L.β • zenith L.frm) (L.β • zenith L.frm)

theorem weak_eq (rings : c.Rings χ L ℓ) (t) (ht : High 0 (L.τ-t)) :
    weakTest ℓ (heddle c L) χ t =
      c.tap ((L.τ-t)/(|L.β| * ℓ)) • panel L := by
  rw [weakTest, rings t ht, tuning_split, add_sub_cancel_left]
  rfl

variable [Tide] [Normal]

theorem price_panel (h : ExactPrice 0 L.β) : Price 0 (panel L) :=
  price_plate (price_Z L h) (price_Z L h)

theorem call_setup (h : Focal.SetUp s a p r e ℓ L g c χ U) :
    Setup a p s ℓ (heddle c L) χ 0 := by
  have β := (h.tuned 0).valid.radius
  refine setup_of_tuned h.pos h.tiny h.p_ok h.r_ok h.e_ok h.tuned
    (price_heddle h.gentle L β) ⟨h.broad.cut, h.broad.reg⟩ Price.zero ?_
  intro t ht
  rw [weak_eq h.rings t (ht.high (by linarith only [h.tiny]))]
  have tap := h.gentle.growth (-10^5*a) (by linarith only [h.pos])
    ((ht.div (β.abs.mul (h.tuned 0).scale).low).mono (by
      linarith only [h.pos, abs_le.mp h.r_ok]))
  exact ⟨by simpa using tap.smul (price_panel β), by simp [panel, plate]⟩

end

namespace Scene
variable [Tide] [Chime] (d : Scene)

theorem time_near {y} (h : d.Small y) : High 0 (d.L.τ - d.time y) := by
  rw [time, sub_sub_cancel]
  exact ((d.radius.abs.mul d.scale).price.mul (h 0)).high (by
    linarith only [d.tiny, abs_le.mp d.r_ok])

variable (rings : d.call.Rings d.χ d.L d.ℓ) (hv : d.v = 0)

include hv in
theorem row_eq [TideDetail] [Kinematics] :
    Focal.row d.L d.ℓ d.g d.χ d.U = d.record := by
  have e : Tide.spin 0 d.packet = 0 := by
    simpa using TideDetail.smul_spin (0:K) 0 d.packet
  rw [record_eq, signal, hv, e, add_zero]
  rfl

variable [Normal]
include rings hv

theorem pitch_eq (ψ y) (hy : d.Small y) :
    d.pitch ψ y = d.call.drive ψ y := by
  rw [pitch, sound, weak_eq rings _ (d.time_near hy), hv, strike_smul_zero, panel,
    strike_pigment_zenith _ _ d.radius.ne_zero, mul_one, time, sub_sub_cancel,
    mul_div_cancel_left₀ _ (d.radius.abs.mul d.scale).ne_zero]
  rfl

theorem soundOut_eq : d.soundOut = Focal.act d.L d.g d.call d.U := by
  funext i ψ y
  simp only [soundOut, strikeOut, touch, Focal.act, Call.key, port, KC.smul_def]
  by_cases h : d.Small y
  · rw [d.pitch_eq rings hv ψ y h]
  · rw [d.U_zero _ _ h, mul_zero, mul_zero]

end Scene

section
open Focal

variable [Tide]

/-- Estimates for the fixed-frequency probes. -/
def Hits (L : Line) (ℓ : K) (g : Chirps) (χ : Signal) (c : Call) (U : Sheets)
    (a r q : ℝ) : Prop :=
  Price (q - 10^50*a) (row L ℓ g χ U) ∧
  (clear q U →
    clear (q + r - 10^50*a) (row L ℓ g χ U - act L g c U) ∧
    clearBeat (q + q + r - 10^50*a)
      (beat ℓ U (row L ℓ g χ U) - phase L c U))

variable [Chime] [Normal] [TideDetail] [Kinematics] [RibbonTheory]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem Scene.hits (d : Scene) (rings : d.call.Rings d.χ d.L d.ℓ) (hv : d.v = 0)
    (gentle : d.call.Gentle) :
    Hits d.L d.ℓ d.g d.χ d.call d.U d.a d.r d.q := by
  rw [Hits, d.row_eq hv, ← d.soundOut_eq rings hv]
  refine ⟨d.record_price.mono (by unfold η; linarith only [d.pos]), fun h => ?_⟩
  constructor
  · have m (i y) := (d.record_est i y).2.mono (show d.q+d.r-10^50*d.a ≤ _ by
      unfold η; linarith only [d.pos])
    exact ⟨fun i ψ y => (m i y).price ψ, fun i ψ y => (m i y).price_difZ h ψ⟩
  · have m (i) := (d.gage_beat gentle (d.pitch_eq rings hv) i).mono
      (show d.q+d.q+d.r-10^50*d.a ≤ _ by unfold η; linarith only [d.pos])
    exact ⟨fun i ψ => (m i).price ψ, fun i ψ => (m i).price_difZ h ψ⟩

theorem hits {s a p r e ℓ L g c χ U q}
    (h : SetUp s a p r e ℓ L g c χ U) (price : Price q U) :
    Hits L ℓ g χ c U a r q := by
  have setup := call_setup h
  obtain ⟨k,hk⟩ := Normal.kernel setup
  let d : Scene :=
    ⟨a,p,r,e,q,ℓ,s,L,g,U,χ,0,c,k,h.r_ok,h.e_ok,h.tuned,h.web,price,setup,hk⟩
  exact d.hits h.rings rfl h.gentle

end

/-! ## Tapers and actual probes -/

theorem window_lt {x : K} (h : Call.window x ≠ 0) : |x| < 1 := by
  by_contra! hh
  exact h (K.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x]))

theorem price_of_window {x : K} (h : Call.window x ≠ 0) : Price 0 x :=
  Price.one.of_abs_le (by simpa using (window_lt h).le)

theorem window_one {x : K} (h : |x| ≤ 1/2) : Call.window x = 1 :=
  K.smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

theorem lift_window : Lifts Call.window :=
  ((LiftsOn.const _).sub (.mul (.const _) (LiftsOn.id.pow 2))).smoothTransition

theorem hol_window [ElemTheory] (x : K) : Hol Call.window (disc 0 x) := by
  by_cases px : Price 0 x
  · refine (hol_smoothTransition (2-2*x^2)).comp
      ((Hol.const _).sub (.mul (.const _) (Hol.id.pow 2))) ?_
    intro y hy
    have d := mem_disc.mp hy
    have py : Price 0 y := by simpa using d.price.add px
    have p : Price 0 (-2:K) := by rw [← one_add_one_eq_two]; exact (Price.one.add Price.one).neg
    apply mem_disc.mpr
    dsimp only
    rw [show _ - (2-2*x^2) = (y-x)*((y+x)*(-2)) by ring]
    simpa only [zero_add] using d.mul_price ((py.add px).mul p)
  · refine (Hol.const 0).congr ?_
    intro y hy
    symm
    by_contra h
    have z := price_of_window h
    exact px (by simpa using z.sub (mem_disc.mp hy).price)

theorem hol_pull {a r : ℝ} (le : a ≤ r) (τ : K) {w : K} (hw : Low a w)
    {F : K → K} (h : ∀ x, Hol F (disc 0 x)) (x) :
    Hol (fun t => F ((τ-t)/w)) (disc r x) := by
  refine (h ((τ-x)/w)).comp ?_ ?_
  · simp only [div_eq_mul_inv]
    exact ((Hol.const _).sub .id).mul (.const _)
  · intro y hy
    refine mem_disc.mpr ?_
    dsimp only
    rw [← sub_div, sub_sub_sub_cancel_left, ← neg_sub y x]
    exact ((mem_disc.mp hy).neg.div hw).mono (by linarith)

theorem lift_pull (τ w : K) {F : K → K} (h : Lifts F) :
    Lifts (fun t => F ((τ-t)/w)) := by
  simp only [div_eq_mul_inv]
  exact feed h (((LiftsOn.const _).sub .id).mul (.const _))

section
variable [Chime]

/-- In the definition of the probe we allow a signed R also. -/
def signed (R : K) (c : Call) : Call :=
  { c with slope := c.slope * (R/|R|) }

theorem split_signed (c : Call) (L : Line) (ℓ x : K) (h : L.β ≠ 0) :
    c.tuning L.frm L.β ℓ x =
      ℓ⁻¹ • heddle (signed L.β c) L + c.tap x • panel L := by
  change _ = _ + (signed L.β c).tap x • plate _ _
  rw [← tuning_split]
  unfold Call.tuning
  simp only [signed, sq_abs,
    (show Even 4 from ⟨2,rfl⟩).pow_abs,
    mul_assoc c.slope, div_mul_cancel₀ _ (abs_ne_zero.mpr h)]

omit [Chime] in
theorem signed_gentle {c : Call} (hc : c.Gentle) {R} (hr : ExactPrice 0 R) :
    (signed R c).Gentle where
  tap := hc.tap
  growth := hc.growth
  mix := hc.mix
  slope := by simpa [signed] using hc.slope.mul (hr.price.div hr.abs.low)

theorem probe_broad [Tide] [Normal] [ElemTheory] {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 2)
    (frm : KS3) {c : Call} {τ R ℓ w : K} (hc : c.Gentle) (ht : Price 0 τ)
    (hr : ExactPrice 0 R) (hl : ExactPrice r ℓ) (hw : ExactPrice 0 w) :
    BroadAt r (c.probe frm τ R ℓ w) := by
  let L : Line := ⟨frm,τ,R⟩
  let D := ℓ⁻¹ • heddle (signed R c) L
  have pd : Price (-r) D := by
    simpa only [D, add_zero] using
      hl.inv.price.smul (price_heddle (signed_gentle hc hr) L hr)
  have size : Low r (R*ℓ) := by simpa using (hr.mul hl).low
  let W (t : K) := Call.window ((τ-t)/w)
  let T (t : K) := c.tap ((τ-t)/(R*ℓ))
  have cut (t) (h : W t ≠ 0) : Price 0 (τ-t) := by
    simpa only [zero_add, div_mul_cancel₀ _ hw.ne_zero] using
      (price_of_window h).mul hw.price
  have eq : c.probe frm τ R ℓ w = fun t => W t • (D + T t • panel L) :=
    funext fun _ => congrArg _ (split_signed c L ℓ _ hr.ne_zero)
  rw [eq]
  constructor
  · intro t h
    have : W t ≠ 0 := by intro e; simp [e] at h
    simpa using ht.sub (cut t this)
  · intro t
    by_cases ne : W t = 0
    · dsimp only; rw [ne, zero_smul]
      exact Price.zero
    have tap : Price (-r) (T t) :=
      hc.growth _ (neg_nonpos.mpr lo) (by simpa using (cut t ne).div size)
    have tag : Price (-r) (T t • panel L) := by
      simpa using tap.smul (price_panel (L := L) hr)
    have pw : Price 0 (W t) := Price.smoothTransition _
    exact (pw.smul (pd.add tag)).mono (by linarith)
  · constructor
    · exact ((lift_pull τ w lift_window).smul ((LiftsOn.const D).add
        ((lift_pull τ (R*ℓ) hc.tap.liftsOn).smul (.const _)))).mono (Set.subset_univ _)
    · intro t _
      rw [kBall_eq_disc]
      have tap (x) : Hol c.tap (disc 0 x) := by
        rw [← kBall_eq_disc]
        exact hc.tap.hol x trivial
      exact (hol_pull lo τ hw.low hol_window t).smul ((Hol.const _).add
        ((hol_pull le_rfl τ size tap t).smul (.const _)))

theorem rings_probe (L : Line) (c : Call) (ℓ : K) {w : K} (hw : ExactPrice 0 w) :
    c.Rings (c.probe L.frm L.τ |L.β| ℓ w) L ℓ := by
  intro t ht
  rw [Call.probe, window_one, one_smul]
  have half : ExactPrice 0 (1/2:K) := by
    simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (c := 1/2) (by norm_num)
  have h : High 0 ((L.τ-t)/w) := by simpa using ht.div hw.low
  exact (h.abs_lt half.low).le.trans (by norm_num)

theorem rings_off (L : Line) (frm : KS3) (c : Call) (R ℓ : K) {τ w : K}
    (hw : ExactPrice 0 w) (far : 2 * |w| ≤ |τ - L.τ|) :
    Call.Rings 0 (c.probe frm τ R ℓ w) L ℓ := by
  intro t ht
  have win : Call.window ((τ-t)/w) = 0 := by
    by_contra ne
    have m := window_lt ne
    rw [abs_div, div_lt_one (abs_pos.mpr hw.ne_zero)] at m
    have e : |τ-L.τ| ≤ |τ-t| + |L.τ-t| := by
      simpa using abs_sub (τ-t) (L.τ-t)
    linarith [ht.abs_lt hw.low]
  rw [Call.probe, win, zero_smul, tuning_split, heddle_zero,
    show (0:Call).tap = 0 from rfl, Pi.zero_apply, smul_zero, zero_smul, add_zero]
end

omit [Zoom] in
theorem makeSymbols [Chime] [Tide] [Normal] [TideDetail] [Kinematics] [RibbonTheory]
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] : Symbols where
  quad := Normal.quad
  fourth := Normal.fourth
  pole := Normal.pole
  harmonic h price := (hits h price).1
  membrane h clear := (hits h clear.1).2 clear
  probe_broad := probe_broad
  rings_probe := rings_probe
  rings_off := rings_off

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Ping.makeSymbols

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping
