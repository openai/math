module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Solving with the compensating field

Part of reflecting proof, ADS §H.

We set up two contracts and prove the equilibrium result from them
and the packet and slope inputs:
* `FrontTheory`: estimates for the map from the carrier sector
  to the compensating field (in particular a Lipschitz estimate
  **gaining** for states of equal energies).
* `BalanceTheory`: force balance and chamber cost evaluation.

Here we solve at valid poses while retaining the chamber knobs. We
prove joint liftability and analyticity along short lines (of knobs,
field and wind; on still shorter lines also of packets). We apply
pose crossing to solve for the knobs as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
noncomputable section

@[expose] public section
section

open ZoomCalc Wave Wave.Mem

variable [Request] [Design] [Book] [Block] [Loom] [Through]

/-- Field on the sphere. -/
abbrev Sky := KS2 → K

/-- Natural tier. -/
abbrev base : ℝ := 1 - a₀

def valid : Set Pose := {p | p.Valid}

/-- Estimates for compensation. Also records a few field regularity
lemmas. -/
class FrontTheory : Prop where
  raw_zero : RawSky 0
  complete : CompleteZ {v | RawSky v}
  raw {p x} : Nice p base x → RawSky (compensator x)
  lip {p x y q} (hx : Nice p base x) (hy : Nice p base y)
    (hm : ∀ v, waveMass (x v) = waveMass (y v))
    (hq : ∀ v, Price (base + q) (Pack.knorm2 (x v - y v))) :
    Price (q + 0.7) (compensator x - compensator y)
  joint {x : Pose → Sheaf} (hx : ∀ p ∈ valid, Nice p base (x p))
    (lj : Sheaf.Joint x valid) :
    LiftsOn (fun z : Pose × KS2 => compensator (x z.1) z.2) {z | z.1 ∈ valid} ∧
    LiftsOn (fun p => slopeAt (x p)) valid
  level {v : Sky} {b W} (hv : RawSky v) (hl : ∀ n, Limited (v n))
    (hb : b = - integralZ kProb2 v) (hW : ∀ n, W n = v n + b) :
    EvenZ0 base W ∧ KS2.Axial W ∧ |b| ≤ K.logSize
  field {p x} : Nice p base x → RawSky (-air x)

variable [Preset]

/-- Update. -/
def update (p : Pose) (v : Sky) : Sky := compensator (Preset.cell p v).X

def sky (p : Pose) : Sky := fixedZ (update p) {v | RawSky v}
def cell (p : Pose) : Stem := Preset.cell p (sky p)
def knobs (p : Pose) : GeoVec := Preset.knobs p (sky p)

def readKnobs (d : GeoVec) : Pose :=
  (fun i => d (Pose.clr (Pose.major i)) 0, fun i => d (Pose.clr (Pose.major i)) 1)

def row (p : Pose) : Pose := -readKnobs (knobs p)
def slope (p : Pose) : K := slopeAt (cell p).X

/-- Balance calculations with the solved field. -/
class BalanceTheory : Prop where
  approx : ∃ fee, FeeOK fee ∧ ∀ p : Pose, p.Valid → CostOK fee p (row p)
  sum (p : Pose) : p.Valid → ∑ i, (row p).1 i = 0

/-- We use the pose from crossing. -/
class Selection [Prime] : Prop where
  tuned : Tuned row slope Prime.pose
  cell_eq : cell Prime.pose = Prime.stem

variable [UniformPair] {p : Pose} {S T : Sky} {s r : Stem} {d e : GeoVec}

omit [Preset] in
lemma posed_nice (hp : p.Valid) (h : Posed p S s d) : Nice p base s.X where
  valid := hp
  width := ⟨le_rfl, h.ready.top⟩
  fits := h.can ▸ h.ready.fits.X
  axial := fun θ => congrArg Bud.X (h.pole.axial θ)
  carrier := h.carrier
  norm := h.norm

omit [Preset] in
private lemma energy_eq (h : Posed p S s d) (j : Posed p T r e) (v) :
    waveMass (s.X v) = waveMass (r.X v) := by
  by_cases hv : ∃ a, v = poseLabel a
  · obtain ⟨a, rfl⟩ := hv
    rw [h.energy, j.energy]
  · rw [not_ne_iff.mp (mt (h.carrier v) hv), not_ne_iff.mp (mt (j.carrier v) hv)]

/-! ## Compensation -/

variable [PresetOK] [FrontTheory]

private abbrev raw := {v | RawSky v}

omit [Book] [Loom] [Through] [Preset] [UniformPair] [PresetOK] [FrontTheory] in
private lemma price_raw (h : S ∈ raw) : Price 0 S := RawSky.price h

private lemma lip (hp : p.Valid) : PriceLip 0.7 (update p) raw := by
  intro _ hs _ ht _ hq
  have h := PresetOK.posed hp hs
  have j := PresetOK.posed hp ht
  exact FrontTheory.lip (posed_nice hp h) (posed_nice hp j)
    (energy_eq h j) (PresetOK.lip hp ht hs hq)

private lemma basin (hp : p.Valid) : BasinZ (update p) raw where
  nonempty := ⟨0, FrontTheory.raw_zero⟩
  complete := FrontTheory.complete
  finite := fun _ hx _ hy => ⟨_, (price_raw hx).sub (price_raw hy)⟩
  mapsTo := fun _ hx => FrontTheory.raw (posed_nice hp (PresetOK.posed hp hx))
  contraction := ⟨_, by norm_num, lip hp⟩

lemma sky_raw (hp : p.Valid) : RawSky (sky p) := (basin hp).mem

lemma sky_eq (hp : p.Valid) : compensator (cell p).X = sky p := (basin hp).fixed

lemma posed (hp : p.Valid) : Posed p (sky p) (cell p) (knobs p) :=
  PresetOK.posed hp (sky_raw hp)

lemma nice (hp : p.Valid) : Nice p base (cell p).X := posed_nice hp (posed hp)

lemma pot (hp : p.Valid) : (cell p).pot = -air (cell p).X := by
  ext n
  rw [Bud.pot, Bud.ρ, (posed hp).ready.lam, (posed hp).field, ←sky_eq hp, compensator]
  simp only [Pi.sub_apply, Pi.neg_apply]
  abel

/-! ## Liftability -/

private lemma lift_sky : LiftsOn (fun z : Pose × KS2 => sky z.1 z.2) {z | z.1 ∈ valid} := by
  have z : 0 ∈ raw := FrontTheory.raw_zero
  have aux (n : ℕ) :
      LiftsOn (fun z : Pose × KS2 => (update z.1)^[n] 0 z.2) {z | z.1 ∈ valid} := by
    induction n with
    | zero => exact .const 0
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have r (p) (hp : p ∈ valid) : RawSky ((update p)^[n] 0) :=
        (basin hp).mapsTo.iterate n z
      have lj := PresetOK.joint (fun p hp => ⟨hp, r p hp⟩) .id ih
      exact (FrontTheory.joint
        (fun p hp => posed_nice hp (PresetOK.posed hp (r p hp))) lj.1.bud.X).1
  apply LiftsOn.limit
  intro q
  obtain ⟨n, hn⟩ := exists_nat_ge (q/0.7)
  refine ⟨_, aux n, fun ⟨p, m⟩ hp => ?_⟩
  have h := (basin hp).price_iterate (lip hp) z
    ((price_raw ((basin hp).mapsTo z)).sub (price_raw z)) n
  exact (h.sub_symm.mono (by rw [zero_add]; exact (div_le_iff₀ (by norm_num : (0:ℝ)<0.7)).mp hn)) m

private lemma lift_both : LiftsOn row valid ∧ LiftsOn slope valid := by
  obtain ⟨j, k⟩ := PresetOK.joint (fun _ hp => ⟨hp, sky_raw hp⟩) .id lift_sky
  exact ⟨.neg (.pair (.pi fun _ => (k.apply _).apply _) (.pi fun _ => (k.apply _).apply _)),
    (FrontTheory.joint (fun _ => nice) j.bud.X).2⟩

/-! ## Short lines -/

variable {v : Pose}

/-- Room for short moves. -/
def Inside (p : Pose) : Prop :=
  ∀ p' : Pose, High 0 (p' - p) → p'.Valid

section
omit [Loom] [Through] [Preset] [UniformPair] [PresetOK] [FrontTheory]

lemma move_price {q} (hv : Price q v) (p : Pose) {t} (ht : t ∈ delta) :
    Price q ((p + t • v) - (p + (0:K) • v)) := by
  rw [zero_smul, add_zero, add_sub_cancel_left, ←zero_add q]
  exact (mem_delta.mp ht).price.smul hv

lemma Inside.move (hp : Inside p) {q} (hq : 0 < q) (hv : Price q v) {t} (ht : t ∈ delta) :
    (p + t • v).Valid := by
  apply hp
  simpa only [zero_smul, add_zero] using (move_price hv p ht).high hq

end

variable [WeatherTheory] (hp : Inside p)
include hp

private def Ripple (V : K → Sky) : Prop :=
  Arc V ∧ ∀ t ∈ delta, Price 0.0001 (V t - V 0)

omit [FrontTheory] in
private lemma along (hv : Price 0.002 v)
    {V} (a : Ripple V) (r : ∀ t ∈ delta, V t ∈ raw) :
    let f := fun t : K => p + t • v
    let s := fun t => Preset.cell (f t) (V t)
    Arc (fun t => update (f t) (V t)) ∧
    Arc (fun t => afWind (s t).X) ∧
    Arc (fun t => Preset.knobs (f t) (V t)) ∧
    (Price 300 v → Arc s) := by
  intro f s
  have h (t) (ht : t ∈ delta) : (f t).Valid := hp.move (by norm_num) hv ht
  have g (t) (ht : t ∈ delta) : Nice (f t) base (s t).X :=
    posed_nice (h t ht) (PresetOK.posed (h t ht) (r t ht))
  obtain ⟨k, _, j, b⟩ := PresetOK.arc (fun t ht => ⟨h t ht, r t ht⟩)
    (.line ..) a.1 (fun t ht => ⟨(move_price hv p ht).mono (by norm_num), a.2 t ht⟩)
  obtain ⟨_, u, w⟩ := WeatherTheory.move g (.line ..)
    (fun _ ht => (move_price hv p ht).high (by norm_num)) j
  exact ⟨u, w, k, fun hh => b (fun _ => move_price hh p)⟩

variable [ArcTheory]

private lemma frozen (hv : Price 0.01 v) (r : S ∈ raw) {t} (ht : t ∈ delta) :
    Price 0.0001 (update (p + t • v) S - update p S) := by
  have hv' : Price 0.002 (mon (-0.0001) • v) :=
    ((Price.mon _).smul hv).mono (by norm_num)
  have ha := (along hp hv' ⟨.const S, by simp⟩ (fun _ _ => r)).1
  have hs : Price 0.0001 (t * mon 0.0001) := by
    simpa only [zero_add] using (mem_delta.mp ht).price.mul (Price.mon 0.0001)
  intro n
  have x := (ha.apply n).price_sub
    (fun _ ht => price_raw ((basin (hp.move (by norm_num) hv' ht)).mapsTo r) n)
    (hs.high (by norm_num : (0:ℝ)<0.0001)) zero_mem_delta
    (q := 0.0001) (by rwa [sub_zero])
  dsimp only at x
  rw [zero_add, zero_smul, add_zero, mul_smul, mon_neg, smul_inv_smul₀ (mon_pos _).ne'] at x
  exact x

/-- Solved field, flat velocity, knobs, and (for very short lines)
packets are analytic along the move. -/
lemma motion (hv : Price 0.01 v) :
    Arc (fun t => sky (p + t • v)) ∧
    Arc (fun t => afWind (cell (p + t • v)).X) ∧
    Arc (fun t => knobs (p + t • v)) ∧
    (Price 300 v → Arc (fun t => cell (p + t • v))) := by
  have hv' : Price 0.002 v := hv.mono (by norm_num)
  have h (t) (ht : t ∈ delta) := hp.move (by norm_num) hv ht
  suffices a : Ripple (fun t => sky (p + t • v)) from
    ⟨a.1, (along hp hv' a (fun t ht => sky_raw (h t ht))).2⟩
  refine fixedZ_induction (fun t ht => basin (h t ht)) Ripple
    ⟨_, ⟨.const 0, by simp⟩, fun _ _ => FrontTheory.raw_zero⟩ ?_ ?_
  · intro V a r
    refine ⟨(along hp hv' a r).1, fun t ht => ?_⟩
    simp only [zero_smul, add_zero]
    have r₀ := r 0 zero_mem_delta
    exact (((lip (h t ht)).price (r t ht) r₀ (a.2 t ht)).mono
      (by norm_num)).sub_trans (frozen hp hv r₀ ht)
  · exact fun _ _ as _ l => ⟨ArcLimitZ.arc (fun n => (as n).1) l,
      fun t ht => ((l t ht).limZ.sub (l _ zero_mem_delta).limZ).convs.price
        (.of_forall fun n => (as n).2 t ht)⟩

omit hp

/-! ## Tuning -/

lemma crossing [BalanceTheory] : Crossing row slope where
  approx := BalanceTheory.approx
  price _ hp :=
    let h := (posed hp).knobs
    .neg ⟨fun _ => h _ _, fun _ => h _ _⟩
  beltway _ hp := (WeatherTheory.solution hp (sky_raw hp)).2.2.1
  lift_row := lift_both.1
  lift_slope := lift_both.2
  sum := BalanceTheory.sum
  arc hp _ hv :=
    let k := (motion (fun _ h => hp h) hv).2.2.1
    .neg ⟨fun _ => k _ _, fun _ => k _ _⟩

section

variable [BalanceTheory] [CrossingTheory]

/-- Use the tuned pose. -/
@[instance_reducible]
def prime : Prime :=
  let q := (CrossingTheory.tune crossing).choose
  ⟨q, cell q⟩

attribute [local instance] prime

theorem selection : Selection :=
  ⟨(CrossingTheory.tune crossing).choose_spec, rfl⟩

end

omit [ArcTheory]

variable [PoseTheory] [Prime] [Selection]
open WGeo.Prime (pose stem)
open Selection

omit [WeatherTheory] in
lemma knobs_zero : knobs pose = 0 := by
  have h := posed tuned.valid
  have z := neg_eq_zero.mp tuned.zero
  funext i
  by_cases hi : (cell pose).Pin i
  · unfold Stem.Pin Stem.Active at hi
    rw [h.can, PoseTheory.pin] at hi
    obtain ⟨j, rfl⟩ := hi
    funext k
    fin_cases k
    · exact congrFun (congrArg Prod.fst z) j
    · exact congrFun (congrArg Prod.snd z) j
    · exact (h.tilt _).1
    · exact (h.tilt _).2
  · exact h.inactive hi

omit [WeatherTheory] in
lemma posed_prime : Posed pose (sky pose) stem 0 := by
  have h := posed tuned.valid
  rwa [cell_eq, knobs_zero] at h

theorem primeOK [CrossingTheory] : PrimeOK := by
  have hp := tuned.valid
  have hs := sky_raw hp
  obtain ⟨e, t, -⟩ := WeatherTheory.solution hp hs
  have a := (e.high (by norm_num)).shadows.add (CrossingTheory.level_limit pose hp)
  rw [sub_add_cancel, zero_add] at a
  constructor <;> try rw [←cell_eq]
  · rwa [sky_eq hp]
  · rw [sky_eq hp]; rfl
  · rw [sky_eq hp]; exact knobs_zero
  · exact tuned.tune
  · exact tuned.lock
  · rw [pot hp, Pi.neg_apply, neg_mul]
    exact a.neg
  · rw [(posed hp).field, add_sub_cancel_right, ←sky_eq hp]
    exact t.sub a

theorem primeLaws : PrimeLaws := by
  have hp := tuned.valid
  have hs := sky_raw hp
  have hl : ∀ n, Limited (sky pose n) := by
    rw [←sky_eq hp]
    exact (WeatherTheory.solution hp hs).2.2.2
  have h := posed_prime
  have n := posed_nice hp h
  have e := pot hp
  rw [cell_eq] at e
  have f : RawSky stem.pot := e.symm ▸ FrontTheory.field n
  obtain ⟨ev, ax, lb⟩ := FrontTheory.level hs hl h.b h.field
  exact {
    valid := hp
    can := h.can
    ears := h.ears
    carrier := h.carrier
    lam := h.ready.lam
    w := h.w
    dormant := fun _ => h.ready.nu
    pins := fun i k => congrFun (congrFun h.ready.pins i) k
    fits := h.ready.fits.X
    axial := n.axial
    even := ev
    axial_W := ax
    price :=
      let k : c 24 ≤ c 29 :=
        (Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))
      (h.ready.price.mono (neg_le_neg (Nat.cast_le.mpr k))).1
    level := lb
    pot := f.even
    axial_pot := f.axial
    pot_price := f.price
    pot_grad := f.grad
    packet := by simpa [Stem.cols] using h.eqn
    miss := by rw [miss, e, add_neg_cancel]
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.Primary.prime
  SmoothBranching.ADS.WGeo.Primary.selection
  SmoothBranching.ADS.WGeo.Primary.primeOK
  SmoothBranching.ADS.WGeo.Primary.primeLaws

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
