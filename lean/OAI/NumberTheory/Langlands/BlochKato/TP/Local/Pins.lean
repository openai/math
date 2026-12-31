module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side

/-!
# Spot pins

`Spot.pin` is duration-1 on the spot. `Spot.tick` measures in valuation
units, `Spot.stepper` maps the latter to the twist group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

namespace Face

def toPin (w : Face p) : PinPoint := ⟨w.abv, (rat p).toPlace, w.abv_rat⟩

@[simp] lemma toPin_abv (w : Face p) : w.toPin.abv = w.abv := rfl
@[simp] lemma toPin_rational (w : Face p) : w.toPin.rational = (rat p).toPlace := rfl

@[simp] lemma toPin_place (w : Face p) (K : LField) :
    w.toPin.place K = (w.loc K).toPlace :=
  Place.ext fun x => (w.toPin.abv_place K x).trans (w.abv_loc K x).symm

lemma toPin_injective : Function.Injective (toPin (p := p)) :=
  fun _ _ e => Face.ext (congrArg PinPoint.abv e)

lemma exists_toPin {x : PinPoint} (e : x.rational = (rat p).toPlace) :
    ∃ w : Face p, w.toPin = x :=
  ⟨⟨x.abv,fun t => by rw [x.abv_rat,e]⟩, PinPoint.ext rfl⟩

open Filter Raster
lemma step_pin (a : Pin) : Step (fun w : Face p => a w.toPin) := by
  obtain ⟨K,h⟩ := a.eventually_galois.exists
  exact (step_iff _).mpr ⟨K,fun _ _ e => h (by simpa using e)⟩

end Face

namespace Spot

open Filter

def zone (a : Spot p) : Set PinPoint := {x | ∃ w ∈ a, Face.toPin w = x}

variable {a b : Spot p} {x : PinPoint}

@[simp] lemma mem_zone {w : Face p} : w.toPin ∈ a.zone ↔ w ∈ a :=
  ⟨fun ⟨_,h,e⟩ => Face.toPin_injective e ▸ h, fun h => ⟨w,h,rfl⟩⟩

lemma rational_zone (h : x ∈ a.zone) : x.rational = (rat p).toPlace := by
  rcases h with ⟨_,_,rfl⟩
  rfl

@[simp] lemma zone_top : x ∈ zone (⊤ : Spot p) ↔ x.rational = (rat p).toPlace := by
  refine ⟨rational_zone, fun e => ?_⟩
  obtain ⟨w,rfl⟩ := Face.exists_toPin e
  simp

lemma zone_mono (e : a ≤ b) : a.zone ⊆ b.zone :=
  fun _ ⟨w,h,h'⟩ => ⟨w,e h,h'⟩

lemma disjoint_zone (h : Disjoint a b) : Disjoint a.zone b.zone := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨w,hw,rfl⟩ hb
  exact Chip.disjoint_def.mp h hw (mem_zone.mp hb)

lemma exists_level (a : Spot p) : ∃ K : GField,
    ∀ {x y : PinPoint}, x.place K = y.place K → x ∈ a.zone → y ∈ a.zone := by
  obtain ⟨K,h⟩ := (Face.step_iff _).mp a.step
  refine ⟨K,?_⟩
  rintro _ y e ⟨w,hw,rfl⟩
  have : y.rational = (rat p).toPlace := by
    rw [← y.rational_place K, ← e, PinPoint.rational_place]; rfl
  obtain ⟨v,rfl⟩ := Face.exists_toPin this
  simp only [Face.toPin_place] at e
  exact mem_zone.mpr ((h (Place.finite.inj e)).mp hw)

open scoped Classical in
def pin (a : Spot p) : Pin :=
  ⟨fun x => if x ∈ a.zone then 1 else 0, show Pin.Good _ from by
    constructor
    · filter_upwards [eventually_cofinite_ne (rat p).toPlace] with v hv x hx
      exact ite_eq_right fun h => hv (hx.symm.trans (rational_zone h))
    · obtain ⟨K,h⟩ := a.exists_level
      filter_upwards [eventually_ge_atTop K.toLField] with F hF x y e
      have e' : x.place K = y.place K := by
        change x.place F = y.place F at e
        rw [← x.restrict_place hF, ← y.restrict_place hF, e]
      simp only [show x ∈ a.zone ↔ y ∈ a.zone from ⟨h e', h e'.symm⟩]⟩

lemma pin_apply (a : Spot p) (x : PinPoint) [Decidable (x ∈ a.zone)] :
    a.pin x = if x ∈ a.zone then 1 else 0 := by
  simp only [pin]
  split <;> simp_all

lemma pin_on (h : x ∈ a.zone) : a.pin x = 1 := by classical rw [pin_apply,ite_eq_left h]
lemma pin_off (h : x ∉ a.zone) : a.pin x = 0 := by classical rw [pin_apply,ite_eq_right h]

lemma pin_nn (a : Spot p) : 0 ≤ a.pin := by
  classical
  intro x
  rw [pin_apply,Voice.zero_apply]
  split <;> simp

@[simp] lemma pin_top : pin (⊤ : Spot p) = Pin.base (rat p).toPlace := by
  classical
  ext x
  simp [pin_apply]

@[simp] lemma pin_bot : pin (⊥ : Spot p) = 0 := by
  ext x
  exact pin_off (by rintro ⟨w,h,_⟩; exact h.elim)

lemma pin_cell (K : GField) (v : FinPlace K)
    (hv : v.restrict (algebraMap ℚ K) = rat p) :
    pin (cell (p := p) K v) = Pin.stud K v.toPlace := by
  classical
  ext x
  have e : x ∈ (cell (p := p) K v).zone ↔ x.place K = v.toPlace := by
    constructor
    · rintro ⟨w,h,rfl⟩
      rw [Face.toPin_place,mem_cell.mp h]
    · intro h
      have : x.rational = (rat p).toPlace := by
        rw [← x.rational_place K,h,← hv]; rfl
      obtain ⟨w,rfl⟩ := Face.exists_toPin this
      simpa using h
  simp [pin_apply,e]

lemma pin_mono (h : a ≤ b) : a.pin ≤ b.pin := by
  intro x
  by_cases hx : x ∈ a.zone
  · rw [pin_on hx,pin_on (zone_mono h hx)]
  · rw [pin_off hx]
    exact b.pin_nn x

lemma pin_sup (h : Disjoint a b) : pin (a ⊔ b) = a.pin + b.pin := by
  ext x
  rw [Voice.add_apply]
  by_cases ha : x ∈ a.zone
  · rw [pin_on (zone_mono le_sup_left ha),pin_on ha,
      pin_off (Set.disjoint_left.mp (disjoint_zone h) ha),add_zero]
  rw [pin_off ha, zero_add]
  by_cases hb : x ∈ b.zone
  · rw [pin_on (zone_mono le_sup_right hb),pin_on hb]
  rw [pin_off hb]
  apply pin_off
  rintro ⟨w,hw,rfl⟩
  exact (Chip.mem_sup.mp hw).elim (fun h => ha (mem_zone.mpr h)) (fun h => hb (mem_zone.mpr h))

def tick (a : Spot p) : ℝ →+o Pin where
  toFun t := (t * Real.log p) • a.pin
  map_add' _ _ := by rw [add_mul,add_smul]
  map_zero' := by rw [zero_mul,zero_smul]
  monotone' _ _ h x := by
    simp only [Voice.smul_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h Ray.logFact.out.le)
      (a.pin_nn x)

lemma tick_apply (a : Spot p) (t : ℝ) : a.tick t = (t * Real.log p) • a.pin := rfl

lemma tick_on (h : x ∈ a.zone) (t : ℝ) :
    a.tick t x = t * Real.log p := by rw [tick_apply,Voice.smul_apply,pin_on h,mul_one]

lemma tick_off (h : x ∉ a.zone) (t : ℝ) :
    a.tick t x = 0 := by rw [tick_apply,Voice.smul_apply,pin_off h,mul_zero]

lemma tick_mono (h : a ≤ b) {t : ℝ} (ht : 0 ≤ t) : a.tick t ≤ b.tick t := by
  intro x
  simp only [tick_apply,Voice.smul_apply]
  exact mul_le_mul_of_nonneg_left (pin_mono h x) (mul_nonneg ht Ray.logFact.out.le)

lemma tick_sup (h : Disjoint a b) (t : ℝ) :
    tick (a ⊔ b) t = a.tick t + b.tick t := by simp [tick_apply,pin_sup h,smul_add]

lemma tick_top_width (t : ℝ) :
    Pin.width (tick (⊤ : Spot p) t) = t * Real.log p := by simp [tick_apply]

end Spot

variable {D : Type*} [AddCommGroup D] [PartialOrder D]

def Spot.stepper (a : Spot p) (n : Pin →+o D) : ℝ →+o D :=
  n.comp a.tick

def timer (p : ℕ) [Fact p.Prime] (n : Pin →+o D) : ℝ →+o D :=
  Spot.stepper (⊤ : Spot p) n

lemma Spot.stepper_apply (a : Spot p) (n : Pin →+o D) (t : ℝ) :
    a.stepper n t = n (a.tick t) := rfl

lemma timer_apply (n : Pin →+o D) (t : ℝ) :
    timer p n t = n (Spot.tick (⊤ : Spot p) t) := rfl

lemma Spot.stepper_mono {a b : Spot p} (h : a ≤ b)
    (n : Pin →+o D) {t : ℝ} (ht : 0 ≤ t) :
    a.stepper n t ≤ b.stepper n t := n.monotone' (Spot.tick_mono h ht)
