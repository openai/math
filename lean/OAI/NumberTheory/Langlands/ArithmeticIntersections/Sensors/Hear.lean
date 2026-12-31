module

import OAI.NumberTheory.Langlands.CAT0Ray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Receive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Seed
public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.EntropyTensorBasic

/-!
# Observed rays and echoes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
open LatticeModifications ArithmeticShtukas.Pulse Fr Fold Meters

/-- Common dependencies across the observed-ray calculations. -/
class EchoKit : Prop extends Observation, Digit.API where
  frame (p : ℕ) [Fact p.Prime] : Fr.API p
  fold (p : ℕ) [Fact p.Prime] : FoldAPI p

attribute [scoped instance] EchoKit.frame EchoKit.fold

variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}
variable {W : WorldF F} (d : Seed W) {t : ℝ}


abbrev mark (σ : w.Split) (b : ℕ) (y : A → 𝓞 F) := listenAt σ b ∘ y
abbrev textMap (σ : w.Split) (b : ℕ) (y : A → 𝓞 F) : Map A (Dig w.p.val b).lab :=
  ⟨mark σ b y,trivial⟩

namespace Seed

def receiver (σ : w.Split) (y : A → 𝓞 F) : Pickup w.p (W.loc w) A Unit where
  meter := d.meter w
  g := 1
  z a := tone _ (pin σ (y a))

def ray (σ : w.Split) (y : A → 𝓞 F) (I : Band) (t : ℝ) :=
  (d.receiver σ y).Z (frame _ I) t

def raw (w : FinPlace F) (b : ℕ) (I : Band) (t : ℝ) :=
  (d.meter w).read (Dig _ b) (Fold.shell _ b I t)

variable [Good d] [EchoKit]

lemma laws (σ : w.Split) (y : A → 𝓞 F) : (d.receiver σ y).Laws 1 :=
  Observation.laws _ (Good.player w)

lemma raw_valid (ht : 0 ≤ t) (r : Ready w.p.val I t b) :
    (Digit.physical w.p (Dig _ b)).valid (Fold.shell _ b I t) :=
  ((Fr.path_ray r).window ⟨ht,le_rfl⟩).valid

lemma raw_caps (ht : 0 ≤ t) (r : Ready w.p.val I t b) :
    Caps (Dig _ b) (d.raw w b I t) 0 t :=
  (((Good.player (d := d) w).model.emulates _).caps (raw_valid ht r) _ _).mpr
    ⟨ht, (Fr.path_ray r).window ⟨ht,le_rfl⟩⟩

lemma raw_even (ht : 0 ≤ t) (r : Ready w.p.val I t b) :
    IsEven (Dig _ b) (d.raw w b I t) :=
  ((Good.player (d := d) w).model.emulates _).isEven (raw_valid ht r)

lemma raw_size (ht : 0 ≤ t) (r : Ready w.p.val I t b) (hl : 0 ≤ I.len) :
    dist (d.raw w b I t) 0 ^ 2 = t^2 * I.len := by
  have m := (Good.player (d := d) w).model.laws (Dig w.p b)
  rw [dist_comm, ← m.std, raw, m.dSq Digit.Geometry.valid_std (raw_valid ht r),
    one_mul]
  exact ((Fr.path_ray r).dSq_std ⟨ht,le_rfl⟩).trans (by rw [Fold.rate _ hl])

lemma pilot (h : Witness w y I b) :
    Ready w.p.val I (log w.p.val * exp I.lo) b :=
  Fold.short _ (by simpa only [h.split.q_eq_p] using h.cover)

lemma receive (h : Witness w y I b) :
    (d.receiver h.split y).Receives (frame _ I) := by
  have pos : 0 < log w.p.val * exp I.lo := mul_pos (Digit.logP_pos _) (exp_pos _)
  refine ⟨inside _ _, _, pos, _, pilot h, (d.laws _ y).uniform pos.le (pilot h) ?_⟩
  change ∀ r, ∃ e : Equiv.Perm A, ∀ a,
    mark h.split b y (e a) = mark h.split b y a + r
  obtain ⟨S,e,he⟩ := h.equip
  change ∀ a, mark h.split b y a = _ at he
  intro r
  let e' := Equiv.prodCongr (Equiv.addRight r) (Equiv.refl S)
  refine ⟨(e.trans e').trans e.symm, fun a => ?_⟩
  rw [he, he a, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

variable {n : ℕ} (h : Witness w y I b) (ht : 0 ≤ t)

include ht

lemma hears (r : Ready w.p.val I t n) :
    Heard (Dig _ n) (mark h.split n y) t (d.raw w n I t) (d.ray h.split y I t) :=
  (d.laws _ y).heard (d.receive h) ht r le_rfl

lemma emits (r : Ready w.p.val I t n) :
    Emit (Dig _ n) (textMap h.split n y) (d.ray h.split y I t) (d.raw w n I t) :=
  (d.laws _ y).emit (d.receive h) ht r

lemma low_ray : LowAll (d.ray h.split y I t) 0 :=
  (d.laws _ y).low (d.receive h) ht

lemma lon_ray : lon (d.ray h.split y I t) = t * I.len := by
  refine ((d.laws _ y).lon (d.receive h) ht).trans ?_
  rw [mul_one]; exact congrArg _ (Fold.rate _ h.len)

lemma pushed_ray (r : Ready w.p.val I t n)
    (e : Gate A ((Dig w.p n).lab.prod C)) (he : ∀ a, (e a).1 = mark h.split n y a) :
    push e (d.ray h.split y I t) = d.raw w n I t ⊗ₑ 0 :=
  (d.laws _ y).push (d.receive h) ht r e he

lemma early [Standard W] (e : t ≤ log w.p.val * exp I.lo) :
    On (d.ray h.split y I t) (residue w b y) := by
  obtain ⟨p, hp⟩ := equip_piece (C := (Dig w.p b).lab) h.equip
  have r : Ready w.p.val I t b := (pilot h).mono e
  refine ⟨_,p,_,fun a a' => ?_,(d.raw_caps ht r).lowAll,d.pushed_ray h ht r _ hp⟩
  rw [hp,hp]
  exact listen_eq ..

lemma size_ray : dist (d.ray h.split y I t) 0 ^ 2 = t ^ 2 * I.len := by
  rw [ray, ← (d.laws _ y).ray (d.receive h) ht, Tits.dist_ray_base _ _ ht, mul_pow,
    (d.laws _ y).speed (d.receive h), one_mul]
  exact congrArg _ (Fold.rate _ h.len)

lemma sends {a : ℕ}
    (r : Ready w.p.val I t n) (s : Ready w.p.val J t n)
    (g : SubTo t (fun u => rat (precision w.p.val a) * frame _ I u) (frame _ J))
    (z : ℤ_[w.p.val]) :
    Emit (Dig _ n)
      ⟨fun i => multiplier _ n ((w.p.val : ℤ_[w.p.val]) ^ a * z)
        (mark h.split n y i),trivial⟩
      (d.ray h.split y I t) (d.raw w n J t) := by
  refine (d.emits h ht r).trans (g := (⟨_,trivial⟩ :
    (Dig w.p n).Hom (Dig w.p n))) ?_
  refine (Good.player (d := d) w).model.emit _ _ _
    (raw_valid ht r) (raw_valid ht s) (fun u hu => ?_)
  exact Fold.send _ g z n hu

lemma sends_mul (r : Ready w.p.val I t n) (s : Ready w.p.val J t n)
    (g : J ≤ I) (a : 𝓞 F) :
    Emit (Dig _ n) (textMap h.split n (fun i => a * y i))
      (d.ray h.split y I t) (d.raw w n J t) := by
  have e := d.sends (a := 0) h ht r s (by
    simpa [precision] using Fold.sub w.p.val g t) (pin h.split a)
  simp only [pow_zero, one_mul] at e
  convert e using 1
  ext i; exact listen_mul ..

end Seed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
