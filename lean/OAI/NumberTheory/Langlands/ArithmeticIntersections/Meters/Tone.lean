module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Visa.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Double
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Reading spells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Drawer Story

namespace Epoch

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N) (e : ℕ → Hopper p)

def physical (x : Reading) (σ : ℕ → Rise) (m h : ℝ) :
    r.Clip (fun _ => x.lab) :=
  fun s => putRead (r.c s) r.ap (x.radio ((e s).ang _)) (σ s) x.a x.b 0 m h

def cube (x : Cube) (m h : ℝ) :
    r.Clip (fun _ => x.lab) :=
  fun s => putRead (r.c s) r.ap (x.radio ((e s).ang _)) (rise s) x.a x.b 0 m h

variable {J : ℕ}

def tone (x : Cube) (m h : ℝ) (d : Drawer J) :
    r.Clip (fun _ => x.lab) :=
  r.cube e (x.dil (width d)) (reds m d) (reds h d)

variable [TestAPI]

lemma physical_zero (x : Reading) (σ) (m) :
    r.physical e x σ m 0 = r.heat m := by
  funext s
  exact putRead_zero _ _ (x.radio_valid _) _ _ _ _ _

lemma cube_zero (x : Cube) (m) :
    r.cube e x m 0 = r.heat m := by
  funext s
  exact putRead_zero _ _ (x.radio_valid _) _ _ _ _ _

lemma tone_zero (x : Cube) (m) (d : Drawer J) :
    r.tone e x m 0 d = r.heat (reds m d) := by
  unfold tone
  rw [show reds 0 d = 0 by simp [reds]]
  exact r.cube_zero ..

end Epoch

/-- A reading travel at specified duration. Echo layer indices as in `Double`. -/
structure Travel where
  x : Reading
  gauge : Gauge x
  σ : ℕ → Rise
  m : ℝ
  h : ℝ

namespace Travel

open Epoch Filter

variable (t : Travel) (I K : Type) [Finite I] [Finite K]

@[instance_reducible] def stamp (J : ℕ) (P : Spool) :
    Visa ((phys J P).register (Double I K t.x.lab)).flat :=
  .phys {
    r := t.x
    gauge := t.gauge
    slope := t.σ
    M := t.m
    T := t.h
    w := (P.prod (I × K)).rate
    copies := (P.prod (I × K)).c
  } (center I K J P t.x.lab)

lemma valid (J P) (hm : 0 ≤ t.m) (hh : 0 < t.h) (sch E ε) (he : ε ≤ t.gauge.c^2) :
    (t.stamp I K J P).story.Valid sch E haze.f ε := by
  apply Visa.valid_phys
  exact ⟨hm, hh, (P.prod (I × K)).tends, he⟩

lemma bill (J P sch) :
    (t.stamp I K J P).story.bill sch =
      (P.rate * Nat.card I * Nat.card K) * t.h * t.gauge.bill := by
  rw [stamp,Visa.bill_phys,Phys.bill]
  simp [Spool.prod,Nat.card_prod,mul_assoc]

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]

lemma shows (J P) (r : Epoch p N) (e : ℕ → Hopper p) (u k) :
    (t.stamp I K J P).showAt r e u k =
      belt (phys J P) (Double I K t.x.lab) (fun _ =>
        echo I (echo K (r.physical e t.x t.σ (u*t.m) (k*t.h)))) := by
  funext s
  rw [stamp,Visa.show_phys,phys_double]
  simp only [Phys.ply]; rfl

end Travel

/-- A box reading journey. -/
structure Trip where
  x : Cube
  J : ℕ
  m : ℝ
  h : ℝ

namespace Trip

open Epoch Filter

variable (t : Trip) (I K : Type) [Finite I] [Finite K]

@[instance_reducible] def stamp (w c : ℝ) :
    Visa ((ordinary t.J w).register (Double I K t.x.lab)).flat :=
  .box {
    c := t.x
    J := t.J
    CI := c
    M := t.m * t.J
    T := t.h * t.J
    w := w * Nat.card I * Nat.card K / t.J^2
    copies := fun j => (((ordinary t.J w).spool (some j)).prod (I × K)).c
  } (outer I K t.J w t.x.lab)

lemma bill (w c sch) :
    (t.stamp I K w c).story.bill sch =
      (w * Nat.card I * Nat.card K / t.J^2) * (t.h * t.J) * t.x.q * t.x.nu *
        (Real.log t.x.N + sch.C t.x.F * t.x.q / t.x.width^2) := by
  rw [stamp,Visa.bill_box]; rfl

structure Enough (sch : Schedule) (E : Finset Nat.Primes) (c : ℝ) : Prop where
  cube : t.x.Valid E
  base : 0 ≤ t.m
  dur : 0 < t.h
  bins : 0 < t.J
  ci : 1 ≤ c
  parameters : (t.m + 4*t.h) * t.J ≤ c * t.x.q
  j_le : t.J ≤ c * t.x.q
  size_le : Real.log t.x.N ≤ c * t.x.q
  large : sch.floor E t.x.F c t.x.a t.x.b ≤ min t.J t.x.q

lemma valid {sch E c} (h : t.Enough sch E c) {w} (hw : 0 ≤ w) (ε) :
    (t.stamp I K w c).story.Valid sch E haze.f ε := by
  apply Visa.valid_box
  refine ⟨h.cube, mul_nonneg h.base (Nat.cast_nonneg _),
    mul_pos h.dur (Nat.cast_pos.mpr h.bins), h.bins,h.ci,?_,h.j_le,h.size_le,h.large,?_⟩
  · simpa only [add_mul,mul_assoc] using h.parameters
  · intro j
    convert (((ordinary t.J w).spool (some j)).prod (I × K)).tends using 1
    simp only [Box.α, Spool.prod, Nat.card_prod,ordinary_rate hw,width_some,
      Nat.cast_mul]
    ring

variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] [VerticalSystem]

lemma shows (h : 0 < t.J) (w c) (r : Epoch p N) (e : ℕ → Hopper p) (u k) :
    (t.stamp I K w c).showAt r e u k =
      belt (ordinary t.J w) (Double I K t.x.lab) (fun d =>
        echo I (echo K (r.tone e t.x (u*t.m) (k*t.h) d))) := by
  funext s
  rw [stamp,Visa.show_box,ordinary_double]
  simp only [Box.ply, tone, reds, red_eq h, mul_assoc, mul_div_assoc]
  rfl

end Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
