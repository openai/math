module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# Letter repetition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Shelf Story Filter
open scoped SG Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]

/-- A rated copy pattern. -/
structure Spool where
  c : Copies
  rate : ℝ
  tends : c.Rate haze.f rate

namespace Spool

abbrev index (P : Spool) (s : ℕ) := P.c.index s

lemma nonneg (P : Spool) : 0 ≤ P.rate := P.tends.nonneg

lemma reconstitute (P : Spool) (Q : Copies)
    (e : ∀ s, Q.index s ≃ P.index s) : Q.Rate haze.f P.rate :=
  P.tends.congr fun s => by rw [Nat.card_congr (e s)]

lemma size (P : Spool) (X : Type) [Finite X] :
    HasSize (fun s => P.index s → X) (P.rate * Real.log (Nat.card X)) :=
  (P.tends.mul_const _).congr fun s => by rw [Nat.card_fun, Nat.cast_pow, Real.log_pow,
    div_mul_eq_mul_div]

@[instance_reducible]
def empty : Spool where
  c.index _ := Empty
  c.finite _ := inferInstance
  rate := 0
  tends := by
    change Tendsto (fun s => (Nat.card Empty : ℝ) / _) _ _
    simp

@[instance_reducible]
def sum (P Q : Spool) : Spool where
  c.index s := P.index s ⊕ Q.index s
  c.finite _ := inferInstance
  rate := P.rate + Q.rate
  tends := (P.tends.add Q.tends).congr fun s => by rw [Nat.card_sum, Nat.cast_add, add_div]

@[instance_reducible]
def prod (P : Spool) (I : Type) [Finite I] : Spool where
  c.index s := P.index s × I
  c.finite _ := inferInstance
  rate := P.rate * Nat.card I
  tends := (P.tends.mul_const _).congr fun s => by rw [Nat.card_prod, Nat.cast_mul, div_mul_eq_mul_div]

private lemma sizeScale : Tendsto (fun s => 2*scale s^2) haze.f atTop :=
  ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (scale_top.mono_left haze_free)).const_mul_atTop
    (show (0:ℝ) < 2 from by norm_num)

lemma halve (P : Spool) : ∃ Q R : Spool, R.rate = 0 ∧
    ∀ s, Nonempty (P.index s ≃ (Q.index s ⊕ Q.index s) ⊕ R.index s) := by
  let n s := Nat.card (P.index s)
  let q : Copies := { index := fun s => Fin (n s / 2), finite := fun _ => inferInstance }
  let r : Copies := { index := fun s => Fin (n s % 2), finite := fun _ => inferInstance }
  have h s : n s = Nat.card (q.index s) + Nat.card (q.index s) + Nat.card (r.index s) := by
    simp only [q, r, Nat.card_fin]
    omega
  have hr : r.Rate haze.f 0 := by
    apply squeeze_zero _ _ (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop sizeScale)
    · intro; positivity
    · intro s
      exact div_le_div_of_nonneg_right (by
        simp only [r, Nat.card_fin]
        exact_mod_cast (Nat.mod_lt (n s) (by decide : 0 < 2)).le) (by positivity)
  have hq : q.Rate haze.f ((P.rate - 0)/2) :=
    ((P.tends.sub hr).div_const _).congr fun s => by
      rw [← sub_div, show Nat.card _ = _ from h s, Nat.cast_add, Nat.cast_add]
      ring
  refine ⟨⟨q, _, hq⟩, ⟨r, 0, hr⟩, rfl, fun s => ?_⟩
  exact Finite.card_eq.mp ((h s).trans (by rw [Nat.card_sum, Nat.card_sum]))

end Spool

/-- Per drawer repeat counts. -/
structure Belt (D : Type) where
  spool : D → Spool

namespace Belt

open Lab

variable {D : Type} (B : Belt D)

abbrev index (s : ℕ) (d : D) := (B.spool d).index s

abbrev Word (X : Type) : Tiles D := fun s d => B.index s d → X

variable [Finite D]

private lemma exists_reg (X : Lab finiteKit) :
    ∃ S, Nonempty (Plot S (B.Word X)) :=
  Plot.available _ (fun d => ⟨_, (B.spool d).size X⟩)

/-- Sensor repeating a finite label. -/
@[no_expose] def register (X : Lab finiteKit) : Shelf D :=
  (B.exists_reg X).choose

@[no_expose] def plot (X : Lab finiteKit) : Plot (B.register X) (B.Word X) :=
  (B.exists_reg X).choose_spec.some

lemma size (X : Lab finiteKit) (d : D) :
    (B.register X).dec.size d = (B.spool d).rate * Real.log (Nat.card X) :=
  tendsto_nhds_unique (((B.register X).dec.ok d).congr (fun s => (B.plot X).iso s d))
    ((B.spool d).size X)

def gate {X Y : Lab finiteKit} (e : Gate X Y) :
    GA (B.register X) (B.register Y) :=
  (B.plot X).gate (B.plot Y) (fun _ _ => Equiv.piCongrRight fun _ => e.toEquiv)

def mul (X Y : finiteKit.groupoid) :
    GA (B.register X ⋄₉ B.register Y) (B.register (X ⋄₉ Y)) :=
  ((B.plot X).prod (B.plot Y)).gate (B.plot (X ⋄₉ Y)) (fun _ _ => Decor.zip)

def unit : GA (Shelf D).one (B.register finiteKit.unit) :=
  (Plot.one D).gate (B.plot _) (fun _ _ =>
    ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩)

def wireRep {X Y : Lab finiteKit} (e : Gate X Y) :=
  (B.plot X).wire (B.plot Y) (fun _ _ => Equiv.piCongrRight fun _ => e.toEquiv)

def zip (X Y : finiteKit.groupoid) :=
  ((B.plot X).prod (B.plot Y)).wire (B.plot (X ⋄₉ Y)) (fun _ _ => Decor.zip)

lemma see_wire {X Y : Lab finiteKit} (g : Gate X Y) (s w d i) :
    (B.plot _).see s (B.wireRep g s w) d i = g ((B.plot _).see s w d i) := by
  rw [wireRep, Plot.see_wire]; rfl

lemma see_zip (X Y : finiteKit.groupoid) (s w d i) :
    (B.plot _).see s (B.zip X Y s w) d i =
      ((B.plot X).see s w.1 d i, (B.plot Y).see s w.2 d i) := by
  erw [zip, Plot.see_wire]; rfl

lemma mark_gate {X Y : Lab finiteKit} (e : Gate X Y) :
    (B.gate e).Mark (fun s => B.wireRep e s) := rfl

lemma mark_mul (X Y : finiteKit.groupoid) :
    (B.mul X Y).Mark (fun s => B.zip X Y s) := rfl

open Patchwork.Specs

lemma agree {S : Shelf D} {X} {g h : GA S (B.register X)} {f f'}
    (p : g.Mark f) (q : h.Mark f') (e : ∀ s w d i,
      (B.plot X).see s (f s w) d i = (B.plot X).see s (f' s w) d i) :
    g = h :=
  Patchwork.Specs.Gate.same p q (Eventually.of_forall fun s w =>
    ((B.plot X).see s).injective (funext fun d => funext (e s w d)))

def functor : SGFun finiteKit.groupoid (Shelf D) where
  obj := B.register
  map := B.gate
  mul := B.mul
  unit := B.unit
  map_id _ := B.agree (B.mark_gate _) (mark_id _) (fun s w d i => B.see_wire ..)
  map_seq g h := B.agree (B.mark_gate _) ((B.mark_gate g).seq (B.mark_gate h))
    fun s w d i => by simp only [see_wire]; rfl
  mul_nat g h := B.agree
    (((B.mark_gate g).tensor (B.mark_gate h)).seq (B.mark_mul ..))
    ((B.mark_mul ..).seq (B.mark_gate _))
    fun s w d i => by simp only [see_zip, see_wire]; rfl
  assoc X Y Z := B.agree
    (((B.mark_mul ..).tensor (mark_id _)).seq ((B.mark_mul ..).seq (B.mark_gate _)))
    ((mark_assoc ..).seq (((mark_id _).tensor (B.mark_mul ..)).seq (B.mark_mul ..)))
    fun s w d i => by simp only [see_zip, see_wire]; rfl
  braid X Y := B.agree ((B.mark_mul ..).seq (B.mark_gate _))
    ((mark_braid ..).seq (B.mark_mul ..))
    fun s w d i => by simp only [see_zip, see_wire]; rfl
  lunit X := B.agree
    ((B.unit.mark.tensor (mark_id _)).seq ((B.mark_mul ..).seq (B.mark_gate _)))
    (mark_lUnit _)
    fun s w d i => by simp only [see_zip, see_wire]; rfl
  runit X := B.agree
    (((mark_id _).tensor B.unit.mark).seq ((B.mark_mul ..).seq (B.mark_gate _)))
    (mark_rUnit _)
    fun s w d i => by simp only [see_zip, see_wire]; rfl

end Belt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
