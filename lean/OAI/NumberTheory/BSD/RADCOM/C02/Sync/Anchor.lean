module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Console
public import OAI.NumberTheory.BSD.RADCOM.C02.Buoy

/-!
# Anchor passage and anchored stage
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

open Ent
variable {F : Frame} [Copies F] {S : Signals F} {s : Scale}

namespace Passage

variable {σ : Type*} {U : σ → Web F} [∀ i, Lat (U i)] [∀ i, Blocks (U i)]
variable {W : Web F} [Lat W] [Blocks W] {z : σ → ℝ}

lemma Rel.emits {p : Passage U W z} {r : Recode (frame s) F} {A B : Reg s}
    {x : W (r A)} {y : W (r B)} {a b} (hx : p.Rel a x) (hy : p.Rel b y) {f : Value A B}
    (h : ∀ i, Emits r (a i) f (b i)) : Emits r x f y :=
  ((hx.ten hy).act _).eq (hx.ten hy) (.of_forall h)

lemma laws (p : Passage U W z) {r : Recode (frame s) F}
    {c : ∀ A, ℝ → W (r A)} {d : ∀ i A, ℝ → U i (r A)}
    (h : ∀ i, AnchorLaws r (d i) (0 ≤ ·))
    (m : ∀ A {t}, 0 ≤ t → p.Rel (fun i => d i A (z i * t)) (c A t)) :
    AnchorLaws r c (0 ≤ ·) where
  zero A := (m A le_rfl).eq p.zero (.of_forall fun i => by rw [mul_zero, (h i).zero])
  speed A t u ht hu := by
    refine ((m A ht).dist_sq (m A hu)).eq (p.const _) ?_
    filter_upwards [p.positive] with i hz
    rw [div_pow, (h i).speed A (mul_nonneg hz.le ht) (mul_nonneg hz.le hu), ← mul_sub]
    field_simp
  center A _ ht := (m A ht).center (p.positive.mono fun i hz =>
    (h i).center A (mul_nonneg hz.le ht))
  act g _ ht := ((m _ ht).act _).eq (m _ ht) (p.positive.mono fun i hz =>
    (h i).act g (mul_nonneg hz.le ht))
  ten A B _ ht := (((m A ht).ten (m B ht)).act _).eq (m _ ht) (p.positive.mono fun i hz =>
    (h i).ten A B (mul_nonneg hz.le ht))
  control {A B} f _ _ ht hu le := by
    have v := (m A ht).ten (m B hu)
    exact (v.act _).eq v (p.positive.mono fun i hz =>
      (h i).control f (mul_nonneg hz.le ht) (mul_nonneg hz.le hu)
        (mul_le_mul_of_nonneg_left le hz.le))
  ea {A B C _} x f k _ ht := by
    obtain ⟨a, hx⟩ := p.total x
    have v := hx.ten (m C ht)
    have w := hx.ten (m B ht)
    unfold defect
    rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow]
    refine (v.dist_sq (v.act _)).le ((w.dist_sq (w.act _)).mul _) ?_
    filter_upwards [p.positive] with i hz
    rw [← mul_pow, mul_div_assoc']
    exact pow_le_pow_left₀ (div_nonneg dist_nonneg hz.le)
      (div_le_div_of_nonneg_right ((h i).ea (a i) f k (mul_nonneg hz.le ht)) hz.le) _

end Passage

variable {P : Type} {ν : P → ℝ} {R : Rhythm ν} {r : R.Beat → Room S}

lemma Wire.holds {v : P} {L : Room S} (w : Wire r v L)
    (b : Buoy s S) (h : ∀ i, b.Holds (R.zoom r i)) : b.Holds L := by
  refine w.p.laws (fun a => h (w.beat a)) (fun A _ ht => ?_)
  simp only [one_mul]; exact w.rel _ ht

namespace Console

variable [Nonempty P] (c : Console r) (b : Buoy s S)

/-- Anchors after synchronization. -/
@[instance_reducible]
def anchored (h : ∀ i, b.Holds (R.zoom r i)) : Anchored s c.g.stage where
  r := b.r
  gen A t := dil t (c.g.v (b.anchor A))
  loc v := b.atRoom (c.localRoom v)
  gen_laws := by
    inhabit P
    exact (c.g.d default).passage.laws (fun _ => (c.wire _).holds b h)
      (fun A _ ht => (c.g.d default).rel_dil (b.anchor A) ht)
  loc_laws v := (c.wire v).holds b h
  solar v A _ ht := (c.g.d v).R_var _ ht
  clean A _ ht := by rw [c.g.stage.h_dil ht, c.g.free _ (b.free A), mul_zero]

end Console
end OAI.NumberTheory.BSD.RADCOM.C02.Sync
