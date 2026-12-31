module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cloud
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Conditions
import OAI.NumberTheory.Langlands.ScoreAlgebra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open CategoryTheory.Langlands
open scoped Ac NNReal
variable {I N : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}

namespace Sun
variable (s : Sun F N)

def gap : Pricing.Gap (RayStar N) where
  d x y := (s.put x).d (s.put y)
  nonneg _ _ := Assignment.d_nonneg ..
  symm _ _ := Assignment.d_comm ..
  self _ := Assignment.d_self ..

abbrev shine (g : Pigment M) : Ink M (RayStar N) := ⟨g, s.put⟩

abbrev row (g : Pigment M) {S : Type} (a : S → Apt N) (x : S → ℝ) :=
  (s.shine g).pull id (Deck.parking (fun i => (a i).star (x i)))

variable (g : Pigment M) {S : Type}


lemma row_combo [PairAPI.{0}] (a : S → Apt N) (x y : S → ℝ) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : t+u=1) :
    s.row g a (t • x + u • y) = (s.row g a x).scale t + (s.row g a y).scale u := by
  apply Ink.ext
  · funext v w
    apply Score2.ext
    change (g v w).ge = ((g v w).toScore.scale t + (g v w).toScore.scale u).ge
    rw [← Score.scale_add _ ht hu, e, Score.scale_one]
  · funext i
    cases i with
    | some i => exact s.linear (a i) (x i) (y i) _ _ ht hu
    | none =>
      change s.put 0 = (s.put 0).scale t + (s.put 0).scale u
      apply Assignment.ext
      intro X
      apply Score2.ext
      change _ = (((s.put 0).flag X).toScore.scale t + ((s.put 0).flag X).toScore.scale u).ge
      rw [← Score.scale_add _ ht hu, e, Score.scale_one]


variable [SingAPI D] (o : Observation I C)

lemma joint [PairAPI.{0}] : ((s.shine g).deck o).Joint c.timer k where
  convex := by
    intro S A B f h a x hx y hy t u ht hu e
    let P (x : (S → ℝ) × ℝ) := (s.row g a x.1).Vanishes h.src h.tgt f x.2
    have eq (x : _) : (((s.shine g).deck o).row A B f id a x.1 x.2 = 0) ↔ P x :=
      (s.shine g).place_zero_iff _ _ h.src h.tgt f _
    apply (eq _).mpr
    change (s.row g a (t • x.1 + u • y.1)).Vanishes _ _ _ _
    rw [s.row_combo g a _ _ ht hu e]
    exact (((eq x).mp hx).scale ht).add (((eq y).mp hy).scale hu)


omit [SingAPI D] in
private lemma reverse {H : Type} {d : Ink M H} {A B ha hb f z} {t : ℝ} (ht : 0 < t)
    (h : (d.scale t).Vanishes (A := A) (B := B) ha hb f (t*z)) :
    d.Vanishes ha hb f z := by
  have e := h.scale (inv_nonneg.mpr ht.le)
  simp only [Ink.Vanishes, Ink.paint_scale, Score2.toScore_scale,
    inv_mul_cancel_left₀ ht.ne'] at e
  simpa [Ink.Vanishes, Score.scale_scale, ht.le, ht.ne'] using e


lemma radial (lin : ∀ v r t, g v (t*r) = (g v r).scale t) :
    ((s.shine g).deck o).Radial c.timer k where
  scale h r hr p z := by
    have e : (s.shine g).pull (r * ·) (Deck.parking (RayStar.dilate r ∘ p)) =
        ((s.shine g).pull id (Deck.parking p)).scale r := by
      apply Ink.ext
      · funext v w
        exact lin v w r
      · funext i
        cases i with
        | some i => exact s.dilate r.coe_nonneg (p i)
        | none => exact s.dilate r.coe_nonneg 0
    unfold Deck.park
    rw [Ink.place_zero_iff _ _ _ h.src h.tgt, Ink.place_zero_iff _ _ _ h.src h.tgt, e]
    exact ⟨fun h => h.scale r.coe_nonneg, reverse hr⟩


variable [PairAPI.{0}]

omit [SingAPI D] in
lemma cone (a : Apt N) : Eucone s.gap.d Set.univ a.star :=
  ⟨trivial, by simp, by simp, a.star_zero, fun {_ _} _ _ => s.dist a _ _⟩

variable [QLinear C]

lemma wire (l : M.Law) : ((s.shine g).deck o).WireLaw c.timer k s.gap.d :=
  (s.shine g).wire_law l s.valid s.gaussian (fun _ _ => rfl)

lemma law (l : M.Law) (m : ∀ X, len D (M.obj X) = X.mass)
    (ho : o.Law c.timer k) (scan : (s.shine g).Scan o) :
    ((s.shine g).deck o).Law c.timer k :=
  (s.shine g).deck_law l m ho (fun x => (s.gaussian x).choose_spec.toCharge) scan

end Sun

open Arith

variable [PairAPI.{0}] [SingAPI D]
variable {R : Arith} [Coherent R] [BandAPI R] {W : Set R.Place}

def sunrise (op : OppAPI W) {h : F.Valid} {d : Cloud (genKit W) h} (v : d.Valid)
    (rd : ∀ j, d.obs.read j = genScroll W) {m : ℕ} {r : Fin m → Assignment F}
    (hr : Recovered h.toLaw r) (e : N ≃ Fin m) :
    Sun F N where
  valid := h
  unit := r ∘ e
  gaussian_unit i := hr.gaussian (e i)
  opp ne := d.recovered v (fun p => op.opposed (Vapor.gap h) (d.law v) (d.wire v) rd p)
    hr (e.injective.ne ne)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
