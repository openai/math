module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Badge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Joint.Mosaic

/-!
# Tag criterion also for central cells

Here we use an additional property of joint spectra: they detect
each label by the projection onto the central cell.
The argument is intrinsic to that sector and independent of
wall and axis assumptions on holdings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open ArithmeticGeometry.Langlands

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable {p : ℕ} [Fact p.Prime] {N : Type} {K : Type} [Field K] [NumberField K]
variable {L X : Type} [Finite X]

/-- The projection through zero detects letter values. -/
def Distinct {holds : Book N → Set L → Prop} (S : Spectrum p holds) : Prop :=
  ∀ {X : Type} [Finite X] {x : L → X}, Bits holds (0,0) x →
    ∀ {d : Cell Plane}, d.IsCentral →
    ∀ (a : Apt N) (y : X → Cp p),
      (S.cuts 0 a).proj d (S.signal 0 x y) = 0 → ∀ l, y (x l) = 0

open Glass
open scoped ENNReal

variable {holds : Book N → Set L → Prop} {S : Spectrum p holds}
variable {a : Apt N} {d : Cell Plane} {x : L → X}
variable [ProfileAPI] [BoxBranchAPI]


section
omit [VerticalSystem]

omit [BoxBranchAPI] in
/-- Vanishing is automatic when letter values vanish. -/
lemma paint_zero {O : Type} [CommRing O] (S : Spectrum p holds)
    (b : Film.Frame O) (hx : Bits holds (0,0) x)
    (y : X → O) (h : ∀ l, y (x l) = 0) :
    paint S 0 x y = 0 := by
  let z := Set.rangeFactorization x
  have hz : Bits holds (0,0) z := by
    intro u
    have : z ⁻¹' u = x ⁻¹' (Subtype.val '' u) := by
      ext l
      exact (Subtype.val_injective.mem_set_image).symm
    rw [this]; exact hx _
  refine Cup.ext b fun i => ?_
  rw [paint_part,map_zero]
  change S.evalDigit 0 (Subtype.val ∘ z) _ = 0
  rw [S.evalDigit_comp hz]
  refine (congrArg _ ?_).trans (map_zero _)
  funext r
  obtain ⟨_,l,rfl⟩ := r
  simp [h]

/-- Central tag of positive order forces all letter values to vanish. -/
theorem Distinct.of_tag (hs : Distinct S)
    (b : Film.Frame (𝓞 K)) (e : K →+* Cp p)
    (m : ℕ) (y : X → 𝓞 K)
    (hx : Bits holds (0,0) x) (hc : d.IsCentral) (hm : 0 < m)
    (h : blend _ (AinfOrder.branch p e 0) ^ m ∣
      (cuts S 0 a b).proj d (paint S 0 x y)) :
    ∀ l, y (x l) = 0 := by
  let r i := algebraMap (𝓞 K) (AinfOrder p K) (y i)
  let u (i) : unitBall (Cp p) :=
    ⟨_,(BoxBranchAPI.branch e 0).eval_le (r i)⟩
  have zero : (S.cuts 0 a).proj d (S.signal 0 x (fun i => u i)) = 0 := by
    refine eq_zero_of_grade fun k => (S.physical_cell hx a u d k).mpr ?_
    rw [← Reading.branch_one e r u (fun _ => rfl)]
    have low := dvd_trans (pow_dvd_pow _ (show 1 ≤ m from hm)) h
    rw [← varnish.iff_dvd b,paint_tag] at low
    exact fun q g => le_top.trans (low q g).ge
  intro l
  have g : AinfOrder.eval p e 0 (r (x l)) = 0 :=
    hs hx hc a (fun i => u i) zero l
  unfold r at g
  rw [AinfOrder.eval_right,map_eq_zero] at g
  exact Subtype.ext g

end

/-- Exact cell tag criterion (including central cells). -/
theorem Joint.seal_iff {p : Nat.Primes} {holds : Book V.N → Set L → Prop}
    {S : Spectrum p holds} [Finite L] {s : Raster V L} {A : Set (V.B.sample p)}
    (h : Joint s A S) (hs : Distinct S)
    (b : Film.Frame (𝓞 K)) (σ : K ≃+* K) (e : K →+* Cp p)
    (m : ℕ) (y : X → 𝓞 K) (hx : Bits holds (0,0) x) (a : Apt V.N) (d : Cell Plane) :
    Seal s A a x y (e.comp σ.toRingHom) m d ↔
      blend _ (AinfOrder.branch p e 0) ^ m ∣ (cuts S 0 a b).proj d
        (paint S 0 x (RingOfIntegers.mapRingHom σ.toRingHom ∘ y)) := by
  by_cases hc : d.IsCentral
  · rw [← transport]
    simp only [Seal,hc,true_implies,not_true_eq_false,false_implies,and_true]
    refine ⟨fun k => ?_,fun dv hm => hs.of_tag b _ m y hx hc hm dv⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    rw [paint_zero S b hx y (k hm),map_zero]; exact dvd_zero _
  · rw [← h.tag_iff b σ e m y hx hc]
    simp [Seal,hc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
