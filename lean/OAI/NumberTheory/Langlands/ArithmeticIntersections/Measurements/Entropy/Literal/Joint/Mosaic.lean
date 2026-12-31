module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Joint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Enamel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Brackets

/-!
# Exact Witt criteria for packet colors, at any joint spectrum

Cell tags, on a noncentral cell. Type with arbitrary walls (axis
condition can itself be one wall; in the closed two-slope case with
l < h it's entailed by the two walls). Leaf colors.

In particular a criterion purely in terms of readings, with no
choice of sales or installation involved, is equivalent to the
Witt expression in *each* joint spectrum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal

variable {p : Nat.Primes} {L X : Type} [Finite L] [Finite X]
variable {s : Raster V L} {A : Set (V.B.sample p)}
variable {holds : Book V.N → Set L → Prop} {S : Spectrum p holds}
variable {a : Apt V.N} {x : L → X}

namespace Joint

open ArithmeticGeometry.Langlands

variable (h : Joint s A S)
include h

/-- Re-selecting the venue's distinguished apartment does
not change jointness. -/
lemma with_ap (a : Apt V.N) : Joint (V := { V with ap := a }) s A S :=
  ⟨fun x v => h.copies x v, fun hx b _ hr _ hc d => h.accepts hx b hr hc d⟩

open Glass

variable [ProfileAPI]


theorem type_iff [DigitLaws] {I : Type} (walls : I → Plane) (o : Pole)
    (hx : Bits holds (0,0) x) :
    (∀ j, Wall s A a x (walls j)) ↔
      ∀ (i : X) (c : Cell Plane), View.Off walls c → (∃ B, ∀ q ∈ c, |o.v q| < B) →
        (S.digitCuts 0 a).proj c (S.weigh 0 x i) = 0 :=
  (forall_congr' fun _ => h.wall hx _).trans (View.walls_iff S a walls o hx)

/-- Vanishing on noncentral cell (any free coefficient ring). -/
theorem zero_iff [DigitLaws] {O : Type} [CommRing O] (b : Film.Frame O) (y : X → O)
    {c : Cell Plane} (hx : Bits holds (0,0) x) (hc : ¬c.IsCentral) :
    (∀ i k, Saturated s A a x (Reading.digit k (fun j => b.coord (y j) i)) c) ↔
      (cuts S 0 a b).proj c (paint S 0 x y) = 0 := by
  rw [blank]
  simp only [h.saturated hx (Reading.valid_digit ..) hc, S.profile_digit,paint_part]
  exact ⟨fun h q g i k => h i k q g,fun h i k q g => h q g i k⟩

variable [BoxBranchAPI]

/-- Color-tag of order m on noncentral cell. -/
theorem tag_iff {K : Type} [Field K] [NumberField K]
    (b : Film.Frame (𝓞 K)) (σ : K ≃+* K) (e : K →+* Cp p)
    (m : ℕ) (y : X → 𝓞 K)
    {c : Cell Plane} (hx : Bits holds (0,0) x) (hc : ¬c.IsCentral) :
    Saturated s A a x (Reading.arith (e.comp σ.toRingHom) m y) c ↔
      blend _ (AinfOrder.branch p e 0) ^ m ∣ (cuts S 0 a b).proj c
        (paint S 0 x (RingOfIntegers.mapRingHom σ.toRingHom ∘ y)) := by
  rw [← transport, ← varnish.iff_dvd b,paint_tag]
  exact h.saturated hx (Reading.valid_branch ..) hc

/-- Tag criterion on a band with positive endpoints. -/
theorem bright_band_iff (P : Palette) (e : P.F →+* Cp p) (y : X → 𝓞 P.F)
    (b : Film.Frame (𝓞 P.F))
    {u v : ℝ} {m : ℕ} {o : Pole}
    (ha : 0 < u) (hb : 0 < v) (hx : Bits holds (0,0) x) :
    Bright s A a x (Reading.arith (e.comp P.color.toRingEquiv.toRingHom) m y) (inside o u v) ↔
      blend _ (AinfOrder.branch p e 0) ^ m ∣
        (cuts S 0 a b).proj (Zoom.band o.axis ⟨u,ha.ne'⟩ ⟨v,hb.ne'⟩)
          (paint S 0 x (RingOfIntegers.mapRingHom P.color.toRingEquiv.toRingHom ∘ y)) := by
  rw [← transport, ← varnish.iff_dvd b,paint_tag]
  refine Iff.trans (h.bright hx (Reading.valid_branch ..)
    (open_inside _ _ _) (fun g => inside_ne g rfl)) ?_
  refine forall_congr' fun q => ?_
  rw [Zoom.mem_band,o.inner_axis]
  exact ⟨fun g z => g ⟨ha.trans z.1,z⟩,fun g z => g z.2⟩

/-- Exact leaf criteria. -/
theorem enamel_iff [DigitLaws] (l : Leaf) (e : l.P.F →+* Cp p) (y : X → 𝓞 l.P.F)
    (b : Film.Frame (𝓞 l.P.F))
    (ha : 0 < l.a) (hb : 0 < l.b) (hx : Bits holds (0,0) x) :
    Enamel l s A (e.comp l.P.color.toRingEquiv.toRingHom) x y ↔
      (∀ (i : X) (c : Cell Plane), View.Outside l.o l.C c →
        (∃ B, ∀ q ∈ c, |l.o.v q| < B) →
        (S.digitCuts 0 V.ap).proj c (S.weigh 0 x i) = 0) ∧
      blend _ (AinfOrder.branch p e 0) ^ l.m ∣
        (cuts S 0 V.ap b).proj (Zoom.band l.o.axis ⟨l.a,ha.ne'⟩ ⟨l.b,hb.ne'⟩)
          (paint S 0 x (RingOfIntegers.mapRingHom l.P.color.toRingEquiv.toRingHom ∘ y)) := by
  refine and_congr (h.type_iff (fun j => (l.C.edge j).vec l.o) l.o hx) ?_
  exact h.bright_band_iff _ _ _ _ ha hb hx

end Joint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
