module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Joint.Mosaic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Divisibility on the horizontal band in a joint spectrum

For N geometries, the tag on the required axial band implies a tag on
the entire horizontal band, including frequencies of arbitrarily
large vertical coordinate.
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


open scoped ENNReal RealInnerProductSpace

variable [ProfileAPI] {p : Nat.Primes} {L X : Type} [Finite L] [Finite X]
variable {s : Raster V L} {A : Set (V.B.sample p)}
variable {holds : Book V.N → Set L → Prop} {S : Spectrum p holds}
variable {x : L → X}

lemma Joint.top_of_wall (h : Joint s A S) (hx : Bits holds (0,0) x)
    {a : Apt V.N} {d q} (w : Wall s A a x d) (pos : 0 < ⟪d,q⟫)
    {r : Reading p X} (hr : r.Valid) :
    S.profile a 0 x r q = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun b => ?_
  have k := S.profile_site hx ((h.wall hx d).mp w
    (b / ⟪d,q⟫) (div_nonneg b.coe_nonneg pos.le)) hr q
  rwa [real_inner_smul_left, div_mul_cancel₀ _ pos.ne',ENNReal.ofReal_coe_nnreal] at k

open Glass

lemma Joint.horizontal [BoxBranchAPI] (h : Joint s A S) (hx : Bits holds (0,0) x)
    (l : Leaf) (e : l.P.F →+* Cp p) (y : X → 𝓞 l.P.F)
    (f : Film.Frame (𝓞 l.P.F))
    (color : Enamel l s A (e.comp l.P.color.toRingEquiv.toRingHom) x y)
    (hl : 0 < l.C.l)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (lo : l.a ≤ a / l.C.h) (hi : b / l.C.l ≤ l.b) :
    blend _ (AinfOrder.branch p e 0) ^ l.m ∣
      (cuts S 0 V.ap f).proj (Zoom.band 1 ⟨a,ha.ne'⟩ ⟨b,hb.ne'⟩)
        (paint S 0 x (RingOfIntegers.mapRingHom l.P.color.toRingEquiv.toRingHom ∘ y)) := by
  rw [← transport, ← varnish.iff_dvd f,paint_tag]
  intro q g
  by_cases bad : ∃ j, 0 < ⟪(l.C.edge j).vec l.o,q⟫
  · obtain ⟨j,pos⟩ := bad
    exact h.top_of_wall hx (color.1 j) pos (Reading.valid_branch ..)
  refine (h.bright hx (Reading.valid_branch ..) (open_inside _ _ _)
    (fun g => inside_ne g rfl)).mp color.2 q ?_
  have hh := hl.trans l.C.lt
  have band : a < q.re ∧ q.re < b := by simpa [Zoom.mem_band] using g
  push Not at bad
  simp only [Edge.inner_vec] at bad
  have k := bad .plus
  have m := bad .minus
  simp [Cone.edge] at k m
  have l₁ : a / l.C.h < l.o.v q := (div_lt_iff₀ hh).mpr (by linarith)
  have l₂ : l.o.v q < b / l.C.l := (lt_div_iff₀ hl).mpr (by linarith)
  exact ⟨(div_pos ha hh).trans l₁, lo.trans_lt l₁, l₂.trans_le hi⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
