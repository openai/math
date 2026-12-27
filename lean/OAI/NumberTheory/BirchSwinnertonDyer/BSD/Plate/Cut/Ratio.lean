module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual

/-!
# Ratios of sections at universal complex points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open BSD.Common

namespace Cut

variable {R : Type} [CommRing R] {X : Sch R}

open Classical in
/-- Ratio of the section `s` to the section defining `d`, zero where undefined. -/
def ratio (d : Cut X) (s : d.L.Section) (x : X.All) : ℂ :=
  if h : d.Good x.pt then h.frame.coord (s.app x.pt) else 0

section
variable {d : Cut X} {x : X.All}

lemma ratio_eq (s : d.L.Section) (h : d.Good x.pt) :
    d.ratio s x = h.frame.coord (s.app x.pt) := _root_.dite_eq_left h

lemma eq_ratio_iff (h : d.Good x.pt) (s : d.L.Section) (z : ℂ) :
    z = d.ratio s x ↔ z • d.s.app x.pt = s.app x.pt := by
  rw [ratio_eq _ h]
  exact h.frame.eq_coord_iff ..

lemma ratio_smul_section (s : d.L.Section) (h : d.Good x.pt) :
    d.ratio s x • d.s.app x.pt = s.app x.pt :=
  (eq_ratio_iff h ..).mp rfl

lemma ratio_section (h : d.Good x.pt) : d.ratio d.s x = 1 :=
  ((eq_ratio_iff h ..).mpr (one_smul ℂ _)).symm

variable (d) in
lemma ratio_zero_of_vanish (s : d.L.Section) (h : s.app x.pt = 0) :
    d.ratio s x = 0 := by
  unfold ratio
  split
  · rw [h, map_zero]
  · rfl

variable (d)

lemma ratio_add (s t : d.L.Section) :
    d.ratio (s+t) = d.ratio s + d.ratio t := by
  funext x
  simp only [Pi.add_apply, ratio]
  split <;> simp


lemma ratio_smul (r : R) (s : d.L.Section) :
    d.ratio (r • s) = (fun x => x.r r) * d.ratio s := by
  funext x
  simp only [Pi.mul_apply, ratio]
  split <;> simp

end

/-!
## Through a local equation

If an element of a chart ring vanishes along the zero scheme of a section,
then multiplying the ratio by this element extends regularly.

Indeed the element is obtained by pairing the denominator with a dual;
now pair the numerator with the same dual.
-/

section
variable (d : Cut X) (c : X.AffChart)

private lemma exists_dual (f : c.S)
    (hf : ∀ {S : Type} [CommRing S] (q : c.S →+* S), d.Zero (X.map q rfl c.pt) → q f = 0) :
    ∃ w, (d.L.fiber c.pt).pair w (d.s.app c.pt) = f := by
  let I : Ideal c.S := ((d.L.fiber c.pt).pair' (d.s.app c.pt)).range
  suffices f ∈ I from this
  let q := Ideal.Quotient.mk I
  let m := d.L.map q rfl (Eq.refl (X.map q rfl c.pt))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hf
  unfold Zero
  apply m.ext_pair'
  intro w
  have he : m (d.s.app c.pt) = _ := d.s.naturality q rfl rfl
  rw [map_zero, ← he, m.pair_dual]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show _ ∈ I from ⟨w, rfl⟩)


lemma extend_ratio (f : c.S)
    (hf : ∀ {S : Type} [CommRing S] (q : c.S →+* S), d.Zero (X.map q rfl c.pt) → q f = 0)
    (s : d.L.Section) :
    ∃ a : c.S, ∀ (x : X.All), d.Good x.pt →
      d.ratio s x * c.value f x = c.value a x := by
  obtain ⟨w, rfl⟩ := exists_dual d c f hf
  refine ⟨(d.L.fiber c.pt).pair w (s.app c.pt), fun x hx => ?_⟩
  by_cases h : x ∈ c.region
  · let m := d.L.map (c.lift h) _ (c.map_lift h)
    have he (t : d.L.Section) : m (t.app c.pt) = t.app x.pt := t.naturality ..
    rw [c.value_eq h, c.value_eq h, ← m.pair_dual, ← m.pair_dual, he, he,
      ← smul_eq_mul, ← map_smul, ratio_smul_section s hx]
  · rw [c.value_out h, c.value_out h, mul_zero]

end

/-!
## The multiplication condition for two ratios
-/

/-- Condition on a numerator divisible by the denominator of the
first ratio. Here `t` will be the numerator of the second ratio, `u` the
desired numerator after composing. We only impose a pointwise condition. -/
structure Switch (d : Cut X) (s : d.L.Section)
    {M : LineBundle X} (t u : M.Section) : Prop where
  zero (x : X.All) : d.Zero x.pt → t.app x.pt = 0
  smul (x : X.All) : d.Good x.pt → d.ratio s x • t.app x.pt = u.app x.pt

section
variable {d e : Cut X} {s : d.L.Section} {t u : e.L.Section}

lemma Switch.ratio_zero (h : d.Switch s t u) (x : X.All) (hd : d.Zero x.pt) :
    e.ratio t x = 0 :=
  e.ratio_zero_of_vanish _ (h.zero x hd)

lemma Switch.ratio_mul (h : d.Switch s t u) (x : X.All)
    (hd : d.Good x.pt) (he : e.Good x.pt) :
    d.ratio s x * e.ratio t x = e.ratio u x := by
  rw [eq_ratio_iff he, mul_smul, ratio_smul_section _ he]
  exact h.smul x hd

variable (d s)

lemma switch_section : d.Switch s d.s s :=
  ⟨fun _ => id, fun _ => ratio_smul_section s⟩

variable {M : LineBundle X} (t : M.Section)

lemma switch_mul : d.Switch s (d.s.mul t) (s.mul t) where
  zero x h := by
    change LineMod.tmul (d.s.app x.pt) (t.app x.pt) = _
    rw [show d.s.app x.pt = 0 from h]
    exact TensorProduct.zero_tmul ..

  smul x h := by
    change d.ratio s x • LineMod.tmul (d.s.app x.pt) (t.app x.pt) =
      LineMod.tmul (s.app x.pt) (t.app x.pt)
    conv_rhs => rw [← ratio_smul_section s h]
    exact TensorProduct.smul_tmul' ..

lemma switch_mul' : d.Switch s (t.mul d.s) (t.mul s) where
  zero x h := by
    change LineMod.tmul (t.app x.pt) (d.s.app x.pt) = _
    rw [show d.s.app x.pt = 0 from h]
    exact TensorProduct.tmul_zero ..
  smul x h := by
    change d.ratio s x • LineMod.tmul (t.app x.pt) (d.s.app x.pt) =
      LineMod.tmul (t.app x.pt) (s.app x.pt)
    conv_rhs => rw [← ratio_smul_section s h]
    exact (TensorProduct.tmul_smul ..).symm

end

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
