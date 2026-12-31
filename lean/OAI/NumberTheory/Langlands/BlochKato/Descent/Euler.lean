module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Twists
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Mixed
import Mathlib.Order.Sublattice

/-!
# Euler law and continuity for disjoint changes

Abstract mixed bound on any twist lattice (sw:D1; sr:46). We need a
sublattice predicate (admissibility), supermodularity, and homogeneity
of scalar twist *differences*.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Descent

open Section Filter MeasureTheory Set

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]

/-- Change upon a scalar twist. -/
def inc (χ : M → ℝ) (d : D) (x : M) : ℝ := χ (twist d x) - χ x

structure EulerLaw (adm : M → Prop) (χ : M → ℝ) : Prop where
  sup {x y} : adm x → adm y → adm (x ⊔ y)
  inf {x y} : adm x → adm y → adm (x ⊓ y)
  tw {x} : adm x → ∀ d, adm (twist d x)
  supermod {x y} : adm x → adm y → χ x + χ y ≤ χ (x ⊓ y) + χ (x ⊔ y)
  homog {x y} : adm x → adm y → ∀ (t : ℝ) d,
    inc χ (t • d) x - inc χ (t • d) y = t * (inc χ d x - inc χ d y)

namespace EulerLaw

variable {adm : M → Prop} {χ : M → ℝ} (L : EulerLaw adm χ)
variable {o x y z w : M} {d e : D}

include L

theorem modular (hx : adm x) (hy : adm y) (d : D) :
    inc χ d x + inc χ d y = inc χ d (x ⊓ y) + inc χ d (x ⊔ y) := by
  have bound (t : ℝ) :
      t * (inc χ d x + inc χ d y - (inc χ d (x ⊓ y) + inc χ d (x ⊔ y))) ≤
        χ (x ⊓ y) + χ (x ⊔ y) - (χ x + χ y) := by
    have h := L.supermod (L.tw hx (t • d)) (L.tw hy (t • d))
    rw [← OrderIso.map_sup,← OrderIso.map_inf] at h
    have a := L.homog hx (L.inf hx hy) t d
    have b := L.homog hy (L.sup hx hy) t d
    unfold inc at *
    linear_combination h - a - b
  by_contra h
  have hb := bound ((χ (x ⊓ y) + χ (x ⊔ y) - (χ x + χ y) + 1) /
    (inc χ d x + inc χ d y - (inc χ d (x ⊓ y) + inc χ d (x ⊔ y))))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h)] at hb
  linarith only [hb]

theorem add (hx : adm x) (hy : adm y) (d e : D) :
    inc χ (d+e) x - inc χ (d+e) y =
    (inc χ d x - inc χ d y) + (inc χ e x - inc χ e y) := by
  have a := L.homog hx hy 2 d
  have b := L.homog hx hy 2 e
  have c := L.homog (L.tw hx (d+e)) (L.tw hy (d+e)) (-1) (d-e)
  unfold inc at *
  rw [two_smul] at a b
  simp only [← twist_add, neg_smul, one_smul, show -(d-e)+(d+e)=e+e by abel,
    show d-e+(d+e)=d+d by abel] at c
  linear_combination (a + b - c) / 2

theorem tw_const (hx : adm x) (hy : adm y) (d e : D) :
    inc χ d (twist e x) - inc χ d (twist e y) = inc χ d x - inc χ d y := by
  have a := L.add hx hy d e
  unfold inc at *
  rw [← twist_add, ← twist_add]
  linear_combination a

theorem glued (h : Glue d e x y z) (he : d ⊓ e = 0) (hx : adm x) (hy : adm y) : adm z := by
  obtain ⟨_,h⟩ := (h.eventually_eq he).exists
  rw [h]
  exact L.inf (L.tw hx _) (L.tw hy _)

omit L in
theorem rectangle (a : Near d o x) (b : Near e o y)
    (c : Near e x z) (f : Near d y z) (h : d ⊓ e = 0) :
    x ⊓ y = o ⊓ z ∧ x ⊔ y = o ⊔ z := by
  have hd := h.symm.trans_le inf_le_left
  have he := h.symm.trans_le inf_le_right
  exact ⟨(a.symm.inf f hd).eq (by rw [inf_comm]; exact b.symm.inf c he) h,
    (a.symm.sup f hd).eq (by rw [sup_comm]; exact b.symm.sup c he) h⟩

theorem inc_glued (ho : adm o) (hx : adm x) (hy : adm y) (a : Near d o x) (b : Near e o y)
    (g : Glue d e x y z) (h : d ⊓ e = 0) (f : D) :
    inc χ f x + inc χ f y = inc χ f o + inc χ f z := by
  have hz := L.glued g h hx hy
  have r := rectangle a b g.1 g.2 h
  rw [L.modular hx hy, r.1,r.2, ← L.modular ho hz]

theorem super_glued (hx : adm x) (hy : adm y) (a : Near d o x) (b : Near e o y)
    (g : Glue d e x y z) (h : d ⊓ e = 0) (ax : o ≤ x) (by' : o ≤ y) :
    χ x + χ y ≤ χ o + χ z := by
  have r := rectangle a b g.1 g.2 h
  have oz := (Glue.refl o).le g h ax by'
  simpa [r.1,r.2,oz] using L.supermod hx hy

theorem inc_mono (hx : adm x) (hy : adm y) (a : Near d x y)
    (h : d ⊓ e = 0) (xy : x ≤ y) : inc χ e x ≤ inc χ e y := by
  have he := h.symm.trans_le inf_le_right
  have step (z : M) : Near e z (twist e z) := by simpa using Near.step he 1 z
  have i := L.super_glued hy (L.tw hx e) a (step x) ⟨step y,a.tw e⟩ h xy (twist_ge he x)
  unfold inc
  linear_combination i

omit L

/-! ## Mixed bound -/

/-- Call cost on a d-patch weighted by the mixed form against e. -/
def call (χ : M → ℝ) (d e : D) (x y : M) (t : ℝ) : ℝ :=
  inc χ e y - inc χ e (y ⊓ twist (t • d) x)

/-- Energy, as in integrating the two directed calls of displacements. -/
def energy (χ : M → ℝ) (d e : D) (x y : M) : ℝ :=
  (∫ t in Ioi (0:ℝ), call χ d e x y t) + (∫ t in Ioi (0:ℝ), call χ d e y x t)

/-- Carry out the sweep estimate on the sublattice of admissible
points bounded along d relative to o. -/
private def box (L : EulerLaw adm χ) (o : M) {d : D} (hd : 0 ≤ d) : Sublattice M where
  carrier := {x | adm x ∧ Near d o x}
  infClosed' := fun _ x _ y => ⟨L.inf x.1 y.1,by simpa using x.2.inf y.2 hd⟩
  supClosed' := fun _ x _ y => ⟨L.sup x.1 y.1,by simpa using x.2.sup y.2 hd⟩

private def charge (L : EulerLaw adm χ) (o : M) {d : D} (hd : 0 ≤ d) (h : d ⊓ e = 0) :
    Charge (L.box o hd) where
  h x := inc χ e x.1
  h_mono {x y} := L.inc_mono x.2.1 y.2.1 (x.2.2.symm.trans y.2.2) h
  move x t := ⟨twist (t • d) x.1, L.tw x.2.1 _, x.2.2.trans (.step hd t _)⟩
  move_zero x := Subtype.ext (by simp)
  move_mono x _ _ t := twist_mono (smul_le_smul_of_nonneg_right t hd) x.1
  cofinal x y := by
    obtain ⟨a,_,h⟩ := (y.2.2.symm.trans x.2.2).1
    exact ⟨a,h⟩

variable (hd : 0 ≤ d) (he : 0 ≤ e) (h : d ⊓ e = 0)

include L

private theorem call_eq (x y : L.box o hd) {t} (ht : 0 ≤ t) :
    (L.charge o hd h).call x y t = call χ d e x y t := by
  change inc χ e (x.1 ⊔ y.1) - inc χ e (twist (t • d) x.1 ⊓ (x.1 ⊔ y.1)) = _
  rw [inf_comm]
  unfold call
  have bx := x.2.1
  have by' := y.2.1
  have tx := L.tw bx (t • d)
  have a := L.modular (L.sup bx by') tx e
  rw [sup_comm x.1 y.1, sup_assoc, sup_eq_right.mpr (twist_ge (smul_nonneg ht hd) x.1),
    sup_comm y.1 x.1] at a
  linear_combination a - L.modular by' tx e

private theorem energy_eq (x y : L.box o hd) :
    (L.charge o hd h).energy x y = energy χ d e x y := by
  unfold energy Charge.energy Charge.cost
  apply congrArg₂ (· + ·) <;>
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => L.call_eq hd h _ _ ht.le)

include h in
lemma energy_nonneg (hx : adm x) (hy : adm y) (a : Near d x y) : 0 ≤ energy χ d e x y := by
  have hd := h.symm.trans_le inf_le_left
  let x' : L.box x hd := ⟨x,hx,.refl _⟩
  let y' : L.box x hd := ⟨y,hy,a⟩
  exact (L.energy_eq hd h x' y') ▸ Charge.energy_nonneg _ _ _

private theorem cross (ho : adm o) :
    Cross (L.charge o hd h) (L.charge o he ((inf_comm ..).trans h)) (fun x y => χ (glue d e x y)) := by
  have g (x : L.box o hd) (y : L.box o he) := x.2.2.glue_spec y.2.2 hd he
  have ad (x : L.box o hd) (y : L.box o he) := L.glued (g x y) h x.2.1 y.2.1
  have eqn (x : L.box o hd) (y : L.box o he) (f : D) :=
    L.inc_glued ho x.2.1 y.2.1 x.2.2 y.2.2 (g x y) h f
  constructor
  · intro x u y v hx hy
    unfold mix
    have a := L.supermod (ad u y) (ad x v)
    change x.1 ≤ u.1 at hx
    change y.1 ≤ v.1 at hy
    have low := (g u y).inf (g x v) hd he
    have high := (g u y).sup (g x v) hd he
    rw [inf_eq_right.mpr hx, inf_eq_left.mpr hy] at low
    rw [sup_eq_left.mpr hx, sup_eq_right.mpr hy] at high
    rw [← low.eq h, ← high.eq h] at a
    linear_combination a
  · intro y t x u _ _
    change χ (glue d e x y) - χ (glue d e u y) -
      χ (glue d e x (twist (t • e) y.1)) + χ (glue d e u (twist (t • e) y.1)) ≤
        t * (inc χ e u - inc χ e x)
    apply le_of_eq
    rw [((g x y).tw_right he t).eq h, ((g u y).tw_right he t).eq h]
    have a := eqn x y (t • e)
    have b := eqn u y (t • e)
    have c := L.homog u.2.1 x.2.1 t e
    unfold inc at *
    linear_combination a - b + c
  · intro x t y v _ _
    change χ (glue d e x y) - χ (glue d e (twist (t • d) x.1) y) -
      χ (glue d e x v) + χ (glue d e (twist (t • d) x.1) v) ≤ t * (inc χ d v - inc χ d y)
    apply le_of_eq
    rw [((g x y).tw_left hd t).eq h, ((g x v).tw_left hd t).eq h]
    have a := eqn x y (t • d)
    have b := eqn x v (t • d)
    have c := L.homog v.2.1 y.2.1 t d
    unfold inc at *
    linear_combination a - b + c

include h

/-- Sharp continuity across d and e, independent of the other prescriptions. -/
theorem mixed_sq {u v} (ho : adm o)
    (hx : adm x) (hu : adm u) (hy : adm y) (hv : adm v)
    (ax : Near d o x) (au : Near d o u) (ay : Near e o y) (av : Near e o v) :
    mix (fun x y => χ (glue d e x y)) x u y v ^ 2 ≤
      4 * energy χ d e x u * energy χ e d y v := by
  have hd := h.symm.trans_le inf_le_left
  have he := h.symm.trans_le inf_le_right
  have a := (L.cross hd he h ho).bound_sq ⟨x,hx,ax⟩ ⟨u,hu,au⟩ ⟨y,hy,ay⟩ ⟨v,hv,av⟩
  rw [energy_eq,energy_eq] at a
  exact a

theorem mixed {u v} (ho : adm o)
    (hx : adm x) (hu : adm u) (hy : adm y) (hv : adm v)
    (ax : Near d o x) (au : Near d o u) (ay : Near e o y) (av : Near e o v) :
    |mix (fun x y => χ (glue d e x y)) x u y v| ≤
      energy χ d e x u + energy χ e d y v := by
  have hd := h.symm.trans_le inf_le_left
  have he := h.symm.trans_le inf_le_right
  have a := (L.cross hd he h ho).bound ⟨x,hx,ax⟩ ⟨u,hu,au⟩ ⟨y,hy,ay⟩ ⟨v,hv,av⟩ one_pos
  rw [energy_eq,energy_eq,inv_one,one_mul,one_mul] at a
  exact a

end EulerLaw
end OAI.NumberTheory.Langlands.BlochKato.Descent
