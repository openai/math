module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut

/-!
# Projection and representation on vertical bands

Splitting at the boundaries gives particularly strong representatives:
with rail bounds including uniform liveness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

variable [RawLaw] [Assembly.Theorem]
variable [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {t b : ℝ} {Y Z : Raw p Ls} {a : Apt N}

open Assembly Assembly.Model

variable {c d : ℝ} {x : D.model.A w t}

lemma Means.of_right (h : w.Means t Z x) (hr : w.Right t Z b c)
    (a : Apt N) (hc : c ≠ 0) :
    (D.model.cuts w t a).On (below hc) x :=
  h.eq ▸ Good.on_right hr _ hc

lemma Means.of_left (h : w.Means t Z x) (hr : w.Left t Z b c)
    (a : Apt N) (hc : c ≠ 0) :
    (D.model.cuts w t a).On (above hc) x :=
  h.eq ▸ Good.on_left hr _ hc

lemma Means.right_proj (h : w.Means t Z x) (hr : w.Right t Y b c)
    (hl : w.Left t (Z-Y) b c) (a : Apt N) (hc : c ≠ 0) :
    w.Means t Y ((D.model.cuts w t a).proj (below hc) x) := by
  have hy := (Val.mean hr.val).1
  have e := ((h.sub hy).of_left hl a hc).disjoint (disjoint_below_above (hc := hc) le_rfl).symm
  rw [map_sub,(hy.of_right hr a hc).proj_eq,sub_eq_zero] at e
  rwa [e]

lemma Means.left_proj (h : w.Means t Z x) (hr : w.Right t Y b c)
    (hl : w.Left t (Z-Y) b c) (a : Apt N) (hc : c ≠ 0) :
    w.Means t (Z-Y) ((D.model.cuts w t a).proj (above hc) x) := by
  have e := h.sub (h.right_proj hr hl a hc)
  rwa [← eq_sub_of_add_eq' (proj_below_above (D.model.cuts w t a) hc x)] at e
lemma Means.stripe_proj (h : w.Means t Z x)
    {X : Raw p Ls} (kc : w.Right t X b c) (kc' : w.Left t (Z-X) b c)
    (kd : w.Right t Y b d) (kd' : w.Left t (Z-Y) b d)
    (a : Apt N) (hc : c ≠ 0) (hd : d ≠ 0) (hle : c ≤ d) :
    w.Means t (Y-X) ((D.model.cuts w t a).proj (stripe hc hd) x) := by
  rw [proj_stripe _ hc hd hle]
  exact (h.right_proj kd kd' a hd).sub (h.right_proj kc kc' a hc)

lemma map_on {C} (hs : w ≤ v) (h : (D.model.cuts w t a).On C x) :
    (D.model.cuts v t a).On C (D.model.map hs x) := by
  rw [CellCuts.On, ← Good.map_cuts,h.proj_eq]


lemma represent (hx : Grade x b) :
    ∃ v, ∃ h : w.Free v, ∃ Z, v.Means t Z (D.model.map h.le x) ∧ v.Val t Z b := by
  obtain ⟨v,h,Z,hl,eq⟩ := Good.represent x
  have hm : v.Means t Z (D.model.map (BaseLaw.cost_le h) x) := ⟨hl,eq.symm⟩
  exact ⟨v,h,Z,hm,(hm.grade_iff _).mp (hx.of_norm_le (Good.norm_map_le ..))⟩

lemma Means.extend₂ {x : D.model.A u t} (hs : u ≤ w) (h : w.Means t Z (D.model.map hs x))
    (hs' : w ≤ v) : v.Means t Z (D.model.map (hs.trans hs') x) := by
  have k := h.extend hs'
  rwa [Good.map_trans] at k

variable [Process] [Helpers] [GateAPI]

private lemma represent_cut (hx : Grade x b) (hc : c ≠ 0) :
    ∃ v, ∃ h : w.Free v, ∃ Z Y,
      v.Means t Z (D.model.map h.le x) ∧ v.Cut t Z b c Y := by
  obtain ⟨u,hu,Z,hm,hz⟩ := represent hx
  obtain ⟨v,hv,Y,hy⟩ := vertical_cut hz hc
  exact ⟨v,hu.trans hv,Z,Y,hm.extend₂ hu.le hv.le,hy⟩

lemma represent_below (hx : Grade x b) {hc : c ≠ 0}
    (ho : (D.model.cuts w t a).On (below hc) x) :
    ∃ v, ∃ h : w.Free v, ∃ Z,
      v.Means t Z (D.model.map h.le x) ∧ v.Right t Z b c ∧ v.Sight (Set.Ici t) Z := by
  obtain ⟨v,h,Z,Y,hm,k⟩ := represent_cut hx hc
  have hy := hm.right_proj k.right k.left a hc
  rw [(map_on h.le ho).proj_eq] at hy
  exact ⟨v,h,Y,hy,k.right,k.sight_right⟩

lemma represent_above (hx : Grade x b) {hc : c ≠ 0}
    (ho : (D.model.cuts w t a).On (above hc) x) :
    ∃ v, ∃ h : w.Free v, ∃ Z,
      v.Means t Z (D.model.map h.le x) ∧ v.Left t Z b c ∧ v.Sight (Set.Iic t) Z := by
  obtain ⟨v,h,Z,Y,hm,k⟩ := represent_cut hx hc
  have hz := hm.left_proj k.right k.left a hc
  rw [(map_on h.le ho).proj_eq] at hz
  exact ⟨v,h,Z-Y,hz,k.left,k.sight_left⟩

lemma represent_stripe (hx : Grade x b) (hle : c ≤ d) {hc : c ≠ 0} {hd : d ≠ 0}
    (ho : (D.model.cuts w t a).On (stripe hc hd) x) :
    ∃ v, ∃ h : w.Free v, ∃ Z,
      v.Means t Z (D.model.map h.le x) ∧ v.Left t Z b c ∧ v.Right t Z b d ∧
      v.Sight Set.univ Z := by
  obtain ⟨u,hu,Z,hm,hl,hsl⟩ := represent_above hx (ho.mono inf_le_left)
  obtain ⟨v,hv,Y,k⟩ := vertical_cut hl.val hd
  have hy := (hm.extend₂ hu.le hv.le).right_proj k.right k.left a hd
  rw [(map_on _ (ho.mono inf_le_right)).proj_eq] at hy
  refine ⟨v,hu.trans hv,Y,hy,?_,k.right,k.sight_right.cases ?_⟩
  · simpa only [sub_sub_cancel] using (hl.extend hv.le).sub (k.left.mono le_rfl hle)
  · simpa only [sub_sub_cancel] using (hsl.extend hv.le).sub k.sight_left

lemma represent_compact {C : Cell Plane} (hc : C.CompactVert)
    (ho : (D.model.cuts w t a).On C x) :
    ∃ v, ∃ h : w.Free v, ∃ Z, v.Means t Z (D.model.map h.le x) ∧ v.Compact Z := by
  obtain ⟨_,hx⟩ := exists_grade x
  obtain ⟨R,hR,hle⟩ := exists_stripe hc
  obtain ⟨v,h,Z,hm,h1,h2,-⟩ := represent_stripe hx (by linarith) (ho.mono hle)
  exact ⟨v,h,Z,hm,_,_,_,_,h1,h2⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
