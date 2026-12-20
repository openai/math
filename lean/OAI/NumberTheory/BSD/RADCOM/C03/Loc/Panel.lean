module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.WinSpec
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.PanelDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps

/-!
# Panel: specialization as a lattice

The `panel` is the intermediate lattice corresponding to
specialization within the window. Subdivision becomes exact formulas
for its meet and join with a shift.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C : W.C.Ob} {X Y : W.G.Cut}

theorem Comm.dom_iff {v : W.Place} (h : W.Comm A B) : v.Dom A X ↔ v.Dom B X :=
  ⟨fun x => ⟨h.host_iff.mp x.toHost, (or_congr Iff.rfl h.reg_iff).mp x.ok⟩,
   fun x => ⟨h.host_iff.mpr x.toHost, (or_congr Iff.rfl h.reg_iff).mpr x.ok⟩⟩

namespace Place

variable (v : W.Place) {l m u : ℝ} {U V : W.C.Cut}

theorem comm_shift_right (a : W.Bundle A) (t) :
    W.Comm A (v.shift t A) := by
  rcases le_total t 0 with p | p
  · simpa using (v.shift_mono p a).comm.symm
  · exact (v.below_outgoing p a).comm

theorem meet_shift (t) (h : W.Comm A B) :
    W.meet (v.shift t A) (v.shift t B) = v.shift t (W.meet A B) :=
  h.mul_meet (v.bundle_line t)

theorem join_shift (t) (h : W.Comm A B) :
    W.join (v.shift t A) (v.shift t B) = v.shift t (W.join A B) :=
  h.mul_join (v.bundle_line t)

namespace Bound
variable {v} (b : v.Bound l u A B)
include b

theorem comm : W.Comm A B :=
  (v.comm_shift_right b.bundle _).trans b.lo.comm

variable (c : v.Bound l u A C)
include c

theorem meet : v.Bound l u A (W.meet B C) :=
  ⟨b.le, b.bundle, b.lo.meet c.lo, b.hi.meet_below c.hi⟩

theorem join : v.Bound l u A (W.join B C) :=
  ⟨b.le, b.bundle, b.lo.trans (b.hi.comm_left c.hi).join_left, b.hi.join c.hi⟩

theorem latticeCut_join :
    v.latticeCut l u A (W.join B C) = v.latticeCut l u A B ⊔ v.latticeCut l u A C := by
  unfold latticeCut
  rwₒ [b.hi.im_join c.hi, map_sup]

theorem latticeCut_meet :
    v.latticeCut l u A (W.meet B C) = v.latticeCut l u A B ⊓ v.latticeCut l u A C := by
  have e :
      (v.winProj l u A).comap (v.latticeCut l u A (W.meet B C)) =
      (v.winProj l u A).comap (v.latticeCut l u A B ⊓ v.latticeCut l u A C) := by
    rwₒ [comap_inf, (b.meet c).comap_latticeCut,
      b.comap_latticeCut, c.comap_latticeCut, b.hi.im_meet c.hi]
  rwₒ [← (v.epi_winProj l u A).map_comap (U := v.latticeCut l u A (W.meet B C)),
      e, (v.epi_winProj l u A).map_comap]

theorem gap_latticeCut :
    W.charge.gap (v.latticeCut l u A B) (v.latticeCut l u A C) = W.formGap B C := by
  rw [Charge.gap, ← b.latticeCut_meet c,
    b.charge_latticeCut, (b.meet c).charge_latticeCut,
    (b.hi.comm_left c.hi).gap_meet]
  ring

end Bound

namespace Lat
variable {v}

theorem comm (b : v.Lat A B) : W.Comm A B := by
  obtain ⟨_,_,h⟩ := b
  exact h.comm

theorem meet (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.meet B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.meet k).lat

theorem join (b : v.Lat A B) (c : v.Lat A C) : v.Lat A (W.join B C) := by
  obtain ⟨_,_,h,k⟩ := b.common c
  exact (h.join k).lat

end Lat

section
variable (p : l ≤ u) (a : W.Bundle A)
  (s : U ≤ (v.win l u A).full) (t : V ≤ (v.win l u A).full)
include p a s t

theorem latticeOf_inf :
    v.latticeOf l u A (U ⊓ V) = W.meet (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).meet (v.bound_latticeOf p a V))).mp
  rwₒ [(v.bound_latticeOf p a U).latticeCut_meet (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]

theorem latticeOf_sup :
    v.latticeOf l u A (U ⊔ V) = W.join (v.latticeOf l u A U) (v.latticeOf l u A V) := by
  apply ((v.bound_latticeOf p a _).latticeCut_inj
    ((v.bound_latticeOf p a U).join (v.bound_latticeOf p a V))).mp
  rwₒ [(v.bound_latticeOf p a U).latticeCut_join (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf, latticeCut_latticeOf]

theorem gap_latticeOf :
    W.formGap (v.latticeOf l u A U) (v.latticeOf l u A V) = W.charge.gap U V := by
  rwₒ [← (v.bound_latticeOf p a U).gap_latticeCut (v.bound_latticeOf p a V),
    latticeCut_latticeOf, latticeCut_latticeOf]

end

section
variable (p : l ≤ m) (q : m ≤ u) (a : W.Bundle A)
include p q a

theorem latticeOf_im_winUp :
    v.latticeOf l u A (v.winUp l m u A).im = v.shift m A := by
  have e := v.latticeOf_winUp p q a le_rfl
  rwₒ [map_full, latticeOf_full] at e
  exact e

variable (s : U ≤ (v.win l u A).full)
include s

theorem meet_latticeOf_shift :
    W.meet (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf l m A ((v.winUp l m u A).comap U) := by
  have r := p.trans q
  rwₒ [← v.latticeOf_im_winUp p q a, ← latticeOf_inf,
    inf_comm, ← map_comap, latticeOf_winUp]

theorem join_latticeOf_shift :
    W.join (v.latticeOf l u A U) (v.shift m A) =
      v.latticeOf m u A ((v.winDown l m u A).map U) := by
  have r := p.trans q
  rwₒ [← v.latticeOf_im_winUp p q a, ← latticeOf_sup,
      (v.exact_winUp_winDown p q A).eq,
      ← v.latticeOf_winDown p q A ((v.winDown l m u A).map U),
      comap_map, src_winDown, inf_of_le_left s, sup_comm]

end

/-! ## Panels -/

theorem panel_bot (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A ⊥ = v.shift l A := by
  rw [panel, v.winSpec_bot p a, v.latticeOf_bot p a]

theorem panel_full (p : l ≤ u) (a : W.Bundle A) :
    v.panel l u A (W.η.ob A).full = v.shift u A := by
  rw [panel, v.winSpec_full p a, v.latticeOf_full p a]

theorem panel_neg_zero (h A X) :
    v.panel (-h) 0 A X = v.modif h A (v.spec h A X) := by
  rw [panel, latticeOf_neg_zero, winSpec_neg_zero]

theorem shift_panel (l u t A X) :
    v.shift t (v.panel l u A X) = v.panel (l+t) (u+t) A X := by
  rw [panel, shift_latticeOf, shiftCut_winSpec, panel]

namespace Dom

variable {v} (x : v.Dom A X)
include x

@[wt] theorem bound_panel (p : l ≤ u) :
    v.Bound l u A (v.panel l u A X) :=
  v.bound_latticeOf p x.bundle _

theorem lo_panel (p : l ≤ u) : W.Below (v.shift l A) (v.panel l u A X) :=
  (x.bound_panel p).lo

theorem hi_panel (p : l ≤ u) : W.Below (v.panel l u A X) (v.shift u A) :=
  (x.bound_panel p).hi

theorem panel_point (t) : v.panel t t A X = v.shift t A :=
  (x.hi_panel le_rfl).antisymm (x.lo_panel le_rfl)

theorem panel_eq_modif (p : l ≤ u) :
    v.panel l u A X =
      v.modif (u-l) (v.shift u A) (v.spec (u-l) (v.shift u A) X) := by
  rw [panel, latticeOf_eq_modif, x.winSpec_eq_spec p]

theorem panel_shift (p : l ≤ u) (w : W.Place) (t) :
    v.panel l u (w.shift t A) X = w.shift t (v.panel l u A X) := by
  rw [panel, x.winSpec_shift p, latticeOf_shift, panel]

theorem latticeCut_panel (p : l ≤ u) :
    v.latticeCut l u A (v.panel l u A X) = v.winSpec l u A X :=
  v.latticeCut_latticeOf p x.bundle (x.winSpec_le p)

theorem d_panel (p : l ≤ u) :
    W.d (v.panel l u A X) = W.d (v.shift l A) + v.weight * (u-l) * len X := by
  rw [panel, v.d_latticeOf p x.bundle (x.winSpec_le p), x.charge_winSpec p]

theorem gap_panel_le (p : l ≤ u) (y : v.Dom A Y) :
    W.formGap (v.panel l u A X) (v.panel l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [← (x.bound_panel p).gap_latticeCut (y.bound_panel p),
      x.latticeCut_panel p, y.latticeCut_panel p]
  exact x.gap_winSpec_le p y

theorem panel_meet (p : l ≤ m) (q : m ≤ u) :
    W.meet (v.panel l u A X) (v.shift m A) = v.panel l m A X := by
  rw [panel, v.meet_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winUp_winSpec p q, panel]

theorem panel_join (p : l ≤ m) (q : m ≤ u) :
    W.join (v.panel l u A X) (v.shift m A) = v.panel m u A X := by
  rw [panel, v.join_latticeOf_shift p q x.bundle (x.winSpec_le (p.trans q)),
      x.winDown_winSpec p q, panel]

theorem panel_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u A Y) :=
  v.latticeOf_mono p x.bundle (x.winSpec_mono p y le)

theorem comm_panel_shift (p : l ≤ u) (t) :
    W.Comm (v.panel l u A X) (v.shift t A) :=
  (x.bound_panel p).comm.symm.trans (v.comm_shift_right x.bundle t)

theorem panel_upper (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l m A X) (v.panel l u A X) := by
  rw [← x.panel_meet p q]
  exact (x.comm_panel_shift (p.trans q) _).meet_left

theorem panel_lower (p : l ≤ m) (q : m ≤ u) :
    W.Below (v.panel l u A X) (v.panel m u A X) := by
  rw [← x.panel_join p q]
  exact (x.comm_panel_shift (p.trans q) _).join_left

theorem integral_panel {g} (p : l ≤ u) (y : v.Dom B Y)
    (i : W.Integral A B g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel l u B Y) g := by
  apply (v.integral_latticeOf_iff p i (x.winSpec_le p) _).mpr
  exact x.map_winSpec p y (W.lift_on ..) (by rwa [i.eta_lift])

variable {s t : ℝ}

theorem panel_interval_mono (p : l ≤ u) (q : s ≤ t) (ls : l ≤ s) (ut : u ≤ t) :
    W.Below (v.panel l u A X) (v.panel s t A X) :=
  (x.panel_upper p ut).trans (x.panel_lower ls q)

theorem integral_panel_eq_width {g} (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (i : W.Integral (v.shift u A) (v.shift t B) g) (le : g.map X ≤ Y) :
    W.Integral (v.panel l u A X) (v.panel s t B Y) g := by
  have q := sub_nonneg.mpr p
  rw [x.panel_eq_modif p, y.panel_eq_modif (sub_nonneg.mp (e.symm ▸ q)), e,
    v.integral_modif_iff q i ((x.shift v u).spec_le q)]
  exact (x.shift v u).map_spec q (y.shift v t) (W.lift_on ..) (by rwa [i.eta_lift])

theorem below_panel_eq_width (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y)
    (h : W.Below (v.shift u A) (v.shift t B)) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel s t B Y) := by
  constructor
  rw [(x.hi_panel p).eta]
  apply x.integral_panel_eq_width p e y h.toIntegral
  rw [map_id]
  exact inf_le_left.trans le

theorem below_panel (p : l ≤ u) (y : v.Dom B Y) (h : W.Below A B) (le : X ≤ Y) :
    W.Below (v.panel l u A X) (v.panel l u B Y) :=
  x.below_panel_eq_width p rfl y (h.shift v u) le

/-- Product of panels of a common width is below the product-cut
panel of that same width. -/
theorem mul_panel (p : l ≤ u) (e : t-s = u-l) (y : v.Dom B Y) :
    W.Below (v.panel l u A X * v.panel s t B Y)
      (v.panel (l+t) (u+t) (A * B) (X * Y)) := by
  have q : s ≤ t := sub_nonneg.mp (e.symm ▸ sub_nonneg.mpr p)
  have x' := x.winSpec_le p
  have y' := y.winSpec_le q
  rw [win_eq_red] at x'
  rw [win_eq_red, e] at y'
  unfold panel
  rw [latticeOf_eq_modif, latticeOf_eq_modif, latticeOf_eq_modif,
      ← x.winSpec_mul_winSpec p y e, e, add_sub_add_right_eq_sub, ← shift_mul_shift]
  exact v.modif_mul_le (sub_nonneg.mpr p) (x.bundle.shift v u) (y.bundle.shift v t) x' y'

theorem panel_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (A * B) (X * (W.η.ob B).full) = v.panel l u A X * B := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_mul_full p b, shift_mul, latticeOf_eq_modif]
  exact v.modif_mul_full (sub_nonneg.mpr p) (x.bundle.shift v u) b s

theorem panel_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.panel l u (B * A) ((W.η.ob B).full * X) = B * v.panel l u A X := by
  have s := x.winSpec_le p
  rw [win_eq_red] at s
  unfold panel
  rw [latticeOf_eq_modif, x.winSpec_full_mul p b, mul_shift, latticeOf_eq_modif]
  exact v.modif_full_mul (sub_nonneg.mpr p) b (x.bundle.shift v u) s

end Dom
end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
